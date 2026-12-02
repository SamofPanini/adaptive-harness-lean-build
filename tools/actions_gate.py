#!/usr/bin/env python3
"""Actions 闸门：把在 GitHub Actions 上踩过的坑做成会失败的检查（判据与私有实验仓的同名工具一致）。

子命令
  lint [workflow...]      对 .github/workflows/*.yml 做静态检查（默认全部，旧 workflow 的 FAIL 只作参考），并扫与标准库同名的 .py。
  prepush                 git pre-push 钩子入口（stdin 为 git 传入的 ref 行）：只 lint 本次推送改动的或会触发的 workflow ＋ W6
                          ＋ 触发分支检查 ＋ 分钟预算。
  budget                  只打印本月已用分钟与余量。
  selftest                用 tools/gate_fixtures/ 的反例与正例自测判据（prepush 每次先跑）。

判据
  W1 tee        run 块里有「非 echo／printf 的命令 | tee」却没有 `pipefail` ⇒ FAIL。〔实例：脚本中途停机，被 tee 吞成 success〕
                只管 tee：其他管道一律加 pipefail 反而会让 `| head` 因 SIGPIPE 误报失败。
  W2 bash {0}   run 块在循环里调用判定器（check-lean／comparator／judge）却没写 `shell: bash {0}` ⇒ FAIL。〔实例：第一个用例失败后其余用例未跑〕
  W3 timeout    每个 job 须有 `timeout-minutes`，且同行注释 `# measured: <N>m`（单 job 实测），并且 timeout ≤ max(15, 2N) ⇒ 否则 FAIL。
                没有实测值时，只允许「探测跑」：矩阵总数为 1 且 timeout ≤ 60（先跑 1 个 job 量时长，再铺开）。
                〔实例：timeout 给了 180 分，多个 job 空烧到超时〕
  W4 swap       调用 check-lean 的 job 没有建 swap 的步骤 ⇒ FAIL。〔实例：runner 被饿死，平台 workflow 早有此步〕
  W5 matrix     动态矩阵（fromJSON）须在 matrix 行注释 `# max-matrix: <N>`，供预算计算 ⇒ 否则 FAIL。
  W6 stdlib     仓内 .py 与 Python 标准库模块同名 ⇒ FAIL。〔实例：名为 select.py 的脚本遮蔽了标准库 select〕
  W7 parity     第三方 workflow 复现须有对照表；闸门看不到上游文件，无法检查步骤是否列全。
  P1 新提交     推到某 workflow 的触发分支时，被推的提交若已在别的远端分支上 ⇒ FAIL（GitHub 不会起 run）。〔实例：发生过两次〕
  P2 预算       本月已用分钟 ＋ 本次推送可能触发的最坏分钟（矩阵大小 × timeout）> 月度额度 − 保留量 ⇒ FAIL。
                额度与保留量读 tools/actions_budget.json。临时放行：ALLOW_ACTIONS_OVER=1（须经仓库所有者同意）。

依赖：PyYAML（不要用 python3 -I 运行，用户 site-packages 里才有）。
"""
import datetime, fnmatch, json, math, os, re, subprocess, sys
from pathlib import Path

ROOT = Path(subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True, check=True).stdout.strip())
WF = ROOT / '.github' / 'workflows'
REPO = re.sub(r'^.*github\.com[:/]|\.git$', '', subprocess.run(['git', 'remote', 'get-url', 'origin'], capture_output=True, text=True, check=True).stdout.strip())
JUDGE = re.compile(r'check-lean|comparator|judge')
TEE = re.compile(r'^(?![ \t]*(echo|printf)\b)[^\n|]*[^|]\|[ \t]*tee\b', re.M)


def load(path):
    import yaml
    return yaml.safe_load(path.read_text())


def raw_lines(path):
    return path.read_text().splitlines()


def jobs_of(doc):
    return (doc or {}).get('jobs') or {}


def origin_repo(path):
    result = subprocess.run(['git', 'remote', 'get-url', 'origin'], capture_output=True, text=True)
    match = re.fullmatch(r'(?:https?://github\.com/|ssh://git@github\.com/|git@github\.com:)([^/\s]+)/([^/\s]+?)(?:\.git)?/?', result.stdout.strip(), re.I)
    if result.returncode or not match:
        sys.exit('W7 %s:1: 无法从 git remote get-url origin 获取 GitHub owner/repo' % path)
    return (match.group(1) + '/' + match.group(2)).lower()


def lint_parity(path, lines):
    import yaml
    own = origin_repo(path)
    node = yaml.compose(path.read_text())
    def mapping(n):
        return {k.value: v for k, v in n.value} if isinstance(n, yaml.MappingNode) else {}
    jobs = mapping(mapping(node).get('jobs'))
    hits = []
    command = re.compile(r'\bgit\s+(?:remote\s+add\s+\S+|clone)\s+https://github\.com/([\w.-]+/[\w.-]+)', re.I)
    for job in jobs.values():
        steps = mapping(job).get('steps')
        if not isinstance(steps, yaml.SequenceNode):
            continue
        for step in steps.value:
            fields = mapping(step)
            run = fields.get('run')
            if isinstance(run, yaml.ScalarNode):
                for i in range(run.start_mark.line, min(run.end_mark.line + 1, len(lines))):
                    text = lines[i].split('#', 1)[0]
                    for match in command.finditer(text):
                        target = re.sub(r'\.git$', '', match.group(1), flags=re.I).lower()
                        if target != own:
                            hits.append(i + 1)
            uses = fields.get('uses')
            with_fields = mapping(fields.get('with'))
            repository = with_fields.get('repository')
            if (isinstance(uses, yaml.ScalarNode) and re.fullmatch(r'actions/checkout(?:@[^\s]+)?', uses.value, re.I)
                    and isinstance(repository, yaml.ScalarNode)):
                target = re.sub(r'\.git$', '', repository.value, flags=re.I).lower()
                if re.fullmatch(r'[\w.-]+/[\w.-]+', target) and target != own:
                    hits.append(repository.start_mark.line + 1)
    if not hits:
        return []
    where = '%s:%s' % (path.relative_to(ROOT) if path.is_relative_to(ROOT) else path, min(hits))
    markers = [(i, re.fullmatch(r'\s*#\s*parity-table:\s*(.*?)\s*', line)) for i, line in enumerate(lines, 1)]
    markers = [(i, m.group(1)) for i, m in markers if m]
    if len(markers) != 1:
        return ['W7 %s: 须恰有一行 parity-table，实有 %d 行' % (where, len(markers))]
    line_no, name = markers[0]
    relative = Path(name)
    table = (ROOT / relative).resolve()
    if not name or relative.is_absolute() or not table.is_relative_to(ROOT.resolve()):
        return ['W7 %s:%d: parity-table 必须为仓库内相对路径' % (path, line_no)]
    if not table.is_file():
        return ['W7 %s:%d: 对照表 %s 不存在' % (path, line_no, name)]
    table_lines = table.read_text().splitlines()
    errors = []
    if not any(re.fullmatch(r'upstream:\s*[\w.-]+/[\w.-]+@[0-9a-fA-F]{40}:[^\s]+\s*', line) for line in table_lines[:5]):
        errors.append('W7 %s:1: 前 5 行缺合格 upstream' % name)
    def cells(line):
        return [cell.strip() for cell in line.strip().strip('|').split('|')]
    header = next((i for i in range(len(table_lines) - 1)
                   if cells(table_lines[i]) == ['对方步骤', '我方处置', '理由']
                   and len(cells(table_lines[i + 1])) == 3
                   and all(re.fullmatch(r':?-{3,}:?', cell) for cell in cells(table_lines[i + 1]))), None)
    if header is None:
        errors.append('W7 %s:1: 缺少三列表头及分隔行' % name)
        return errors
    rows = []
    for i in range(header + 2, len(table_lines)):
        line = table_lines[i]
        if '|' not in line or not line.strip():
            break
        row = cells(line)
        rows.append(i)
        if len(row) != 3:
            errors.append('W7 %s:%d: 数据行必须有三列' % (name, i + 1))
        elif row[1] not in ('照搬', '改写', '省略'):
            errors.append('W7 %s:%d: 非法处置值 %s' % (name, i + 1, row[1]))
        elif row[1] in ('改写', '省略') and not row[2]:
            errors.append('W7 %s:%d: %s 的理由为空' % (name, i + 1, row[1]))
    if not rows:
        errors.append('W7 %s:%d: 对照表没有数据行' % (name, header + 2))
    # 本地闸门无法读取上游文件，因此不能验证是否列全上游步骤。
    return errors


def lint_workflow(path):
    errs = []
    doc, lines = load(path), raw_lines(path)
    errs += lint_parity(path, lines)
    for name, job in jobs_of(doc).items():
        tm = job.get('timeout-minutes')
        line = next((l for l in lines if re.match(r'[ \t]+timeout-minutes:[ \t]*%s\b' % re.escape(str(tm)), l)), '') if tm else ''
        m = re.search(r'#[ \t]*measured:[ \t]*(\d+(?:\.\d+)?)m', line)
        if tm is None:
            errs.append('W3 %s: job %s 没有 timeout-minutes' % (path.name, name))
        elif not m:
            if re.search(r'#[ \t]*calibration-run:', line) and is_public() and tm <= 350:
                pass   # 公开仓不计额度：允许带标注的校准测量运行（上限仍低于 GitHub 的 6 小时）
            elif matrix_size(job, lines) != 1 or tm > 60:
                errs.append('W3 %s: job %s 没有实测时长（`# measured: <N>m`），只能先以单 job（矩阵 1、timeout ≤60）探测' % (path.name, name))
        elif tm > max(15, 2 * float(m.group(1))):
            errs.append('W3 %s: job %s timeout %s 分 > max(15, 2×实测 %s 分)' % (path.name, name, tm, m.group(1)))
        mat = ((job.get('strategy') or {}).get('matrix'))
        dims = list(mat.values()) if isinstance(mat, dict) else [mat]
        if any(is_dynamic(v) for v in dims):
            if not any(re.search(r'#[ \t]*max-matrix:[ \t]*\d+', l) for l in lines if 'fromJSON' in l):
                errs.append('W5 %s: job %s 动态矩阵缺 `# max-matrix: <N>`' % (path.name, name))
        steps = job.get('steps') or []
        uses_checker = any('check-lean' in (s.get('run') or '') for s in steps)
        if uses_checker and not any('swapon' in (s.get('run') or '') for s in steps):
            errs.append('W4 %s: job %s 调用 check-lean 却没有建 swap 的步骤' % (path.name, name))
        for s in steps:
            run = s.get('run') or ''
            code = '\n'.join(l.split('#')[0] if not l.strip().startswith('#') else '' for l in run.splitlines())
            if TEE.search(code) and 'pipefail' not in code:
                errs.append('W1 %s: job %s 步骤「%s」把命令输出接进 tee 却没有 pipefail' % (path.name, name, s.get('name', '?')[:50]))
            if re.search(r'^[ \t]*(for|while)\b', code, re.M) and JUDGE.search(code) and s.get('shell') != 'bash {0}':
                errs.append('W2 %s: job %s 步骤「%s」在循环里调用判定器，须写 shell: bash {0}' % (path.name, name, s.get('name', '?')[:50]))
    return errs


_PUBLIC = {}


def is_public():
    if 'v' not in _PUBLIC:
        _PUBLIC['v'] = subprocess.run(['gh', 'repo', 'view', REPO, '--json', 'visibility', '-q', '.visibility'],
                                      capture_output=True, text=True).stdout.strip() == 'PUBLIC'
    return _PUBLIC['v']


def lint_stdlib():
    names = set(getattr(sys, 'stdlib_module_names', ()))
    if not names:   # Python < 3.10：用标准库目录与内建模块兜底
        import pkgutil, sysconfig
        std = sysconfig.get_paths()['stdlib']
        names = set(sys.builtin_module_names) | {m.name for m in pkgutil.iter_modules([std, os.path.join(std, 'lib-dynload')])}
        if len(names) < 150:
            return ['W6 标准库模块名只读到 %d 个，读法不对，无法检查' % len(names)]
    out = []
    for p in ROOT.rglob('*.py'):
        if '.git' in p.parts:
            continue
        if p.stem in names:
            out.append('W6 %s 与标准库模块 `%s` 同名' % (p.relative_to(ROOT), p.stem))
    return out


def selftest():
    """闸门自测：tools/gate_fixtures/ 里的反例必须报出 expect.json 所列判据码（按次数），正例必须零报。
    闸门自己出漏洞时（如 12-02 动态矩阵写法被算成 1），这里先失败。"""
    fx = ROOT / 'tools' / 'gate_fixtures'
    exp = json.loads((fx / 'expect.json').read_text())
    errs = []
    for name, codes in exp.items():
        if not name.endswith('.yml'):
            continue
        got = sorted(e.split()[0] for e in lint_workflow(fx / name))
        if got != sorted(codes):
            errs.append('SELFTEST %s：应报 %s，实报 %s' % (name, sorted(codes), got))
    return errs


def lint(paths=None):
    paths = [Path(p) for p in paths] if paths else sorted(WF.glob('*.yml'))
    errs = []
    for p in paths:
        errs += lint_workflow(p)
    return errs + lint_stdlib()


def triggers(doc):
    on = (doc or {}).get('on', (doc or {}).get(True)) or {}
    push = on.get('push') if isinstance(on, dict) else None
    return (push or {}).get('branches') or [] if isinstance(push, dict) else []


def is_dynamic(v):
    return isinstance(v, str) and 'fromJSON' in v


def matrix_size(job, lines):
    """矩阵总数。动态矩阵（整个 matrix 或其中某一维是 fromJSON 字符串）读 `# max-matrix: N` 注释；没有注释按 16 计。
    12-02 订正：最初只认「整个 matrix 是字符串」，而实际写法是 {i: '${{ fromJSON(...) }}'} ⇒ 被算成 1，W3／W5／P2 同时失效。"""
    mat = (job.get('strategy') or {}).get('matrix')
    dims = list(mat.values()) if isinstance(mat, dict) else ([mat] if mat is not None else [])
    n = 1
    for v in dims:
        if isinstance(v, list):
            n *= len(v)
        elif is_dynamic(v):
            mm = [re.search(r'#[ \t]*max-matrix:[ \t]*(\d+)', l) for l in lines if 'fromJSON' in l]
            n *= int(next((m.group(1) for m in mm if m), 16))
    return n


def worst_minutes(path):
    doc, lines = load(path), raw_lines(path)
    return sum(matrix_size(job, lines) * (job.get('timeout-minutes') or 360) for job in jobs_of(doc).values())


def month_used():
    """本月本仓实际运行的 job 分钟（按 job 起止取整累加）。只算拿到 runner 的 job：排队后被取消的 job 也带 started_at，
    12-02 曾因此把 1,808 分算成 3,697 分（与账单 1,809 分对照查出）。"""
    start = datetime.date.today().replace(day=1).isoformat()
    out = subprocess.run(['gh', 'api', '--paginate', 'repos/%s/actions/runs?created=>=%s&per_page=100' % (REPO, start),
                          '-q', '.workflow_runs[].id'], capture_output=True, text=True)
    if out.returncode != 0:
        return None
    used = 0
    for rid in out.stdout.split():
        j = subprocess.run(['gh', 'api', 'repos/%s/actions/runs/%s/jobs?per_page=100' % (REPO, rid), '-q',
                            '.jobs[]|select(.started_at!=null and (.runner_name//"")!="")|[.started_at,(.completed_at//"")]|@tsv'],
                           capture_output=True, text=True)
        for l in j.stdout.splitlines():
            a, b = (l.split('\t') + [''])[:2]
            ta = datetime.datetime.fromisoformat(a.replace('Z', '+00:00'))
            tb = datetime.datetime.fromisoformat(b.replace('Z', '+00:00')) if b else datetime.datetime.now(datetime.timezone.utc)
            used += math.ceil((tb - ta).total_seconds() / 60)
    return used


def budget_cfg():
    return json.loads((ROOT / 'tools' / 'actions_budget.json').read_text())


def prepush(stdin):
    remote = sys.argv[2] if len(sys.argv) > 2 else 'origin'
    worst, hits, touched = 0, [], set()
    errs = selftest() + lint_stdlib()
    for line in stdin.splitlines():
        parts = line.split()
        if len(parts) != 4 or parts[1] == '0' * 40:
            continue
        lref, lsha, rref, rsha = parts
        branch = rref.replace('refs/heads/', '')
        base = rsha if rsha != '0' * 40 else subprocess.run(['git', 'merge-base', lsha, '%s/main' % remote],
                                                            capture_output=True, text=True).stdout.strip()
        if base:
            diff = subprocess.run(['git', 'diff', '--name-only', base, lsha], capture_output=True, text=True).stdout.split()
            touched |= {ROOT / f for f in diff if f.startswith('.github/workflows/') and (ROOT / f).exists()}
        for p in sorted(WF.glob('*.yml')):
            pats = triggers(load(p))
            if any(fnmatch.fnmatch(branch, pat) for pat in pats):
                hits.append((branch, p.name))
                touched.add(p)
                worst += worst_minutes(p)
                others = subprocess.run(['git', 'branch', '-r', '--contains', lsha], capture_output=True, text=True).stdout.split()
                others = [o for o in others if o not in ('%s/%s' % (remote, branch),) and '->' not in o]
                if others:
                    errs.append('P1 推到触发分支 %s 的提交 %s 已在 %s 上：GitHub 不会起 run。先在触发分支上做一个新提交再推'
                                % (branch, lsha[:8], ', '.join(others[:3])))
    for p in sorted(touched):
        errs += lint_workflow(p)
    public = subprocess.run(['gh', 'repo', 'view', REPO, '--json', 'visibility', '-q', '.visibility'],
                            capture_output=True, text=True).stdout.strip() == 'PUBLIC'
    if hits and public:
        print('actions_gate: %s 是公开仓，标准 runner 不计额度，跳过 P2' % REPO, file=sys.stderr)
    elif hits:
        cfg, used = budget_cfg(), month_used()
        if used is None:
            errs.append('P2 读不到本月 Actions 用量（gh api 失败）——读不到不等于充足')
        else:
            room = cfg['monthly_minutes'] - cfg['reserve_minutes'] - used
            print('actions_gate: 本月已用约 %d 分；本次可能触发 %s，最坏 %d 分；可用余量 %d 分（额度 %d − 保留 %d）'
                  % (used, hits, worst, room, cfg['monthly_minutes'], cfg['reserve_minutes']), file=sys.stderr)
            if worst > room and os.environ.get('ALLOW_ACTIONS_OVER') != '1':
                errs.append('P2 最坏 %d 分 > 余量 %d 分。缩小矩阵／压低 timeout，或经 Sam 同意后 ALLOW_ACTIONS_OVER=1' % (worst, room))
    return errs


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else ''
    if cmd == 'lint':
        errs = lint(sys.argv[2:])
    elif cmd == 'prepush':
        errs = prepush(sys.stdin.read())
    elif cmd == 'selftest':
        errs = selftest()
    elif cmd == 'budget':
        cfg, used = budget_cfg(), month_used()
        print('本月已用约 %s 分；额度 %d，保留 %d' % (used, cfg['monthly_minutes'], cfg['reserve_minutes']))
        return
    else:
        sys.exit(__doc__)
    for e in errs:
        print('actions_gate FAIL', e, file=sys.stderr)
    if errs:
        sys.exit(1)
    print('actions_gate: PASS（%s）' % cmd, file=sys.stderr)


if __name__ == '__main__':
    main()
