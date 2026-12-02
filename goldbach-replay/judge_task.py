#!/usr/bin/env python3
"""Judge every candidate of one task in a queued batch (one Actions job = one task).

Preconditions (done by the workflow): the parent commit of the task is checked out at <base> and the
task's file is absent; toolchain, `lake exe cache get`, the production prebuild and swap are in place.

For each manifest item {id, i, lemma, statement_of?}:
  scope check fails          -> REJECTED / stage=scope (the checker is not run)
  check-lean exit 0          -> ACCEPTED
  exit 1                     -> REJECTED / stage=check (reason = last `REJECTED (...)` line)
  exit 124 or 137            -> TIMEOUT (per-candidate limit: item or manifest `candidate_timeout_s`, default 1200, at most 10800)
  exit 3 or anything else    -> CHECKER_FAULT
`statement_of` (default: i) picks whose recorded statement the candidate is checked against.
The log returned is stdout + stderr of the checker, first 3000 and last 1000 characters. check-lean passes on
only the last lines of a failed build, so (as the platform workflow does) every lake call goes through
lake-log.sh, which keeps the full output, and the first errors of each failed build are put at the top of the log.
Fail-closed: no items for this task, a missing candidate file, a lemma that does not match tasks.json,
or the task file already present at the parent commit stops the job.

Usage: judge_task.py <base> <tasks.json> <i> <batch dir with manifest.json and candidates> <out dir>
Environment: TC_BIN, NODE_BIN, GOLDBACH_HOME.
"""
import json, os, re, subprocess, sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
from scope import scope

BASE, TASKS, I, Q, OUT = Path(sys.argv[1]), json.loads(Path(sys.argv[2]).read_text())['tasks'], int(sys.argv[3]), Path(sys.argv[4]), Path(sys.argv[5])
t = TASKS[I]
assert t['i'] == I
man = json.loads((Q / 'manifest.json').read_text())
LIMIT = int(man.get('candidate_timeout_s', 1200))
if not 60 <= LIMIT <= 10800:
    sys.exit('stop: candidate_timeout_s %d out of range' % LIMIT)
items = [x for x in man['items'] if x['i'] == I]
if not items:
    sys.exit('stop: no items for task %d in this batch' % I)
for x in items:
    lim = int(x.get('candidate_timeout_s', LIMIT))
    if not 60 <= lim <= 10800:
        sys.exit('stop: item %s candidate_timeout_s %d out of range' % (x['id'], lim))
    if x['lemma'] != t['lemma']:
        sys.exit('stop: item %s names lemma %s, tasks.json has %s' % (x['id'], x['lemma'], t['lemma']))
    if not (Q / (x['id'] + '.lean')).is_file():
        sys.exit('stop: missing candidate %s' % x['id'])
target = BASE / t['file']
if target.exists():
    sys.exit('stop: the task file already exists at the parent commit')
OUT.mkdir(parents=True, exist_ok=True)
env = {'HOME': os.environ['HOME'], 'LANG': 'C.UTF-8',
       'PATH': '%s:%s:/usr/bin:/bin' % (os.environ['TC_BIN'], os.environ['NODE_BIN']),
       'GOLDBACH_REAL_LAKE': str(Path(__file__).resolve().parent / 'lake-log.sh'), 'LAKE_REAL': os.environ['TC_BIN'] + '/lake',
       'GOLDBACH_HOME': os.environ['GOLDBACH_HOME']}
if not os.access(env['GOLDBACH_REAL_LAKE'], os.X_OK):
    sys.exit('stop: lake-log.sh is not executable')
FIRST = re.compile(r'^lake |^error|^\u2716|: error')


def first_errors(builds):
    """Same selection as the platform workflow: per failed build, cmd+out+err without the module-system notice,
    up to 8 matching lines, each with the 15 lines after it."""
    parts = []
    for b in sorted(builds.iterdir()):
        cmd = (b / 'cmd').read_text(encoding='utf-8', errors='replace') if (b / 'cmd').exists() else ''
        if not cmd or cmd.rstrip().endswith('(exit 0)'):
            continue
        text = cmd + ''.join((b / f).read_text(encoding='utf-8', errors='replace') for f in ('out', 'err') if (b / f).exists())
        lines = [l for l in text.splitlines() if 'designed for use with the module system' not in l]
        keep, hits = set(), 0
        for n, l in enumerate(lines):
            if FIRST.search(l):
                hits += 1
                if hits > 8:
                    break
                keep.update(range(n, min(n + 16, len(lines))))
        if keep:
            parts.append('----- first errors of a build that failed -----\n' + '\n'.join(lines[n] for n in sorted(keep)) + '\n')
    return ''.join(parts)


rows = []
for x in items:
    j = x.get('statement_of', I)
    stmt = OUT / ('statement-%s.txt' % x['id'])
    stmt.write_text(TASKS[j]['statement'], encoding='utf-8')
    src = (Q / (x['id'] + '.lean')).read_text(encoding='utf-8')
    row = dict(id=x['id'], i=I, lemma=t['lemma'], parent=t['parent'], statement_of=j)
    ok, bad = scope(BASE, src)
    if not ok:
        log = 'REJECTED (scope): these imports are not allowed:\n' + '\n'.join(bad) + '\n'
        row.update(verdict='REJECTED', stage='scope', exit=None, seconds=0, reason=log.splitlines()[0])
    else:
        target.write_text(src, encoding='utf-8')
        builds = OUT / ('builds-%s' % x['id'])
        builds.mkdir()
        env['GOLDBACH_BUILD_LOGS'] = str(builds)
        t0 = time.time()
        try:
            r = subprocess.run(['timeout', '-k', '30', str(int(x.get('candidate_timeout_s', LIMIT))), 'node', 'tools/check-lean.mjs', t['file'], str(stmt), 'check'],
                               cwd=BASE, env=env, capture_output=True)
            code, so, se = r.returncode, r.stdout.decode('utf-8', 'replace'), r.stderr.decode('utf-8', 'replace')
        finally:
            target.unlink()
        log = (first_errors(builds) if code != 0 else '') + so + ('\n--- stderr ---\n' + se if se.strip() else '')
        lines = [l for l in so.splitlines() if l.strip()]
        rej = [l for l in lines if l.startswith('REJECTED')]
        v = {0: 'ACCEPTED', 1: 'REJECTED', 124: 'TIMEOUT', 137: 'TIMEOUT'}.get(code, 'CHECKER_FAULT')
        row.update(verdict=v, stage='check', exit=code, seconds=round(time.time() - t0, 1),
                   reason=(rej[-1] if rej else (lines[-1] if lines else ''))[:300])
    (OUT / (x['id'] + '.log')).write_text(log, encoding='utf-8')
    row['feedback_log'] = log if len(log) <= 4000 else log[:3000] + '\n[...]\n' + log[-1000:]
    rows.append(row)
    print('JUDGE %s %s %s %s' % (x['id'], row['verdict'], row['stage'], row['reason'][:120]), flush=True)
if target.exists():
    sys.exit('stop: the task file was not cleaned up')
(OUT / ('rows-%02d.json' % I)).write_text(json.dumps(rows, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')
