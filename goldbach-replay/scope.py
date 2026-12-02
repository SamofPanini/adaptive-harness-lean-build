#!/usr/bin/env python3
"""Import scope check for a candidate proof, run against the parent commit of the task.

Allowed imports: Mathlib (and its submodules), ResearchSupport.Defs, and Conjectures.* modules that
exist at that commit and whose import closure does not reach the platform's GRH library
(Main, Statements, Lib.*, New.*, ResearchSupport.GRHSource). Building the GRH library takes hours on a
standard runner, so this replay leaves it out of scope.

Candidate files are read in the wide form (public / private / meta import, import all), so a variant
spelling cannot slip an import past the check.
"""
import re
from pathlib import Path

GRH = re.compile(r'^(Main|Statements|Lib\..+|New\..+|ResearchSupport\.GRHSource)$')
IMP = re.compile(r'^import[ \t]+(\S+)', re.M)
IMP_ANY = re.compile(r'^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?(\S+)', re.M)


def grh_tainted(imports):
    """imports: {module: [imported module]}. Returns the modules whose import closure reaches GRH (fixed point)."""
    bad = {m for m, imps in imports.items() if any(GRH.match(i) for i in imps)}
    while True:
        more = {m for m, imps in imports.items() if m not in bad and any(i in bad for i in imps)}
        if not more:
            return bad
        bad |= more


def scope(repo, proof_text):
    """Returns (ok, [reasons]) for the imports of proof_text against the tree at repo."""
    root = Path(repo) / 'lean'
    imports = {}
    for f in sorted((root / 'Conjectures').rglob('*.lean')):
        imports['.'.join(f.relative_to(root).with_suffix('').parts)] = IMP.findall(f.read_text(encoding='utf-8', errors='replace'))
    if not imports:
        raise SystemExit('scope: no Conjectures modules found under %s' % root)
    tainted = grh_tainted(imports)
    bad = []
    for m in IMP_ANY.findall(proof_text):
        if m == 'Mathlib' or m.startswith('Mathlib.') or m == 'ResearchSupport.Defs':
            continue
        if m.startswith('Conjectures.') and m in imports and m not in tainted:
            continue
        why = ('depends on the GRH library' if m in tainted else
               'no such module at this commit' if m.startswith('Conjectures.') else 'not an allowed import')
        bad.append('%s (%s)' % (m, why))
    return not bad, bad
