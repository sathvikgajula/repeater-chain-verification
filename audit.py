"""Fail closed on missing or unexpected transitive axiom reports."""
import re, sys
from pathlib import Path
source, log = (Path(p).read_text() for p in sys.argv[1:])
names = set(re.findall(r'^#print axioms (\S+)', source, re.M))
assert {n.split('.')[-1] for n in names} == set(re.findall(r'^theorem (\w+)',source,re.M))
assert names, 'No declarations found'
assert set(re.findall(r'^#print axioms (\S+)', source, re.M)) == names
assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b', re.sub(r'/-.*?-/|--[^\n]*', '', source, flags=re.S).split('#print axioms')[0]), 'Forbidden source token'
assert not re.search(r'error:|uses .sorry.|sorryAx',log,re.I), 'Lean error or sorry found'
reports = {}
for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log):
    assert m[1] not in reports, f'Duplicate axiom report: {m[1]}'
    reports[m[1]] = set(x.strip() for x in (m[2] or '').split(',') if x.strip())
assert names == set(reports), f'Missing or unexpected axiom reports: {names ^ set(reports)}'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, axioms in sorted(reports.items()):
    assert axioms <= allowed, (name, axioms - allowed)
    print(name, sorted(axioms))
print(f'PASS: {len(names)} declarations; only allowlisted foundational axioms')
