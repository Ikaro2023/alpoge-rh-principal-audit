#!/usr/bin/env python3
"""Per-module .olean comparison and per-target axiom comparison for the Paper #2 Linux replay."""
import glob
import hashlib
import json
import os
import re
from collections import Counter

R = os.path.expanduser('~/zen2_20261127/alpoge-rh-principal-audit-v2.0.0')
O = os.path.expanduser('~/zen2_20261127/results')
X = O + '/extra_axioms'
os.chdir(R)


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


ROOTS = ['lean/support', 'lean/core', 'lean/companion', 'lean/checker_diagnostics']
rc = json.load(open('LINUX_CLEAN_REPLAY_RECEIPT.json'))
sums = {}
for ln in open('SHA256SUMS.txt', encoding='utf-8').read().splitlines():
    if ln.strip():
        h, rel = ln.split('  ', 1)
        sums[rel] = h
J = {f: json.load(open(f, encoding='utf-8')) for f in sorted(glob.glob('receipts/**/*.json', recursive=True))}


def walk(o, src):
    if isinstance(o, dict):
        if o.get('source_sha256') == src and 'olean_sha256' in o:
            yield o['olean_sha256']
        for v in o.values():
            yield from walk(v, src)
    elif isinstance(o, list):
        for v in o:
            yield from walk(v, src)


rows = []
for m in rc['modules']:
    rel = m['module'].replace('.', '/')
    root = [r for r in ROOTS if os.path.exists(f'{r}/{rel}.lean')][0]
    srcrel = f'{root}/{rel}.lean'
    ob = sha(f'{root}/{rel}.olean')
    exp = rf = None
    for f, j in J.items():
        for v in walk(j, m['source_sha256']):
            exp, rf = v, f
    rows.append(dict(module=m['module'], source=srcrel, source_sha256=m['source_sha256'],
                     source_in_SHA256SUMS=(sums.get(srcrel) == m['source_sha256']),
                     built_olean_sha256=ob, receipt=rf or '', receipt_olean_sha256=exp or '',
                     olean_match=('MATCH' if exp == ob else 'DIFF') if exp else 'n/a (no bundled receipt)',
                     lean_sec=m['lean_sec'], leanchecker_sec=m['leanchecker_sec']))
with open(O + '/modules_olean_compare.tsv', 'w', newline='\n') as f:
    k = list(rows[0].keys())
    f.write('\t'.join(k) + '\n')
    for r in rows:
        f.write('\t'.join(str(r[x]) for x in k) + '\n')

AX_RE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
NOAX_RE = re.compile(r"'([^']+)' does not depend on any axioms")


def parse_ax(text, into):
    for n, a in AX_RE.findall(text):
        into[n] = sorted(x.strip() for x in a.replace('\n', ' ').split(','))
    for n in NOAX_RE.findall(text):
        into[n] = []


got, decls, per_mod, union = {}, {}, {}, {}
for g in ['support', 'core', 'companion', 'diag']:
    t = open(f'{X}/{g}.out').read()
    assert not re.search(r'error', t), (g, 'error in output')
    parse_ax(t, got)
    m = re.search(r'GROUP_DECLS (\d+) PER_MODULE \[(.*?)\]\n', t, re.S)
    decls[g] = int(m.group(1))
    per_mod[g] = re.sub(r'\s+', ' ', m.group(2))
    u = re.search(r'GROUP_AXIOM_UNION \[([^\]]*)\]', t)
    union[g] = sorted(x.strip() for x in u.group(1).split(',') if x.strip())


def targets(f):
    d = J[f]
    if isinstance(d.get('targets'), list):
        return d['targets']
    if 'lean' in d and 'stdout' in d['lean']:
        return re.findall(r"'([^']+)' depends on axioms:", d['lean']['stdout'])
    return J['receipts/five_kernel/GOAL_B_21_TARGETS.json']['targets']


STD = {'propext', 'Classical.choice', 'Quot.sound'}
recf = sorted(glob.glob('receipts/five_kernel/*_VERIFICATION.json')) + \
    sorted(glob.glob('receipts/checker_diagnostics/*_VERIFICATION.json'))
out = []
for f in recf:
    claims = {}

    def ws(o):
        if isinstance(o, dict):
            for k, v in o.items():
                if k != 'grounded_layer':  # archive-linked layer, outside default replay
                    ws(v)
        elif isinstance(o, list):
            for v in o:
                ws(v)
        elif isinstance(o, str):
            parse_ax(o, claims)
    ws(J[f])
    for t in targets(f):
        c, g = claims.get(t), got.get(t)
        cn = None if c is None else sorted({'Classical.choice' if x == 'choice' else x for x in c})
        if c is None:
            match = 'n/a (receipt has no axiom text)'
        elif c == g:
            match = 'MATCH'
        elif cn == g:
            match = 'MATCH (receipt pp name `choice` = Classical.choice)'
        else:
            match = 'DIFF'
        out.append(dict(receipt=f, target=t,
                        linux_axioms=','.join(g) if g is not None else 'NOT_PRINTED',
                        receipt_axioms=','.join(c) if c is not None else '-',
                        standard_only=(g is not None and set(g) <= STD), match=match))
with open(O + '/axioms_targets_compare.tsv', 'w', newline='\n') as f:
    k = list(out[0].keys())
    f.write('\t'.join(k) + '\n')
    for r in out:
        f.write('\t'.join(str(r[x]) for x in k) + '\n')

S = dict(
    targets=len(out),
    printed=sum(r['linux_axioms'] != 'NOT_PRINTED' for r in out),
    standard_only=sum(r['standard_only'] for r in out),
    no_axioms=sum(r['linux_axioms'] == '' for r in out),
    match_counts=dict(Counter(r['match'] for r in out)),
    axioms_seen_in_targets=sorted({a for r in out for a in r['linux_axioms'].split(',') if a and a != 'NOT_PRINTED'}),
    all_module_decls_total=sum(decls.values()),
    all_module_decls_by_group=decls,
    all_module_decls_by_module=per_mod,
    axiom_union_over_all_module_decls=union,
    olean_compare=dict(Counter(r['olean_match'] for r in rows)),
    sources_matching_SHA256SUMS=sum(r['source_in_SHA256SUMS'] for r in rows),
    modules=len(rows),
)
json.dump(S, open(O + '/axioms_and_olean_summary.json', 'w'), indent=2)
print(json.dumps(S, indent=1))
