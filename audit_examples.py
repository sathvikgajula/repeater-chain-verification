"""Read the exported orbit witnesses without importing any construction code."""
import csv, itertools, collections, math
from fractions import Fraction as Q
groups=collections.defaultdict(list)
with open('pairwise_witnesses.csv') as f:
    for a in csv.DictReader(f):
        groups[(int(a['n']),Q(a['link_fidelity']),a['extremum'])].append(
            ([int(a[x]) for x in ['I','X','Z','Y']],Q(a['orbit_mass']),Q(a['target_fidelity'])))
assert len(groups)==8
for (n,f,side),rows in groups.items():
    probabilities=[f]+[(1-f)/3]*3
    assert all(sum(c)==n and min(c)>=0 and w>0 for c,w,h in rows)
    assert sum(w for c,w,h in rows)==1
    assert len(set(h for c,w,h in rows))==1
    success=0
    pair=collections.Counter()
    for c,w,h in rows:
        for perm in itertools.permutations(c[1:]):
            k=[c[0],*perm]
            syndrome=0
            for i in range(4):
                for _ in range(k[i]):syndrome^=i
                for j in range(4):
                    pair[i,j]+=w*k[i]*(k[j]-(i==j))/(6*n*(n-1))
            success+=w*(syndrome==0)/6
    assert success==rows[0][2]
    assert all(pair[i,j]==probabilities[i]*probabilities[j]
               for i in range(4) for j in range(4))
    print(n,f,side,success,'all 16 ordered probabilities exact')
with open('graph.csv') as f:
    rows=list(csv.DictReader(f))
assert len(set(x['path'] for x in rows))==len(rows)==49
assert all((x['product_above_half_but_min_not']=='True')==(x['links']=='3') for x in rows)
print('Path counts by length',sorted(collections.Counter(x['links'] for x in rows).items()))
