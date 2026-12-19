"""Six-dot example, independent of check.cpp. Standard library only."""
import itertools as it
import math
from collections import Counter

V = range(6)
edges = tuple(it.combinations(V, 2))
trips = tuple(it.combinations(V, 3))
fours = tuple(it.combinations(V, 4))
scale = 10**14

def graph(parts):
    labels = [i for i, size in enumerate(parts) for _ in range(size)]
    return {e for e in edges if labels[e[0]] != labels[e[1]]}

def score(E):
    degrees = [sum(v in edge for edge in E) for v in V]
    # Three vertices induce a connected subgraph iff they have >= 2 edges.
    return Counter(sum(degrees[v]**2 for v in S) for S in trips
                   if sum(p in E for p in it.combinations(S, 2)) >= 2)

def bounds(hist):
    lo = sum(count*math.isqrt(i*scale**2) for i,count in hist.items())
    return lo, lo + sum(hist.values())

def show(name, E):
    a,b = bounds(score(E))
    print(f"{name}, {len(E)} edges, score approx {(a+b)/(2*scale):.8f}")

B, C = graph((2,2,2)), graph((1,2,3))
show("2 + 2 + 2", B)
show("1 + 2 + 3", C)
show("2 + 2 + 2 minus an edge", B - {(0,2)})
print("Gap approx %.8f" % ((bounds(score(B))[0]-bounds(score(C))[1])/scale))

def labels(E):
    return {frozenset(tuple(sorted((perm[i],perm[j]))) for i,j in E)
            for perm in it.permutations(V)}

winners, runners = labels(B), labels(C)
assert len(winners) == 15 and len(runners) == 60
assert bounds(score(B))[0] > bounds(score(C))[1]
first, second, other = 0,0,0
lo_second = bounds(score(C))[0]
for m in range(1 << len(edges)):
    E = frozenset(e for i,e in enumerate(edges) if (m >> i) & 1)
    if any(all(e in E for e in it.combinations(S,2)) for S in fours):
        continue
    if E in winners:
        first += 1
    elif E in runners:
        second += 1
    else:
        assert bounds(score(E))[1] < lo_second
        other += 1
assert first == 15 and second == 60
print("PASS",first,"winners,",second,"runners-up and",other,"other eligible graphs")
