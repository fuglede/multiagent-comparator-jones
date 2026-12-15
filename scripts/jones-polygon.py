#!/usr/bin/env python3
"""Evaluate two derivatives at i for a polygon dissection.

Supply a JSON list of bounded faces, each in cyclic order, with consecutive
vertex indices from 0. Optional signed odd half-lengths are in vertex order
then lexicographic edge order. See notes/jones-polygon-second.md.
"""
import argparse
import json
from itertools import pairwise
from math import prod
from pathlib import Path
from runpy import run_path


def edge(x, y):
    return min(x, y), max(x, y)


def structure(faces):
    """Check that gluing along the dual tree adds a fresh path at each step."""
    if not faces:
        raise ValueError("need a dissection")
    sides = {}
    tree = [{} for _ in faces]
    for v, face in enumerate(faces):
        if len(face) < 3 or len(set(face)) != len(face):
            raise ValueError("need simple faces of length at least three")
        for i, j in pairwise(face+[face[0]]):
            e = edge(i, j)
            if e in sides:
                u = sides[e]
                if u is None or u in tree[v]:
                    raise ValueError("each shared edge must join two different faces once")
                tree[u][v] = tree[v][u] = e
                sides[e] = None
            else:
                sides[e] = v
    queue = [0]
    parent = {0: None}
    vertices = set(faces[0])
    for v in queue:
        for w, e in tree[v].items():
            if w == parent[v]:
                continue
            if w in parent or vertices.intersection(faces[w]) != set(e):
                raise ValueError("expected polygon faces glued along single edges")
            parent[w] = v
            vertices.update(faces[w])
            queue.append(w)
    if len(queue) != len(faces) or vertices != set(range(len(vertices))):
        raise ValueError("use a connected dissection on consecutive vertices from 0")
    return tree, queue, parent, len(vertices), sorted(sides)


def graph_derivatives(faces):
    """Return P, the first two log derivatives in D, and vertex data."""
    tree, queue, parent, n, edges = structure(faces)
    degree = [0]*n
    for i, j in edges:
        degree[i] += 1
        degree[j] += 1
    sign = [(-1)**d for d in degree]
    odd = sum(s < 0 for s in sign)
    msg = {}
    for v in reversed(queue):
        msg[v, parent[v]] = 2**(len(faces[v])-2)*prod(
            1-msg[w, v] for w in tree[v] if w != parent[v])
    p = sum(4*x for x in msg.values())
    first = p-2*len(edges)+odd
    second = -2*odd-2*sum(s*d for s, d in zip(sign, degree))
    total = 0
    for v in queue:
        face = faces[v]
        c = 4*msg[v, parent[v]]*(1-msg.get((parent[v], v), 0))
        total += c
        second += c*(2*len(face)+sum(sign[i] for i in face)-c)
        for w, (i, j) in tree[v].items():
            if w != parent[v]:
                msg[v, w], rem = divmod(c, 4*(1-msg[w, v]))
                assert rem == 0
                shared = -4*msg[w, v]*msg[v, w]
                total -= shared
                second += shared*(4-sign[i]-sign[j]+shared)
    assert total == p
    return p, first, second, sign, edges


def evaluate(faces, weights=None):
    """Weights are signed half-lengths on vertices then sorted edges."""
    p, first, second, sign, edges = graph_derivatives(faces)
    n = len(sign)
    out = dict(P=p, imaginary=2*first, B=second,
               odd=[i for i in range(n) if sign[i] < 0])
    if weights is None:
        return out
    if len(weights) != n+len(edges) or any(x % 2 == 0 for x in weights):
        raise ValueError("provide an odd half-length for every vertex and edge")
    a, b = weights[:n], weights[n:]
    real = 2*sum(a[i] for i in out["odd"])
    t = sum(w*(a[i]+a[j]) for w, (i, j) in zip(b, edges))
    twisted = sum(w*(a[i]*sign[i]+a[j]*sign[j]) for w, (i, j) in zip(b, edges))
    curvature = -4*(twisted+second)
    out.update(real=real, second_at_one=-6*t, real_log_second=curvature,
               result="Jones differs from one" if first or real or t or curvature else "inconclusive")
    return out


def family(t):
    """Even zigzag followed by paired triangle additions until Z'(2) vanishes."""
    if t < 4 or t % 2:
        raise ValueError("need even t at least four")
    faces = [[i, i+1, i+2] for i in range(t)]
    u, v, w = 1, 0, 2
    f = 2*(3*t+2-2**(t+1))//9
    for i in range((t-f)//2):
        a = t+2+2*i
        faces.extend([[u, a, v], [w, a+1, v]])
        u, v, w = w, a+1, v
    return faces


def balanced(faces, t):
    """Make the first four derivatives at one vanish in the zigzag family."""
    _, _, _, n, edges = structure(faces)
    s = (len(faces)-t)//2
    k = (t-2)//4
    count = s+t//2-3-2*k
    v = t+2*s-3
    assert 0 <= count <= s-1 and 3*k <= t-3
    negative = {v, t+1} | {3*i for i in range(1, k+1)}
    leaves = [t+2+2*i for i in range(s) if i+1 != s-1]
    negative.update(leaves[:count])
    assert not any(i in negative and j in negative for i, j in edges)
    assert sum(i in negative or j in negative for i, j in edges) == (len(edges)+1)//2
    a = [-1 if i in negative else 1 for i in range(n)]
    # Prescribe the first edge, then use an Euler trail in the remainder.
    graph = [set() for _ in range(n)]
    for i, j in edges:
        if (i, j) != (t, t+1):
            graph[i].add(j)
            graph[j].add(i)
    stack, path = [t+1], []
    while stack:
        i = stack[-1]
        if not graph[i]:
            path.append(stack.pop())
        else:
            j = graph[i].pop()
            graph[j].remove(i)
            stack.append(j)
    assert path[0] == v and len(path) == len(edges)
    signs = {edge(i, j): (-1)**k for k, (i, j) in enumerate(pairwise([t]+path[::-1]))}
    return a+[signs[e] for e in edges]


def self_test():
    moments = run_path(str(Path(__file__).with_name("jones-four-moments.py")))
    flow = moments["flow"]

    def compare(faces, a, b):
        *_, n, edges = structure(faces)
        triples = [(x, y, w) for (x, y), w in zip(edges, b)]
        word, signs = moments["polygon"](n, triples, 1)
        for i, w in enumerate(a):
            signs[2*i+1] = 2*w-1
        poly = flow["evaluate"](*flow["binary_data"](word, signs))
        data = evaluate(faces, a+b)
        val = [sum(v for e, v in poly.items() if e%4 == j) for j in range(4)]
        d = [sum(e*v for e, v in poly.items() if e%4 == j) for j in range(4)]
        d2 = [sum(e*e*v for e, v in poly.items() if e%4 == j) for j in range(4)]
        assert val[0]-val[2] == 1 and val[1] == val[3]
        assert data["real"] == d[0]-d[2] and data["imaginary"] == d[1]-d[3]
        assert data["real_log_second"] == d2[0]-d2[2]-data["real"]**2+data["imaginary"]**2
        assert data["second_at_one"] == sum(d2)

    compare([[0, 1, 2]], [1, -3, 5], [-1, 3, 1])
    compare([[0, 1, 2], [0, 2, 3]], [-1, 1, 1, -1], [1, 3, 5, -1, 3])
    compare([[0, 1, 2, 3], [0, 3, 4]], [3, 3, -3, -1, -5], [1, -3, 3, -5, 1, 1])
    compare([[0, 1, 2], [0, 2, 3], [0, 3, 4]],
            [1, 1, -1, 1, 1], [1, 1, -1, 1, 1, 1, 1])
    # Branching dual tree. Check B directly by differentiating the rank sum.
    faces = [[0, 2, 4], [0, 1, 2], [2, 3, 4], [0, 4, 5]]
    p, first, second, sign, edges = graph_derivatives(faces)
    rows = [(1 << i) | (1 << j) for i, j in edges]
    n, m = len(sign), len(rows)
    twice = four = 0
    for a in range(1 << n):
        for b in range(1 << m):
            r = moments["base"]["rank"]([x & a for i, x in enumerate(rows) if b >> i & 1])
            k = a.bit_count()+b.bit_count()
            weight = (-1)**(n+m-k)*2**(k-r)
            twice -= r*weight
            four += r*(r+1)*weight
    assert 2*first == twice and 4*second == four-twice**2
    for t in (4, 6, 8):
        faces = family(t)
        s = (len(faces)-t)//2
        p, first, second, sign, edges = graph_derivatives(faces)
        u, v = [i for i in range(len(sign)) if sign[i] < 0]
        assert sorted(sum(x in e for e in edges) for x in (u, v)) == [3, 5]
        assert first == 0 and p == 2*len(edges)-2 and second > 16*2**(t+s)
        if t == 4:
            assert second == 9624
        weights = balanced(faces, t)
        out = evaluate(faces, weights)
        assert out["real"] == out["imaginary"] == out["second_at_one"] == 0
        assert out["real_log_second"] == -4*second and out["result"] == "Jones differs from one"
        n = len(sign)
        graph = [set() for _ in weights]
        for w, (i, j) in enumerate(edges, n):
            graph[w].update([i, j])
            graph[i].add(w)
            graph[j].add(w)
        check = moments["component"](graph, weights, list(range(n)), list(range(n, len(weights))))
        assert all(check[k] == 0 for k in ("T", "S", "R", "U"))
    print("Verified both log derivatives, face sums and the exponential length obstruction.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--family", type=int, help="even zigzag size, at least four")
    parser.add_argument("--weights", help="comma-separated odd half-lengths")
    parser.add_argument("faces", nargs="?", help="JSON array of face cycles")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.faces or args.family is not None:
        faces = json.loads(args.faces) if args.faces else family(args.family)
        weights = balanced(faces, args.family) if not args.faces else None
        if args.weights:
            weights = [int(x) for x in args.weights.split(",")]
        print(json.dumps(evaluate(faces, weights), indent=2))
    else:
        parser.print_help()
