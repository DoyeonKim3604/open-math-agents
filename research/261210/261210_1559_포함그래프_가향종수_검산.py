"""Verify the orientable genera of the pair/triple inclusion graphs on six and seven labels.

Run with Python 3.10 or later. The verifier uses only the standard library.
Vertex labels are positive integers encoding subsets by their set bits.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product


def graph(n):
    vertices = [v for v in range(1 << n) if v.bit_count() in (2, 3)]
    return {v: tuple(w for w in vertices if (v ^ w).bit_count() == 1) for v in vertices}


def face_lengths(adjacency, rotation):
    assert rotation.keys() == adjacency.keys()
    successor = {}
    for v, around in rotation.items():
        assert sorted(around) == sorted(adjacency[v])
        for k, previous in enumerate(around):
            successor[previous, v] = (v, around[(k + 1) % len(around)])
    remaining = set(successor)
    lengths = []
    while remaining:
        start = next(iter(remaining))
        dart = start
        length = 0
        while dart in remaining:
            remaining.remove(dart)
            dart = successor[dart]
            length += 1
        assert dart == start
        lengths.append(length)
    return tuple(sorted(lengths))


SIX_ROTATION = """
3:7 35 11 19
5:7 37 21 13
6:7 22 14 38
9:11 13 41 25
10:11 42 26 14
12:13 14 28 44
17:19 25 21 49
18:19 50 26 22
20:21 28 22 52
24:25 56 26 28
33:35 49 37 41
34:35 38 50 42
36:37 38 52 44
40:41 44 42 56
48:49 52 56 50
7:3 6 5
11:3 10 9
13:5 9 12
14:6 12 10
19:3 17 18
21:5 17 20
22:6 18 20
25:9 24 17
26:10 24 18
28:12 20 24
35:3 33 34
37:5 36 33
38:6 34 36
41:9 33 40
42:10 34 40
44:12 40 36
49:17 33 48
50:18 48 34
52:20 48 36
56:24 40 48
"""
SEVEN_ORBITS = """
3:7 11 35 19 67
5:7 37 21 69 13
9:11 13 41 73 25
7:3 6 5
11:3 9 10
13:5 12 9
19:3 17 18
21:5 20 17
"""


def certificate(rows, n, repeat):
    def shift(v):
        return ((v << 1) % (1 << n)) | (v >> (n - 1))

    rotation = {}
    for line in rows.strip().splitlines():
        first, rest = line.split(":")
        v, around = int(first), tuple(map(int, rest.split()))
        for _ in range(repeat):
            assert v not in rotation
            rotation[v] = around
            v, around = shift(v), tuple(map(shift, around))
    return rotation


def hexagon(pivot, triple):
    a = 1 << pivot
    b, c, d = (1 << j for j in triple)
    return (a | b, a | b | c, a | c, a | c | d, a | d, a | d | b)


def edge(b, c):
    return 1 << (min(b, c) * 7 + max(b, c))


def triangles_and_wedges(pivot, count):
    candidates = list(combinations([i for i in range(7) if i != pivot], 3))
    packs = []
    for faces in combinations(candidates, count):
        covered = 0
        wedges = [0] * 7
        for tri in faces:
            mask = sum(edge(b, c) for b, c in combinations(tri, 2))
            if covered & mask:
                break
            covered |= mask
            for b, c, d in (tri, (tri[1], tri[2], tri[0]), (tri[2], tri[0], tri[1])):
                wedges[b] |= edge(c, d)
        else:
            packs.append((faces, tuple(wedges)))
    return packs


def prove_first_packing_orbit(packs):
    representative = packs[0][0]
    orbit = set()
    for perm in permutations(range(1, 7)):
        fs = tuple(sorted(tuple(sorted(perm[x - 1] for x in f)) for f in representative))
        orbit.add(fs)
    assert orbit == {p[0] for p in packs}


class SevenVerifier:
    def __init__(self):
        self.graph = graph(7)
        self.orders = {}
        self.wedges = {}
        for v, neighbors in self.graph.items():
            options = [(neighbors[0],) + p for p in permutations(neighbors[1:]) if p[0] < p[-1]]
            self.orders[v] = options
            if v.bit_count() == 2:
                self.wedges[v] = []
                for order in options:
                    extras = [(w ^ v).bit_length() - 1 for w in order]
                    self.wedges[v].append(sum(edge(x, extras[k - 1]) for k, x in enumerate(extras)))

    @cache
    def compatible_orders(self, v, wedges_a, wedges_b):
        if wedges_a & wedges_b:
            return ()
        required = wedges_a | wedges_b
        return tuple(order for mask, order in zip(self.wedges[v], self.orders[v])
                     if mask & required == required)

    def evaluate(self, chosen):
        local_orders = []
        for v, options in self.orders.items():
            if v.bit_count() == 2:
                a, b = (j for j in range(7) if v & (1 << j))
                options = self.compatible_orders(v, chosen[a][1][b], chosen[b][1][a])
            local_orders.append((v, options))
        local_orders.sort(key=lambda item: (item[0].bit_count() == 2, len(item[1])))
        corners = defaultdict(list)
        face_number = 0
        for a, (triangles, _) in enumerate(chosen):
            for t in triangles:
                cycle = hexagon(a, t)
                for k, v in enumerate(cycle):
                    corners[v].append((128 + face_number, cycle[k - 1], cycle[(k + 1) % 6]))
                face_number += 1

        def possible_signs(equations):
            neighbors = defaultdict(list)
            for v, f, d in equations:
                neighbors[v].append((f, d))
                neighbors[f].append((v, d))
            signs, components = {}, []
            for start in self.graph:
                if start in signs:
                    continue
                signs[start] = 0
                component, stack = [], [start]
                while stack:
                    u = stack.pop()
                    component.append(u)
                    for w, parity in neighbors[u]:
                        required = signs[u] ^ parity
                        if w in signs:
                            if signs[w] != required:
                                return None
                        else:
                            signs[w] = required
                            stack.append(w)
                components.append(component)
            return signs, components

        def equations_at(v, order):
            extra = []
            for f, prev, nxt in corners[v]:
                k = order.index(prev)
                if order[(k + 1) % len(order)] == nxt:
                    parity = 0
                else:
                    assert order[k - 1] == nxt
                    parity = 1
                extra.append((v, f, parity))
            return extra

        triple_equations = []
        rotation = {}
        pair_choices = []
        for v, options in local_orders:
            if v.bit_count() == 3:
                (rotation[v],) = options
                triple_equations.extend(equations_at(v, rotation[v]))
            else:
                pair_choices.append((v, [(order, equations_at(v, order)) for order in options]))
        if possible_signs(triple_equations) is None:
            return

        for selection in product(*(opts for v, opts in pair_choices)):
            equations = list(triple_equations)
            for (v, _), (order, extra) in zip(pair_choices, selection):
                rotation[v] = order
                equations.extend(extra)
            signed = possible_signs(equations)
            if signed is None:
                continue
            base_signs, components = signed
            # Reversing the orientation globally preserves all face lengths.
            for choices in product((0, 1), repeat=len(components) - 1):
                signs = dict(base_signs)
                for flip, component in zip(choices, components[1:]):
                    if flip:
                        for v in component:
                            signs[v] ^= 1
                oriented = {v: order[::-1] if signs[v] else order for v, order in rotation.items()}
                lengths = face_lengths(self.graph, oriented)
                self.histogram[len(lengths)] += 1

    def run(self, first_count):
        self.histogram = Counter()
        self.survivors = 0
        packs = [triangles_and_wedges(a, first_count if a == 0 else 4) for a in range(7)]
        prove_first_packing_orbit(packs[0])
        allowed = {}
        for a, b in combinations(range(7), 2):
            v = (1 << a) | (1 << b)
            for ia, (_, wa) in enumerate(packs[a]):
                allowed[a, ia, b] = sum(1 << ib for ib, (_, wb) in enumerate(packs[b])
                                        if self.compatible_orders(v, wa[b], wb[a]))

        def recurse(chosen, domains):
            a = len(chosen)
            if a == 7:
                self.survivors += 1
                self.evaluate(chosen)
                return
            remaining = domains[a]
            while remaining:
                one = remaining & -remaining
                remaining ^= one
                ia = one.bit_length() - 1
                narrowed = list(domains)
                for b in range(a + 1, 7):
                    narrowed[b] &= allowed[a, ia, b]
                    if narrowed[b] == 0:
                        break
                else:
                    recurse(chosen + [packs[a][ia]], narrowed)

        recurse([], [1] + [(1 << len(p)) - 1 for p in packs[1:]])
        return len(packs[0]), self.survivors, dict(sorted(self.histogram.items()))


if __name__ == "__main__":
    six = face_lengths(graph(6), certificate(SIX_ROTATION, 6, 1))
    seven = face_lengths(graph(7), certificate(SEVEN_ORBITS, 7, 7))
    print("Six-label certificate", dict(Counter(six)))
    print("Seven-label certificate", dict(Counter(seven)))
    assert len(six) == 17 and len(seven) == 31
    verifier = SevenVerifier()
    for first_count, count, expected in [(4, 30, 512), (3, 120, 854)]:
        pack_count, survivors, histogram = verifier.run(first_count)
        print("Triangles at first label", first_count, "packings", pack_count,
              "locally compatible", survivors, "orientable face counts", histogram)
        assert pack_count == count and survivors == expected
        assert sum(histogram.values()) == 64 and 33 not in histogram

