"""Finite checks for the research note. Python 3.10+, standard library only.
Authors: Christian Reitwiessner, OpenAI Codex (AI-assisted research draft)
"""
from itertools import permutations, product, combinations
from math import comb, prod
from fractions import Fraction


def mul(x, y):
    """Polynomial basis of F16 modulo T^4 + T + 1."""
    r = 0
    while y:
        if y & 1:
            r ^= x
        y >>= 1
        x <<= 1
        if x & 16:
            x ^= 19
    return r


def power(x, n):
    r = 1
    for _ in range(n):
        r = mul(r, x)
    return r


def contract(values, z):
    a = values[:]
    for v in z[::-1]:
        a = [mul(a[i], v) ^ a[i + 1] for i in range(0, len(a), 2)]
    assert len(a) == 1
    return a[0]


def check_field():
    assert set(power(2, n) for n in range(15)) == set(range(1, 16))
    mu3 = [power(2, j * 5) for j in range(3)]
    mu5 = [power(2, j * 3) for j in range(5)]
    for m in range(1, 7):
        xs = list(product(range(2), repeat=m))
        target = [mu5[sum(x) % 5] for x in xs]
        path = [mu3[sum(a*b for a, b in zip(x, x[1:])) % 3] for x in xs]
        probes = list(product(mu3, repeat=m))
        assert all(contract(target, z) for z in probes)
        assert sum(bool(contract(path, z)) for z in probes) >= 2*len(probes)//3
        # The zero phase suffices by rescaling each z by the local phase.
        for r in range(m + 1):
            values = [prod(x[:r]) for x in xs]
            assert sum(bool(contract(values, z)) for z in probes) == 2**(m-r)*3**r
    # Arbitrary affine changes of three data bits and all choices of slopes.
    count = 0
    for rows in permutations(range(1, 8), 3):
        mapped = [tuple((a & y).bit_count() % 2 for a in rows) for y in range(8)]
        if len(set(mapped)) != 8:
            continue
        count += 1
        # Translation is absorbed by sign changes of slopes and an overall scalar.
        tables = [[mu5[sum(i*j for i, j in zip(b, x)) % 5] for x in mapped]
                  for b in product(range(5), repeat=3)]
        assert all(sum(bool(contract(t, z)) for t in tables) >= 4**3
                   for z in product(mu3, repeat=3))
    assert count == 168
    print("F16 checks passed for m = 1..6 and all 168 invertible 3-bit maps")


def compose(g, h):
    return tuple(g[i] for i in h)


def group_pow(g, n):
    t = tuple(range(5))
    for _ in range(n % 60):
        t = compose(t, g)
    return t


def check_group():
    group = [g for g in permutations(range(5))
             if sum(a > b for a, b in combinations(g, 2)) % 2 == 0]
    assert len(group) == 60
    a, c = (0, 4, 3, 2, 1), (1, 2, 3, 4, 0)
    assert a in group and c in group
    for x, b in product(range(2), range(5)):
        assert compose(compose(group_pow(a, x), group_pow(c, 2*b)),
                       compose(group_pow(a, -x), group_pow(c, -2*b))) == group_pow(c, b*x)
    for t in group:
        assert len({(h, compose(group_pow(h, -1), t)) for h in group}) == 60
        assert all(compose(h, compose(group_pow(h, -1), t)) == t for h in group)
    # Quotient by constants, normalized to last coordinate zero.
    for p in (2, 3, 5, 7):
        for v in product(range(p), repeat=4):
            if not any(v):
                continue
            line = {tuple(i*x % p for x in v) for i in range(p)}
            w = v + (0,)
            assert any(tuple((w[g[i]]-w[g[4]]) % p for i in range(4)) not in line
                       for g in group)
    print("A5 blocks, mask bijections and quotient lines passed for p = 2,3,5,7")


def check_arithmetic():
    assert 2*8**16*3**128 < 4**128
    assert 2*8**2*15**128 < 16**128
    for n in range(1, 129):
        for w in range(1, n+1):
            # The ratio of the two sides, without the factor four.
            assert sum(min(Fraction(m*w, n), Fraction(n, m*w))
                       for m in (1 << i for i in range(n.bit_length()))) <= 4
    # Build the interpolation table [z!=0 mod p^a] over Fp and CRT recombination.
    for h in range(2, 101):
        components = []
        rest = h
        for p in range(2, h+1):
            if rest % p:
                continue
            pa = 1
            while rest % p == 0:
                pa *= p
                rest //= p
            coeff = [0]
            for i in range(1, pa):
                coeff.append((1-sum(a*comb(i, j) for j, a in enumerate(coeff))) % p)
            components.append((p, pa, coeff))
        for z in range(3*h):
            total = 0
            for p, pa, coeff in components:
                digit = sum(a*comb(z, j) for j, a in enumerate(coeff)) % p
                assert digit == int(z % pa != 0)
                total += h//p * digit
            assert (total % h == 0) == (z % h == 0)
    # Check the algebraic monomial-to-phase conversion separately.
    # This tests the final Fourier step directly for primes 2,3, using l=7 and l=2.
    for p, l, theta in [(2, 7, 2), (3, 2, 2)]:
        def times(x, y):
            if p == 3:
                return x*y % 3
            # F8 modulo T^3 + T + 1.
            out = 0
            while y:
                if y & 1:
                    out ^= x
                y >>= 1
                x <<= 1
                if x & 8:
                    x ^= 11
            return out
        def add(x, y):
            return x ^ y if p == 2 else (x+y) % 3
        powers = [1]
        for j in range(l):
            powers.append(times(powers[-1], theta))
        assert powers[-1] == 1 and len(set(powers[:-1])) == l
        for bits in product(range(2), repeat=5):
            # Expand product(theta^x_i - 1) by subsets and compare both sides.
            left = 0
            for mask in product(range(2), repeat=len(bits)):
                term = powers[sum(i*j for i, j in zip(mask, bits)) % l]
                left = add(left, times(term, (-1)**(len(bits)-sum(mask)) % p))
            right = prod(bits)
            for _ in bits:
                right = times(right, add(theta, p-1))
            assert left == right
    print("Contraction constants, dyadic bound, CRT h = 2..100 and phase expansion passed")


def check_separators():
    # Exhaust all labelled acyclic digraphs in this fixed order on three
    # sources and three gate vertices. Test every source/gate separator.
    edges = [(i, j) for j in range(3, 6) for i in range(j)]
    xs = list(product(range(2), repeat=3))
    checked = 0
    for encoded in range(1 << len(edges)):
        incoming = [[] for _ in range(6)]
        for t, (i, j) in enumerate(edges):
            if encoded >> t & 1:
                incoming[j].append(i)
        for mask in range(64):
            reach = [0 if mask >> i & 1 else (1 << i) for i in range(3)]
            for j in range(3, 6):
                support = 0
                if not mask >> j & 1:
                    for i in incoming[j]:
                        support |= reach[i]
                reach.append(support)
            if any(r.bit_count() > 1 for r in reach):
                continue
            checked += 1
            # The substituted predecessor of every check depends on at most
            # one free source. Validate the combinatorial hitting criterion.
            for x in range(3):
                for y in range(x):
                    live = {x, y} - {i for i in range(3) if mask >> i & 1}
                    if len(live) < 2:
                        continue
                    a, b = {x}, {y}
                    for j in range(3, 6):
                        if not mask >> j & 1:
                            if a.intersection(incoming[j]):
                                a.add(j)
                            if b.intersection(incoming[j]):
                                b.add(j)
                    assert a.isdisjoint(b)
        # One nontrivial choice of cut, with a second layer of guessed gates.
        for x in xs:
            valid = []
            for guesses in product(range(2), repeat=3):
                z = [*x, *guesses]
                if all(z[j] == int(sum(z[i] for i in incoming[j]) % j == 0)
                       for j in range(3, 6)):
                    valid.append(z)
            assert len(valid) == 1
    print(f"Separator checks passed for {1 << len(edges)} DAGs, {checked} valid cuts")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y)) % 3


def signed_direction(rows, length):
    """Solve the small cases independently by exhaustive enumeration."""
    for v in product((0, 1, -1), repeat=length):
        if sum(v) % 5 and all(dot(row, v) == 0 for row in rows):
            return v
    return None


def check_dense():
    # All systems through t = 2, including dependent and zero equations.
    systems = 0
    for t in range(3):
        length = 2*t+1
        for rows in product(list(product(range(3), repeat=length)), repeat=t):
            assert signed_direction(rows, length) is not None
            systems += 1
        pairing = [tuple(int(j//2 == i) for j in range(2*t)) for i in range(t)]
        assert signed_direction(pairing, 2*t) is None

    # Simultaneously restrict dense, nonsparse forms, allowing negative slopes.
    from random import Random
    rng = Random(2312)
    trials = 0
    for h, m in [(0, 5), (1, 4), (2, 4), (3, 3)]:
        k = m+h*m*(m-1)
        for _ in range(10):
            forms = []
            for _ in range(h):
                a = [[0]*k for _ in range(k)]
                for i in range(k):
                    for j in range(i+1):
                        a[i][j] = a[j][i] = rng.randrange(1, 3)
                forms.append(a)
            directions = []
            start = 0
            for i in range(m):
                end = start+1+2*h*i
                rows = [[dot(row, v) for row in a[start:end]]
                        for a in forms for v in directions]
                w = signed_direction(rows, end-start)
                assert w is not None
                directions.append((0,)*start + w + (0,)*(k-end))
                start = end
            offset = [int(-1 in column) for column in zip(*directions)]
            images = {}
            for y in product((0, 1), repeat=m):
                x = [bit+sum(a*b for a, b in zip(y, col))
                     for bit, col in zip(offset, zip(*directions))]
                assert set(x) <= {0, 1}
                images[y] = x
            for a in forms:
                values = {y: dot(x, [dot(row, x) for row in a])
                          for y, x in images.items()}
                bias = values[(0,)*m]
                coeff = [values[tuple(int(i == j) for j in range(m))]-bias
                         for i in range(m)]
                assert all((dot(coeff, y)+bias) % 3 == value
                           for y, value in values.items())
            # Every one of the contractions must survive on the actual target.
            target = [power(2, 3*(sum(x) % 5)) for x in images.values()]
            for z in product([power(2, 5*i) for i in range(3)], repeat=m):
                assert contract(target, z) != 0
            trials += 1
    print(f"Dense score checks passed for {systems} ternary systems and {trials} block tests")


def full_column_rank(rows, p, dimension):
    """Gaussian elimination of an evaluation matrix over the prime field."""
    pivots = {}
    for row in rows:
        for i in range(dimension):
            value = row[i]
            if value:
                if i not in pivots:
                    pivots[i] = [x*pow(value, -1, p) % p for x in row]
                    break
                row = [(x-value*y) % p for x, y in zip(row, pivots[i])]
    return len(pivots) == dimension


def check_support():
    # If evaluation off the chosen level has zero kernel, no nonzero
    # low-degree polynomial can be supported entirely on that level.
    count = 0
    for p, q in [(2, 3), (2, 5), (3, 5), (5, 2)]:
        for n in range(1, 8):
            masks = [a for a in range(1 << n) if 2*a.bit_count() < n]
            matrix = [[int(x & a == a) for a in masks] for x in range(1 << n)]
            weights = product(range(1, q), repeat=n) if n <= 4 else [
                (1,)*n, tuple(1+i % (q-1) for i in range(n))]
            for b in weights:
                sums = [sum(w for i, w in enumerate(b) if x >> i & 1) % q
                        for x in range(1 << n)]
                for a in range(q):
                    rows = [r for s, r in zip(sums, matrix) if s != a]
                    assert full_column_rank(rows, p, len(masks)), (p, q, n, b, a)
                    count += 1
        # The strict inequality matters. The linear polynomial x-y
        # on two bits is supported entirely on the weight-one level.
        assert not full_column_rank([[1, 0, 0], [1, 1, 1]], p, 3)
    print(f"Support lemma checks passed for {count} evaluation matrices")


def block_length(p, degree, h, m):
    return m+2*(p-1)*h*sum((degree-j+1)*comb(m, j) for j in range(1, degree+1))


def freeze(p, degree, h, m, weights, query):
    """Find blocks by direct search. Use integer masks for Boolean vectors."""
    directions = []
    start = 0
    for i in range(m):
        end = block_length(p, degree, h, i+1)
        # Compare answers on inputs of weight < degree in the old variables.
        # The difference polynomial has degree at most degree-1 in those bits.
        old = [sum(a) for j in range(degree) for a in combinations(directions, j)]
        expected = [query(x) for x in old]
        for mask in range(1, 1 << (end-start)):
            v = mask << start
            if sum(w for j, w in enumerate(weights[start:end]) if mask >> j & 1) % 5:
                if all(query(x | v) == t for x, t in zip(old, expected)):
                    directions.append(v)
                    break
        else:
            raise AssertionError("no valid direction")
        start = end
    assert start == len(weights)
    return directions


def check_freezing():
    from random import Random
    rng = Random(50112)
    cases = 0
    for p, degree, h, m in [(2, 3, 1, 3), (3, 2, 1, 4), (3, 1, 2, 4)]:
        n = block_length(p, degree, h, m)
        for _ in range(8):
            # First freeze a binary parity on 3n original bits. The next
            # queries can be chosen from its answer. Check the entire final
            # cube directly in the original coordinates.
            weights = [rng.randrange(1, 5) for _ in range(3*n)]
            parity = rng.getrandbits(3*n)
            first = freeze(2, 1, 1, n, weights, lambda x: (x & parity).bit_count() % 2)
            assert all((v & parity).bit_count() % 2 == 0 for v in first)
            new_weights = [sum(w for j, w in enumerate(weights) if v >> j & 1) % 5
                           for v in first]
            assert all(new_weights)
            terms = [[(sum(1 << j for j in rng.sample(range(3*n), d)), rng.randrange(1, p))
                      for d in range(degree+1) for _ in range(n)] for _ in range(h)]

            def query(x):
                return tuple(sum(c for a, c in poly if x & a == a) % p for poly in terms)

            def lift(y):
                return sum(v for i, v in enumerate(first) if y >> i & 1)

            blocks = freeze(p, degree, h, m, new_weights, lambda y: query(lift(y)))
            final = list(map(lift, blocks))
            assert all(sum(w for j, w in enumerate(weights) if v >> j & 1) % 5
                       for v in final)
            assert all(not (v & w) for v, w in combinations(final, 2))
            for y in range(1 << m):
                x = sum(v for i, v in enumerate(final) if y >> i & 1)
                assert (x & parity).bit_count() % 2 == 0
                assert query(x) == query(0)
            cases += 1
    print(f"Shared polynomial checks passed for {cases} two-stage restrictions")


def field_rank(rows):
    """Eliminate over the same F16 as the modular contractions."""
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in pivots:
                inv = power(row[i], 14)
                pivots[i] = [mul(x, inv) for x in row]
                break
            row = [x ^ mul(row[i], y) for x, y in zip(row, pivots[i])]
    return len(pivots)


def check_cuts():
    from math import sqrt
    from random import Random
    rng = Random(2317)
    m = 4
    cuts = list(product((0, 1), repeat=2*m))
    # A matrix for one split pair has rank two and an unsplit pair
    # contributes merely a row or column factor. Check all bipartitions.
    for cut in cuts:
        left = [i for i, side in enumerate(cut) if side]
        right = [i for i, side in enumerate(cut) if not side]
        rows = []
        for a in product((0, 1), repeat=len(left)):
            row = []
            for b in product((0, 1), repeat=len(right)):
                bits = [x for _, x in sorted(zip(left+right, a+b))]
                score = sum(x*y for x, y in zip(bits[::2], bits[1::2]))
                row.append(power(2, 3*(score % 5)))
            rows.append(row)
        splits = sum(x != y for x, y in zip(cut[::2], cut[1::2]))
        assert field_rank(rows) == 1 << splits

    # Check the distance estimate itself, including unsplit pairs and
    # duplicate sites. This does not construct a spectral point.
    for t in (1, 2, 5, 12):
        for _ in range(50):
            family = rng.choices(cuts, k=t)
            points = []
            for i in range(0, 2*m, 2):
                vec = [c[i]-c[i+1] for c in family]
                if not any(vec):
                    vec[0] = 1
                length = sqrt(sum(x*x for x in vec))
                points.extend([[sign*x/length for x in vec] for sign in (1, -1)])
            for j, c in enumerate(family):
                splits = sum(x != y for x, y in zip(c[::2], c[1::2]))
                for radius in (0.01, 0.5, 1.5):
                    cost = sum(sqrt(sum((x-(2*s-1)*radius*(i == j))**2
                                        for i, x in enumerate(v)))
                               for s, v in zip(c, points))
                    assert cost <= 2*m+m*radius**2-2*radius*splits/sqrt(t)+1e-10
    print(f"Geometric checks passed for {len(cuts)} cut ranks and 200 placements")


def cube_edges(d):
    return [(v, v ^ (1 << i)) for v in range(1 << d) for i in range(d) if not v >> i & 1]


def margulis_edges(l):
    # Taking undirected edges includes the inverses of all four maps.
    edges = set()
    for x, y in product(range(l), repeat=2):
        v = x*l+y
        for a in range(2):
            for w in (((x+2*y+a) % l)*l+y, x*l+(y+2*x+a) % l):
                if v != w:
                    edges.add((min(v, w), max(v, w)))
    return sorted(edges)


def check_matching():
    from random import Random
    rng = Random(301)
    balanced = 0
    for n, edges, ratio in [(8, cube_edges(3), Fraction(3, 16)),
                             (9, margulis_edges(3), Fraction(1, 250))]:
        for cut in product((0, 1), repeat=n):
            if n <= 4*sum(cut) <= 3*n:
                assert sum(cut[i] != cut[j] for i, j in edges) >= n*ratio
                balanced += 1

    # All local linear terms, all sums of four resulting residue sets.
    ranges = set()
    for a, b in product(range(5), repeat=2):
        score = [[(x*y+a*x+b*y) % 5 for y in range(2)] for x in range(2)]
        ranges.add(frozenset(v for row in score for v in row))
        assert field_rank([[power(2, 3*v) for v in row] for row in score]) == 2
    sums = {frozenset({0})}
    for _ in range(4):
        sums = {frozenset((x+y) % 5 for x in old for y in new)
                for old in sums for new in ranges}
    assert sums == {frozenset(range(5))}

    # Take more steps than required by the asymptotic proof on small graphs.
    for n, edges in [(256, cube_edges(8)), (256, margulis_edges(16))]:
        neighbors = [set() for _ in range(n)]
        for u, v in edges:
            neighbors[u].add(v)
            neighbors[v].add(u)
        assert all(len(group) <= 8 for group in neighbors)
        for _ in range(5):
            pool = edges
            chosen = []
            for _ in range(8):
                u, v = rng.choice(pool)
                chosen.append((u, v))
                blocked = {u, v} | neighbors[u] | neighbors[v]
                old = len(pool)
                pool = [(a, b) for a, b in pool if a not in blocked and b not in blocked]
                assert old-len(pool) <= 2*8*9
            vertices = {v for pair in chosen for v in pair}
            assert len(vertices) == 16
            assert {(u, v) for u, v in edges if u in vertices and v in vertices} == set(chosen)
            pinned = {v for v in range(n) if v not in vertices and rng.randrange(2)}

            def score(active):
                return sum(u in active and v in active for u, v in edges) % 5

            reserve = [v for pair in chosen[:4] for v in pair]
            data = [v for pair in chosen[4:] for v in pair]
            shifts = {}
            bias = score(pinned)
            for bits in product((0, 1), repeat=8):
                active = {v for v, bit in zip(reserve, bits) if bit}
                shifts[(bias-score(pinned | active)) % 5] = active
            assert len(shifts) == 5
            for bits in product((0, 1), repeat=8):
                active = {v for v, bit in zip(data, bits) if bit}
                value = (bias + sum(x*y for x, y in zip(bits[::2], bits[1::2]))
                         + sum(len(neighbors[v] & pinned) for v in active)) % 5
                for a, shift in shifts.items():
                    assert (score(pinned | active | shift) == 0) == (value == a)
    print(f"Graph checks passed for {balanced} balanced cuts, all affine shifts and 10 matchings")


def check_support_test():
    # The independent-set test on a matching becomes x <= y coordinatewise
    # after complementing the second endpoint. The weight filter works
    # across every partition, including those leaving some pairs intact.
    m = 3
    for bits in product((0, 1), repeat=2*m):
        x, y = bits[::2], bits[1::2]
        accepted = all(not (a and not b) for a, b in zip(x, y))
        for cut in product((0, 1), repeat=2*m):
            difference = [v if i % 2 == 0 else -v for i, v in enumerate(bits)]
            left = sum(w for w, c in zip(difference, cut) if c)
            right = sum(w for w, c in zip(difference, cut) if not c)
            mask = sum((left == j)*(right == -j) for j in range(-m, m+1))
            assert accepted*mask == (x == y)

    # Every possible nonzero diagonal over Z/6, including both zero divisors.
    for values in product(range(1, 6), repeat=4):
        p = max((2, 3), key=lambda p: sum(v % p != 0 for v in values))
        assert sum(v % p != 0 for v in values) >= 2
        for x in range(4):
            shift = next(h for h in range(4) if values[x ^ h] % p)
            w = values[x ^ shift]
            assert w*pow(w, -1, p) % p == 1
    print("Matching weight filter and all 625 nonzero MOD-6 diagonals passed")


def check_center_copy():
    # Enumerate even errors and arbitrary lifts via their exact denominators.
    # Include partial diagonals, negative weights and nonunit entries.
    m = 2
    q = m+1
    bits = list(product((0, 1), repeat=m))
    aux = list(product(range(q), repeat=m))
    shifts = [0, 1]
    cases = errors = 0
    for a in range(2, 7):
        modulus = 1 << a
        diag = [0, -(1 << (a-1)), 3, 0]
        owners = [next(h for h in shifts if diag[g ^ h] % modulus) for g in range(4)]
        for x, y, u, v in product(bits, bits, aux, aux):
            z = Fraction(0)
            for g in bits:
                local = [c-b+i-j for c, b, i, j in zip(g, x, u, v)]
                assert all((h == 0) == (h % (q+1) == 0) for h in local)
                filt = sum(c*c-b*b-2*d*j+2*b*i for c, b, d, i, j in zip(g, x, y, u, v))
                assert (filt == 0) == (filt % (4*m*q+1) == 0)
                survives = not any(local) and filt == 0
                if x == y:
                    assert survives == (g == x and u == v)
                if survives:
                    label = 2*g[0]+g[1]
                    h = owners[label]
                    w = diag[label ^ h]+3*modulus
                    denominator = w & -w
                    lift = w if x == y else -5*modulus
                    z += Fraction(lift, denominator)
                    errors += int(x != y)
            assert z.denominator == 1
            assert z % 2 == int(x == y and u == v)
            cases += 1
    assert errors > 0
    print(f"Arithmetic copy checks passed for {cases} entries, {errors} surviving off-diagonal lifts")


def check_projections():
    from math import sqrt
    # Compute potentials by solving the grounded Laplacian over the rationals.
    # Its solutions differ from the pseudoinverse solutions by constants.
    n = 16
    edges = margulis_edges(4)
    basis = [[Fraction((-1)**((i & mask).bit_count()), 4) for i in range(n)]
             for mask in (1, 2, 4)]
    d = len(basis)
    lap = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i, j in edges:
        lap[i][i] += 1
        lap[j][j] += 1
        lap[i][j] -= 1
        lap[j][i] -= 1
    rows = [lap[i][:-1]+[v[i] for v in basis] for i in range(n-1)]
    for col in range(n-1):
        pivot = rows[col][col]
        rows[col] = [x/pivot for x in rows[col]]
        for i in range(n-1):
            if i != col:
                rows[i] = [x-rows[i][col]*y for x, y in zip(rows[i], rows[col])]
    potentials = [row[n-1:] for row in rows] + [[Fraction(0)]*d]
    w = [[x-y for x, y in zip(potentials[i], potentials[j])] for i, j in edges]
    for v in range(n):
        for h in range(d):
            assert sum(a[h]*((i == v)-(j == v)) for (i, j), a in zip(edges, w)) == basis[h][v]
    for h, f in product(range(d), repeat=2):
        assert sum(a[h]*a[f] for a in w) == sum(basis[h][i]*potentials[i][f] for i in range(n))

    # Test the score bound for cuts around one reference and an unrelated cut.
    kappa = (8-5*sqrt(2))/8
    eta = 0.5
    tau = 4*sqrt(d/n)/(kappa*eta)
    sites = [[float(x)/tau for x in a] if sum(x*x for x in a) <= tau*tau else [0]*d for a in w]
    checked = 0
    for changes in range(5):
        for subset in combinations(range(n), changes):
            signs = [(-1 if i in subset else 1)*(-1)**(i % 2) for i in range(n)]
            direction = [sum(x*y for x, y in zip(v, signs)) for v in basis]
            norm = sqrt(sum(x*x for x in direction))
            assert norm >= eta*sqrt(n)
            unit = [float(x)/norm for x in direction]
            score = sum((signs[i]-signs[j])*sum(x*y for x, y in zip(u, unit))
                        for (i, j), u in zip(edges, sites))
            assert score >= kappa*eta**2*n/(8*sqrt(d))
            checked += 1
    assert all(sum(x*(-1)**(i//8) for i, x in enumerate(v)) == 0 for v in basis)
    print(f"Projection checks passed for {checked} cuts and one orthogonal counterexample")


def check_priority_matching():
    # Path with five edges. Adjacent edges and edges separated by one other
    # edge conflict. Integrate the independent thinning coins analytically.
    m, k = 5, 3
    conflicts = [[j for j in range(m) if abs(i-j) <= 2] for i in range(m)]
    cap = max(map(len, conflicts))
    totals = [0]*m
    trials = 0
    for sample in combinations(range(m), k):
        for priorities in permutations(range(m)):
            retain = [i for i in sample if priorities[i] == min(priorities[j] for j in conflicts[i])]
            assert all(j not in conflicts[i] for i, j in combinations(retain, 2))
            for i in retain:
                totals[i] += len(conflicts[i])
            trials += 1
    assert all(Fraction(t, cap*trials) == Fraction(k, m*cap) for t in totals)
    print(f"Priority matching checks passed for all {trials} samples and orders")


def check_word_maps():
    from functools import reduce
    a, c = (0, 4, 3, 2, 1), (1, 2, 3, 4, 0)
    identity = tuple(range(5))
    rho = {}
    for i in range(5):
        h = group_pow(c, i)
        u, v = power(2, 3*i), power(2, 3*(-i % 5))
        rho[h] = (u, 0, 0, v)
        rho[compose(h, a)] = (0, u, v, 0)
    assert len(rho) == 10
    for g, h in product(rho, repeat=2):
        x, y = rho[g], rho[h]
        assert rho[compose(g, h)] == tuple(
            mul(x[2*i], y[j]) ^ mul(x[2*i+1], y[j+2]) for i, j in product(range(2), repeat=2))

    # E11 = (rho(c) + lambda^(-1) I)/(lambda + lambda^(-1)).
    # Multiplication on the right or left by rho(a) gives E12 or E21.
    alphabet = [identity, c, a, compose(c, a)]
    u, v = rho[c][0], rho[c][3]
    inv = power(u ^ v, 14)
    unit = {0: mul(v, inv), 1: inv}
    maps = [[unit, {2: mul(v, inv), 3: inv}], [unit, {2: mul(u, inv), 3: inv}]]
    cases = 0
    for m in range(1, 4):
        # Weighted sum over suffixes selects exactly the product matrix entry.
        table = {idx: rho[reduce(compose, (alphabet[i] for i in idx))][0]
                 for idx in product(range(4), repeat=2*m)}
        for bits in product(range(2), repeat=2*m):
            result = 0
            choices = [maps[i % 2][x].items() for i, x in enumerate(bits)]
            for term in product(*choices):
                index, coeffs = zip(*term)
                result ^= reduce(mul, coeffs, table[index])
            assert result == int(bits[::2] == bits[1::2])
            cases += 1
    print(f"Dihedral representation passed 100 products and {cases} transformed word entries")


def check_cut_count():
    # Every nonempty family of sign vectors on a path of three vertices.
    signs = list(product((-1, 1), repeat=3))
    patterns = [tuple((a-b)//2 for a, b in zip(s, s[1:])) for s in signs]
    assert all(patterns.count(p) <= 2 for p in patterns)
    for mask in range(1, 1 << len(signs)):
        family = [p for i, p in enumerate(patterns) if mask >> i & 1]
        gains = [max(sum(a*b for a, b in zip(p, x)) for p in family)
                 for x in product((-1, 1), repeat=2)]
        for side in (-1, 1):
            supports = {tuple(a == side for a in p) for p in family}
            dim = max(j for j in range(3) for subset in combinations(range(2), j)
                      if len({tuple(p[i] for i in subset) for p in supports}) == 2**j)
            assert len(supports) <= sum(comb(2, i) for i in range(dim+1))
            assert 2*sum(gains) >= len(gains)*dim
    # Compare moving one bit with the number of row/column mismatches.
    for cut in product((-1, 1), repeat=6):
        for orient in product((-1, 1), repeat=3):
            new_cut = [v for x in orient for v in (x, -x)]
            gain = sum(x*(a-b)//2 for x, a, b in zip(orient, cut[::2], cut[1::2]))
            assert sum(a != b for a, b in zip(cut, new_cut)) == 3-gain
    # Diagonal maps with zero divisors, including the odd prime square.
    cases = 0
    for h in (4, 6, 9, 12):
        for a, b in product(range(1, h), repeat=2):
            assert len({(a*x % h, b*y % h) for x, y in product(range(h), repeat=2)}) >= 4
            cases += 1
    print(f"Cut counts passed 255 families, 512 cut comparisons and {cases} ring diagonals")


def check_single_gate():
    for h in range(8):
        rows = [[int((x & y).bit_count() % 3 == 0) for y in range(1 << h)]
                for x in range(1 << h)]
        expected = 1+sum(comb(h, j) for j in range(1, h+1) if j % 3)
        rank = field_rank(rows)
        assert rank == expected
        assert 2*rank >= 1 << h
    print("Single MOD-3 gate rank formula passed for 0..7 pairs")


def check_joint():
    # The nonzero functionals on the characteristic-two permutation
    # quotient are exactly the nonempty even subsets of the five letters.
    group = [g for g in permutations(range(5))
             if sum(a > b for a, b in combinations(g, 2)) % 2 == 0]
    for mask in range(1, 32):
        if mask.bit_count() % 2:
            continue
        def image(g):
            return sum(((mask >> g[i]) & 1) << i for i in range(5))
        assert len({tuple(image(compose(g, r)) for g in group) for r in group}) == 60

    # A full-cube sum of any function of rank-deficient parities is zero.
    # This includes functions of many dependent but nonconstant parities.
    checked = 0
    for rows in product(range(8), repeat=4):
        values = [tuple((a & x).bit_count() % 2 for a in rows) for x in range(8)]
        if len(set(values)) < 8:
            assert all(values.count(y) % 2 == 0 for y in set(values))
            checked += 1

    # A complex contraction of the light signals uses one common z for
    # every bias. Compute it exactly in Z[t]/(t^2-c*t+1) for orders 3,4,6.
    for modulus, c in [(3, -1), (4, 0), (6, 1)]:
        roots = [(1, 0)]
        for _ in range(modulus):
            a, b = roots[-1]
            roots.append((-b, a+c*b))
        assert roots[-1] == (1, 0) and len(set(roots[:-1])) == modulus
        # The exponents of z are chosen to hit every multiple of the
        # all-ones slope once. Each residue indicator then contracts to zero.
        sums = [[0, 0] for _ in range(modulus)]
        for x in product(range(2), repeat=modulus):
            exponent = sum(i for i, bit in enumerate(x) if not bit)
            coeff = roots[exponent % modulus]
            for i in range(2):
                sums[sum(x) % modulus][i] += (-1)**(modulus-sum(x))*coeff[i]
        assert not any(any(pair) for pair in sums)
        # Add arbitrary multiples of h at every input and one exceptional
        # residue only at the all-ones point, then reduce both coefficients.
        for h in range(2, 14):
            for residue in range(h):
                result = [0, 0]
                for x in product(range(2), repeat=modulus):
                    score = h*(1+sum(x)**2)+residue*prod(x)
                    exponent = sum(i for i, bit in enumerate(x) if not bit)
                    for i in range(2):
                        result[i] += (-1)**(modulus-sum(x))*roots[exponent % modulus][i]*score
                assert [v % h for v in result] == [residue, 0]
    print(f"Joint contraction checks passed for 15 row orbits, {checked} deficient maps and 3 radices")


def check_sections():
    from random import Random
    rng = Random(1228)
    # Three left bits, four right bits. Gates include constants, gates on
    # either side, gates meeting X once, and a gate meeting X twice and Y once.
    left = list(product(range(2), repeat=3))
    right = list(product(range(2), repeat=4))
    cases = 0
    collisions = 0
    for p, modulus in ((2, 4), (3, 3), (3, 9), (2, 6), (3, 6)):
        for width in (2, 3):
            sets = [(), (2,), (0, 1), (0, 3), (2, 4), (3, 5), (0, 5), (1, 2), (3,)]
            if width == 3:
                sets += [(0, 1, 5), (0, 3, 5), (1, 4, 5)]
            observed = sorted({i for a in sets if sum(j < 3 for j in a) >= 2 for i in a if i >= 3})
            assert observed == ([] if width == 2 else [5])
            for _ in range(8):
                table = [{w: rng.randrange(2) for w in product(range(2), repeat=len(a))}
                         for a in sets]
                generators = [[rng.randrange(modulus) for _ in sets] for _ in range(2)]
                if modulus == 4:
                    generators[0] = [2*v % modulus for v in generators[0]]
                known = {}
                for y in right:
                    def evaluate(i, x):
                        return table[i][tuple((x+y)[v] for v in sets[i])]

                    sections = []
                    transcript = [y[i-3] for i in observed]
                    for row in generators:
                        base = sum(row[i]*evaluate(i, left[0]) for i, a in enumerate(sets)
                                   if all(j >= 3 for j in a)) % modulus
                        single = {(v, bit): sum(
                            row[i]*evaluate(i, (bit,)*3) for i, a in enumerate(sets)
                            if [j for j in a if j < 3] == [v]) % modulus
                            for v in range(3) for bit in range(2)}
                        transcript.extend([base, *single.values()])
                        sections.append([(base + sum(single[v, x[v]] for v in range(3))
                                          + sum(row[i]*evaluate(i, x) for i, a in enumerate(sets)
                                                if sum(j < 3 for j in a) >= 2)) % modulus
                                         for x in left])
                    if tuple(transcript) in known:
                        collisions += 1
                        assert known[tuple(transcript)] == sections
                    known[tuple(transcript)] = sections
                    for a, b in ((1, 0), (0, 1), (p, -1), (-1, p)):
                        row = [(a*v+b*w) % modulus for v, w in zip(*generators)]
                        for index, x in enumerate(left):
                            actual = sum(v*evaluate(i, x) for i, v in enumerate(row)) % modulus
                            assert actual == (a*sections[0][index]+b*sections[1][index]) % modulus
                            cases += 1
    assert collisions > 0
    print(f"Shared observation checks passed for {cases} row evaluations and {collisions} collisions")


def check_order_changes():
    identity = tuple(range(5))
    group = [g for g in permutations(range(5))
             if sum(a > b for a, b in combinations(g, 2)) % 2 == 0]
    by_order = {q: {g for g in group if g != identity and group_pow(g, q) == identity}
                for q in (2, 3)}
    cases = 0
    for q, other in [(2, 3), (3, 2)]:
        factors = {compose(x, y): (x, y) for x in by_order[q] for y in by_order[q]}
        for goal in by_order[other]:
            for slopes in product(range(1, q), repeat=2*(q-1)):
                for bit in (0, 1):
                    result = identity
                    for i, g in enumerate(factors[goal]):
                        block = slopes[i*(q-1):(i+1)*(q-1)]
                        use = next(w for w in product(range(2), repeat=q-1)
                                   if sum(x*y for x, y in zip(w, block)) % q == 1)
                        for take, slope in zip(use, block):
                            result = compose(result, group_pow(g, take*bit*slope))
                    assert result == (goal if bit else identity)
                    cases += 1
    print(f"Group order changes passed for all {cases} two-factor tests")


def check_translates():
    from random import Random
    rng = Random(2471)
    spaces = 0
    for m, h in ((4, 1), (6, 2), (7, 1), (8, 3)):
        for _ in range(8):
            # Store a form by its nonzero pairs. Affine offsets are immaterial.
            pairs = list(combinations(range(m), 2))
            forms = [[(i, j) for i, j in pairs if rng.randrange(2)] for _ in range(h)]
            tables = [[sum((x >> i & 1)*(x >> j & 1) for i, j in form) % 2
                       for x in range(1 << m)] for form in forms]
            basis = []
            space = {0}
            while (1+h)*len(basis) < m:
                v = next(v for v in range(1 << m) if v not in space
                         and all(t[u ^ v] == t[u] ^ t[v] for u in basis for t in tables))
                basis.append(v)
                space |= {u ^ v for u in space}
            for t in tables:
                for b in range(1 << m):
                    for u in space:
                        for v in basis:
                            assert t[b ^ u ^ v] ^ t[b ^ u] == t[b ^ v] ^ t[b]
            spaces += 1

    # Every systematic binary embedding with two additional rows, including
    # zero and repeated rows. Compute the Fourier sums from the truth tables.
    # In the two cases below p has order q-1 modulo q. Thus a sum of powers
    # of a primitive q-th root vanishes iff all q coefficients agree modulo p.
    tests = 0
    for p, q in ((3, 5), (5, 3)):
        assert len({pow(p, i, q) for i in range(q-1)}) == q-1
        for r in range(1, 5):
            cube = range(1 << r)
            signs = [[1-2*((v & z).bit_count() % 2) for z in cube] for v in cube]
            for a, b in product(cube, repeat=2):
                extra = [int(signs[a][z] < 0)+int(signs[b][z] < 0) for z in cube]
                supports = []
                for c in cube:
                    weights = [((z ^ c).bit_count()+extra[z]) % q for z in cube]
                    support = 0
                    for row in signs:
                        coeff = [0]*q
                        for w, sign in zip(weights, row):
                            coeff[w] += sign
                        support += any((v-coeff[0]) % p for v in coeff[1:])
                    supports.append(support)
                assert sum(supports) >= 3**r
                tests += 1
    print(f"Translated restrictions passed for {spaces} spaces and {tests} Fourier tests")


def check_output_comparisons():
    identity = tuple(range(5))
    group = [g for g in permutations(range(5))
             if sum(a > b for a, b in combinations(g, 2)) % 2 == 0]
    inverse = {g: tuple(g.index(i) for i in range(5)) for g in group}

    def commutator(a, b):
        return compose(compose(a, b), compose(inverse[a], inverse[b]))

    by_order = {q: [g for g in group if g != identity and group_pow(g, q) == identity]
                for q in (2, 3, 5)}
    pairs = {commutator(a, b): (a, b) for a, b in product(by_order[3], repeat=2)}
    assert commutator((0, 1, 3, 4, 2), (1, 2, 0, 3, 4)) == (2, 1, 3, 0, 4)

    def reverse_word(word):
        return [(i, inverse[g]) for i, g in reversed(word)]

    def and_word(a, start, k):
        if k == 1:
            return [(start, a)]
        b, c = pairs[a]
        left = and_word(b, start, k//2)
        right = and_word(c, start+k//2, k//2)
        return left + right + reverse_word(left) + reverse_word(right)

    words = 0
    for a in by_order[3]:
        for k in (1, 2, 4, 8):
            word = and_word(a, 0, k)
            assert len(word) == k*k
            for x in product(range(2), repeat=k):
                value = identity
                for i, g in word:
                    if x[i]:
                        value = compose(value, g)
                assert value == (a if all(x) else identity)
                words += 1

    comparisons = 0
    for q, elements in by_order.items():
        noncommuting = {t: next(a for a in elements if commutator(a, t) != identity)
                        for t in group if t != identity}
        for r, other in permutations(group, 2):
            u = inverse[r]
            t = compose(u, other)
            a = noncommuting[t]
            for j in range(q):
                left = group_pow(a, j)
                first = commutator(left, compose(u, r))
                second = commutator(left, compose(u, other))
                # With a zero test, the first sum always vanishes.
                assert first == identity and (second == identity) == (j == 0)
                # With a nonzero test, use a different suffix.
                w = commutator(a, t)
                assert first != w and (second == w) == (j == 1)
                comparisons += 1
    print(f"Output comparison checks passed for {words} AND words and {comparisons} residue cases")


def check_addresses():
    # Four x bits, two address blocks of length two, four data bits.
    # Shared bottom gates compute two pair ANDs and two parities. Each
    # address uses a zero test on five mismatch bits, hence MOD-6 suffices.
    strings = list(product(range(2), repeat=4))
    indices = list(product(range(2), repeat=2))
    tables = {}
    for y in strings:
        output = {}
        # The partial sums on gates outside X and S count data mismatches.
        observations = tuple((1-bit) % 6 for bit in y)
        for x, address_bits in product(strings, repeat=2):
            left = [int((x[i]+x[i+1]) % 6 == 2) for i in (0, 2)]
            address = [(address_bits[i]+address_bits[i+1]) % 2 for i in (0, 2)]
            scores = [2-sum(left)+sum(a != b for a, b in zip(address, index))+mismatch
                      for index, mismatch in zip(indices, observations)]
            total = sum(v % 6 == 0 for v in scores)
            actual = all(x) and y[indices.index(tuple(address))]
            assert (total % 6 != 0) == actual
            assert (total % 6 == 0) == (1-actual)
            output[x, address_bits] = total
        tables[y] = output

    comparisons = 0
    for i, j in product((0, 1), (2, 3)):
        for y, other in combinations(strings, 2):
            first = next(t for t in range(4) if y[t] != other[t])
            address_bits = [0]*4
            address_bits[i], address_bits[j] = indices[first]
            for x in strings:
                key = x, tuple(address_bits)
                diff = tables[y][key]-tables[other][key]
                assert (diff % 6 != 0) == all(x)
            comparisons += 1
    print(f"Address checks passed for {len(strings)**3} inputs and {comparisons} comparisons")


def check_phase_bound():
    from random import Random
    rng = Random(1226)
    def inner(x, y):
        return sum(a*b for a, b in zip(x, y))

    sums = 0
    projections = 0
    for radix in (2, 3):
        # Work over F41 for binary phases, and F16 for ternary phases.
        # Both coefficient fields contain fifth roots.
        if radix == 2:
            add = lambda x, y: (x+y) % 41
            times = lambda x, y: x*y % 41
            root, lam = 9, 10
        else:
            add = lambda x, y: x ^ y
            times = mul
            root, lam = power(2, 5), power(2, 3)

        def powers(a, order):
            values = [1]
            for _ in range(order):
                values.append(times(values[-1], a))
            assert values[-1] == 1 and len(set(values)) == order
            return values[:-1]

        phases = powers(root, 4 if radix == 2 else 3)
        chars = phases[::2] if radix == 2 else phases
        fifths = powers(lam, 5)
        pairs = list(product(range(radix), repeat=2))
        triples = list(product(range(radix), repeat=3))
        # Sum out one coordinate, then search the full label space of the
        # remaining two. Test proportionality by cross multiplication.
        for trial in range(120):
            coeff = [rng.randrange(len(phases)) if trial else 0 for _ in range(9)]
            table = {}
            for x in triples:
                linear = sum(a*t for a, t in zip(coeff, x))
                products = [x[i]*x[j] for i in range(3) for j in range(i, 3)]
                quadratic = sum(a*t for a, t in zip(coeff[3:], products))
                e = linear + (2 if radix == 2 else 1)*quadratic
                table[x[:2]] = add(table.get(x[:2], 0), phases[e % len(phases)])
            if not any(table.values()):
                continue
            pivot = next(x for x in pairs if table[x])
            labels = []
            for u, v in product(pairs, repeat=2):
                moved = {}
                for x in pairs:
                    y = tuple((a+b) % radix for a, b in zip(x, u))
                    moved[x] = times(chars[inner(x, v) % radix], table[y])
                if all(times(table[pivot], moved[x]) == times(moved[pivot], table[x])
                       for x in pairs):
                    labels.append((u, v))
            assert len(labels) == radix**2
            assert all((inner(u, b)-inner(v, a)) % radix == 0
                       for (u, v), (a, b) in combinations(labels, 2))
            sums += 1

        # Realize a nonconstant predicate with an auxiliary coordinate by
        # counting projective hyperplanes, then sum with a character.
        directions = [v for v in triples if next((i for i in v if i), 0) == 1]
        baseline = (radix**2-1)//(radix-1)
        for mask in range(1 << len(pairs)):
            support = [x+(0,) for j, x in enumerate(pairs) if mask >> j & 1]
            for j, x in enumerate(pairs):
                total = 0
                for t in range(radix):
                    count = 0
                    for y in support:
                        delta = tuple(a-b for a, b in zip(x+(t,), y))
                        count += sum(inner(v, delta) % radix == 0 for v in directions)-baseline
                    exponent = count*pow(radix**2, -1, 5) % 5
                    total = add(total, times(chars[t], fifths[exponent]))
                scalar = add(lam, 40 if radix == 2 else 1)
                assert total == (scalar if mask >> j & 1 else 0), (radix, mask, j, total, scalar, directions)
                projections += 1
    print(f"Quadratic phase checks passed for {sums} stabilized sums and {projections} projections")


def check_switch():
    from math import sqrt, log2
    for radix in (2, 3, 5, 7):
        width = 1+sqrt(3)
        k = 16*radix
        loss = radix*(radix-1)*radix**(-(2+4*k*(2-sqrt(3))/radix)/width)
        assert width*log2(1-loss) > -log2(radix)/2
    cases = 0
    for radix in (2, 3):
        registers = list(product(range(radix), repeat=radix))
        def swap(t, x, y):
            return x[:t]+y[t:t+1]+x[t+1:], y[:t]+x[t:t+1]+y[t+1:]
        for t, u in product(range(radix), repeat=2):
            for x, y in product(registers, repeat=2):
                left, right = swap(u, *swap(t, x, y))
                for i in range(radix):
                    expected = (y[i], x[i]) if (i == t) != (i == u) else (x[i], y[i])
                    assert (left[i], right[i]) == expected
                cases += 1
    # Compare an entire zero class with complements of classes. Here the
    # vanishing class itself must determine every low-degree coefficient.
    for radix, q, d, n in [(2, 3, 2, 12), (3, 2, 2, 8), (2, 5, 1, 10)]:
        masks = [i for i in range(1 << n) if i.bit_count() <= d]
        for residue in range(q):
            rows = ([int(x & i == i) for i in masks] for x in range(1 << n)
                    if x.bit_count() % q == residue)
            assert full_column_rank(rows, radix, len(masks))
    print(f"Switch contraction checks passed for {cases} cases and 10 weight classes")


def check_weighted_switch():
    from random import Random
    from math import sqrt, log2
    rng = Random(325)
    pairs = 0
    for radix, p in ((2, 3), (3, 2)):
        # Two controls, one active data pair per control, all other pairs
        # pinned to zero. The active pair is the one marked by control 0.
        # Restrict to a translated repetition code, then contract by equality.
        strings = list(product(range(radix), repeat=2))
        labels = list(product(strings, repeat=3))
        route = {}
        for t, x, y in labels:
            route[t, x, y] = tuple((a, b) if c else (b, a) for c, a, b in zip(t, x, y))
        for _ in range(3):
            weights = {u: rng.randrange(p) for u in labels}
            code = max(({t for t in strings if (t[0]-t[1]) % radix == d}
                        for d in range(radix)),
                       key=lambda c: sum(bool(w) for (t, x, y), w in weights.items() if t in c))
            keep = [u for u in labels if u[0] in code and weights[u]]
            assert len(keep)*radix >= sum(bool(w) for w in weights.values())
            for u, v in product(keep, repeat=2):
                t, x, y = u
                other, a, b = v
                entry = int(route[u] == route[v])*weights[u]*weights[v] % p
                if t == other:
                    assert entry == (weights[u]**2 % p if u == v else 0)
                else:
                    crossed = [(i != 0) != (j != 0) for i, j in zip(t, other)]
                    agrees = all((y[i], x[i]) == (a[i], b[i]) if c else
                                 (x[i], y[i]) == (a[i], b[i]) for i, c in enumerate(crossed))
                    assert bool(entry) == agrees
                pairs += 1
            # Normalize each diagonal label at its first covering shift.
            restored = {}
            for shift in labels:
                for u in keep:
                    label = tuple(tuple((a+b) % radix for a, b in zip(i, j))
                                  for i, j in zip(u, shift))
                    if label not in restored:
                        value = weights[u]**2 % p
                        restored[label] = value*pow(value, -1, p) % p
                if len(restored) == len(labels):
                    break
            assert len(restored) == len(labels) and set(restored.values()) == {1}
    delta = 1/256
    for radix in range(2, 258):
        k = 4096*radix
        assert delta*log2(3*radix/delta) < log2(radix)/20
        assert 4*k*delta/radix*(1-sqrt(3)/2) > 2*(1+sqrt(3))
    print(f"Weighted switch checks passed for {pairs} ordered pairs and 256 parameter choices")


def check_triple_covers():
    # A shared bottom gate is an arbitrary truth table. Check every possible
    # cover of each XOR, including the empty cover when there are no triples.
    from random import Random
    rng = Random(3406)
    n = 6
    inputs = list(product(range(2), repeat=n))
    patterns = [(0,), (0, 3), (2, 4), (0, 2, 4), (1, 3, 5), (1, 2, 4, 5)]
    values = [{x: rng.randrange(2) for x in product(range(2), repeat=len(a))}
              for a in patterns]
    cases = 0
    for use in ((0, 1, 2), (1, 2, 3), (1, 3, 4), (1, 3, 4, 5)):
        triples = {edge for i in use for edge in combinations(patterns[i], 3)}
        out = {x: sum(values[i][tuple(x[j] for j in patterns[i])] for i in use) % 2
               for x in inputs}
        for cover in inputs:
            if any(not any(cover[j] for j in edge) for edge in triples):
                continue
            fixed = tuple(i for i, b in enumerate(cover) if b)
            free = tuple(i for i, b in enumerate(cover) if not b)
            for bits in product(range(2), repeat=len(fixed)):
                base = dict(zip(fixed, bits))
                coeff = []
                for mask in range(1 << len(free)):
                    assignment = base | {v: mask >> j & 1 for j, v in enumerate(free)}
                    coeff.append(out[tuple(assignment[i] for i in range(n))])
                for j in range(len(free)):
                    for mask in range(1 << len(free)):
                        if mask >> j & 1:
                            coeff[mask] ^= coeff[mask ^ (1 << j)]
                assert all(not b or i.bit_count() <= 2 for i, b in enumerate(coeff))
                cases += 1
    # Restricting to bits loses information before a ternary summation.
    root = power(2, 5)
    phase = [power(root, t*t-t) for t in range(3)]
    assert phase[:2] == [1, 1] and phase[0] ^ phase[1] ^ phase[2] == power(root, 2) != 1
    print(f"Triple-cover checks passed for {cases} restrictions and the ternary obstruction")


def check_ternary_charts():
    from random import Random
    rng = Random(350)
    # Independent interpolation of a 3 x 3 lookup using every total-degree
    # two polynomial. Compare it with the row and column test on all tables.
    points = list(product(range(3), repeat=2))
    basis = [(a, b) for a, b in points if a+b <= 2]
    quadratics = {tuple(sum(v*x**a*y**b for (a, b), v in zip(basis, coeff)) % 3
                        for x, y in points)
                  for coeff in product(range(3), repeat=6)}
    assert len(quadratics) == 3**6
    for table in product(range(3), repeat=9):
        rows = [sum(table[i:i+3]) % 3 for i in (0, 3, 6)]
        cols = [sum(table[i::3]) % 3 for i in range(3)]
        assert (len(set(rows)) == len(set(cols)) == 1) == (table in quadratics)

    # Check the two nonlinear coefficient matrices on a non-coordinate
    # plane in three trits. Diagonals can move into the quadratic part.
    for _ in range(100):
        raw = [[rng.randrange(3) for _ in range(9)] for _ in range(9)]
        matrix = [[(raw[i][j]+raw[j][i]) % 3 for j in range(9)] for i in range(9)]
        a = [[2*sum(matrix[u][3*j+1]-matrix[u][3*j+2] for u in range(3*i, 3*i+3)) % 3
              for j in range(3)] for i in range(3)]
        b = [[sum(matrix[u][v] for u in range(3*i, 3*i+3) for v in range(3*j, 3*j+3)) % 3
              for j in range(3)] for i in range(3)]
        residual = []
        for x, y in points:
            t = (x, y, (x+y) % 3)
            value = sum(matrix[3*i+t[i]][3*j+t[j]] for i, j in points)
            defect = sum(t[i]**2*(a[i][j]*t[j]+b[i][j]*t[j]**2) for i, j in points if i != j)
            residual.append((value-defect) % 3)
        assert tuple(residual) in quadratics

    # Transcribe affine indicators on redundant trit coordinates to F16,
    # including products of overlapping parity queries on those indicators.
    omega = power(2, 5)
    forms = list(product(range(3), repeat=3))
    for x, y in points:
        bits = [int(dot(f, (1, x, y)) == 0) for f in forms]
        for j, f in enumerate(forms):
            u = dot(f, (1, x, y))
            assert 1 ^ power(omega, u) ^ power(omega, 2*u) == bits[j]
        for _ in range(40):
            terms = {frozenset()}
            result = 1
            for _ in range(4):
                inputs = rng.sample(range(len(forms)), 4)
                result &= sum(bits[i] for i in inputs) % 2
                new = set()
                for term, i in product(terms, inputs):
                    new.symmetric_difference_update([term | {i}])
                terms = new
            assert all(len(term) <= 4 for term in terms)
            assert sum(prod(bits[i] for i in term) for term in terms) % 2 == result
    print("Ternary chart checks passed for 19683 blocks, 100 planes and 360 parity products")


def check_robust_rows():
    from random import Random
    rng = Random(3710)
    # The anchored unary and pair part of XOR agrees with a quadratic
    # in the count modulo three, but the omitted higher terms do matter.
    failures = 0
    count = 0
    inputs = list(product(range(3), repeat=3))
    for slopes in product(range(4), repeat=3):
        def terms(t):
            return [int(bool((1 << value) & (2*mask))) for mask, value in zip(slopes, t)]
        for bias in (0, 1):
            values = {t: bias ^ (sum(terms(t)) % 2) for t in inputs}
            for t in inputs:
                singles = [values[tuple(v if j == i else 0 for j, v in enumerate(t))]
                           for i in range(3)]
                pairs = [values[tuple(v if j != i else 0 for j, v in enumerate(t))]
                         for i in range(3)]
                truncated = (sum(pairs)-sum(singles)+bias) % 3
                z = sum(terms(t))
                assert truncated == (bias+(1-2*bias)*(z*(z+1)//2)) % 3
                if truncated != values[t]:
                    assert all(slopes)
                    failures += 1
                count += 1
    assert failures

    # Check the lift of any two-residue predicate and the Fourier support
    # bound on random linear subspaces with explicitly chosen free bits.
    fifths = [power(2, 3*i) for i in range(5)]
    for a, b in combinations(range(5), 2):
        for t in range(5):
            out = 0
            for shift in range(5):
                if (t-shift) % 5 in (a, b):
                    out ^= fifths[shift]
            assert out == mul(fifths[t], fifths[-a] ^ fifths[-b]) != 0
    spaces = 0
    for d, codim in ((4, 1), (5, 2), (6, 3), (7, 1)):
        cube = range(1 << d)
        for _ in range(6):
            constraints = [rng.choice(cube) for _ in range(codim)]
            weights = [(x.bit_count()+sum((x & a).bit_count() % 2 for a in constraints)) % 5
                       for x in cube]
            support = 0
            for v in cube:
                coeff = [0]*5
                for x in cube:
                    coeff[weights[x]] += (-1)**((v & x).bit_count() % 2)
                # The fifth cyclotomic polynomial is irreducible over F3.
                support += len({u % 3 for u in coeff}) != 1
            assert support >= 2**(d-codim)
            spaces += 1
    print(f"Row checks passed for {count} truncations ({failures} corrections) and {spaces} spaces")


def check_ternary_freezing():
    from random import Random
    rng = Random(3810)
    # Search for blocks for the cubic and quartic matrices on small examples.
    # Require each coefficient of the substituted formal polynomial to vanish,
    # including coefficients which become linear after reduction on trits.
    sizes = [8, 12, 17]
    n = sum(sizes)
    cases = 0
    for _ in range(6):
        a = [[0 if i == j else rng.randrange(3) for j in range(n)] for i in range(n)]
        b = [[0]*n for _ in range(n)]
        for i, j in combinations(range(n), 2):
            b[i][j] = b[j][i] = rng.randrange(3)

        def block_sum(matrix, left, right):
            return sum(matrix[i][j] for i in left for j in right) % 3

        blocks = []
        start = 0
        for size in sizes:
            group = range(start, start+size)
            valid = (v for k in range(2, size+1) if k % 5 for v in combinations(group, k)
                     if all(not block_sum(matrix, v, v) for matrix in (a, b))
                     and all(not (block_sum(a, u, v) or block_sum(a, v, u) or block_sum(b, u, v))
                             for u in blocks))
            blocks.append(next(valid))
            start += size
        for z in product(range(3), repeat=len(blocks)):
            t = [0]*n
            for value, block in zip(z, blocks):
                for i in block:
                    t[i] = value
            assert sum(t[i]**2*(a[i][j]*t[j]+b[i][j]*t[j]**2)
                       for i in range(n) for j in range(n)) % 3 == 0
            assert sum(v != 0 for v in t) == sum(len(v) for x, v in zip(z, blocks) if x)
            cases += 1
    # The four cross coefficients in the obstruction are independently
    # determined by the four non-axis evaluations.
    pts = list(product((1, 2), repeat=2))
    tables = {tuple(sum(c*x**i*y**j for (i, j), c in zip(pts, coeff)) % 3
                    for x, y in pts) for coeff in product(range(3), repeat=4)}
    assert len(tables) == 81
    print(f"Ternary freezing checks passed for {cases} inputs and {len(tables)} cross tables")


def check_weight_counting():
    from collections import Counter
    from math import log2
    from random import Random
    rng = Random(3910)
    # Work in the F4 subfield of F16. Enumerate all subsets of the
    # product columns; a space meets them in a subset of no larger rank.
    roots = [power(2, 5*i) for i in range(3)]
    def trace(v):
        return v ^ mul(v, v)

    assert [trace(w) for w in roots] == [0, 1, 1]
    points = list(product(range(2), repeat=2))
    directions = list(product(range(3), repeat=2))
    columns = [[roots[dot(x, u)] for x in points] for u in directions]
    for mask in range(1 << len(columns)):
        selected = [v for i, v in enumerate(columns) if mask >> i & 1]
        assert len(selected)/9 <= (field_rank(selected)/4)**log2(1.5) + 1e-12
    matrices = 0
    for a, b, c, d in product([0]+roots, repeat=4):
        if mul(a, d) == mul(b, c):
            continue
        def image(x, y):
            return trace(mul(a, x) ^ mul(b, y)), trace(mul(c, x) ^ mul(d, y))
        full = Counter(image(x, y) for x, y in product([0]+roots, repeat=2))
        nonzero = Counter(image(x, y) for x, y in product(roots, repeat=2))
        assert set(full.values()) == {4} and max(nonzero.values()) <= 4
        matrices += 1
    assert matrices == 180

    # Check the moment transfer for different coordinate systems, masks
    # and targets. Use integer counts for a fixed sample with repetitions.
    def table(mask, transform):
        def row(u):
            return sum(trace(mul(v, roots[dot(transform(x), u)])) << i
                       for i, (v, x) in enumerate(zip(mask, sample)))
        return Counter(row(u) for u in directions)

    def combine(tables):
        result = {0: 1}
        for values in tables:
            new = Counter()
            for u, m in result.items():
                for v, n in values.items():
                    new[u ^ v] += m*n
            result = new
        return result

    trials = 0
    for s in (2, 4, 6):
        for _ in range(50):
            sample = rng.choices(points, k=6)
            masks = [rng.choices(roots, k=4) for _ in range(s)]
            tables = [table([mask[points.index(x)] for x in sample],
                            (lambda x: (x[1], x[0] ^ x[1])) if j % 2 else (lambda x: x))
                      for j, mask in enumerate(masks)]
            bound = prod(combine([values]*s)[0] for values in tables)
            assert max(combine(tables).values())**s <= bound
            trials += 1
    print(f"Weight counts passed for 512 column subsets, {matrices} trace maps and {trials} moments")


def check_weight_lifts():
    # Test the rank and translation assertions using ternary elimination.
    for n in range(2, 9):
        for u in product(range(2), repeat=n):
            for shift in (0, 2):
                flips = [[((v ^ (i == j))-shift) % 3 for j, v in enumerate(u)]
                         for i in range(n)]
                assert full_column_rank(flips + [list(u[j]-shift for j in range(n))], 3, n)
    points = range(8)
    characters = [[(-1)**((u & v).bit_count() % 2) % 3 for v in points] for u in points]
    bases = 0
    for d in range(1, 9):
        for chosen in combinations(points, d):
            rows = [[row[j] for j in chosen] for row in characters]
            basis = next(i for i in combinations(points, d)
                         if full_column_rank([rows[j] for j in i], 3, d))
            for shift in points:
                assert full_column_rank([rows[j ^ shift] for j in basis], 3, d)
                bases += 1
    for x, y in product(range(2), repeat=2):
        assert (2+(x-2)*(-1)**y) % 3 == x ^ y
        assert x*y == (2*(x-x*(-1)**y)) % 3
    print(f"Weight lifts passed for 1016 flip matrices and {bases} translated bases")


def check_score_combinations():
    from collections import Counter
    # Mix two generators into three gates. Enumerate two independent
    # coefficient columns, including all deficient mixing matrices.
    pairs = list(product(range(3), repeat=2))
    triples = list(product(range(3), repeat=3))
    ranks = Counter()
    for matrix in product(pairs, repeat=3):
        rank = 2 if full_column_rank(matrix, 3, 2) else int(any(any(row) for row in matrix))
        ranks[rank] += 1
        columns = [tuple(dot(row, v) for row in matrix) for v in pairs]
        counts = Counter(product(columns, repeat=2))
        assert len(counts) == 3**(2*rank)
        # Compare point masses to two unrestricted uniform columns.
        assert all(m*len(triples)**2 == 3**(2*(3-rank))*len(pairs)**2
                   for m in counts.values())
    assert ranks == {0: 1, 1: 104, 2: 624}
    print(f"Score conditioning passed for {sum(ranks.values())} mixing matrices")


def check_inner_product():
    # Compute the alternating cube sum of one column explicitly.
    corners = 0
    for d in range(2, 6):
        bits = list(product(range(2), repeat=d))
        counts = [0]*3
        for u, v in product(bits, repeat=2):
            exponent = sum((-1)**sum(z)*prod((u[i], v[i])[z[i]] for i in range(d))
                           for z in bits)
            assert exponent == prod(x-y for x, y in zip(u, v))
            counts[exponent % 3] += 1
            corners += 1
        assert counts[1] == counts[2]
        assert Fraction(counts[0]-counts[1], sum(counts)) == 1-Fraction(3, 2**(d+1))

    # Two four-bit rows. On each part, a parity assigned to the first
    # row factors through the second, even with repeated projections.
    parities = [(u, v) for u in (3, 5, 6) for v in range(1, 16)]
    parts = {}
    for x in range(16):
        key = tuple((x & u).bit_count() % 2 for u in (3, 5))
        table = [[((x & u).bit_count()+(y & v).bit_count()) % 2 for u, v in parities]
                 for y in range(16)]
        assert parts.setdefault(key, table) == table
    assert len(parts) == 4
    print(f"Inner product checks passed for {corners} cubes and {len(parities)} crossing parities")


def check_mixed_interpolation():
    # Exhaust all Boolean bottom functions on two left bits and one
    # right bit. A disjoint set of left bits is used in each term.
    def coefficients(table, modulus):
        return [sum((-1)**((i ^ j).bit_count())*v for j, v in enumerate(table) if i & j == j)
                % modulus for i in range(4)]

    cases = 0
    for p in (6, 30):
        for f in range(256):
            for y in range(4):
                first = coefficients([(f >> (i+4*(y & 1))) & 1 for i in range(4)], p)
                second = coefficients([(f >> (i+4*(y >> 1))) & 1 for i in range(4)], p)
                for x in range(16):
                    got = sum(2*first[i] for i in range(4) if x & i == i)
                    got += sum(3*second[i] for i in range(4) if (x >> 2) & i == i)
                    expected = 2*((f >> ((x & 3)+4*(y & 1))) & 1)
                    expected += 3*((f >> ((x >> 2)+4*(y >> 1))) & 1)
                    assert (got-expected) % p == 0
                    cases += 1
    print(f"Mixed residue checks passed for {cases} interpolations")


def check_bilinear_matrix():
    # F9 = F3[i] with i^2 = -1. Restrict to the prime field for q = 3.
    def add(u, v):
        return ((u % 3 + v % 3) % 3) + 3*((u//3 + v//3) % 3)

    def times(u, v):
        a, b = u % 3, u//3
        c, d = v % 3, v//3
        return (a*c-b*d) % 3 + 3*((a*d+b*c) % 3)

    def matrix(q):
        field = range(q)
        inv = {u: next(v for v in field if times(u, v) == 1) for u in range(1, q)}
        rows = []
        for a, b in product(field, repeat=2):
            values = [add(times(t, add(t, a)), b) for t in field]
            if 0 not in values:
                rows.append([times(z, inv[value]) % 3 for value in values for z in field])
        assert len(rows) == q*(q-1)//2
        assert all(row.count(1) == q*q//3 for row in rows)
        return rows

    # Uniform z gives a uniform trit except at the numerator's roots.
    rows = matrix(9)
    cases = 0
    for i, j in combinations(range(len(rows)), 2):
        for a, b in product((1, 2), repeat=2):
            values = [(a*x+b*y) % 3 for x, y in zip(rows[i], rows[j])]
            assert values.count(1) == values.count(2)
            assert 0 <= values.count(0)-values.count(1) <= 2*9
            cases += 1

    # The class-weighted bias bound, using exact squared magnitudes
    # of means of complex cube roots. Include unequal class sizes.
    def bias_squared(exponents):
        counts = [exponents.count(j) for j in range(3)]
        return Fraction(3*sum(c*c for c in counts)-len(exponents)**2, 2*len(exponents)**2)

    m = len(rows[0])
    trace_square = sum(bias_squared([(x-y) % 3 for x, y in zip(u, v)])
                       for u, v in product(rows, repeat=2))/len(rows)**2
    projections = 0
    for step in (1, 2, 4, 5, 9, 17, 81):
        for order in (list(range(m)), sorted(range(m), key=rows[0].__getitem__)):
            parts = [order[i:i+step] for i in range(0, m, step)]
            avg = sum(len(part)*bias_squared([row[j] for j in part])
                      for row in rows for part in parts)/(m*len(rows))
            assert avg**2 <= len(parts)*trace_square
            if step == 1:
                assert avg == 1
            if step == m:
                assert avg == 0
            projections += 1
    print(f"Class bias checks passed for {projections} projections")

    # All one-equation binary fibers for q = 3. Check ternary profiles
    # and F4 ranks by eliminating only distinct columns on each fiber.
    rows = matrix(3)
    profiles = [tuple(dot(row, y) for row in rows) for y in product(range(2), repeat=9)]
    xs = list(product(range(2), repeat=3))
    roots = [power(2, 5*i) for i in range(3)]
    vectors = {u: [roots[dot(x, u)] for x in xs] for u in set(profiles)}
    for mask in range(1, 512):
        parts = [set(), set()]
        for y, u in enumerate(profiles):
            parts[(y & mask).bit_count() % 2].add(u)
        for part in parts:
            assert field_rank([vectors[u] for u in part])*27 >= 8*len(part)
    print(f"Bilinear matrix checks passed for {cases} combinations and 1022 affine fibers")


def check_two_scores():
    roots = [power(2, 5*i) for i in range(3)]
    for a, b in product(range(3), repeat=2):
        plus, minus = (a+b) % 3 == 0, (a-b) % 3 == 0
        target = bool(a*b)
        assert (plus ^ minus) == (plus+minus == 1) == target
        assert target == (a*a*b*b) % 3
        phase = 0
        for j in range(3):
            if (a+j) % 3:
                phase ^= roots[-j]
        assert phase == roots[a]

    # Direct Walsh expansion of the nonzero test on one 2 by 2 block.
    # The degree-four coefficient squares on taking the disjoint product.
    for block in product(range(3), repeat=4):
        coeff = 0
        for x, y, z, w in product(range(2), repeat=4):
            q = dot(block, (x*z, x*w, y*z, y*w))
            coeff += (-1)**(x+y+z+w)*(q != 0)
        a, b, c, d = block
        assert (coeff-2*(a*d+b*c)) % 3 == 0
        if block == (1, 1, 1, 1):
            assert coeff**2 % 3 == 1
    # The binary translates of any nonzero ternary table cover its
    # domain. Test the support product on all three-bit tables.
    signs = [[(-1)**((i & j).bit_count()) for i in range(8)] for j in range(8)]
    for values in product(range(3), repeat=8):
        if any(values):
            support = sum(dot(row, values) != 0 for row in signs)
            assert support*sum(v != 0 for v in values) >= 8
    print("Two-score checks passed for 9 residue pairs, 81 Walsh blocks and 6560 tables")


def check_recombination():
    # All sixteen combiners of two answers, and every setting of the
    # four ternary scores. Keep one representative per opposite pair.
    cases = 0
    for truth in product(range(2), repeat=4):
        coeff = [sum(v for j, v in enumerate(truth) if i & j == j) % 2 for i in range(4)]
        tests = []
        for u in product(range(3), repeat=4):
            if next((a for a in u if a), 0) != 1:
                continue
            if bool(u[0]) != bool(u[1]) or bool(u[2]) != bool(u[3]):
                continue
            if coeff[bool(u[0])+2*bool(u[2])]:
                tests.append(u)
        assert 2*len(tests) == sum(coeff[i]*4**i.bit_count() for i in range(1, 4))
        for scores in product(range(3), repeat=4):
            index = all(scores[:2])+2*all(scores[2:])
            assert (coeff[0]+sum(dot(u, scores) != 0 for u in tests)) % 2 == truth[index]
            cases += 1
    print(f"Score recombination passed for {cases} combiner and residue settings")


def check_xor_amplification():
    # Compute each middle test from its subset product, including
    # the empty subset. Compare the output for all pairs of residues.
    cases = 0
    for t in range(1, 5):
        sets = [indices for r in range(t+1) for indices in combinations(range(t), r)]
        def sign_score(values):
            return sum(prod(values[i] for i in indices) % 3 != 0 for indices in sets) % 3

        for pairs in product(list(product(range(3), repeat=2)), repeat=t):
            plus = sign_score([a+b for a, b in pairs])
            minus = sign_score([a-b for a, b in pairs])
            assert (plus != minus) == sum(bool(a*b) for a, b in pairs) % 2
            cases += 1

    # Walsh expansion over F3 of the sign on two disjoint copies.
    # Take each one-bit-by-one-bit bilinear form with a shift bit.
    def support(table):
        values = list(table)
        step = 1
        while step < len(values):
            for i in range(len(values)):
                if not i & step:
                    a, b = values[i], values[i+step]
                    values[i], values[i+step] = (a+b) % 3, (a-b) % 3
            step *= 2
        return sum(v != 0 for v in values)

    def test_sign(a, b):
        return 1-2*bool((a % 3)*(b % 3))

    for shift in range(3):
        scores = [x*y+u+shift for x, y, u in product(range(2), repeat=3)]
        signs = [test_sign(a, b) for a, b in product(scores, repeat=2)]
        assert support([a*b for a, b in product(signs, repeat=2)]) == support(signs)**2
    print(f"XOR amplification checks passed for {cases} residue lists and 3 support products")


def check_amplified_restrictions():
    # Test the full binary coefficient for all offsets and the sign
    # obtained on the corners of a box after doubling each input bit.
    boxes = 0
    for d in range(1, 8):
        bits = list(product(range(2), repeat=d))
        def phase(x, shift):
            return 1-2*int((sum(x)+shift) % 3 != 0)

        good = [j for j in range(3) if prod(phase(x, j) for x in bits) == -1]
        assert len(good) == 2
        if d <= 4:
            for j in good:
                total = 0
                for pairs in product(list(product(range(2), repeat=2)), repeat=d):
                    total += prod(phase(x, j) for x in product(*pairs))
                    boxes += 1
                assert total == 4**d - 2*2**d

    # Recover the IP matrix from the six shifted tests, in both
    # characteristic two (F4 inside F16) and odd characteristic.
    ranks = 0
    for k in range(1, 5):
        for p in (2, 3, 5):
            if p == 2:
                roots = [power(2, 5*(i % 3)) for i in range(6)]
            else:
                roots = [pow(-1, i, p) for i in range(6)]
            for offset in range(6):
                mat = []
                for x in range(1 << k):
                    row = []
                    for y in range(1 << k):
                        z = offset+(x & y).bit_count()
                        a = sum(roots[-w]*int((z+w) % 6 == 0) for w in range(6))
                        assert a == roots[z % 6]
                        row.append(a)
                    mat.append(row)
                assert (field_rank(mat) == 1 << k if p == 2 else full_column_rank(mat, p, 1 << k))
                ranks += 1
    print(f"Amplified restriction checks passed for {boxes} boxes and {ranks} shifted rank tests")


def check_frequency_sums():
    from random import Random
    rng = Random(5100)
    # P_a in the ring with z_i^2 = 0, indexed by squarefree monomials.
    def expansion(a):
        return [prod(x for i, x in enumerate(a) if mask >> i & 1) % p
                for mask in range(1 << len(a))]

    products = bounds = 0
    for p in (2, 3, 5):
        vectors = list(product(range(p), repeat=3))
        polynomials = {a: expansion(a) for a in vectors}
        for a, b in product(vectors, repeat=2):
            c = tuple((x+y) % p for x, y in zip(a, b))
            result = [0]*8
            for i, u in enumerate(polynomials[a]):
                for j, v in enumerate(polynomials[b]):
                    if not i & j:
                        result[i | j] += u*v
            assert [v % p for v in result] == polynomials[c]
            products += 1

        # Distinct supports after allowing one additional coordinate.
        n = 12
        for size in range(1, 8):
            rows = [tuple(rng.randrange(p) for _ in range(n)) for _ in range(size)]
            for delta in (1, 2, 3):
                supports = set()
                for j in range(delta+1):
                    for subset in combinations(rows, j):
                        mask = sum(1 << i for i in range(n) if sum(a[i] for a in subset) % p)
                        supports.add(mask)
                for e in (0, 1):
                    expanded = supports.copy()
                    if e:
                        expanded.update(mask ^ (1 << i) for mask in supports for i in range(n))
                    for d in range(n+1):
                        count = sum(mask.bit_count() == d for mask in expanded)
                        for r in range(1, d+2):
                            bound = sum(comb(size, j)*sum(comb(n, i) for i in range(
                                1+min(d-r*j, e+(r-1)*(delta-j))))
                                for j in range(min(size, delta, d//r)+1))
                            assert count <= bound
                            bounds += 1
    print(f"Frequency checks passed for {products} products and {bounds} support bounds")


def check_mixed_contractions():
    # Keep one bit free or use (f(1) - z f(0))/(1-z). A matched
    # coordinate can survive only through the polynomial mask.
    cases = 0
    for p, roots in [(3, (1, 2)), (7, (1, 2, 4)), (5, (1, 2, 3, 4))]:
        for slopes in product(roots, repeat=3):
            for mask in (0, 1, 3):
                values = [prod(v for j, v in enumerate(slopes) if i >> j & 1) % p
                          if i & mask == mask else 0
                          for i in range(8)]
                for maps in product((0,)+roots[1:], repeat=3):
                    table = values
                    for z in reversed(maps):
                        if z:
                            half = len(table)//2
                            table = [(table[i+half]-z*table[i])*pow(1-z, -1, p) % p
                                     for i in range(half)]
                        else:
                            # Pin free coordinates to one for this check.
                            table = table[len(table)//2:]
                    killed = any(v == z and not (mask >> j & 1)
                                 for j, (v, z) in enumerate(zip(slopes, maps)))
                    assert (table[0] == 0) == killed
                    cases += 1
    print(f"Mixed contraction checks passed for {cases} phase and mask choices")


def check_depth_construction():
    from random import Random
    rng = Random(5200)
    def multiply(x, y):
        return (int((x+y) % 3 != 0)-int((x-y) % 3 != 0)) % 3

    cases = 0
    for h in range(3, 8):
        for t in range(1, 10):
            r = (8*t+(1 << h)-1) >> h
            for _ in range(20):
                pairs = [rng.choices(range(3), k=2) for _ in range(t)]
                def compute(sign):
                    vals = [(a+sign*b) % 3 for a, b in pairs]
                    groups = []
                    for i in range(0, t, r):
                        part = vals[i:i+r]
                        groups.append(sum(prod(s) % 3 != 0 for j in range(len(part)+1)
                                          for s in combinations(part, j)) % 3)
                    assert len(groups) <= 1 << (h-3)
                    for _ in range(h-3):
                        if len(groups) % 2:
                            groups.append(1)
                        groups = [multiply(x, y) for x, y in zip(groups[::2], groups[1::2])]
                    assert len(groups) == 1
                    return groups[0]
                assert (compute(1) != compute(-1)) == sum(bool(a*b) for a, b in pairs) % 2
                cases += 1

    powers = 0
    for p, modulus in ((3, 3), (3, 9), (5, 5), (5, 25)):
        for j in range(1, min(9, modulus)):
            for _ in range(30):
                lifts = [rng.randrange(4*modulus) for _ in range(j)]
                total = sum((-1)**(j-k)*comb(sum(subset) % modulus, j)
                            for k in range(j+1) for subset in combinations(lifts, k))
                assert (total-prod(lifts)) % p == 0
                powers += 1
    # Round up once for the batch length, then once for the group
    # length. Skipping layers is allowed once only one product remains.
    batches = 0
    for layers in range(4):
        for capacities in product((2, 8, 26), repeat=layers):
            for t, s in product(range(1, 49), range(1, 13)):
                step = s*prod(capacities)
                k = (t+step-1)//step
                largest = (t+s-1)//s
                groups = (largest+k-1)//k
                assert groups <= prod(capacities)
                for fanin in capacities:
                    groups = (groups+fanin-1)//fanin
                assert groups == 1
                batches += 1
    print(f"Depth checks passed for {cases} trees, {powers} prime-power products and {batches} batches")


def check_ternary_compression():
    # Degree of the canonical polynomial, by interpolation in each trit.
    def degree(table):
        coefficients = list(table)
        step = 1
        while step < len(table):
            for base in range(0, len(table), 3*step):
                for i in range(base, base+step):
                    a, b, c = coefficients[i:i+3*step:step]
                    coefficients[i+step] = 2*(b-c) % 3
                    coefficients[i+2*step] = (2*(b+c)-a) % 3
            step *= 3
        def weight(i):
            return 0 if i == 0 else i % 3 + weight(i//3)
        return max((weight(i) for i, x in enumerate(coefficients) if x), default=0)

    def score(z):
        k = len(z)
        if k % 2 == 0:
            signs = [1+x*x for x in z]
            return (prod(signs[k//2:])-prod(signs[:k//2])) % 3
        a, b, c, d = 1, 0, 0, 1
        for x in z:
            y = 1+x*x
            a, b, c, d = (a*x+b) % 3, (a*y+b*x) % 3, (c*x+d) % 3, (c*y+d*x) % 3
        return (a+d) % 3

    cases = batches = 0
    for k in range(1, 10):
        values = []
        for z in product(range(3), repeat=k):
            v = score(z)
            assert bool(v) == sum(x != 0 for x in z) % 2
            values.append(v)
            cases += 1
        assert degree(values) == k
        assert degree([1+int(bool(v)) for v in values]) == 2*k
    for t in range(1, 5):
        for z in product(range(3), repeat=2*t):
            inputs = [v % 3 for x, y in zip(z[::2], z[1::2]) for v in (x+y, x-y)]
            goal = sum(bool(x*y) for x, y in zip(z[::2], z[1::2])) % 2
            for s in range(1, 2*t+2):
                size = (2*t+s-1)//s
                tests = [score(inputs[i:i+size]) for i in range(0, 2*t, size)]
                assert len(tests) <= s and sum(map(bool, tests)) % 2 == goal
                for h in range(2, 6):
                    assert (size-1)//2**(h-2) == (8*t-1)//(s*2**h)
                batches += 1
    print(f"Ternary compression passed for {cases} inputs and {batches} grouped computations")


def check_switch_restrictions():
    # At zero rows the two unit columns must give identical records.
    # Take all functions of the row selector and the column choice in
    # one group, including those for which the record condition fails.
    examples = 0
    for coeffs in product(range(3), repeat=4):
        def table(a, u):
            return dot(coeffs, (1, a, u, a*u))
        if table(0, 0) == table(0, 1):
            assert (table(1, 1)-table(1, 0)) % 3 == coeffs[-1]
        elif not coeffs[-1]:
            # Without matching records a column-only term changes the switch.
            assert table(1, 1) != table(1, 0)
        examples += 1

    # Two groups, two slots each. At most one group may have both
    # sides in a counted monomial. Include arbitrary one-sided terms.
    # Verify the mixed difference on each monomial separately, then
    # on sums with identical records but nonidentical summands.
    def mixed(f):
        return sum((-1)**(x+y)*f(x, y) for x, y in product(range(2), repeat=2)) % 3

    def slots(x, y, a, b):
        return (a, 0, x, 1-x, b, 0, y, 1-y)

    for mask in range(256):
        def evaluate(x, y, a, b):
            return prod(v for j, v in enumerate(slots(x, y, a, b)) if mask >> j & 1)
        coeff = mixed(lambda a, b: mixed(lambda x, y: evaluate(x, y, a, b)))
        if any(not (mask & pair) for pair in (3, 12, 48, 192)):
            assert coeff == 0
        if mask == 85:  # Both matched pairs present.
            assert coeff == 1

    # The first comparison takes place at a=0, the second at b=0
    # after setting a=1. The original columns need not be twins when
    # both rows are zero in the second comparison.
    records = 0
    for coeffs in product(range(3), repeat=8):
        def value(x, y, a, b):
            return dot(coeffs, (x, y, a*x, a*y, b*y, x*y, a*x*y, b*x*y))
        if any(value(0, y, 0, b) != value(1, y, 0, b) for y, b in product(range(2), repeat=2)):
            continue
        if any(value(x, 0, 1, 0) != value(x, 1, 1, 0) for x in range(2)):
            continue
        assert mixed(lambda x, y: value(x, y, 1, 1)) == 0
        records += 1
    assert records == 27

    for a, b, c in product(range(3), repeat=3):
        for u, v in product(range(2), repeat=2):
            z = (u+v) % 3
            assert (a+b*(u+v)+c*u*v) % 3 == (a+b*z+c*z*(z-1)//2) % 3
    print(f"Switch restrictions passed for {examples} tables, 256 monomials and {records} record pairs")


def check_quadratic_transfer():
    from random import Random
    rng = Random(6100)

    def zero_set(vectors):
        r = len(vectors[0])
        for length in range(1, len(vectors)+1):
            for subset in combinations(range(len(vectors)), length):
                if all(sum(vectors[j][i] for j in subset) % 3 == 0 for i in range(r)):
                    return subset
        return None

    # The strict inequality in the point-indicator argument matters.
    for r in range(1, 5):
        basis = [tuple(int(i == j) for j in range(r)) for i in range(r)]
        assert zero_set(basis*2) is None
        for extra in product(range(3), repeat=r):
            assert zero_set(basis*2+[extra]) is not None

    # Random quadratic scores in column bits on five disjoint sets.
    # Take the target slopes nonzero, modeling the step after fixing rows.
    # At step j, each proposed column carries one cross coefficient
    # for each earlier switch. Test the restriction on the full cube.
    cases = 0
    for _ in range(50):
        ranges = [range(i*i, (i+1)**2) for i in range(5)]
        pairs = {(i, j): rng.randrange(3) for i, j in combinations(range(25), 2)}
        linear = [rng.randrange(3) for _ in range(25)]
        def score(active):
            return (sum(linear[i] for i in active)
                    + sum(pairs[i, j] for i, j in combinations(active, 2))) % 3

        chosen = []
        for indices in ranges:
            columns = [tuple(sum(pairs[i, j] for i in old) % 3 for old in chosen)
                       for j in indices]
            take = zero_set(columns)
            assert take
            chosen.append([indices[j] for j in take])
        slopes = [score(subset) for subset in chosen]
        for bits in product(range(2), repeat=5):
            active = [i for subset, bit in zip(chosen, bits) if bit for i in subset]
            assert score(active) == dot(slopes, bits)
            cases += 1
        target = rng.choices((1, 2), k=5)
        subset = zero_set(list(zip(slopes, target)))
        assert subset and len(subset) >= 2
        for z, indices in enumerate(((), subset[:1], subset[1:])):
            active = [i for j in indices for i in chosen[j]]
            assert score(active) == z*slopes[subset[0]] % 3
            assert sum(target[j] for j in indices) % 3 == z*target[subset[0]] % 3
    assert 3**10 >= 16*(2*7*4*(4*7+6)+1)
    print(f"Quadratic transfer passed for {cases} switch inputs and 50 trit restrictions")


def check_anchored_directions():
    # Directions are uniform on the binary kernel before imposing
    # ternary constraints. Check the marginal at each switch setting
    # and the support bound on that kernel over F3.
    n = 5
    cube = range(1 << n)
    checks = 0
    for mask in range(1, 1 << n):
        kernel = [w for w in cube if (w & mask).bit_count() % 2 == 0]
        for u in range(2):
            counts = [0]*len(cube)
            for y, w in product(cube, kernel):
                point = y ^ (u*w)
                counts[point] += 1
                assert ((point ^ y) & mask).bit_count() % 2 == 0
            assert set(counts) == {len(kernel)}
        for y in cube:
            def slope(w):
                return sum(1-2*(y >> j & 1) for j in range(n) if w >> j & 1) % 3
            good = [w for w in kernel if slope(w) == 0]
            assert all(((y ^ w).bit_count()-y.bit_count()) % 3 == 0 for w in good)
            # Characters with masks a and a XOR mask coincide on the kernel.
            support = sum(sum((-1)**((w & a).bit_count()) for w in good) % 3 != 0
                          for a in cube if a < (a ^ mask))
            assert support <= 1+n+comb(n, 2)
            assert len(good)*support >= len(kernel)
            checks += 1
    print(f"Anchored restriction checks passed for {checks} anchors and kernels")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    check_group()
    check_field()
    check_arithmetic()
    check_separators()
    check_dense()
    check_support()
    check_freezing()
    check_cuts()
    check_matching()
    check_support_test()
    check_center_copy()
    check_projections()
    check_priority_matching()
    check_word_maps()
    check_cut_count()
    check_single_gate()
    check_joint()
    check_sections()
    check_order_changes()
    check_translates()
    check_output_comparisons()
    check_addresses()
    check_phase_bound()
    check_switch()
    check_weighted_switch()
    check_triple_covers()
    check_ternary_charts()
    check_robust_rows()
    check_ternary_freezing()
    check_weight_counting()
    check_weight_lifts()
    check_score_combinations()
    check_inner_product()
    check_mixed_interpolation()
    check_bilinear_matrix()
    check_two_scores()
    check_recombination()
    check_xor_amplification()
    check_amplified_restrictions()
    check_frequency_sums()
    check_mixed_contractions()
    check_depth_construction()
    check_ternary_compression()
    check_switch_restrictions()
    check_quadratic_transfer()
    check_anchored_directions()
