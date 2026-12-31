#!/usr/bin/env python3
"""Exact checks for When Conservation Forces a Gravitational Action.

Python 3.9+ standard library. Run with assertions enabled.
The general analytic arguments are in the paper and its appendices.
The two vacuum-wave calculations use different pair contractions and sums.
"""
from fractions import Fraction as Q
from itertools import product, combinations, combinations_with_replacement, permutations
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O so all checks are active.")

axes = range(3)
four = range(4)
eta = [-1, 1, 1, 1]
pairs = [(0, 1), (0, 2), (0, 3), (2, 3), (3, 1), (1, 2)]


def linear_R(k, h, weyl=True):
    def R(i, j, l, m):
        return (k[i]*k[l]*h[j][m] + k[j]*k[m]*h[i][l]
                - k[i]*k[m]*h[j][l] - k[j]*k[l]*h[i][m])/2

    ric = [[sum(eta[r]*R(r, j, r, m) for r in four) for m in four] for j in four]
    scalar = sum(eta[i]*ric[i][i] for i in four)

    def g(i, j):
        return eta[i]*int(i == j)

    def mixed(i, j, l, m):
        result = R(i, j, l, m)
        if weyl:
            result -= (g(i, l)*ric[j][m] - g(i, m)*ric[j][l]
                       - g(j, l)*ric[i][m] + g(j, m)*ric[i][l])/2
            result += scalar*(g(i, l)*g(j, m)-g(i, m)*g(j, l))/6
        return eta[l]*eta[m]*result

    return [[mixed(i, j, l, m) for l, m in pairs] for i, j in pairs]


def dual(C):
    return C[3:] + [[-x for x in row] for row in C[:3]]


def quad_contraction(A, B):
    return 4*sum(A[i][j]*B[j][i] for i, j in product(range(6), repeat=2))


def negate_sum(vectors):
    return tuple(-sum(column) for column in zip(*vectors))


def norm(k):
    return sum(value**2*(-1 if i == 0 else 1) for i, value in enumerate(k))




def dot(a, b):
    return sum(i*j for i, j in zip(a, b))


def det_int(rows):
    a = [list(row) for row in rows]
    n = len(a)
    sign, previous = 1, 1
    for i in range(n-1):
        j = next((j for j in range(i, n) if a[j][i]), None)
        if j is None:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            sign *= -1
        pivot = a[i][i]
        for j in range(i+1, n):
            for k in range(i+1, n):
                val = a[j][k]*pivot - a[i][k]*a[j][i]
                assert val % previous == 0
                a[j][k] = val//previous
        previous = pivot
    return sign*a[-1][-1]


# 1. A separate exact linear algebra check of the four-dimensional step.
# All equations below are over the rationals. A row is a sparse covector.
def row_basis(equations):
    basis = {}
    for equation in equations:
        row = {k: Q(v) for k, v in equation.items() if v}
        while row:
            key = min(row)
            value = row[key]
            if key not in basis:
                basis[key] = {k: x/value for k, x in row.items()}
                break
            for k, x in basis[key].items():
                row[k] = row.get(k, 0) - value*x
                if not row[k]:
                    del row[k]
    return basis


def implied(basis, equation):
    row = dict(equation)
    while row:
        key = min(row)
        value = row[key]
        if key not in basis:
            return False
        for k, x in basis[key].items():
            row[k] = row.get(k, 0) - value*x
            if not row[k]:
                del row[k]
    return True


def add_vec(u, v):
    return tuple(i+j for i, j in zip(u, v))


E4 = tuple(tuple(int(i == j) for j in four) for i in four)


def form_row(u, v):
    row = {}
    for i, j in product(four, repeat=2):
        slot = (min(i, j), max(i, j))
        row[slot] = row.get(slot, 0) + u[i]*v[j]
    return {k: x for k, x in row.items() if x}


a0, b0, c0, d0 = E4
planes = [(a0, b0), (c0, d0), (add_vec(a0, c0), add_vec(b0, d0)),
          (add_vec(a0, d0), add_vec(b0, c0))]
assert len(row_basis(form_row(x, y) for u, v in planes
                     for x, y in ((u, u), (v, v), (u, v)))) == 10


reduced_degrees = [d for d in product(range(3), repeat=5) if sum(d) == 6]


def output_constraints(q, perturbations):
    # Y(z) sum_i z_i q_i = 0 for 45 monomials, and derivatives of this
    # identity. A jet label 0 denotes the value, positive labels derivatives.
    equations = {}
    for deg in reduced_degrees:
        for leg in range(5):
            out = tuple(k+int(j == leg) for j, k in enumerate(deg))
            for component in four:
                for jet in range(len(perturbations)+1):
                    row = equations.setdefault((jet, out, component), {})
                    parts = [(jet, q[leg])]
                    if jet and leg == 2:
                        parts.append((0, perturbations[jet-1]))
                    for level, vec in parts:
                        for index, value in enumerate(vec):
                            if value:
                                key = (level, deg, min(component, index), max(component, index))
                                row[key] = row.get(key, 0)+value
    return row_basis(equations.values())


def deduced(basis, u, v):
    return implied(basis, {(0, (2, 1, 1, 1, 1), i, j): val
                           for (i, j), val in form_row(u, v).items()})


# A single integer frame works for all four restrictions. Each pair (u,v)
# specifies a bivector. The last vector is the partner in slot zero.
def scale(r, x):
    return tuple(r*xi for xi in x)


def wedge(x, y):
    return tuple(x[i]*y[j]-x[j]*y[i] for i, j in combinations(four, 2))


def check_frame():
    data = (*E4, (1, 1, 1, -3), (-2, 3, -1, 2), (2, -1, -2, 1),
            (-3, 3, -2, -1), (1, 3, -3, -2), (1, -2, 3, 3), (-3, -1, 2, -3))
    assert all(det_int(rows) for rows in combinations(data, 4))
    u, v, w = data[:10:2], data[1:10:2], data[-1]
    tests = [*data[:8], add_vec(u[0], v[0]), add_vec(u[1], v[1])]
    assert det_int([[x[i]*x[j] for i, j in combinations_with_replacement(four, 2)]
                    for x in tests]) == 411
    minors = []
    for i in four:
        def n(x):
            return det_int((u[i], v[i], w, x))

        others = [(i+k) % 4 for k in (1, 2, 3)]
        cuts = [add_vec(scale(n(v[j]), u[j]), scale(-n(u[j]), v[j])) for j in others]
        assert all(n(z) == 0 for z in cuts) and n(u[4])
        basis = [*cuts, u[4]]
        D = det_int(basis)
        assert D
        minors.append(D)
        for p, partner in ((u[i], v[i]), (v[i], scale(-1, u[i])), (add_vec(u[i], v[i]), v[i])):
            assert wedge(p, partner) == wedge(u[i], v[i])
            nums = [det_int([p if j == k else z for j, z in enumerate(basis)]) for k in four]
            assert nums[-1] == 0 and all(nums[:3])
            q = [scale(Q(k, D), z) for k, z in zip(nums, cuts)]
            assert tuple(map(sum, zip(*q))) == p
            for z, k, j in zip(q, nums, others):
                r = scale(Q(D, k*n(v[j])), v[j])
                assert wedge(z, r) == wedge(u[j], v[j])
            # Both output partners lie in the same three-space. In the
            # basis (q_b,q_c,q_d,u[4]) the input is always ±(1,1,1,0).
            assert n(w) == n(partner) == 0
    assert minors == [-2340, 9336, -255697, 283040]


check_frame()

# All 45 order patterns have ten independent symmetric entries. In the
# four-cubes coefficient, the shifted input cannot lower a background order.
patterns = [d for d in product(range(2, 5), repeat=5) if sum(d) == 16]
assert len(patterns) == 45
assert [d for d in patterns if max(d[1:]) <= 3] == [(4, 3, 3, 3, 3)]
for sign in (-1, 1):
    fixed = output_constraints([(sign, sign, sign, 0), *E4], [])
    assert len(fixed) == 430
    assert all(deduced(fixed, x, y) for x, y in combinations_with_replacement(E4[:3], 2))

# Rank alone does not determine the restriction. The three-space must
# contain q_i and its three projected directions must be distinct.
outside = output_constraints([(1, 1, 1, 1), *E4], [])
assert len(outside) == 430 and not deduced(outside, a0, c0)
q_special = [add_vec(a0, b0), *E4]
special = output_constraints(q_special, [])
assert len(special) == 424 and not deduced(special, a0, c0)
for directions, rank in (([c0], 854), ([c0, d0], 1278)):
    prolonged = output_constraints(q_special, directions)
    assert len(prolonged) == rank
    assert {(i, j) for i in four for j in range(i, 4)
            if not deduced(prolonged, E4[i], E4[j])} == {(2, 3)}


# At q_i=q_b+q_c a concrete symmetric polynomial survives the fixed
# equations. Variables are (s,x,y,u,v), Q=(s+x,s+y,u,v). Form
# s²xy (a hᵀ + h aᵀ) with a=(u,-u,y-x,0) and h=(0,0,v,-u).
def check_collapse():
    entries = {}
    for i, l, r in [(0, 3, 1), (1, 3, -1), (2, 2, 1), (2, 1, -1)]:
        for j, m, t in [(2, 4, 1), (3, 3, -1)]:
            powers = [2, 1, 1, 0, 0]
            powers[l] += 1
            powers[m] += 1
            assert tuple(powers) in reduced_degrees
            key = (0, tuple(powers), min(i, j), max(i, j))
            entries[key] = entries.get(key, 0) + r*t*(2 if i == j else 1)
    assert all(sum(a*entries.get(k, 0) for k, a in row.items()) == 0
               for row in special.values())
    w = add_vec(a0, c0)
    assert sum(entries.get((0, (2, 1, 1, 1, 1), i, j), 0)*a
               for (i, j), a in form_row(w, w).items()) == 2


check_collapse()
print("1. Four planes, three directions, both signs and the four-cubes coefficient verified.")
print("   Ranks 430/450 for both signs, 424/450 at collapse, 854/900 and 1278/1350 with derivatives.")


# 2. Curvature data at one point in a Lorentzian orthonormal frame.
# Ricci with one index raised. E=diag(1,-1,0), B=E+X with X12=X21=1.
def mm(A, B):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]


def trprod(A, B):
    return sum(A[i][j]*B[j][i] for i in range(len(A)) for j in range(len(A)))


def point_block(cubic=False):
    A = [[-2,-1,-1,-1], [1,3,0,0], [1,0,5,0], [1,0,0,7]]
    E = [[1,0,0],[0,-1,0],[0,0,0]]
    B = [[1,1,0],[1,-1,0],[0,0,0]]
    if cubic:
        B[0][2] = B[2][0] = 1
    assert 16*trprod(E,B) == 32
    powers = [[[int(i==j) for j in four] for i in four]]
    for i in range(3):
        powers.append(mm(powers[-1],A))
    cols = []
    for i,j in [(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]:
        S = [[int((r,l) in ((i,j),(j,i))) for l in range(3)] for r in range(3)]
        dA = [[-int(i==j),0,0,0]]+[[0]+[-x for x in row] for row in S]
        cols.append([8*trprod(B,S),8*trprod(E,S)]+[
            (l+1)*trprod(power,dA) for l,power in enumerate(powers)])
        if cubic:
            # Cubic Weyl scalar is -Tr of the cube on the six real bivectors.
            block = [x+y for x,y in zip([[-e for e in rr] for rr in E], B)]
            block += [[-b for b in x]+[-e for e in y] for x,y in zip(B,E)]
            scalar = Q(sum(S[l][l] for l in axes),3)
            dE = [[(S[a][b]-scalar*int(a == b))/2 for b in axes] for a in axes]
            dblock = [[-dE[a%3][b%3] if a//3 == b//3 else 0
                       for b in range(6)] for a in range(6)]
            value = -3*trprod(mm(block,block),dblock)
            assert value == 6*(trprod(mm(E,E),dE) - trprod(mm(B,B),dE))
            assert value.denominator == 1
            cols[-1][-1] = int(value)
    return cols


point = point_block()
assert point == [[8,8,-2,-2,-27,-48], [-8,-8,-2,-6,-75,-424],
                 [0,0,-2,-10,-147,-1280], [16,0,0,0,6,48],
                 [0,0,0,0,6,64], [0,0,0,0,6,80]]
assert det_int(point) == -294912
shorter = point_block(cubic=True)
assert shorter == [[8,8,-2,-2,-27,-2], [-8,-8,-2,-6,-75,1],
                   [0,0,-2,-10,-147,1], [16,0,0,0,6,0],
                   [16,0,0,0,6,-6], [0,0,0,0,6,-6]]
assert det_int(shorter) == -110592
assert sum((4,4,2,4,6,6)) + 4 == 30
print("2. Fifth-order curvature blocks have determinants", det_int(point), "and", det_int(shorter))


# 3. Translation identity, and sharpness examples via the exterior derivative.
def det(A):
    a0 = [list(map(Q, row)) for row in A]
    result = Q(1)
    for i in range(len(a0)):
        r = next((r for r in range(i, len(a0)) if a0[r][i]), None)
        if r is None:
            return Q(0)
        if r != i:
            a0[r], a0[i] = a0[i], a0[r]
            result *= -1
        pivot = a0[i][i]
        result *= pivot
        for s0 in range(i+1, len(a0)):
            factor = a0[s0][i]/pivot
            a0[s0] = [x0-factor*y0 for x0, y0 in zip(a0[s0], a0[i])]
    return result


def scalar_factor(momenta, D):
    # Columns of the linear variations of R, Box R, ... for conformal input.
    norms = list(map(norm, momenta))
    assert len(set(norms)) == len(norms) and 0 not in norms
    a0 = [[(D-1)*v*(-v)**i for v in norms] for i in range(len(norms))]
    result = det(a0)
    factors = prod(norms[i]-v for i in range(len(norms)) for v in norms[i+1:])
    assert result == (D-1)**len(norms)*prod(norms)*factors != 0
    return result


def power_coefficient(momenta, D):
    # Evaluate the polarized determinant by also summing over assignments of
    # background legs to spatial columns. The universal phase i^D is suppressed.
    base = momenta[2:]
    assert len(base) == D
    v = scalar_factor(momenta, D)*det(base)
    assert v != 0
    if D <= 4:
        total = 0
        for perm in permutations(base):
            total += scalar_factor(momenta[:2]+list(perm), D)*prod(perm[i][i] for i in range(D))
        assert total == v
    return v


for D in range(2, 9):
    base = [tuple((i+1)*int(i == j) for j in range(D)) for i in range(D)]
    for r in range(1, D+1):
        ps = base[:r]
        # The independent columns in the symbol proof are already visible here.
        assert det([p[:r] for p in ps]) != 0
        assert negate_sum(ps+[negate_sum(ps)]) == (0,)*D
    extra = (D**3,)+(0,)*(D-1)
    legs = [negate_sum([extra]+base), extra]+base
    assert negate_sum(legs) == (0,)*D
    assert power_coefficient(legs, D) != 0

plus = [[Q(int(i == j)*k) for j in four] for i, k in enumerate([0, 1, -1, 0])]
cross_pol = [[Q(int({i, j} == {1, 2})) for j in four] for i in four]
wave1, wave2 = (-1, 0, 0, 1), (-1, 0, 0, -1)
tt1 = linear_R(wave1, plus)
tt2 = linear_R(wave2, cross_pol)
pontryagin = 2*quad_contraction(tt1, dual(tt2))
assert pontryagin == -16
base = [tuple((i+1)*int(i == j) for j in four) for i in four]
other = negate_sum([wave1, wave2]+base)
assert norm(other) == 28
even_helmholtz = pontryagin*scalar_factor([other]+base, 4)*det(base)
assert even_helmholtz != 0
print("3. Nonzero determinant examples, oriented D=2,...,8 and unoriented D=4 passed.")


# 4. Rotation identities at the first possible failure of variationality.
# Each leg starts with a frame equal to I. The three basis momenta, the
# extra moving momentum and the anchored one have weights (2,3,4,1,0).
# A word of length m is evaluated over t_j^2=0, j=1..m. The integer mask S
# denotes the square-free monomial with the indices in S, including S=0.
def subsets(mask):
    s0 = mask
    while True:
        yield s0
        if not s0:
            return
        s0 = (s0-1) & mask


def word_action(word, weights=(2, 3, 4)):
    # Execute successive infinitesimal rotations of the covectors and frames.
    block = range(3)
    legs = range(5)
    origin = [[int(i == j) for i in block] for j in block]
    origin += [[-z0 for z0 in weights], [z0-1 for z0 in weights]]
    frame = [[[[int(i == j) for j in block] for i in block] for a0 in legs]]
    for letter in word:
        i, j = {'A': (0, 1), 'B': (0, 2), 'C': (1, 2)}[letter]
        momentum = [[[dot(row, origin[leg]) for row in frames[leg]]
                     for leg in legs] for frames in frame]
        w = []
        for mask, p in enumerate(momentum):
            assert all(sum(p[leg][r] for leg in legs) == 0 for r in block)
            # P w = -p_* with P(0) = I. Triangular in the subset order.
            w.append([-p[3][r]-sum(momentum[s0][a0][r]*w[mask ^ s0][a0]
                                    for s0 in subsets(mask) if s0 for a0 in block)
                      for r in block] + [int(mask == 0), 0])
        for mask in range(len(frame)):
            inc = []
            for leg in legs:
                new = [[0]*3 for _ in block]
                for r, k, sign in ((i, j, 1), (j, i, -1)):
                    for t in block:
                        new[r][t] = sign*sum(w[s0][leg]*frame[mask ^ s0][leg][k][t]
                                             for s0 in subsets(mask))
                inc.append(new)
            frame.append(inc)
    return frame[-1]


def bracket(left, right):
    return [(a0+b0, s*t) for a0, s in left for b0, t in right] + [
        (b0+a0, -s*t) for a0, s in left for b0, t in right]


def bracket_row(terms):
    words = [(word_action(word), sign) for word, sign in terms]
    F = [[[sum(sign*val[a0][i][j] for val, sign in words)
           for j in axes] for i in axes] for a0 in range(5)]
    assert all(f[i][j] == -f[j][i] for f in F for i in axes for j in axes)
    assert not any(v for f in F[3:] for row in f for v in row)
    assert not any(sum(F[a0][i][a0] for a0 in axes) for i in axes)
    return [F[a0][i][j] for a0, i, j in [
        (0, 0, 1), (0, 0, 2), (1, 0, 1), (0, 1, 2), (1, 0, 2), (2, 0, 1)]]


def triple(i, j, k):
    return bracket([(i, 1)], bracket([(j, 1)], [(k, 1)]))


def minus(terms):
    return [(word, -v) for word, v in terms]


cert = [
    triple('A', 'B', 'C'),
    triple('B', 'A', 'C'),
    triple('B', 'B', 'C') + minus(triple('A', 'A', 'C')),
    triple('C', 'A', 'C') + minus(triple('B', 'A', 'B')),
    triple('C', 'B', 'C') + triple('A', 'A', 'B'),
    bracket([('A', 1)], triple('A', 'B', 'C')),
]
rank_matrix = [bracket_row(z0) for z0 in cert]
assert rank_matrix == [
    [-24, -12, 14, 0, 0, 0],
    [12, 24, 16, 0, 0, 0],
    [-12, -12, 0, -6, 30, 30],
    [-18, 0, 48, 60, 60, 36],
    [0, -12, -48, -60, 36, 60],
    [20, -96, -118, 0, 0, -24],
]
assert det(rank_matrix) == 170532864
print("4. Six rotation brackets passed. Exact frame determinant", det(rank_matrix))


# 5. Squared-length sections, determinant one-forms and the extremal order.
for D in range(2, 9):
    ys = [Q(3**i) for i in range(D+2)]
    for pair in [(0, 1), (0, 2)]:
        other = tuple(i for i in range(D+2) if i not in pair)
        ts = [None]*len(ys)
        for group, sign in ((pair, 1), (other, -1)):
            coeffs = [1]*(len(group)-1)+[1-len(group)]
            L0 = sum(ys[i]/k for i, k in zip(group, coeffs))
            assert L0
            for i, k in zip(group, coeffs):
                ts[i] = sign*k*L0
        # The metric in this null frame is 2 du dv.
        section = [(t, y0/(2*t)) for t, y0 in zip(ts, ys)]
        assert negate_sum(section) == (0, 0)
        assert [2*u0*v0 for u0, v0 in section] == ys


def leading_forms(D, t):
    """Mixed coefficients divided only by the common phase i^D."""
    base = [tuple((i+1)*int(i == j) for j in range(D)) for i in range(D)]
    p = [(t,)+(0,)*(D-1)] + base
    p.insert(0, negate_sum(p))
    indices = range(D+2)
    y0 = list(map(norm, p))
    columns = [[(D-1)*y*(-y)**j for j in indices] for y in y0]
    exterior = det(base)*det(columns)

    def form(a, b0):
        # a labels the scalar used as multiplier, b0 labels the test leg.
        result = 0
        for j in indices:
            if j == b0:
                continue
            bg = [k for k in indices if k not in (b0, j)]
            minor = [[columns[k][m] for m in indices if m != a] for k in [b0]+bg]
            result += (-1)**a * columns[j][a]*det([p[k] for k in bg])*det(minor)
        return result

    values = []
    for a0 in (D, D+1):
        left = form(a0, 0)
        right = form(a0, 1)
        assert right-left == exterior != 0
        values.append(left)
    return (exterior, values[0], values[1], sum(values)/2)


def difference_degree(values):
    degree = 0
    while len(values) > 1:
        row = [y0-x0 for x0, y0 in zip(values, values[1:])]
        if not any(row):
            return degree
        values = row
        degree += 1
    raise AssertionError("Degree exceeds the tested range.")


for D in range(2, 6):
    table = [leading_forms(D, D**3+j) for j in range(4*D+8)]
    degs = [difference_degree(col) for col in zip(*table)]
    assert degs == [4*D+5, 4*D+6, 4*D+6, 4*D+5]
print("5. Two rational sections and mixed one-form coefficients passed.")
print("   D=4 orders of the two representatives and their mean were 22, 22 and 21.")


# 6. A nonzero on-shell exterior derivative from disjoint pairs.
labels = [(-3, 3, -2), (-2, 0, 1), (-3, 0, 2), (1, -1, 2),
          (-1, 3, 1), (-1, 1, 2), (-2, 1, 3), (-1, -3, -3),
          (0, 0, -17), (1, 0, 13), (0, 1, -9), (-1, 0, 7)]


def null(a, b, t):
    return tuple(t*v for v in (-1-a*a-b*b, 2*a, 2*b, 1-a*a-b*b))


def dot4(u, v):
    return sum(s*x*y for s, x, y in zip(eta, u, v))


def polarization(a, b, t):
    p = null(a, b, t)
    u, v = (-a, 1, 0, -a), (-b, 0, 1, -b)
    assert dot4(p, u) == dot4(p, v) == dot4(u, v) == 0
    assert norm(u) == norm(v) == 1
    return [[Q(u[i]*u[j]-v[i]*v[j]) for j in four] for i in four]


def matchings(ids):
    if not ids:
        yield ()
        return
    for j in range(1, len(ids)):
        for more in matchings(ids[1:j]+ids[j+1:]):
            yield ((ids[0], ids[j]),)+more


def integral(x):
    assert x.denominator == 1
    return int(x)


ids = tuple(range(12))
momenta = [null(*p) for p in labels]
polar = [polarization(*p) for p in labels]
curv = [linear_R(k, h) for k, h in zip(momenta, polar)]
assert all(linear_R(k, h, False) == C for k, h, C in zip(momenta, polar, curv))
assert not any(map(norm, momenta))
assert negate_sum(momenta) == (0, 0, 0, 0)
norms = [norm(negate_sum(sub)) for r in range(2, 11) for sub in combinations(momenta, r)]
assert len(norms) == 4070 and 0 not in norms
pair_k, cols = {}, {}
for i, j in combinations(ids, 2):
    k = tuple(x+y for x, y in zip(momenta[i], momenta[j]))
    c = integral(2*quad_contraction(curv[i], curv[j]))
    d = integral(2*quad_contraction(curv[i], dual(curv[j])))
    pair_k[i, j] = k
    cols[i, j] = [d]+[c*(-norm(k))**m for m in range(5)]


def exterior_sum():
    value, count, nonzero = 0, 0, 0
    for pairs0 in matchings(ids):
        if pairs0[0] == (0, 1):
            continue
        assert pairs0[0][0] == 0 and pairs0[1][0] == 1
        term = det_int([cols[p] for p in pairs0])*det_int([pair_k[p] for p in pairs0[2:]])
        value += term
        count += 1
        nonzero += int(term != 0)
    return value, count, nonzero

raw12, count, nonzero = exterior_sum()
assert (count, nonzero) == (9450, 9044)
assert raw12 == 94392499773043411556044542631603956227805101409776726887992328716288
assert raw12 % 1009 == 296
assert min(map(abs, norms)) == 4 and max(map(abs, norms)) == 8832
print("6. All 4070 internal norms nonzero. 9044 nonzero summands of 9450.")
print("   Exterior coefficient =", raw12)


# 7. A second route uses the one-form itself before exterior differentiation.
# Remove the time component of the polarization vectors by a gauge shift.
# Store 2E and 2B so that all contractions are over the integers.
def tides(lbl):
    a, b, t = lbl
    k = null(a, b, t)
    u = [k[0]*i+a*j for i, j in zip((1, 0, -a), k[1:])]
    v = [k[0]*i+b*j for i, j in zip((0, 1, -b), k[1:])]
    E = [[i*j-l*m for j, m in zip(u, v)] for i, l in zip(u, v)]
    B = []
    for i in range(3):
        j, l = (i+1) % 3, (i+2) % 3
        numer = [k[1+j]*y-k[1+l]*x for x, y in zip(E[j], E[l])]
        assert all(w % k[0] == 0 for w in numer)
        B.append([w//k[0] for w in numer])
    assert B == list(map(list, zip(*B)))
    return tuple(sum(E, [])), tuple(sum(B, []))


def pair_data():
    fields = [tides(lbl) for lbl in labels]
    inner2 = lambda x, y: sum(i*j for i, j in zip(x, y))
    for i, j in combinations(ids, 2):
        E, B = fields[i]
        G, H = fields[j]
        W = 4*(inner2(E, G)-inner2(B, H))
        P = 4*(inner2(E, H)+inner2(B, G))
        s0 = -2*dot4(momenta[i], momenta[j])
        kw = tuple(x+y for x, y in zip(momenta[i], momenta[j]))
        assert cols[i, j] == [P]+[W*s0**m for m in range(5)]
        yield (1 << i)+(1 << j), kw, W, P, s0


coeffs = list(pair_data())


def raw_form(leg):
    # For columns (variation, time, x, y, z) multiply the five rows by
    # exterior products. The first key tracks distinct wave labels and the
    # second tracks the columns used. i^4=1 for the spacetime derivatives.
    b = 1 << leg
    values = {(mask, 0): d for mask, k, c, d, s in coeffs if not mask & b and d}
    for power in range(5):
        row = []
        for mask, k, c, d, s in coeffs:
            vector = (1, 0, 0, 0, 0) if mask & b else (0,)+k
            row.append((mask, [(j, c*s**power*x) for j, x in enumerate(vector) if c*x]))
        updated = {}
        for (used, wedge), v in values.items():
            for mask, terms in row:
                if used & mask:
                    continue
                for j, term in terms:
                    if wedge & (1 << j):
                        continue
                    sign = (-1)**(bin(wedge >> (j+1)).count("1"))
                    key = (used+mask, wedge+(1 << j))
                    updated[key] = updated.get(key, 0)+sign*v*term
        values = updated
    return values[(4095, 31)]


theta0, theta1 = raw_form(0), raw_form(1)
assert theta1-theta0 == raw12
scores = [theta0,theta1]+[raw_form(i) for i in range(2,12)]

assert all(sum(k[j]*v for v,k in zip(scores,momenta)) == 0 for j in four)

assert [v % 1009 for v in scores] == [520,816,444,93,536,653,46,369,126,17,565,34]
print("7. Electric and magnetic calculation of the one-form, mod 1009")
print("  ", [v % 1009 for v in scores])
print("   T1 - T0 =", (theta1-theta0) % 1009, "mod 1009. Integer momentum sums vanish.")
print("Both wave calculations agree over the integers.")
