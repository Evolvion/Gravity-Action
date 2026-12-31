"""Finite curvature-space calculations for the main trace and total-count proofs.

All ranks use rational Gaussian elimination. This file runs independently of the
wave, bracket and prolongation checks in identities.py.
"""
from fractions import Fraction as Q
from itertools import combinations, product


def rank(rows):
    basis = {}
    for raw in rows:
        row = tuple(map(Q, raw))
        for i in sorted(basis):
            if row[i]:
                row = tuple(u-row[i]*v for u, v in zip(row, basis[i]))
        pivot = next((i for i, x in enumerate(row) if x), None)
        if pivot is not None:
            basis[pivot] = tuple(x/row[pivot] for x in row)
    return len(basis)


def simple_curvatures():
    """The squares (p wedge u)^2 span the 20-dimensional Bianchi hyperplane."""
    indices = list(combinations(range(4), 2))
    directions = [v for v in product((0, 1), repeat=4) if 1 <= sum(v) <= 2]
    rows = []
    for p, u in combinations(directions, 2):
        a,b,c,d,e,f = z = [p[i]*u[j]-p[j]*u[i] for i,j in indices]
        assert a*f - b*e + c*d == 0
        rows.append([z[i]*z[j] for i in range(6) for j in range(i, 6)])
    assert rank(rows) == 20
    print("8. Simple curvature squares span rank 20 in Sym²(Λ²).")


def matrix(f):
    return tuple(tuple(f(i,j) for j in range(3)) for i in range(3))


def diagonal(x,y,z):
    return matrix(lambda i,j: (x,y,z)[i] if i == j else 0)


def unit(r,c):
    return matrix(lambda i,j: int(i == r and j == c))


def combine(a,b,c=1):
    return matrix(lambda i,j: a[i][j] + c*b[i][j])


def mul(a,b):
    return matrix(lambda i,j: sum(a[i][k]*b[k][j] for k in range(3)))


def comm(a,b):
    return combine(mul(a,b),mul(b,a),-1)


def flat(a):
    return tuple(x for row in a for x in row)


zero = diagonal(0,0,0)
axes = range(3)
skew = tuple(combine(unit(i,j),unit(j,i),-1) for i,j in combinations(axes,2))
rotations = [(g,zero) for g in skew] + [(zero,g) for g in skew]
traceless = [diagonal(1,0,-1), diagonal(0,1,-1)] + [
    combine(unit(i,j),unit(j,i)) for i,j in combinations(axes,2)]


def coordinates(a):
    assert a == matrix(lambda i,j: a[j][i])
    assert sum(a[i][i] for i in axes) == 0
    return (a[0][0],a[1][1],a[0][1],a[0][2],a[1][2])


def rotation_blocks():
    """Check all tangent and separation ranks needed in Orbit.noLinearSix."""
    rectangular = [combine(diagonal(2,5,8),unit(i,j)) for i,j in product(axes,repeat=2)]
    # Four spanning sets consisting entirely of regular points in their summand.
    points = [[1], traceless, traceless, rectangular]
    vectors = [lambda s: (s,), coordinates, coordinates, flat]
    action = [
        lambda a,b,x: (0,),
        lambda a,b,x: coordinates(comm(a,x)),
        lambda a,b,x: coordinates(comm(b,x)),
        lambda a,b,x: flat(combine(mul(a,x),mul(x,b),-1))
    ]
    spaces, tangents, sweeps = [], [], []
    for block, samples in enumerate(points):
        spaces.append(rank(vectors[block](x) for x in samples))
        tangents.append({rank(action[block](a,b,x) for a,b in rotations) for x in samples})
        sweeps.append([rank(action[block](a,b,x) for a,b in generators for x in samples)
                       for generators in (rotations[:3], rotations[3:])])
    assert spaces == [1,5,5,9]
    assert tangents == [{0},{3},{3},{6}]
    assert sweeps == [[0,0],[5,0],[0,5],[9,9]]
    for i, j in combinations(range(4), 2):
        assert any(bool(a) != bool(b) for a,b in zip(sweeps[i], sweeps[j]))
    kernel = [sum(spaces[j] for j in (1,2,3) if j != i) + next(iter(tangents[i]))
              for i in range(4)]
    assert kernel == [19,17,17,16]
    assert all(20-k < 6 for k in kernel)
    print("9. Rotation spans", spaces, "and kernel lower bounds", kernel,
          "leave at most four arguments in each block.")

    # For Weyl data (electric,magnetic)=(diag(1,0,-1),0) the boosts act by i
    # times a skew commutator. Both conventions for the sign give rank six.
    tide = diagonal(1,0,-1)
    rows = [coordinates(comm(a,tide))+coordinates(comm(b,tide)) for a,b in rotations]
    assert rank(rows) == 6
    print("10. Lorentz orbit in the ten-dimensional Weyl space has rank 6.")


def trace_symbols():
    """Rebuild the timelike Hessian of the Weyl square and R² on a spatial basis."""
    basis = traceless + [diagonal(1,1,1)]
    eta = (-1,1,1,1)
    p = (1,0,0,0)
    indices = list(product(range(4),repeat=4))

    def curvature(a):
        h = [[0 if not i or not j else Q(a[i-1][j-1])
              for j in range(4)] for i in range(4)]
        R = {(i,j,k,l): (p[i]*p[k]*h[j][l]+p[j]*p[l]*h[i][k]
                          -p[i]*p[l]*h[j][k]-p[j]*p[k]*h[i][l])/2
             for i,j,k,l in indices}
        ric = [[sum(eta[r]*R[r,j,r,l] for r in range(4))
                for l in range(4)] for j in range(4)]
        scalar = sum(eta[i]*ric[i][i] for i in range(4))
        g = lambda i,j: eta[i] * int(i == j)
        weyl = {(i,j,k,l): R[i,j,k,l] - (g(i,k)*ric[j][l]-g(i,l)*ric[j][k]
                 -g(j,k)*ric[i][l]+g(j,l)*ric[i][k])/2
                 + scalar*(g(i,k)*g(j,l)-g(i,l)*g(j,k))/6 for i,j,k,l in indices}
        return scalar, weyl

    values = list(map(curvature, basis))
    H = []
    for a,(s,C) in zip(basis,values):
        assert s == -sum(a[i][i] for i in axes)
        row = []
        for b,(t,D) in zip(basis,values):
            x = 2*sum(eta[i]*eta[j]*eta[k]*eta[l]*C[i,j,k,l]*D[i,j,k,l]
                      for i,j,k,l in indices)
            assert x == sum(u*v for u,v in zip(flat(a),flat(b))) - s*t/3
            row.append(x)
        H.append(row)
    assert rank(H) == 5 and not any(H[-1])
    assert rank([[2*s*t for t,_ in values] for s,_ in values]) == 1
    print("11. Timelike Hessians of the Weyl square and R² have ranks 5 and 1.")

def check():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active.")
    simple_curvatures()
    rotation_blocks()
    trace_symbols()


if __name__ == "__main__":
    check()
