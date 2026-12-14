"""An exact six-qubit check of the scope of the averaged repeater certificate.

Run with Python 3 and SymPy (tested with 1.14.0).
    python verify_repeater_postselection.py

Theorem 2 of "What pairwise link tests certify in quantum repeater chains"
averages over every corrected Bell outcome. Here a fixed rule selecting a
subset of ideal outcomes can give a separable conditional state even when
the averaged output is guaranteed to be entangled.

Construction in the order L1 R1 L2 R2 L3 R3. Let D = W_(13/16)^tensor3,
S be the projector onto zero total input Bell label, and
U = I Z Z X X I be a product of two measured stabilizers. In the input
Bell basis U shifts the labels by (01,11,10) up to signs. Let R be a
product of Bell-diagonal states that give weight 7/18 each to label 0
and the local shift, and 2/18 each to the other labels. Define
    rho = D + U (I - 2S) R / 6.
U commutes with S and R. Each coherence changes all three links, so each
two-link marginal is unchanged. The input Bell basis splits into 32
positive 2-by-2 blocks, verified by exact determinants below.

Under R the XOR is uniform since the shifts span the label group and
each site's distribution is invariant under its shift. For a product
Bell word all 16 swap records are equiprobable and the corrected end
label equals the XOR. On a record of sign s = (-1)^(a1+b2), U acts as s.
Thus the correction to the unnormalized endpoint probabilities is
s*(-1,1,1,1)/(16*24). The script checks this prediction by directly
projecting the six-qubit density matrix and applying the frame correction.
As a control, sigma = D + U R / 12 gives exactly the same probability for
each recorded outcome, pair marginals, and average output. Its correction
on each record is s*I/(16*48), and even its positive group is entangled.
This is a stress test of a stronger, conditional interpretation only.
"""
from itertools import product
from sympy import Matrix, Rational as Q, eye, zeros, kronecker_product as kron

if not __debug__:
    raise RuntimeError("Run without -O so that checks remain enabled.")

I = eye(2)
X = Matrix([[0, 1], [1, 0]])
Z = Matrix.diag(1, -1)
# Labels use integer 2*a+b. The vectors below have squared norm 2.
P = [X**a * Z**b for a, b in product(range(2), repeat=2)]
v = [kron(I, p) * Matrix([1, 0, 0, 1]) for p in P]
B = [w * w.T / 2 for w in v]


def iso(f):
    return f * B[0] + (1-f) * (eye(4)-B[0]) / 3


def weighted(shift):
    return (2 * eye(4) + 5 * (B[0] + B[shift])) / 18


f = Q(13, 16)
e = 1-f
W = iso(f)
D = kron(W, W, W)
U = kron(I, Z, Z, X, X, I)
R = kron(weighted(1), weighted(3), weighted(2))
S = (eye(64)+kron(*([Z]*6))) * (eye(64)+kron(*([X]*6))) / 4
rho = D + U * (eye(64) - 2*S) * R / 6
sigma = D + U * R / 12

# Change basis exactly. A column of V has squared norm 8.
V = kron(*([Matrix.hstack(*v)]*3))
assert V.T * V == 8*eye(64)
for name, source in [('rho', rho), ('sigma', sigma)]:
    assert source == source.T and source.trace() == 1
    print(name)
    M = V.T * source * V / 8
    assert M.diagonal() == (V.T * D * V / 8).diagonal()
    mask = 16*1 + 4*3 + 2
    blocks = 0
    for i in range(64):
        j = i ^ mask
        assert [k for k in range(64) if k != i and M[i,k] != 0] == [j]
        if i < j:
            assert M[i,i] > 0 and M[i,i]*M[j,j] > M[i,j]**2
            blocks += 1
    assert blocks == 32

    # Trace out one whole link in the computational basis.
    for omitted in range(3):
        pair = zeros(16)
        for t in range(4):
            ids = []
            for a, b in product(range(4), repeat=2):
                word = [a,b]
                word.insert(omitted,t)
                ids.append(16*word[0]+4*word[1]+word[2])
            pair += source.extract(ids,ids)
        assert pair == kron(W,W)
    print("PASS: unit trace, 32 positive blocks, all three full pair marginals.")

low, high = 1-3*e+2*e**2, 1-3*e+4*e**2
F = (1+3*((4*f-1)/3)**3)/4
assert (low,F,high) == (Q(65,128), Q(145,256), Q(37,64))
assert Q(1,2) < low < F < high
print("Theorem 2 interval", low, high)

# Project actual interior qubits R1 L2 and R2 L3, then correct R3.
groups = {1: zeros(4), -1: zeros(4)}
controls = {1: zeros(4), -1: zeros(4)}
for m, n in product(range(4), repeat=2):
    A = kron(I, v[m].T, v[n].T, I) / 2
    C = kron(I, P[m ^ n])
    sign = (-1)**((m >> 1) + (n & 1))
    assert A*U == sign*A
    K = C*A
    assert K*D*K.T == iso(F)/16
    out = K*rho*K.T
    assert out == (iso(F) + sign*(eye(4)-2*B[0])/24)/16
    other = K*sigma*K.T
    assert other == (iso(F) + sign*eye(4)/48)/16
    assert out.trace() == other.trace()
    controls[sign] += other
    groups[sign] += out
    print(f"{m:02b} {n:02b}  sign {sign:+d}  probability {out.trace()}  "
          f"rho {(B[0]*out).trace()/out.trace()}  "
          f"sigma {(B[0]*other).trace()/other.trace()}")

assert groups[1]+groups[-1] == controls[1]+controls[-1] == iso(F)
assert controls[1] == Q(13,24)*iso(Q(451,832))
assert controls[-1] == Q(11,24)*iso(Q(419,704))
assert Q(451,832) > Q(1,2) and Q(419,704) > Q(1,2)
for sign, prob, overlap in [(1,Q(13,24),Q(31,64)),(-1,Q(11,24),Q(467,704))]:
    assert groups[sign].trace() == prob
    state = groups[sign] / prob
    assert state == iso(overlap)
    # W_t = (1-2t) W_0 + 2t W_(1/2) is separable for 0 <= t <= 1/2.
    if sign == 1:
        assert state == (iso(0)+31*iso(Q(1,2)))/32
        assert overlap < Q(1,2) < low
    else:
        assert overlap > high
    print(f"PASS: sign {sign:+d}, probability {prob}, rho corrected state W_({overlap})")
print(f"PASS: all 16 outcomes combined give W_({F}).")
