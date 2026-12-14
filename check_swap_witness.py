"""Recalculate the three-basis swapping witness from published counts.

Source: J. Fernandez et al., arXiv:2611.41647v1, Fig. 2(b) and supplement S5.
https://arxiv.org/abs/2611.41647v1
Run with Python 3, NumPy and SciPy. Tested with NumPy 2.3.5 and SciPy 1.17.0.

This checks the counting model. It cannot validate sampling, detector
calibration or a loophole-free Bell test. The p-value conditions on the
three sample sizes and uses independent binomial counts. Tail thresholds
are exact integer comparisons, while probabilities and optimization are
numerical. Multiple starts are a check, not a global optimization proof.
"""
from math import lcm
import numpy as np
from scipy.optimize import minimize
from scipy.stats import binom, norm


def main():
    # Ordered Z, X, Y. Within each same-basis block, count off-diagonal events.
    k = np.array([111 + 85, 54 + 64, 67 + 63])
    n = np.array([240, 144, 157])
    c = k / n
    w = c.sum()
    se = np.sqrt(np.sum(c * (1 - c) / n))
    print("Events per basis:", n, " anti-correlated:", k)
    print(f"W3 = {w:.9f}, standard error = {se:.9f}, excess/SE = {(w-2)/se:.6f}")
    # For a common two-qubit state, sum_i (I - sigma_i x sigma_i)/2
    # equals I + 2 |Psi-><Psi-|. Check directly.
    X = np.array([[0,1],[1,0]])
    Y = np.array([[0,-1j],[1j,0]])
    Z = np.diag([1,-1])
    v = np.array([0,1,-1,0])
    witness = sum((np.eye(4)-np.kron(p,p))/2 for p in (Z,X,Y))
    if not np.array_equal(witness, np.eye(4)+np.outer(v,v)):
        raise ArithmeticError("Wrong witness identity")
    print(f"Singlet overlap from W3 = {(w-1)/2:.9f} (not a tomography fit)")
    # For fixed Z and X counts, find the smallest Y count reaching W3.
    a, b, d = lcm(*map(int,n)) // n
    x = np.arange(n[0]+1)
    y = np.arange(n[1]+1)
    offset = a*(x[:,None]-k[0])+b*(y[None,:]-k[1])
    y_min = k[2] - offset//d
    if y_min[k[0],k[1]] != k[2]:
        raise ArithmeticError("Incorrect tail threshold")

    # S5 uses opposite unit Bloch vectors. The correlations on this face
    # are q_i=(1+u_i^2)/2 with q_i >= 1/2 and sum q_i=2.
    # For a product with Bloch vectors u,v, -u_i*v_i <= (u_i^2+v_i^2)/2.
    # Thus every separable mixture is coordinatewise dominated by a point
    # on this face. The tail event is increasing in each coordinate.
    def neglog(q):
        z1,x1 = q
        y1 = 2-z1-x1
        if min(z1,x1,y1)<0.5 or max(z1,x1,y1)>1:
            return np.inf
        prob = (binom.pmf(x,n[0],z1) @ binom.sf(y_min-1,n[2],y1)
                @ binom.pmf(y,n[1],x1))
        return -np.log(prob)

    fits = [minimize(neglog,start,method='Nelder-Mead',
                     options={'xatol':1e-8, 'fatol':1e-10})
            for start in [(0.76,0.61),(0.66,0.67),(0.55,0.74)]]
    if not all(f.success for f in fits) or np.ptp([f.fun for f in fits])>1e-7:
        raise ArithmeticError("Numerical cross-check failed")
    best = min(fits,key=lambda f:f.fun)
    p = np.exp(-best.fun)
    print("Numerical maximizing correlations:", np.r_[best.x,2-sum(best.x)])
    print(f"Binomial tail = {p:.9g}, one-sided Gaussian equivalent = {norm.isf(p):.6f}")
    if not (2.4641<w<2.4642 and 2.96e-15<p<2.98e-15):
        raise ArithmeticError("Unexpected result")


if __name__ == "__main__":
    main()
