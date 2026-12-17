"""Check the two-temperature construction in Thermal-light.pdf.

Run with Python 3 and mpmath (tested with mpmath 1.3.0).
The rational bounds use only fractions. Numerical quadrature checks the ideal
spectrum independently of the moment formula. Neither test establishes
transcendence or publication priority.
"""
from fractions import Fraction as F
import mpmath as mp

mp.mp.dps = 65


def zeta_interval(s, n=20):
    # Integral comparison for the decreasing tail of sum k**(-s).
    lower = sum(F(1, k**s) for k in range(1, n+1))
    return lower, lower + F(1, (s-1)*n**(s-1))


def certify_parameters():
    # a^2 = (4/5)^2 C_2 / C_1^2 and ab = (8/5) C_2^2 / (C_1 C_3).
    # C_1 = 4 z5/z4, C_2 = 20 z6/z4, C_3 = 120 z7/z4.
    l4, u4 = zeta_interval(4)
    l5, u5 = zeta_interval(5)
    l6, u6 = zeta_interval(6)
    l7, u7 = zeta_interval(7)
    a2_lo, a2_hi = F(4,5)*l4*l6/u5**2, F(4,5)*u4*u6/l5**2
    ab_lo, ab_hi = F(4,3)*l6**2/(u5*u7), F(4,3)*u6**2/(l5*l7)
    assert F(819,1000) < a2_lo < a2_hi < F(820,1000)
    assert F(1319,1000) < ab_lo < ab_hi < F(1321,1000)
    print("Exact interval check for a^2 and ab passed.")


def C(j):
    return mp.factorial(j+3)*mp.zeta(j+4)/(6*mp.zeta(4))


def q(j):
    return C(j)/C(2)**(mp.mpf(j)/2)


def witness():
    a, b = mp.mpf(4)/5/q(1), 2/q(3)
    s = (b-a)/(1-a*a)
    d = s*a-1
    delta = mp.sqrt(s*s-4*d)
    cold, hot = (s-delta)/2, (s+delta)/2
    w = (hot-a)/(hot-cold)
    assert 0 < cold < a < hot and 0 < w < 1
    return ((w, cold), (1-w, hot))


def check(weights, cutoff=mp.inf):
    def spectrum(x):
        if x == 0:
            return mp.mpf(0)
        return x**3*mp.fsum(w/(t**4*mp.expm1(x/t)) for w, t in weights)
    nodes = [0] + [n for n in (1, 4, 12, 30, 70) if n < cutoff] + [cutoff]
    integrals = [mp.quad(lambda x: x**j*spectrum(x), nodes) for j in range(6)]
    rms = mp.sqrt(integrals[2]/integrals[0])
    return [v/integrals[0]/rms**j for j, v in enumerate(integrals)]


def band_example():
    # A finite demonstration of two steps of the infinite construction.
    # x = h*nu/(k_B*T_rms). All nodes use the same fixed reference scale.
    raw = [mp.mpf(v)/10 for v in (3, 5, 7, 10, 13, 18)]
    scale = mp.sqrt(mp.fsum(t*t for t in raw)/len(raw))
    ts = [t/scale for t in raw]
    bands = [(1,3), (5,9)]
    def band(t, lo, hi):
        return mp.quad(lambda u: u**3/mp.expm1(u), [lo/t, hi/t])/(6*mp.zeta(4))
    def row(j):
        return [q(j)*t**j for t in ts]
    mat = mp.matrix([row(0), row(2)] +
                    [[band(t,*pair) for t in ts] for pair in bands] +
                    [row(1), row(3)])
    w0 = mp.matrix([mp.mpf(1)/len(ts) for t in ts])
    initial = mat*w0
    target = initial.copy()
    for i in (4,5):
        target[i] = mp.nint(initial[i]*10000)/10000
    w1 = mp.lu_solve(mat,target)
    final = mat*w1
    assert min(w1)>0 and mp.norm(final-target,mp.inf) < mp.mpf("1e-55")
    print("Scaled temperatures", [mp.nstr(t,12) for t in ts])
    print("Reweighted fractions", [mp.nstr(w,12) for w in w1])
    print("Maximum relative change",mp.nstr(max(abs(v/u-1) for u,v in zip(w0,w1)),9))
    for i,name in enumerate(("mass", "second", "band 1", "band 2", "Q_1", "Q_3")):
        print(name,mp.nstr(initial[i],16),mp.nstr(final[i],16))
    print("Max residual of frozen readings",mp.nstr(max(abs(initial[i]-final[i]) for i in range(4)),6))
    # Independent quadrature in x rather than u = x/t.
    for i,(lo,hi) in enumerate(bands):
        def energy(x):
            return mp.fsum(w*x**3/t**4/mp.expm1(x/t) for w,t in zip(w1,ts))
        via_x = mp.quad(energy,[lo,hi])/(6*mp.zeta(4))
        assert abs(via_x-initial[2+i]) < mp.mpf("1e-50")




    # A seventh, much hotter component. Keep the total, second moment
    # and both bands fixed by adjusting four of the six original weights.
    frozen = mat[:4,:]
    active = [0,1,3,5]
    square = mp.matrix([[frozen[i,j] for j in active] for i in range(4)])
    print("Determinant of the four response columns",mp.nstr(mp.det(square),12))
    R, eta = mp.mpf(100), mp.mpf("0.000001")
    col = mp.matrix([1,R**2] + [band(R,*pair) for pair in bands])
    adjust = mp.lu_solve(square,-eta*col)
    new = w0.copy()
    for i,k in enumerate(active):
        new[k] += adjust[i]
    assert min(new) > 0
    print("Six adjusted weights", [mp.nstr(w,14) for w in new])
    err = mp.norm(frozen*new+eta*col-initial[:4,:],mp.inf)
    assert err < mp.mpf("1e-55")
    print("Residual after adding hot source",mp.nstr(err,9))
    for j in (1,3,4,5):
        before = mp.fdot(row(j),w0)
        after = mp.fdot(row(j),new)+eta*R**j*q(j)
        print(f"Q_{j} before {mp.nstr(before,15)} after {mp.nstr(after,15)} factor {mp.nstr(after/before,12)}")
    for i,(lo,hi) in enumerate(bands):
        def new_energy(x):
            terms = [w*x**3/t**4/mp.expm1(x/t) for w,t in zip(new,ts)]
            return mp.fsum(terms)+eta*x**3/R**4/mp.expm1(x/R)
        new_band = mp.quad(new_energy,[lo,hi])/(6*mp.zeta(4))
        assert abs(new_band-initial[2+i]) < mp.mpf("1e-50")


def certify_hot_example():
    """Bound the exact band-preserving example with interval arithmetic.

    Expand the energy above z into positive exponential integrals. Successive
    terms have ratio <= exp(-z), so a geometric series bounds the remainder.
    Cramer's rule gives enclosures for the four changes of bolometric weight.
    """
    from itertools import permutations
    iv = mp.iv
    iv.dps = 38

    def tail(z):
        def term(n):
            r = iv.mpf(1)/n
            return iv.exp(-n*z)*r*(z**3 + 3*z**2*r + 6*z*r**2 + 6*r**3)
        partial = sum(term(n) for n in range(1,101))
        bound = term(101)/(1-iv.exp(-z))
        return 15*(partial+iv.mpf([0,1])*bound)/iv.pi**4

    def response(t):
        return [iv.mpf(1),t**2,tail(1/t)-tail(3/t),tail(5/t)-tail(9/t)]

    def det(cols):
        total = iv.mpf(0)
        for p in permutations(range(4)):
            inversions = sum(p[i] > p[j] for i in range(4) for j in range(i+1,4))
            term = iv.mpf((-1)**inversions)
            for j,i in enumerate(p):
                term *= cols[j][i]
            total += term
        return total

    raw = (3,5,7,10,13,18)
    ts = [n/iv.sqrt(iv.mpf(sum(x*x for x in raw))/6) for n in raw]
    active = [0,1,3,5]
    cols = [response(ts[k]) for k in active]
    denom = det(cols)
    assert iv.mpf("0.04585") < denom and denom < iv.mpf("0.04586")
    R, eta = iv.mpf(100), iv.mpf(1)/1000000
    rhs = [-eta*x for x in response(R)]
    old = [iv.mpf(1)/6]*6
    new = old.copy()
    for j,k in enumerate(active):
        changed = cols.copy()
        changed[j] = rhs
        new[k] += det(changed)/denom
    assert all(v > iv.mpf("0.15") for v in new)
    for j,lo,hi in [(4,"52.90","52.92"), (5,"3396","3397")]:
        before = sum(w*t**j for w,t in zip(old,ts))
        after = sum(w*t**j for w,t in zip(new,ts))+eta*R**j
        factor = after/before
        assert iv.mpf(lo) < factor and factor < iv.mpf(hi)
        print(f"Interval check for Q_{j} factor: {lo} < ratio < {hi}")



def main():
    certify_parameters()
    weights = witness()
    for w,t in weights:
        print("energy fraction",mp.nstr(w,18),"scaled T",mp.nstr(t,18))
    moments = [q(j)*mp.fsum(w*t**j for w,t in weights) for j in range(6)]
    by_integral = check(weights)
    tol = mp.mpf("1e-45")
    assert abs(q(4)-mp.mpf(441)/200) < tol
    assert abs(moments[1]-mp.mpf(4)/5) < tol
    assert abs(moments[3]-2) < tol
    for j,(calc,obs) in enumerate(zip(moments,by_integral)):
        err = abs(calc-obs)/abs(calc)
        assert err < tol
        print(f"Q_{j} = {mp.nstr(calc,20)}    relative error {mp.nstr(err,3)}")
    D = moments[4]/q(4)-1
    bound = mp.sqrt(1+D)+mp.sqrt(D)
    ratio = weights[1][1]/weights[0][1]
    assert 1 < bound <= ratio
    print("D =",mp.nstr(D,15),"minimum ratio =",mp.nstr(bound,15),
          "actual ratio =",mp.nstr(ratio,15))
    narrow = check(weights,12)
    print("Truncated at x = 12, with RMS recomputed, Q_4 =",mp.nstr(narrow[4],14))
    # Exact equality example for the unconditional temperature bound.
    y1, y2 = F(1), F(4)
    m1, m2 = (4*y1+y2)/5, (4*y1*y1+y2*y2)/5
    assert F(441,200)*m2/m1**2 == F(441,128)
    assert m2/m1**2-1 == F(9,16)
    print("Equality example passed.")


if __name__ == "__main__":
    main()
    band_example()
    certify_hot_example()



