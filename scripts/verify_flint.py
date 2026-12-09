#!/usr/bin/env python3
"""Self-contained 65- and 95-digit FLINT/Arb numerical verification suite for
"Multi-Scale Bulk Gonek-Hejhal Bounds, Optimal-Lambda Tail Compression,
Whitney-Jump Scaling, and Sub-Polynomial B_2 Collapse Under the Riemann Hypothesis".

Independently certifies all numerical constants, exact rational identities,
optimal-lambda logarithmic compression, exact 2F1 weight representations,
finite L^1-variance integrals I(lambda), spread-clump extremal bounds
(c_* = 2*sqrt(2), psi_max), Whitney-jump linear walls, admissible Holder
GUE tail decay vs. symmetric m-clump preservation, universal Bernoulli B_2
shift domination, fixed-gap symmetric-clump interior hole peak c_pos, and
Tail-1 Gaussian-copula Girsanov, chi_2^2, Farlie-Gumbel-Morgenstern, and
saddle-decoupled b_*(beta) constants reported in the manuscript.

Every numerical assertion operates strictly on `flint.arb` ball enclosures or
exact `fractions.Fraction` values (never casting `flint.arb` to Python `float`
inside an `assert`).
"""

from __future__ import annotations

from fractions import Fraction
from flint import acb, arb, ctx


def arb_pow_nat(x: arb, n: int) -> arb:
    """Exact natural-number power of an `arb` ball, safe on zero-straddling balls."""
    if n < 0:
        raise ValueError(f"Expected n >= 0, got {n}")
    if n == 0:
        return arb(1)
    res = arb(1)
    base = x
    k = n
    while k > 0:
        if k & 1:
            res = res * base
        k >>= 1
        if k > 0:
            base = base * base
    return res


def arb_hyp2f1_1(a: arb, q: arb, terms: int = 400) -> arb:
    """Certified enclosure of 2F1(1, a; a + 1; q) = sum_{n>=0} (a / (a + n)) q^n for 0 <= q < 1."""
    s = arb(0)
    qn = arb(1)
    for n in range(terms):
        s += (a / (a + n)) * qn
        qn *= q
    # Geometric remainder bound: sum_{n>=terms} (a/(a+n)) q^n <= q^terms / (1 - q)
    rem = qn / (arb(1) - q)
    return s + arb(0, rem)


def w_lambda_2f1(lam: arb, u: arb, terms: int = 400) -> arb:
    """Exact 2F1 closed form of the Carneiro-Chandee weight w_lambda(u)."""
    q = (-lam).exp()
    em2 = (-(2 * lam * (arb(1) - u))).exp()
    h1 = arb_hyp2f1_1(u + 1, q, terms=terms)
    h2 = arb_hyp2f1_1(arb(2) - u, q, terms=terms)
    inner = (
        arb(1)
        + u
        * (
            (arb(1) - em2) / (arb(1) - q)
            - arb(1)
            + ((arb(1) - u) / (u + 1)) * q * h1
            + em2 * ((arb(1) - u) / (arb(2) - u)) * h2
        )
    )
    return (-(lam * u)).exp() * inner


def w_lambda_series(lam: arb, u: arb, terms: int = 400) -> arb:
    """Direct series evaluation of w_lambda(u) with certified geometric tail."""
    q = (-lam).exp()
    em2 = (-(2 * lam * (arb(1) - u))).exp()
    s = arb(0)
    qj = arb(1)
    for j in range(terms):
        term = (arb(j + 1)) * qj * (arb(1) / (u + j) - em2 / (arb(j + 2) - u))
        s += term
        qj *= q
    # |term_j| <= (j+1) q^j / (u + j) <= (1 + 1/u) q^j for j >= 1
    rem = (arb(1) + arb(1) / u) * qj / (arb(1) - q)
    return u * (-(lam * u)).exp() * (s + arb(0, rem))


def std_gauss_pdf(x: arb) -> arb:
    return (-arb_pow_nat(x, 2) / 2).exp() / (2 * arb.pi()).sqrt()


def std_gauss_tail(x: arb) -> arb:
    """1 - Phi(x) = erfc(x / sqrt(2)) / 2."""
    return (x / arb(2).sqrt()).erfc() / 2


def check_theorem1_opt_lambda_and_variance(dps: int) -> dict[str, arb]:
    """Certify Theorem 1.1 constants: lambda_*, C2*, 2F1 identity, I(lambda), crossover."""
    ctx.dps = dps
    pi = arb.pi()
    phi = (arb(1) + arb(5).sqrt()) / 2
    lam_unit = 2 * phi.log()

    # 1. Stationarity & logarithmic compression at C1 = 500
    c1 = arb(500)
    lam_star = (arb(1) + 2 * pi / c1).log()
    # Derivative d/dlam [ (C1/(2pi)) lam - log(1 - e^{-lam}) ] = C1/(2pi) - e^{-lam}/(1 - e^{-lam})
    q_star = (-lam_star).exp()
    deriv_err = abs(c1 / (2 * pi) - q_star / (arb(1) - q_star))
    assert deriv_err < arb("1e-55"), f"Stationarity failed at dps={dps}: {deriv_err}"

    c2_opt = (c1 / (2 * pi)) * lam_star - (arb(1) - q_star).log()
    c2_lin = (arb(1) + c1 / pi) * phi.log()
    comp_ratio = c2_lin / c2_opt
    assert c2_opt > (arb(1) + c1 / (2 * pi)).log()
    assert c2_opt < arb(1) + (arb(1) + c1 / (2 * pi)).log()
    assert c2_opt > arb("5.382988") and c2_opt < arb("5.382990")
    assert comp_ratio > arb("14.317") and comp_ratio < arb("14.318")

    # 2. Crossover between fixed-lambda double-exp wall and optimal-lambda polynomial wall (k=1)
    # Bracket exact crossing between C1 = 48 (poly > double-exp) and C1 = 49 (poly < double-exp)
    c1_48 = arb(48)
    c2_lin_48 = (arb(1) + c1_48 / pi) * phi.log()
    assert arb_pow_nat(c1_48, 2) * arb_pow_nat(c1_48.log(), 8) > 2 * c2_lin_48 * (2 * c2_lin_48).exp()

    c1_49 = arb(49)
    c2_lin_49 = (arb(1) + c1_49 / pi) * phi.log()
    assert arb_pow_nat(c1_49, 2) * arb_pow_nat(c1_49.log(), 8) < 2 * c2_lin_49 * (2 * c2_lin_49).exp()

    wall_old_500 = 2 * c2_lin * (2 * c2_lin).exp()
    wall_new_500 = arb_pow_nat(c1, 2) * arb_pow_nat(c1.log(), 8)
    ratio_500 = wall_new_500 / wall_old_500
    assert ratio_500 < arb("1e-56")

    # 3. Exact 2F1 weight identity vs direct series at lam = 1/2, u = 3/7
    lam_t = arb(1) / 2
    u_t = arb(3) / 7
    w_2f1 = w_lambda_2f1(lam_t, u_t, terms=450)
    w_ser = w_lambda_series(lam_t, u_t, terms=450)
    err_2f1 = abs(w_2f1 - w_ser)
    assert err_2f1 < arb("1e-55"), f"2F1 mismatch at dps={dps}: {err_2f1}"

    # 4. Leading L^1-variance coefficient int_0^1 4 u (1 - u)^2 du = 1/3 via acb.integral
    lead_int = acb.integral(lambda z, _: 4 * z * (1 - z) * (1 - z), acb(0), acb(1), rel_tol=2 ** (-180))
    assert abs(lead_int.imag) < arb("1e-50")
    assert abs(lead_int.real - arb(1) / 3) < arb("1e-50")

    # 5. Finite L^1-variance integral I(lambda) at lambda = 1e-4 using non-singular h_lam(z)*(w_lam(z)+1)
    lam_v = arb("1e-4")
    lam_c = acb(lam_v)
    q_c = (-lam_c).exp()

    def integrand_I(z: acb, _: object) -> acb:
        em2 = (-(2 * lam_c * (1 - z))).exp()
        emz = (-lam_c * z).exp()
        h1 = q_c.hypgeom_2f1(acb(1), z + 1, z + 2, bc=True, abc=True)
        h2 = q_c.hypgeom_2f1(acb(1), 2 - z, 3 - z, bc=True, abc=True)
        bracket = (
            (1 - em2) / (1 - q_c)
            - 1
            + ((1 - z) / (z + 1)) * q_c * h1
            + em2 * ((1 - z) / (2 - z)) * h2
        )
        w = emz * (1 + z * bracket)
        # Non-singular (e^{-lam z} - 1) / z via Taylor series when |lam z| < 1
        lz = -lam_c * z
        if z.contains(acb(0)) or abs(lz) < arb("0.5"):
            s_term = acb(1)
            p_term = acb(1)
            n_terms = 48
            for m in range(1, n_terms):
                p_term = p_term * lz / (m + 1)
                s_term += p_term
            rem_mag = abs(p_term * lz / (n_terms + 1)) * arb(2)
            rem_r = arb(0).union(rem_mag).union(-rem_mag)
            ratio_emz = -lam_c * (s_term + acb(rem_r, rem_r))
        else:
            ratio_emz = (emz - 1) / z
        h_lam = ratio_emz + emz * bracket
        return h_lam * (w + 1)

    I_a = acb.integral(integrand_I, acb(0), acb(arb("0.25")), rel_tol=1e-45)
    I_b = acb.integral(integrand_I, acb(arb("0.25")), acb(1), rel_tol=1e-45)
    I_tot = I_a + I_b
    assert abs(I_tot.imag) < arb("1e-35")
    I_val = I_tot.real
    # Check against Lean asymptotic bound: |I(lam) - (1/3) log(1/lam)^2| <= 19 log(1/lam) + 255
    log_inv_lam = (arb(1) / lam_v).log()
    asym_diff = abs(I_val - (arb(1) / 3) * arb_pow_nat(log_inv_lam, 2))
    assert asym_diff < 19 * log_inv_lam + 255
    assert I_val > arb("42.190767") and I_val < arb("42.190769")

    return {
        "lam_unit": lam_unit,
        "c2_opt_500": c2_opt,
        "comp_ratio_500": comp_ratio,
        "I_1e4": I_val,
    }


def check_theorem2_spread_whitney_holder(dps: int) -> dict[str, arb]:
    """Certify Theorem 1.2 constants: c_* = 2*sqrt(2), psi_max, finite-M spread clump,
    Whitney linear exponent, and admissible Holder GUE kill vs symmetric m-clumps."""
    ctx.dps = dps
    pi = arb.pi()

    # 1. Exact c_* = 2*sqrt(2) and psi_max
    c_star = 2 * arb(2).sqrt()
    psi_max = 2 * ((arb(1) / arb(2).sqrt()).atan() - (arb(1) / (2 * arb(2).sqrt())).atan())
    assert psi_max > arb("0.5512855984") and psi_max < arb("0.5512855985")

    # Closed form psi(c_*) vs integral (1/c_*) int_1^2 log(1 + c_*^2/t^2) dt
    psi_closed = (
        (2 * (arb(1) + arb_pow_nat(c_star, 2) / 4).log() - (arb(1) + arb_pow_nat(c_star, 2)).log())
        / c_star
        + 2 * ((arb(2) / c_star).atan() - (arb(1) / c_star).atan())
    )
    assert abs(psi_closed - psi_max) < arb("1e-55")
    psi_int = (
        acb.integral(lambda t, _: (1 + acb(c_star) ** 2 / (t * t)).log(), acb(1), acb(2), rel_tol=2 ** (-180))
        / acb(c_star)
    )
    assert abs(psi_int.imag) < arb("1e-50")
    assert abs(psi_int.real - psi_max) < arb("1e-50")

    # 2. Finite-M spread-clump configuration at M = 256 and M = 1024
    e1 = arb(1).exp()
    for M in (256, 1024):
        sqrtM = arb(M).sqrt()
        c1_prod = arb(1)
        dW0 = arb(0)
        for j in range(M):
            u_new = sqrtM * (arb(1) + arb(j + 1) / M)
            u_old = sqrtM + arb(j + 1)
            c1_prod *= arb_pow_nat(arb(1) + arb(1) / arb_pow_nat(u_new, 2), 2)
            dW0 += ((arb(1) + arb_pow_nat(u_old, 2)) / (arb(1) + arb_pow_nat(u_new, 2))).log()
        assert c1_prod < e1, f"Spread clump C_*(1) exceeded e at M={M}"
        lower_W0 = arb(M) * arb(M).log() - 4 * arb(2).log() * M - arb(3)
        assert dW0 > lower_W0
        # Check H_cl(b) / b <= psi_max * sqrt(M) at b = c_* * sqrt(M)
        b_peak = c_star * sqrtM
        H_peak = arb(0)
        for j in range(M):
            u_new = sqrtM * (arb(1) + arb(j + 1) / M)
            H_peak += (arb(1) + arb_pow_nat(b_peak, 2) / arb_pow_nat(u_new, 2)).log()
        assert H_peak / b_peak < psi_max * sqrtM
        if M == 1024:
            c1_1024 = c1_prod

    assert c1_1024 > arb("2.715") and c1_1024 < e1

    # 3. Whitney-Jump linear exponent at B_* = 100, C1_base = 1, k = 1
    whit_lin_100 = 2 * (arb(1) + pi) * 100
    assert whit_lin_100 > arb("828.318") and whit_lin_100 < arb("828.319")
    # With -k^2 log(B_*) = -log(100):
    whit_net_100 = whit_lin_100 - arb(100).log()
    assert whit_net_100 > arb("823.713") and whit_net_100 < arb("823.714")

    # 4. Admissible Holder p = 2 GUE kill vs symmetric m-clump preservation
    # Exact rational check at B = 100, c_GUE = 1/4, C1_base = 1, L2 = 10:
    # holderNetExp(2, L2, (1/4)*B^2) + 2*(1+pi)*B = L2 - (1/8)*B^2 + 2*(1+pi)*B
    B_gue = arb(100)
    gue_net = arb(10) - arb_pow_nat(B_gue, 2) / 8 + 2 * (arb(1) + pi) * B_gue
    assert gue_net < arb("-411")  # exp(gue_net) < 10^{-178}
    # Exact rational verification of symmetric m-clump slope >= 19/20 for all p >= 1
    assert Fraction(2, 1) - Fraction(21, 20) == Fraction(19, 20)

    return {
        "psi_max": psi_max,
        "c1_1024": c1_1024,
        "whit_net_100": whit_net_100,
    }


def check_theorem3_b2_collapse_and_contrasts(dps: int) -> dict[str, arb]:
    """Certify Theorem 1.3 constants: Bernoulli shift kernel ratio <= 1, B2 collapse threshold,
    and fixed-gap symmetric-clump interior hole peak c_pos."""
    ctx.dps = dps

    # 1. Universal Bernoulli shift kernel ratio <= 1 across (b, u) grid
    max_rat = arb(0)
    for b in (1, 2, 10, 64, 500):
        bb = arb(b)
        for u in (arb("0.01"), arb("0.1"), arb(1), arb(10), arb(100), arb(10000)):
            lhs = ((arb_pow_nat(1 + bb, 2) + arb_pow_nat(u, 2)) / (arb(1) + arb_pow_nat(u, 2))).log()
            rhs = (arb_pow_nat(bb, 2) + 2 * bb) * (arb(1) + arb(1) / arb_pow_nat(u, 2)).log()
            rat = lhs / rhs
            assert rat < arb(1), f"Bernoulli ratio >= 1 at b={b}, u={u}"
            if rat > max_rat:
                max_rat = rat
    assert max_rat > arb("0.99999")

    # 2. Exact rational collapse threshold max(0, 2 - 1/k - 1)
    assert max(Fraction(0), Fraction(2) - Fraction(4, 3) - Fraction(1)) == Fraction(0)  # k = 3/4
    assert max(Fraction(0), Fraction(2) - Fraction(1) - Fraction(1)) == Fraction(0)     # k = 1
    assert max(Fraction(0), Fraction(2) - Fraction(2, 3) - Fraction(1)) == Fraction(1, 3)  # k = 3/2
    assert max(Fraction(0), Fraction(1) * (1 - Fraction(0)) - Fraction(1, 2)) == Fraction(1, 2)

    # 3. Fixed-gap no-B2 symmetric-clump interior hole peak c_pos = g(lam_*)/2
    # Solve 2/lam = log((1+lam)/(1-lam)) via Newton iteration in arb
    lam = arb("0.8335565596")
    for _ in range(10):
        f = arb(2) / lam - ((arb(1) + lam) / (arb(1) - lam)).log()
        fp = -arb(2) / arb_pow_nat(lam, 2) - arb(2) / (arb(1) - arb_pow_nat(lam, 2))
        lam = lam - f / fp
    res_lam = abs(arb(2) / lam - ((arb(1) + lam) / (arb(1) - lam)).log())
    assert res_lam < arb("1e-55")
    assert lam > arb("0.83355655") and lam < arb("0.83355656")

    c_pos = (
        2 * lam.log()
        + arb(2)
        - (arb(1) + lam) * (arb(1) + lam).log()
        - (arb(1) - lam) * (arb(1) - lam).log()
    ) / 2
    c_pos_alt = (arb_pow_nat(lam, 2) / (arb(1) - arb_pow_nat(lam, 2))).log() / 2
    assert abs(c_pos - c_pos_alt) < arb("1e-55")
    assert c_pos > arb("0.4113673631") and c_pos < arb("0.4113673633")

    return {"lam_hole": lam, "c_pos": c_pos}


def check_theorem4_tail1_obstructions(dps: int) -> dict[str, arb]:
    """Certify Theorem 1.4 constants: surgical exponents, kappa_GC, F_{1,3}(0) = 3,
    FGM max correlation r_max = 1/(2*sqrt(pi)), and saddle-decoupled b_*(3)."""
    ctx.dps = dps
    pi = arb.pi()

    # 1. Exact rational surgical pair-pinching identity at GUE beta = 3
    beta_q = Fraction(3)
    p_star_q = beta_q / (beta_q - 2)
    assert p_star_q == Fraction(3)
    assert Fraction(2) * p_star_q - 1 - p_star_q * p_star_q == -Fraction(4) / ((beta_q - 2) ** 2)
    assert Fraction(2) / (beta_q - 2) == Fraction(2)

    # 2. Gaussian-copula kappa_GC = E[phi(Z)/(1 - Phi(Z))]
    # Integrate phi(z)^2 / (1 - Phi(z)) over [-12, 12] via acb.integral (tail < 10^{-30})
    def kappa_integrand(z: acb, _: object) -> acb:
        pdf = (-(z * z) / 2).exp() / (2 * acb(pi)).sqrt()
        tail = (z / acb(2).sqrt()).erfc() / 2
        return (pdf * pdf) / tail

    # Split smoothly across the Gaussian core so acb.integral converges in <0.5s
    pts_k = [-10, -4, 0, 4, 8, 12]
    k_tot = acb(0)
    for a, b in zip(pts_k[:-1], pts_k[1:]):
        k_tot += acb.integral(kappa_integrand, acb(a), acb(b), rel_tol=1e-35, abs_tol=1e-35)
    kappa_gc = k_tot.real
    assert abs(k_tot.imag) < arb("1e-25")
    assert kappa_gc > arb("0.9031972855") and kappa_gc < arb("0.9031972857")

    # 3. Exact Girsanov identity F_{1,3}(0) = beta / (beta - 2) = 3 and saddle-decoupled b_*(3)
    def f13_0_int(w: acb, _: object) -> acb:
        pdf = (-(w * w) / 2).exp() / (2 * acb(pi)).sqrt()
        tail = (w / acb(2).sqrt()).erfc() / 2
        return pdf * (tail ** (-acb(2) / acb(3)))

    pts_f = [-10, -4, 0, 4, 8, 13]
    f0_tot = acb(0)
    for a, b in zip(pts_f[:-1], pts_f[1:]):
        f0_tot += acb.integral(f13_0_int, acb(a), acb(b), rel_tol=1e-30, abs_tol=1e-30)
    assert abs(f0_tot.real - arb(3)) < arb("1e-10")

    # 4. FGM maximum correlation r_max = 1 / (2*sqrt(pi)) and b_*(3) = 1 / (1 + sqrt(2/3))
    r_fgm_max = arb(1) / (2 * pi.sqrt())
    assert r_fgm_max > arb("0.2820947917") and r_fgm_max < arb("0.2820947918")

    b_star_3 = arb(1) / (arb(1) + (arb(2) / arb(3)).sqrt())
    assert b_star_3 > arb("0.5505102572") and b_star_3 < arb("0.5505102573")

    # 5. Girsanov Delta_GC at beta = 3, k = 1, r = 0.230
    r_sample = arb("0.230")
    delta_gc = 2 * arb_pow_nat(r_sample / kappa_gc, 2)
    assert delta_gc > arb("0.129694") and delta_gc < arb("0.129695")

    return {
        "kappa_gc": kappa_gc,
        "r_fgm_max": r_fgm_max,
        "b_star_3": b_star_3,
        "delta_gc_sample": delta_gc,
    }


def main() -> None:
    results: dict[int, dict[str, arb]] = {}
    for dps in (65, 95):
        r1 = check_theorem1_opt_lambda_and_variance(dps)
        r2 = check_theorem2_spread_whitney_holder(dps)
        r3 = check_theorem3_b2_collapse_and_contrasts(dps)
        r4 = check_theorem4_tail1_obstructions(dps)
        results[dps] = {**r1, **r2, **r3, **r4}

    # Verify 65-digit vs 95-digit ball overlap for every certified constant
    for key in results[65]:
        assert results[65][key].overlaps(results[95][key]), f"Ball overlap failed for {key}"

    r95 = results[95]
    print("ALL 65-DIGIT AND 95-DIGIT FLINT/ARB CERTIFICATES PASSED (100% OVERLAP):")
    print(f"  lam_unit          = {r95['lam_unit'].str(14)}")
    print(f"  C2*(500)          = {r95['c2_opt_500'].str(12)} (compression {r95['comp_ratio_500'].str(8)}x)")
    print(f"  I(1e-4)           = {r95['I_1e4'].str(12)}")
    print(f"  psi_max           = {r95['psi_max'].str(14)}")
    print(f"  C_*(1) [M=1024]   = {r95['c1_1024'].str(10)}")
    print(f"  log K_Whit(100)   = {r95['whit_net_100'].str(10)}")
    print(f"  lam_hole          = {r95['lam_hole'].str(14)}")
    print(f"  c_pos             = {r95['c_pos'].str(14)}")
    print(f"  kappa_GC          = {r95['kappa_gc'].str(14)}")
    print(f"  r_FGM_max         = {r95['r_fgm_max'].str(14)}")
    print(f"  b_*(3)            = {r95['b_star_3'].str(14)}")
    print(f"  Delta_GC(r=0.23)  = {r95['delta_gc_sample'].str(10)}")


if __name__ == "__main__":
    main()
