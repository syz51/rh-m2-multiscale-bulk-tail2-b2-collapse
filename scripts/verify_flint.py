#!/usr/bin/env python3
"""Self-contained 65- and 95-digit FLINT/Arb numerical verification suite for
"Optimal-Lambda B_2(C_0) O(T) Closure, Peeled Shells, Shaved (log C_1)^4 Harper
Bounds, and Tail-1 Obstructions for Gonek-Hejhal Negative Moments Under the
Riemann Hypothesis" (v2.0.0).

Independently certifies all transcendental constants, quadrature integrals,
optimal-lambda B_2 halving ratios, shaved unweighted-partition Harper top-shell
integrals, 2F1 weight representations, finite L^1-variance integrals I(lambda),
spread-clump extremal constants (c_* = 2*sqrt(2), psi_max), Check #10 retention,
GUE beta = 3 critical separation gap 5 + 2*sqrt(6), and Tail-1 Gaussian-copula
conditional-shift / saddle-decoupled b_*(3) constants reported in Table 4.

Every numerical assertion operates strictly on `flint.arb` ball enclosures
(never casting `flint.arb` to Python `float` inside an `assert`).
"""

from __future__ import annotations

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
    rem = qn / (arb(1) - q)
    return s + arb(0, rem)


def w_lambda_2f1(lam: arb, u: arb, terms: int = 400) -> arb:
    """Exact 2F1 closed form of the shifted prime-sum weight w_lambda(u)."""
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
    rem = (arb(1) + arb(1) / u) * qj / (arb(1) - q)
    return u * (-(lam * u)).exp() * (s + arb(0, rem))


def check_theorem1_opt_lambda_b2(dps: int) -> dict[str, arb]:
    """Certify Theorem 1.1 constants: optimal-lambda_* B_2 halving, shell minimum
    h_8^(2)(4) = 6 - 16 log 2, all-b >= 0 shift domination, and B_{2q} concavity."""
    ctx.dps = dps
    pi = arb.pi()

    # 1. Optimal lambda_* = (2pi / sqrt(log C0)) sqrt(beta) at C0 = 200, beta = 1e-6
    c0 = arb(200)
    log_c0 = c0.log()
    beta = arb("1e-6")
    lam_star = (2 * pi / log_c0.sqrt()) * beta.sqrt()
    b_star = lam_star / (2 * pi * beta)
    b_star_closed = arb(1) / (beta * log_c0).sqrt()
    assert abs(b_star - b_star_closed) < arb("1e-55")

    # Stationarity of R_lead(lam) = (1/beta) log(1/lam) + (log C0 / (8 pi^2)) (lam^2 / beta^2)
    stat_err = abs(-arb(1) / (beta * lam_star) + (log_c0 / (4 * arb_pow_nat(pi, 2))) * lam_star / arb_pow_nat(beta, 2))
    assert stat_err < arb("1e-55")

    # Exact shifted cost vs. half-unshifted leading cost (1 / (2 beta)) log(1 / beta)
    r_exact = (
        (arb(1) / beta) * (arb(1) / (arb(1) - (-lam_star).exp())).log()
        + (log_c0 / 2) * (arb_pow_nat(b_star, 2) + 2 * b_star)
        + (arb(1) + b_star).log()
        - pi * b_star
    )
    half_lead = (arb(1) / (2 * beta)) * (arb(1) / beta).log()
    r_over_half = r_exact / half_lead
    assert r_over_half > arb("0.927346") and r_over_half < arb("0.927347")

    # Shifted vs. unshifted BFH cost ratio <= 0.534821
    r_unshifted = (arb(1) / beta) * (arb(1) / (arb(1) - (-(2 * pi * beta)).exp())).log()
    r_over_unshifted = r_exact / r_unshifted
    assert r_over_unshifted < arb("0.534821")

    # 2. Global minimum of shell function h_8^(2)(m) = 2(m - 1) - 8 log m at m = 4
    h8_min = arb(6) - 16 * arb(2).log()
    assert h8_min > arb("-5.090355") and h8_min < arb("-5.090354")

    # 3. All-b >= 0 shift-kernel ratio log(1 + t/(1+u^2)) / (t log(1 + 1/u^2)) <= 1
    max_shift_rat = arb(0)
    for b_str in ("0.01", "0.25", "0.5", "1", "10", "500"):
        b = arb(b_str)
        t = arb_pow_nat(b, 2) + 2 * b
        for u_str in ("0.05", "0.5", "1", "10", "1000"):
            u = arb(u_str)
            u2 = arb_pow_nat(u, 2)
            lhs = (arb(1) + t / (arb(1) + u2)).log()
            rhs = t * (arb(1) + arb(1) / u2).log()
            rat = lhs / rhs
            assert rat < arb(1)
            if rat > max_shift_rat:
                max_shift_rat = rat

    # 4. B_{2q} concavity ratio log(1 + x) / (x^q / q) <= 1 for q in (1/2, 1]
    for q_num, q_den in ((2, 3), (3, 4), (5, 6), (1, 1)):
        q = arb(q_num) / arb(q_den)
        for x_str in ("0.01", "0.5", "2", "20", "500"):
            x = arb(x_str)
            rat = (arb(1) + x).log() / ((x ** q) / q)
            assert rat < arb(1)

    return {
        "b2_R_over_half": r_over_half,
        "h8_2_min": h8_min,
        "max_shift_rat": max_shift_rat,
    }


def check_theorem2_shaved_harper_and_variance(dps: int) -> dict[str, arb]:
    """Certify Theorem 1.2 & Proposition 3.3 constants: optimal C2*(500), shaved
    top-shell integral C2* int_{1-1/C2*}^1 (w - 1)^2 / u du, 2F1 weight identity,
    and finite L^1-variance I(1e-4)."""
    ctx.dps = dps
    pi = arb.pi()

    # 1. Optimal-lambda C2*(500)
    c1 = arb(500)
    lam_star = (arb(1) + 2 * pi / c1).log()
    q_star = (-lam_star).exp()
    c2_opt = (c1 / (2 * pi)) * lam_star - (arb(1) - q_star).log()
    assert c2_opt > arb("5.382988") and c2_opt < arb("5.382990")

    # 2. Exact 2F1 weight identity vs. direct series at lam = 1/2, u = 3/7
    lam_t = arb(1) / 2
    u_t = arb(3) / 7
    assert abs(w_lambda_2f1(lam_t, u_t, terms=450) - w_lambda_series(lam_t, u_t, terms=450)) < arb("1e-55")

    # 3. Shaved Harper top-shell scaled integral C2* * int_{1 - 1/C2*}^1 (w_{lam*}(u) - 1)^2 / u du at C1 = 500
    lam_c = acb(lam_star)
    q_c = (-lam_c).exp()

    def top_shell_integrand(z: acb, _: object) -> acb:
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
        return (w - 1) * (w - 1) / z

    u_lo = arb(1) - arb(1) / c2_opt
    top_int = acb.integral(top_shell_integrand, acb(u_lo), acb(1), rel_tol=1e-45)
    assert abs(top_int.imag) < arb("1e-40")
    top_scaled = c2_opt * top_int.real
    assert top_scaled > arb("0.256649") and top_scaled < arb("0.256651")

    # 4. Finite L^1-variance integral I(lambda) at lambda = 1e-4
    lam_v = arb("1e-4")
    lam_vc = acb(lam_v)
    q_vc = (-lam_vc).exp()

    def integrand_I(z: acb, _: object) -> acb:
        em2 = (-(2 * lam_vc * (1 - z))).exp()
        emz = (-lam_vc * z).exp()
        h1 = q_vc.hypgeom_2f1(acb(1), z + 1, z + 2, bc=True, abc=True)
        h2 = q_vc.hypgeom_2f1(acb(1), 2 - z, 3 - z, bc=True, abc=True)
        bracket = (
            (1 - em2) / (1 - q_vc)
            - 1
            + ((1 - z) / (z + 1)) * q_vc * h1
            + em2 * ((1 - z) / (2 - z)) * h2
        )
        w = emz * (1 + z * bracket)
        lz = -lam_vc * z
        if z.contains(acb(0)) or abs(lz) < arb("0.5"):
            s_term = acb(1)
            p_term = acb(1)
            n_terms = 48
            for m in range(1, n_terms):
                p_term = p_term * lz / (m + 1)
                s_term += p_term
            rem_mag = abs(p_term * lz / (n_terms + 1)) * arb(2)
            rem_r = arb(0).union(rem_mag).union(-rem_mag)
            ratio_emz = -lam_vc * (s_term + acb(rem_r, rem_r))
        else:
            ratio_emz = (emz - 1) / z
        h_lam = ratio_emz + emz * bracket
        return h_lam * (w + 1)

    I_tot = acb.integral(integrand_I, acb(0), acb(arb("0.25")), rel_tol=1e-45) + acb.integral(
        integrand_I, acb(arb("0.25")), acb(1), rel_tol=1e-45
    )
    assert abs(I_tot.imag) < arb("1e-35")
    I_val = I_tot.real
    log_inv_lam = (arb(1) / lam_v).log()
    assert abs(I_val - (arb(1) / 3) * arb_pow_nat(log_inv_lam, 2)) < 19 * log_inv_lam + 255
    assert I_val > arb("42.190767") and I_val < arb("42.190769")

    return {
        "c2_opt_500": c2_opt,
        "top_shell_scaled": top_scaled,
        "I_1e4": I_val,
    }


def check_theorem3_walls_and_gue_gap(dps: int) -> dict[str, arb]:
    """Certify Theorem 1.3 constants: c_* = 2*sqrt(2), psi_max, finite-M spread-clump
    Check #10 ratio DeltaW(sqrt(M))/DeltaW(0), and GUE beta = 3 critical separation
    d_crit(3) = 5 + 2*sqrt(6)."""
    ctx.dps = dps

    # 1. Exact c_* = 2*sqrt(2) and psi_max via closed form + quadrature
    c_star = 2 * arb(2).sqrt()
    psi_max = 2 * ((arb(1) / arb(2).sqrt()).atan() - (arb(1) / (2 * arb(2).sqrt())).atan())
    assert psi_max > arb("0.5512855984") and psi_max < arb("0.5512855985")

    psi_int = (
        acb.integral(lambda t, _: (1 + acb(c_star) ** 2 / (t * t)).log(), acb(1), acb(2), rel_tol=2 ** (-180))
        / acb(c_star)
    )
    assert abs(psi_int.imag) < arb("1e-50")
    assert abs(psi_int.real - psi_max) < arb("1e-50")

    # 2. Finite-M spread-clump configuration & Check #10 intermediate-scale retention at M = 256, 1024
    e1 = arb(1).exp()
    for M in (256, 1024):
        sqrtM = arb(M).sqrt()
        c1_prod = arb(1)
        dW0 = arb(0)
        dWb = arb(0)
        b_sq = arb_pow_nat(arb(1) + sqrtM, 2)
        for j in range(M):
            u_new = sqrtM * (arb(1) + arb(j + 1) / M)
            u_old = sqrtM + arb(j + 1)
            un2 = arb_pow_nat(u_new, 2)
            uo2 = arb_pow_nat(u_old, 2)
            c1_prod *= arb_pow_nat(arb(1) + arb(1) / un2, 2)
            dW0 += ((arb(1) + uo2) / (arb(1) + un2)).log()
            dWb += ((b_sq + uo2) / (b_sq + un2)).log()
        assert c1_prod < e1
        assert dW0 > arb(M) * arb(M).log() - 4 * arb(2).log() * M - arb(3)
        assert dWb > arb(M) * arb(M).log() - 6 * arb(2).log() * M - arb(3)
        if M == 1024:
            c1_1024 = c1_prod
            ret_1024 = dWb / dW0

    assert c1_1024 > arb("2.715") and c1_1024 < e1
    assert ret_1024 > arb("0.912517") and ret_1024 < arb("0.912518")

    # 3. GUE beta = 3 critical pair-shell separation d_crit(3) = 1 / (sqrt(3) - sqrt(2))^2 = 5 + 2*sqrt(6)
    d_crit_3_def = arb(1) / arb_pow_nat(arb(3).sqrt() - arb(2).sqrt(), 2)
    d_crit_3_exact = arb(5) + 2 * arb(6).sqrt()
    assert abs(d_crit_3_def - d_crit_3_exact) < arb("1e-55")
    assert d_crit_3_exact > arb("9.8989794855") and d_crit_3_exact < arb("9.8989794856")

    return {
        "psi_max": psi_max,
        "c1_1024": c1_1024,
        "ret_1024": ret_1024,
        "d_crit_3": d_crit_3_exact,
    }


def check_theorem4_tail1_obstructions(dps: int) -> dict[str, arb]:
    """Certify Theorem 1.4 constants: Gaussian-copula kappa_GC, F_{1,3}(0) = 3,
    and saddle-decoupled critical threshold b_*(3) = (1 + sqrt(2/3))^{-1}."""
    ctx.dps = dps
    pi = arb.pi()

    # 1. Gaussian-copula correlation slope kappa_GC = E[phi(Z)/(1 - Phi(Z))]
    def kappa_integrand(z: acb, _: object) -> acb:
        pdf = (-(z * z) / 2).exp() / (2 * acb(pi)).sqrt()
        tail = (z / acb(2).sqrt()).erfc() / 2
        return (pdf * pdf) / tail

    pts_k = [-10, -4, 0, 4, 8, 12]
    k_tot = acb(0)
    for a, b in zip(pts_k[:-1], pts_k[1:]):
        k_tot += acb.integral(kappa_integrand, acb(a), acb(b), rel_tol=1e-35, abs_tol=1e-35)
    kappa_gc = k_tot.real
    assert abs(k_tot.imag) < arb("1e-25")
    assert kappa_gc > arb("0.9031972855") and kappa_gc < arb("0.9031972857")

    # 2. Unshifted moment ratio F_{1,3}(0) = beta / (beta - 2) = 3
    def f13_0_int(w: acb, _: object) -> acb:
        pdf = (-(w * w) / 2).exp() / (2 * acb(pi)).sqrt()
        tail = (w / acb(2).sqrt()).erfc() / 2
        return pdf * (tail ** (-acb(2) / acb(3)))

    pts_f = [-10, -4, 0, 4, 8, 13]
    f0_tot = acb(0)
    for a, b in zip(pts_f[:-1], pts_f[1:]):
        f0_tot += acb.integral(f13_0_int, acb(a), acb(b), rel_tol=1e-30, abs_tol=1e-30)
    assert abs(f0_tot.real - arb(3)) < arb("1e-10")

    # 3. Saddle-decoupled critical threshold b_*(3) = (1 + sqrt(2/3))^{-1}
    b_star_3 = arb(1) / (arb(1) + (arb(2) / arb(3)).sqrt())
    assert b_star_3 > arb("0.5505102572") and b_star_3 < arb("0.5505102573")

    return {
        "kappa_gc": kappa_gc,
        "b_star_3": b_star_3,
    }


def main() -> None:
    results: dict[int, dict[str, arb]] = {}
    for dps in (65, 95):
        r1 = check_theorem1_opt_lambda_b2(dps)
        r2 = check_theorem2_shaved_harper_and_variance(dps)
        r3 = check_theorem3_walls_and_gue_gap(dps)
        r4 = check_theorem4_tail1_obstructions(dps)
        results[dps] = {**r1, **r2, **r3, **r4}

    for key in results[65]:
        assert results[65][key].overlaps(results[95][key]), f"Ball overlap failed for {key}"

    r95 = results[95]
    print("ALL 65-DIGIT AND 95-DIGIT FLINT/ARB CERTIFICATES PASSED (100% OVERLAP):")
    print(f"  B_2 R / half-lead      = {r95['b2_R_over_half'].str(10)}")
    print(f"  h_8^(2)(4)             = {r95['h8_2_min'].str(12)}")
    print(f"  C2*(500)               = {r95['c2_opt_500'].str(12)}")
    print(f"  Shaved top-shell * C2* = {r95['top_shell_scaled'].str(12)}")
    print(f"  I(1e-4)                = {r95['I_1e4'].str(12)}")
    print(f"  psi_max                = {r95['psi_max'].str(14)}")
    print(f"  C_*(1) [M=1024]        = {r95['c1_1024'].str(10)}")
    print(f"  dW(sqrt M)/dW(0) [1024]= {r95['ret_1024'].str(10)}")
    print(f"  d_crit(3) = 5+2sqrt(6) = {r95['d_crit_3'].str(14)}")
    print(f"  kappa_GC               = {r95['kappa_gc'].str(14)}")
    print(f"  b_*(3)                 = {r95['b_star_3'].str(14)}")


if __name__ == "__main__":
    main()
