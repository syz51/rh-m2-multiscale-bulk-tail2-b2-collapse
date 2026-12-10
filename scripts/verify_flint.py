#!/usr/bin/env python3
"""Self-contained 65- and 95-digit FLINT/Arb numerical verification suite for
"Optimal-Lambda B_2(C_0) O(T) Closure, Peeled Shells, Shaved (log C_1)^4 Harper
Bounds, and Sharpness Examples for Gonek-Hejhal Negative Moments Under the
Riemann Hypothesis" (v3.0.0).

Independently certifies the genuine quadrature, transcendental-integral,
hypergeometric-series, and 1024-term spread-clump quantities reported in Table 4
(with elementary arithmetic expressions omitted from the certificate table):
1. Shaved Harper top-shell quadrature C2*(500) * int_{1 - 1/C2*(500)}^1 (w_{lam*}(u) - 1)^2 / u du;
2. Finite L^1-variance quadrature I(1e-4) = int_0^1 (w_{1e-4}(u)^2 - 1) / u du
   (plus 55-digit cross-check of the 2F1 closed form against the direct series);
3. Spread-clump extremal integral psi_max = (1 / (2 sqrt 2)) int_1^2 log(1 + 8/t^2) dt;
4. 1024-term finite spread-clump intermediate-scale retention ratio DeltaW_1024(sqrt 1024) / DeltaW_1024(0).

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


def check_shaved_harper_and_variance_quadrature(dps: int) -> dict[str, arb]:
    """Certify the 2F1 identity and the two hypergeometric quadrature integrals
    (shaved top-shell integral at C1 = 500 and finite L^1-variance I(1e-4))."""
    ctx.dps = dps
    pi = arb.pi()

    # 1. Exact 2F1 weight identity vs. direct series at lam = 1/2, u = 3/7
    lam_t = arb(1) / 2
    u_t = arb(3) / 7
    assert abs(w_lambda_2f1(lam_t, u_t, terms=450) - w_lambda_series(lam_t, u_t, terms=450)) < arb("1e-55")

    # 2. Shaved Harper top-shell scaled integral C2* * int_{1 - 1/C2*}^1 (w_{lam*}(u) - 1)^2 / u du at C1 = 500
    c1 = arb(500)
    lam_star = (arb(1) + 2 * pi / c1).log()
    q_star = (-lam_star).exp()
    c2_opt = (c1 / (2 * pi)) * lam_star - (arb(1) - q_star).log()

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

    # 3. Finite L^1-variance integral I(lambda) at lambda = 1e-4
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
        "top_shell_scaled": top_scaled,
        "I_1e4": I_val,
    }


def check_spread_clump_extremal_and_retention(dps: int) -> dict[str, arb]:
    """Certify the spread-clump extremal integral psi_max = psi(2*sqrt(2)) and
    the 1024-term finite-sum intermediate-scale retention ratio DeltaW_1024(sqrt 1024) / DeltaW_1024(0)."""
    ctx.dps = dps

    # 1. Exact c_* = 2*sqrt(2) and psi_max via closed form + certified quadrature
    c_star = 2 * arb(2).sqrt()
    psi_max = 2 * ((arb(1) / arb(2).sqrt()).atan() - (arb(1) / (2 * arb(2).sqrt())).atan())
    assert psi_max > arb("0.5512855984") and psi_max < arb("0.5512855985")

    psi_int = (
        acb.integral(lambda t, _: (1 + acb(c_star) ** 2 / (t * t)).log(), acb(1), acb(2), rel_tol=2 ** (-180))
        / acb(c_star)
    )
    assert abs(psi_int.imag) < arb("1e-50")
    assert abs(psi_int.real - psi_max) < arb("1e-50")

    # 2. Finite-M spread-clump configuration & intermediate-scale retention at M = 256, 1024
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
            ret_1024 = dWb / dW0

    assert ret_1024 > arb("0.912517") and ret_1024 < arb("0.912518")

    return {
        "psi_max": psi_max,
        "ret_1024": ret_1024,
    }


def main() -> None:
    results: dict[int, dict[str, arb]] = {}
    for dps in (65, 95):
        r1 = check_shaved_harper_and_variance_quadrature(dps)
        r2 = check_spread_clump_extremal_and_retention(dps)
        results[dps] = {**r1, **r2}

    for key in results[65]:
        assert results[65][key].overlaps(results[95][key]), f"Ball overlap failed for {key}"

    r95 = results[95]
    print("ALL 65-DIGIT AND 95-DIGIT FLINT/ARB CERTIFICATES PASSED (100% OVERLAP):")
    print(f"  Shaved top-shell * C2* = {r95['top_shell_scaled'].str(12)}")
    print(f"  I(1e-4)                = {r95['I_1e4'].str(12)}")
    print(f"  psi_max                = {r95['psi_max'].str(14)}")
    print(f"  dW(sqrt M)/dW(0) [1024]= {r95['ret_1024'].str(10)}")


if __name__ == "__main__":
    main()
