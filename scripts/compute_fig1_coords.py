"""Strictly isolated 35-digit mpmath Figure 1 coordinate generator for
Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones,
and Ptolemy-Casey-Pappus-Fuss Circle Geometry.

Outputs verbatim TikZ/pgfplots coordinate lists for:
  Panel A: Pappus arbelos chain normalized radius r_n/R and altitude y_n/R vs n in [0, 10]
           for aspect ratios a/b in {1, 2}.
  Panel B: Bicentric closure curves r/R vs eccentricity d/R in [0, 1.00] for
           Euler (n=3), Fuss (n=4), Fuss (n=6), and Steiner porism (n=6).
"""
from __future__ import annotations

import mpmath as mp

mp.mp.dps = 35


def fmt_zero_clean(val: mp.mpf, digits: int = 6) -> str:
    if abs(val) < mp.mpf("1e-25"):
        return "0.0"
    return mp.nstr(val, digits)


def pappus_r_over_R(a: mp.mpf, b: mp.mpf, n: mp.mpf) -> mp.mpf:
    # Outer radius R = (a + b) / 2, r_n = a*b*(a+b) / (2*(a^2 + a*b + b^2*n^2))
    # => r_n / R = a*b / (a^2 + a*b + b^2*n^2)
    return (a * b) / (a**2 + a * b + b**2 * n**2)


def fuss_n3_ratio(rho: mp.mpf) -> mp.mpf:
    # d^2 = R^2 - 2*R*r => r/R = (1 - rho^2) / 2
    return (1 - rho**2) / 2


def fuss_n4_ratio(rho: mp.mpf) -> mp.mpf:
    # (R^2 - d^2)^2 = 2*r^2*(R^2 + d^2) => r/R = (1 - rho^2) / sqrt(2*(1 + rho^2))
    return (1 - rho**2) / mp.sqrt(2 * (1 + rho**2))


def fuss_n6_ratio(rho: mp.mpf) -> mp.mpf:
    # 16*rho^2*x^2 + 4*(1+rho^2)*(1-rho^2)^2*x - 3*(1-rho^2)^4 = 0, x = (r/R)^2
    t = 1 - rho**2
    if rho == 0:
        return mp.sqrt(3) / 2
    A = 16 * rho**2
    B = 4 * (1 + rho**2) * t**2
    C = -3 * t**4
    x = (-B + mp.sqrt(B**2 - 4 * A * C)) / (2 * A)
    return mp.sqrt(x)


def steiner_n6_ratio(rho: mp.mpf) -> mp.mpf:
    # 3*(1 + s^2 - rho^2) = 10*s => 3*s^2 - 10*s + 3*(1 - rho^2) = 0 (inner radius s = r/R < 1 - rho)
    return (10 - mp.sqrt(100 - 36 * (1 - rho**2))) / 6


def main() -> None:
    print("=== PANEL A: PAPPUS ARBELOS CHAIN r_n/R AND y_n/R vs n (a/b = 1, 2) ===")
    ns = [mp.mpf(k) / 2 for k in range(21)]  # 0.0, 0.5, ..., 10.0
    for label, a, b in [("ratio1", mp.mpf(1), mp.mpf(1)), ("ratio2", mp.mpf(2), mp.mpf(1))]:
        r_pts = " ".join(f"({fmt_zero_clean(nv)},{fmt_zero_clean(pappus_r_over_R(a, b, nv))})" for nv in ns)
        y_pts = " ".join(f"({fmt_zero_clean(nv)},{fmt_zero_clean(2 * nv * pappus_r_over_R(a, b, nv))})" for nv in ns)
        print(f"% Pappus_r_{label}:")
        print(r_pts)
        print(f"% Pappus_y_{label}:")
        print(y_pts)
        n_star = mp.sqrt(a * (a + b)) / b
        y_max = 2 * n_star * pappus_r_over_R(a, b, n_star)
        print(f"% Peak {label}: n* = {mp.nstr(n_star, 8)}, y_max/R = {mp.nstr(y_max, 8)}")

    print("\n=== PANEL B: BICENTRIC CLOSURE & STEINER PORISM r/R vs d/R ===")
    rhos = [mp.mpf(k) / 25 for k in range(26)]  # 0.00, 0.04, ..., 1.00
    for name, fn in [
        ("Fuss_n3_Euler", fuss_n3_ratio),
        ("Fuss_n4_Quad", fuss_n4_ratio),
        ("Fuss_n6_Hex", fuss_n6_ratio),
        ("Steiner_n6_Porism", steiner_n6_ratio),
    ]:
        pts = " ".join(f"({fmt_zero_clean(rv)},{fmt_zero_clean(fn(rv))})" for rv in rhos)
        print(f"% {name}:")
        print(pts)


if __name__ == "__main__":
    main()
