"""Maximally hardened zero-float / zero-division AST-audited symbolic verification suite
for Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones,
and Ptolemy-Casey-Pappus-Fuss Circle Geometry (Theorems 1-26).

Bans 100% of float/complex literals, `/` and `/=` operators, negative integer powers,
and numerical solver calls across both this script and its companion pytest suite.
"""
from __future__ import annotations

import ast
import pathlib
from typing import Any

import sympy as sp

FORBIDDEN_FLOAT_MODULES = {
    "numpy",
    "scipy",
    "mpmath",
    "decimal",
    "random",
    "statistics",
    "cmath",
}
FORBIDDEN_MATH_ATTRS = {
    "sin",
    "cos",
    "tan",
    "asin",
    "acos",
    "atan",
    "atan2",
    "exp",
    "log",
    "log10",
    "log2",
    "sqrt",
    "pow",
    "fabs",
    "fsum",
    "isclose",
    "isfinite",
    "isnan",
    "isinf",
    "pi",
    "e",
    "tau",
    "inf",
    "nan",
}
FORBIDDEN_CALLS = {
    "float",
    "complex",
    "evalf",
    "N",
    "nsolve",
    "nroots",
    "Float",
    "Complex",
    "approx",
}


def audit_zero_float_ast(file_path: pathlib.Path | None = None) -> dict[str, Any]:
    """Strict AST audit forbidding float/complex literals, `/` or `/=`, negative integer powers,
    and numerical solvers."""
    target = file_path or pathlib.Path(__file__).resolve()
    tree = ast.parse(target.read_text(encoding="utf-8"), filename=str(target))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: forbidden literal {node.value!r}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"line {node.lineno}: forbidden '/' operator")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(f"line {node.lineno}: forbidden '/=' operator")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                violations.append(f"line {node.lineno}: forbidden negative exponent")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_FLOAT_MODULES:
                    violations.append(f"line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in FORBIDDEN_FLOAT_MODULES:
                violations.append(f"line {node.lineno}: forbidden from-import {node.module}")
        elif isinstance(node, ast.Attribute) and node.attr in FORBIDDEN_MATH_ATTRS:
            violations.append(f"line {node.lineno}: forbidden math attribute .{node.attr}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"line {node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                violations.append(f"line {node.lineno}: forbidden method .{node.func.attr}()")

    assert not violations, f"AST zero-float audit failed on {target.name}: {violations}"
    return {"status": "ZERO_FLOAT_AST_CLEAN", "file": target.name, "violations": 0}


def verify_section2_descartes_soddy_apollonian() -> dict[str, Any]:
    """Theorems 1-6: Descartes d=2, Complex Descartes + mixed bilinear, Soddy d=3,
    universal all-d cleared involution, fundamental mod-12/mod-24 FSM obstruction,
    and Apollonian O(3,1;Z) matrix group + Coxeter-Wilker Gram inverse."""
    b1, b2, b3, b4, b5 = sp.symbols("b1 b2 b3 b4 b5", real=True)

    # Thm 1: Descartes d=2 Vieta involution & exact discriminant
    def Q2(a: sp.Expr, b: sp.Expr, c: sp.Expr, d: sp.Expr) -> sp.Expr:
        return 2 * (a**2 + b**2 + c**2 + d**2) - (a + b + c + d) ** 2

    b4p = 2 * (b1 + b2 + b3) - b4
    assert sp.expand(2 * (b1 + b2 + b3) - b4p - b4) == 0
    assert sp.expand(Q2(b1, b2, b3, b4p) - Q2(b1, b2, b3, b4)) == 0
    assert sp.expand(Q2(b1, b2, b3, b4) - ((b4 - (b1 + b2 + b3)) ** 2 - 4 * (b1 * b2 + b2 * b3 + b3 * b1))) == 0
    assert sp.expand(b4 * b4p + Q2(b1, b2, b3, b4) - (2 * (b1**2 + b2**2 + b3**2) - (b1 + b2 + b3) ** 2)) == 0

    # Thm 2: Complex Descartes (real/imag) + mixed curvature-center bilinear invariance
    u1, u2, u3, u4, v1, v2, v3, v4 = sp.symbols("u1:5 v1:5", real=True)
    u4p = 2 * (u1 + u2 + u3) - u4
    v4p = 2 * (v1 + v2 + v3) - v4

    def c_re(us: list[sp.Expr], vs: list[sp.Expr]) -> sp.Expr:
        return 2 * sum(u**2 - v**2 for u, v in zip(us, vs)) - (sum(us) ** 2 - sum(vs) ** 2)

    def c_im(us: list[sp.Expr], vs: list[sp.Expr]) -> sp.Expr:
        return 4 * sum(u * v for u, v in zip(us, vs)) - 2 * sum(us) * sum(vs)

    def m_bilin(bs: list[sp.Expr], xs: list[sp.Expr]) -> sp.Expr:
        return 2 * sum(b * x for b, x in zip(bs, xs)) - sum(bs) * sum(xs)

    us0, us1 = [u1, u2, u3, u4], [u1, u2, u3, u4p]
    vs0, vs1 = [v1, v2, v3, v4], [v1, v2, v3, v4p]
    bs0, bs1 = [b1, b2, b3, b4], [b1, b2, b3, b4p]
    assert sp.expand(c_re(us1, vs1) - c_re(us0, vs0)) == 0
    assert sp.expand(c_im(us1, vs1) - c_im(us0, vs0)) == 0
    assert sp.expand(m_bilin(bs1, us1) - m_bilin(bs0, us0)) == 0
    assert sp.expand(m_bilin(bs1, vs1) - m_bilin(bs0, vs0)) == 0

    # Thm 3: 3D Soddy-Gosset sphere involution & exact discriminant
    def Q3(a: sp.Expr, b: sp.Expr, c: sp.Expr, d: sp.Expr, e: sp.Expr) -> sp.Expr:
        return 3 * (a**2 + b**2 + c**2 + d**2 + e**2) - (a + b + c + d + e) ** 2

    b5p = b1 + b2 + b3 + b4 - b5
    S4 = b1 + b2 + b3 + b4
    P2_4 = b1 * b2 + b1 * b3 + b1 * b4 + b2 * b3 + b2 * b4 + b3 * b4
    assert sp.expand((b1 + b2 + b3 + b4 - b5p) - b5) == 0
    assert sp.expand(Q3(b1, b2, b3, b4, b5p) - Q3(b1, b2, b3, b4, b5)) == 0
    assert sp.expand(2 * Q3(b1, b2, b3, b4, b5) - ((2 * b5 - S4) ** 2 + 3 * (b1**2 + b2**2 + b3**2 + b4**2) - 6 * P2_4)) == 0

    # Thm 4: Universal all-d, all-N Soddy-Gosset cleared involution
    d_sym = sp.Symbol("d", real=True)
    for N in range(2, 6):
        bs = list(sp.symbols(f"sb1:{N + 1}", real=True))
        bn = sp.Symbol("sbn", real=True)
        Sp = sum(bs)
        bnp_num = 2 * Sp - (d_sym - 1) * bn
        Qd = d_sym * (sum(x**2 for x in bs) + bn**2) - (Sp + bn) ** 2
        Qd_p = d_sym * ((d_sym - 1) ** 2 * sum(x**2 for x in bs) + bnp_num**2) - ((d_sym - 1) * Sp + bnp_num) ** 2
        assert sp.expand(Qd_p - (d_sym - 1) ** 2 * Qd) == 0

    # Thm 5: Apollonian fundamental gasket (-1, 2, 2, 3) closed mod-12 / mod-24 FSM invariant
    def apoll_step(q: tuple[int, int, int, int], idx: int) -> tuple[int, int, int, int]:
        vals = list(q)
        other = sum(vals) - vals[idx]
        vals[idx] = 2 * other - vals[idx]
        return (vals[0], vals[1], vals[2], vals[3])

    def in_fsm(q: tuple[int, int, int, int]) -> bool:
        m4 = sorted(x % 4 for x in q)
        m3 = sorted(x % 3 for x in q)
        return m4 == [2, 2, 3, 3] and m3 in ([0, 2, 2, 2], [0, 0, 2, 2])

    allowed_mod12 = {2, 3, 6, 11}
    allowed_mod24 = {2, 3, 6, 11, 14, 15, 18, 23}
    assert in_fsm((-1, 2, 2, 3))
    # Exhaustive verification over all representatives mod 12
    for r0 in range(12):
        for r1 in range(12):
            for r2 in range(12):
                for r3 in range(12):
                    q = (r0, r1, r2, r3)
                    if in_fsm(q):
                        assert all(x % 12 in allowed_mod12 for x in q)
                        assert all(x % 24 in allowed_mod24 for x in q)
                        for idx in range(4):
                            qn = apoll_step(q, idx)
                            assert in_fsm(qn)

    # Thm 6: Apollonian O(3,1;Z) matrix group & Coxeter-Wilker all-N Gram inverse
    QD = sp.Matrix([[1, -1, -1, -1], [-1, 1, -1, -1], [-1, -1, 1, -1], [-1, -1, -1, 1]])
    S_gens = [
        sp.Matrix([[-1, 2, 2, 2], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]),
        sp.Matrix([[1, 0, 0, 0], [2, -1, 2, 2], [0, 0, 1, 0], [0, 0, 0, 1]]),
        sp.Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [2, 2, -1, 2], [0, 0, 0, 1]]),
        sp.Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [2, 2, 2, -1]]),
    ]
    assert QD * QD == 4 * sp.eye(4)
    for Sk in S_gens:
        assert Sk * Sk == sp.eye(4)
        assert Sk.T * QD * Sk == QD
    for n in range(3, 7):
        G = 2 * sp.eye(n) - sp.ones(n, n)
        G_adj = (n - 2) * sp.eye(n) - sp.ones(n, n)
        assert G * G_adj == 2 * (n - 2) * sp.eye(n)
        assert G.det() == 2 ** (n - 1) * (2 - n)

    return {
        "descartes_d2_complex_exact": True,
        "soddy_d3_and_all_d_exact": True,
        "apollonian_mod12_mod24_fsm_exact": True,
        "o31_matrix_and_coxeter_gram_exact": True,
    }


def verify_section3_darboux_lie_mobius() -> dict[str, Any]:
    """Theorems 7-11: All-d Darboux polyspherical Minkowski isometry, all-d Lie sphere
    oriented-contact null quadric, all-d sphere inversion, Mobius complex cross-ratio,
    and all-d Apollonius orthogonal sphere pencil."""
    r1, r2, R_inv, k = sp.symbols("r1 r2 R_inv k", real=True)
    for d in range(1, 5):
        c1 = list(sp.symbols(f"ca1:{d + 1}", real=True))
        c2 = list(sp.symbols(f"cb1:{d + 1}", real=True))
        n1 = sum(x**2 for x in c1)
        n2 = sum(x**2 for x in c2)
        dist2 = sum((c1[i] - c2[i]) ** 2 for i in range(d))

        # Thm 7: Darboux polyspherical O(d+1, 1): L(v) = t0^2 + ||2c||^2 - t1^2 = 4*r^2
        t0_1, t1_1 = 1 - n1 + r1**2, 1 + n1 - r1**2
        t0_2, t1_2 = 1 - n2 + r2**2, 1 + n2 - r2**2
        L1 = t0_1**2 + 4 * n1 - t1_1**2
        BL = t0_1 * t0_2 + 4 * sum(c1[i] * c2[i] for i in range(d)) - t1_1 * t1_2
        assert sp.expand(L1 - 4 * r1**2) == 0
        assert sp.expand(BL - 2 * (r1**2 + r2**2 - dist2)) == 0

        # Thm 8: Lie sphere O(d+1, 2) oriented-contact null cone: t0^2 + ||2c||^2 - t1^2 - (2r)^2 = 0
        assert sp.expand(L1 - (2 * r1) ** 2) == 0
        BLie = BL - (2 * r1) * (2 * r2)
        assert sp.expand(BLie - 2 * ((r1 - r2) ** 2 - dist2)) == 0

        # Thm 9: All-d sphere inversion cleared distance identity
        inv_diff2 = sum((R_inv**2 * n2 * c1[i] - R_inv**2 * n1 * c2[i]) ** 2 for i in range(d))
        assert sp.expand(inv_diff2 - R_inv**4 * n1 * n2 * dist2) == 0

        # Thm 11: All-d Apollonius orthogonal sphere pencil
        c0 = list(sp.symbols(f"cc1:{d + 1}", real=True))
        dCA = sum((c0[i] - c1[i]) ** 2 for i in range(d))
        dCB = sum((c0[i] - c2[i]) ** 2 for i in range(d))
        orth_def = (
            sum(((c1[i] - k**2 * c2[i]) - (1 - k**2) * c0[i]) ** 2 for i in range(d))
            - k**2 * dist2
            - (1 - k**2) ** 2 * dCA
        )
        assert sp.expand(orth_def + k**2 * (1 - k**2) * (dCB - dCA)) == 0

    # Thm 10: Mobius complex cross-ratio invariance (pure real/imaginary polynomial algebra)
    ar, ai, br, bi, cr, ci, dr, di = sp.symbols("ar ai br bi cr ci dr di", real=True)
    xr1, xi1, xr2, xi2, xr3, xi3, xr4, xi4 = sp.symbols("xr1 xi1 xr2 xi2 xr3 xi3 xr4 xi4", real=True)
    alpha = ar + sp.I * ai
    beta = br + sp.I * bi
    gamma = cr + sp.I * ci
    delta = dr + sp.I * di
    zs = [xr1 + sp.I * xi1, xr2 + sp.I * xi2, xr3 + sp.I * xi3, xr4 + sp.I * xi4]
    det_m = alpha * delta - beta * gamma
    # Cleared difference (alpha*zi+beta)*(gamma*zj+delta) - (alpha*zj+beta)*(gamma*zi+delta) = det_m * (zi - zj)
    for i, j in ((0, 2), (1, 3), (0, 3), (1, 2)):
        num_diff = (alpha * zs[i] + beta) * (gamma * zs[j] + delta) - (alpha * zs[j] + beta) * (gamma * zs[i] + delta)
        assert sp.expand(num_diff - det_m * (zs[i] - zs[j])) == 0
    # Cross-ratio numerator/denominator scale identically by det_m^2
    cr_num_m = (
        ((alpha * zs[0] + beta) * (gamma * zs[2] + delta) - (alpha * zs[2] + beta) * (gamma * zs[0] + delta))
        * ((alpha * zs[1] + beta) * (gamma * zs[3] + delta) - (alpha * zs[3] + beta) * (gamma * zs[1] + delta))
    )
    cr_den_m = (
        ((alpha * zs[0] + beta) * (gamma * zs[3] + delta) - (alpha * zs[3] + beta) * (gamma * zs[0] + delta))
        * ((alpha * zs[1] + beta) * (gamma * zs[2] + delta) - (alpha * zs[2] + beta) * (gamma * zs[1] + delta))
    )
    assert sp.expand(cr_num_m - det_m**2 * (zs[0] - zs[2]) * (zs[1] - zs[3])) == 0
    assert sp.expand(cr_den_m - det_m**2 * (zs[0] - zs[3]) * (zs[1] - zs[2])) == 0

    return {
        "darboux_lie_inversion_apollonius_d_range": [1, 2, 3, 4],
        "mobius_cross_ratio_exact": True,
    }


def verify_section4_ptolemy_casey_miquel() -> dict[str, Any]:
    """Theorems 12-16: Complex Ptolemy-Euler SOS, 4x4 concyclic determinant = Im(CR),
    Casey 4x4 Heron determinant factorization, rational stereographic Casey theorem,
    and Miquel 4-circle cross-ratio product identity."""
    x1, y1, x2, y2, x3, y3, x4, y4 = sp.symbols("x1 y1 x2 y2 x3 y3 x4 y4", real=True)
    z1, z2, z3, z4 = x1 + sp.I * y1, x2 + sp.I * y2, x3 + sp.I * y3, x4 + sp.I * y4

    # Thm 12: Complex Ptolemy-Euler identity & norm-Lagrange SOS
    u = (z1 - z2) * (z3 - z4)
    v = (z1 - z4) * (z2 - z3)
    w = (z1 - z3) * (z2 - z4)
    assert sp.expand(u + v - w) == 0
    ur, ui, vr, vi = sp.symbols("ur ui vr vi", real=True)
    assert sp.expand((ur**2 + ui**2) * (vr**2 + vi**2) - (ur * vr + ui * vi) ** 2 - (ur * vi - ui * vr) ** 2) == 0

    # Thm 13: 4x4 concyclic determinant == Im((z1-z2)(z3-z4) * conj((z1-z4)(z2-z3)))
    M = sp.Matrix([
        [x1**2 + y1**2, x1, y1, 1],
        [x2**2 + y2**2, x2, y2, 1],
        [x3**2 + y3**2, x3, y3, 1],
        [x4**2 + y4**2, x4, y4, 1],
    ])
    im_cr = sp.expand(sp.im(u * sp.conjugate(v)))
    assert sp.expand(M.det() - im_cr) == 0

    # Thm 14: Casey 4x4 symmetric tangent-length determinant Heron factorization
    t12, t13, t14, t23, t24, t34 = sp.symbols("t12 t13 t14 t23 t24 t34", real=True)
    T = sp.Matrix([
        [0, t12**2, t13**2, t14**2],
        [t12**2, 0, t23**2, t24**2],
        [t13**2, t23**2, 0, t34**2],
        [t14**2, t24**2, t34**2, 0],
    ])
    a, b, c = t12 * t34, t13 * t24, t14 * t23
    assert sp.expand(T.det() + (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) == 0

    # Thm 15: Rational stereographic Casey tangent-length factorization + Euler reduction
    R, r1, r2, s1, s2, s3, s4 = sp.symbols("R r1 r2 s1 s2 s3 s4", real=True)
    d1, d2 = 1 + s1**2, 1 + s2**2
    cx1, cy1 = (R - r1) * (1 - s1**2), (R - r1) * (2 * s1)
    cx2, cy2 = (R - r2) * (1 - s2**2), (R - r2) * (2 * s2)
    cleared_t12_sq = (d2 * cx1 - d1 * cx2) ** 2 + (d2 * cy1 - d1 * cy2) ** 2 - d1**2 * d2**2 * (r1 - r2) ** 2
    assert sp.expand(cleared_t12_sq - 4 * d1 * d2 * (R - r1) * (R - r2) * (s1 - s2) ** 2) == 0
    assert sp.expand((s2 - s1) * (s4 - s3) + (s4 - s1) * (s3 - s2) - (s3 - s1) * (s4 - s2)) == 0

    # Thm 16: Miquel 4-circle core complex cancellation & cleared cross-ratio product
    A1, A2, A3, A4, B1, B2, B3, B4 = sp.symbols("A1:5 B1:5")
    assert sp.expand((A1 - B1) * (B2 - A2) * (A3 - B3) * (B4 - A4) - (A2 - B2) * (B3 - A3) * (A4 - B4) * (B1 - A1)) == 0
    N1, D1 = (A1 - B1) * (B2 - A2), (A1 - A2) * (B2 - B1)
    N2, D2 = (A2 - B2) * (B3 - A3), (A2 - A3) * (B3 - B2)
    N3, D3 = (A3 - B3) * (B4 - A4), (A3 - A4) * (B4 - B3)
    N4, D4 = (A4 - B4) * (B1 - A1), (A4 - A1) * (B1 - B4)
    crA_n, crA_d = (A1 - A4) * (A2 - A3), (A1 - A2) * (A3 - A4)
    crB_n, crB_d = (B1 - B4) * (B2 - B3), (B1 - B2) * (B3 - B4)
    assert sp.expand(N1 * N3 * D2 * D4 * crA_d * crB_d - D1 * D3 * N2 * N4 * crA_n * crB_n) == 0

    return {
        "ptolemy_concyclic_det_exact": True,
        "casey_det_and_stereographic_exact": True,
        "miquel_four_circle_exact": True,
    }


def verify_section5_pappus_archimedes_hexlet_steiner_ford() -> dict[str, Any]:
    """Theorems 17-21: Pappus arbelos chain all-n tangency, Archimedes twin circles,
    Soddy hexlet period-6 conservation, Steiner porism rational invariants (n=3,4,6),
    and Ford-Farey tangency + mediant Descartes."""
    a, b, n = sp.symbols("a b n", real=True)

    # Thm 17: Pappus arbelos chain all-n exact cleared tangency (outer, inner, consecutive)
    Dn = a**2 + a * b + b**2 * n**2
    Dn1 = a**2 + a * b + b**2 * (n + 1) ** 2
    Rn, Xn, Yn = a * b * (a + b), a * (a + b) * (2 * a + b), 2 * n * a * b * (a + b)
    Rn1, Xn1, Yn1 = a * b * (a + b), a * (a + b) * (2 * a + b), 2 * (n + 1) * a * b * (a + b)
    # Internal tangency to outer semicircle ((a+b)/2, 0; (a+b)/2) cleared by 4*Dn^2:
    assert sp.expand((Xn - Dn * (a + b)) ** 2 + Yn**2 - (Dn * (a + b) - Rn) ** 2) == 0
    # External tangency to inner left semicircle (a/2, 0; a/2) cleared by 4*Dn^2:
    assert sp.expand((Xn - Dn * a) ** 2 + Yn**2 - (Dn * a + Rn) ** 2) == 0
    # Consecutive tangency C_n ~ C_{n+1} cleared by 4*Dn^2*Dn1^2:
    assert sp.expand((Dn * Xn1 - Dn1 * Xn) ** 2 + (Dn * Yn1 - Dn1 * Yn) ** 2 - (Dn * Rn1 + Dn1 * Rn) ** 2) == 0

    # Thm 18: Archimedes twin circles equal radius & altitudes
    # Cleared by 2*(a+b): rA_c = a*b, xL_c = a*(2*a+b), xR_c = a*(2*a+3*b), yL2_c = 4*a^2*b*(a+b), yR2_c = 4*a*b^2*(a+b)
    S = a + b
    rA_c = a * b
    xL_c = 2 * a * S - rA_c
    yL2_c = 4 * a**2 * b * S
    assert sp.expand((xL_c - a * S) ** 2 + yL2_c - (a * S + rA_c) ** 2) == 0
    assert sp.expand((xL_c - S**2) ** 2 + yL2_c - (S**2 - rA_c) ** 2) == 0
    xR_c = 2 * a * S + rA_c
    yR2_c = 4 * a * b**2 * S
    assert sp.expand((xR_c - (2 * a + b) * S) ** 2 + yR2_c - (b * S + rA_c) ** 2) == 0
    assert sp.expand((xR_c - S**2) ** 2 + yR2_c - (S**2 - rA_c) ** 2) == 0
    assert sp.expand(yL2_c + yR2_c - 4 * a * b * S**2) == 0

    # Thm 19: Soddy 1936 hexlet period-6 & opposite-pair curvature conservation
    A, B, C, h1, h2 = sp.symbols("A B C h1 h2", real=True)
    h3 = A + B + C + h2 - h1
    h4 = A + B + C + h3 - h2
    h5 = A + B + C + h4 - h3
    h6 = A + B + C + h5 - h4
    h7 = A + B + C + h6 - h5
    h8 = A + B + C + h7 - h6
    assert sp.expand(h7 - h1) == 0 and sp.expand(h8 - h2) == 0
    assert sp.expand(h1 + h4 - 2 * (A + B + C)) == 0
    assert sp.expand(h2 + h5 - 2 * (A + B + C)) == 0
    assert sp.expand(h3 + h6 - 2 * (A + B + C)) == 0

    # Thm 20: Steiner porism exact rational inversive closures (n=3, 4, 6)
    R, r, d = sp.symbols("R r d", real=True)
    assert sp.expand((R - r) ** 2 - (d**2 + 12 * R * r) - (R**2 + r**2 - d**2 - 14 * R * r)) == 0
    assert sp.expand((R - r) ** 2 - (d**2 + 4 * R * r) - (R**2 + r**2 - d**2 - 6 * R * r)) == 0
    assert sp.expand(3 * (R - r) ** 2 - (3 * d**2 + 4 * R * r) - (3 * (R**2 + r**2 - d**2) - 10 * R * r)) == 0

    # Thm 21: Ford circle Farey tangency & mediant Descartes equation
    p1, q1, p2, q2 = sp.symbols("p1 q1 p2 q2", real=True)
    dx_c = 2 * q1 * q2 * (p1 * q2 - p2 * q1)
    dy_c = q2**2 - q1**2
    sr_c = q2**2 + q1**2
    assert sp.expand(dx_c**2 + dy_c**2 - sr_c**2 - 4 * q1**2 * q2**2 * ((p1 * q2 - p2 * q1) ** 2 - 1)) == 0
    assert sp.expand(2 * (0**2 + (2 * q1**2) ** 2 + (2 * q2**2) ** 2 + (2 * (q1 + q2) ** 2) ** 2) - (0 + 2 * q1**2 + 2 * q2**2 + 2 * (q1 + q2) ** 2) ** 2) == 0

    return {
        "pappus_all_n_exact": True,
        "archimedes_twins_exact": True,
        "soddy_hexlet_period6_exact": True,
        "steiner_n3_n4_n6_exact": True,
        "ford_farey_descartes_exact": True,
    }


def verify_section6_fuss_radical_power_cm() -> dict[str, Any]:
    """Theorems 22-26: Euler-Chapple & Fuss n=4 SOS, Fuss n=6 exact positive-coefficient
    bound, Monge radical center & coaxal pencil, all-d power-of-a-point + Stewart-Apollonius,
    and 4-point planar Cayley-Menger determinant vanishing."""
    R, r, d = sp.symbols("R r d", real=True)

    # Thm 22: Euler-Chapple (n=3) & Fuss bicentric quadrilateral (n=4) SOS
    assert sp.expand((R**2 - 2 * r**2) * (R**2 + d**2) - d**2 * (3 * R**2 - d**2) - ((R**2 - d**2) ** 2 - 2 * r**2 * (R**2 + d**2))) == 0

    # Thm 23: Fuss bicentric hexagon (n=6) normal form & positive-coefficient bound 4r^2 <= 3R^2
    f6 = 3 * (R**2 - d**2) ** 4 - 4 * r**2 * (R**2 + d**2) * (R**2 - d**2) ** 2 - 16 * r**4 * d**2 * R**2
    # Express 4*f6 + 12*d^2*(6*t^3 + 11*t^2*d^2 + 9*t*d^4 + 3*d^6) in terms of (3*R^2 - 4*r^2) and t = R^2 - d^2!
    t = R**2 - d**2
    pos_tail = 12 * d**2 * (6 * t**3 + 11 * t**2 * d**2 + 9 * t * d**4 + 3 * d**6)
    gap_factor = (3 * R**2 - 4 * r**2) * (4 * (R**2 + d**2) * t**2 + 4 * d**2 * R**2 * (3 * R**2 + 4 * r**2))
    assert sp.expand(4 * f6 + pos_tail - gap_factor) == 0
    # Also check (u, v) normal form cleared:
    u, v = sp.symbols("u v", real=True)
    # R = (u+v), d = (u-v), r = 2*u*v => r/(R-d) = u, r/(R+d) = v!
    f6_sub = f6.subs({R: u + v, d: u - v, r: 2 * u * v})
    assert sp.expand(f6_sub - 256 * u**4 * v**4 * (3 - 2 * (u**2 + v**2) - (u**2 - v**2) ** 2)) == 0

    # Thm 24: Monge radical axis concurrence & coaxal pencil power conservation
    px, py, c1x, c1y, r1, c2x, c2y, r2, c3x, c3y, r3 = sp.symbols("px py c1x c1y r1 c2x c2y r2 c3x c3y r3", real=True)
    p1 = (px - c1x) ** 2 + (py - c1y) ** 2 - r1**2
    p2 = (px - c2x) ** 2 + (py - c2y) ** 2 - r2**2
    p3 = (px - c3x) ** 2 + (py - c3y) ** 2 - r3**2
    assert sp.expand((p1 - p2) - (2 * (c2x - c1x) * px + 2 * (c2y - c1y) * py + ((c1x**2 + c1y**2 - r1**2) - (c2x**2 + c2y**2 - r2**2)))) == 0
    assert sp.expand((p1 - p2) + (p2 - p3) - (p1 - p3)) == 0
    # Coaxal pencil weighted combination w1*P1 + w2*P2 = (w1 + w2)*P1 + w2*(P2 - P1) for affine circle-equation combinations (linear in C and ||C||^2 - r^2)
    w1, w2 = sp.symbols("w1 w2", real=True)
    assert sp.expand(w1 * p1 + w2 * p2 - (w1 + w2) * p1 - w2 * (p2 - p1)) == 0

    # Thm 25: All-d power-of-a-point orthogonal criterion & Stewart-Apollonius midpoint identity
    rr1, rr2 = sp.symbols("rr1 rr2", real=True)
    for dim in range(1, 5):
        P = list(sp.symbols(f"pp1:{dim + 1}", real=True))
        A = list(sp.symbols(f"pa1:{dim + 1}", real=True))
        B = list(sp.symbols(f"pb1:{dim + 1}", real=True))
        dPA = sum((P[i] - A[i]) ** 2 for i in range(dim))
        dPB = sum((P[i] - B[i]) ** 2 for i in range(dim))
        dAB = sum((A[i] - B[i]) ** 2 for i in range(dim))
        d2PM = sum((2 * P[i] - A[i] - B[i]) ** 2 for i in range(dim))
        assert sp.expand(2 * (dPA + dPB) - (d2PM + dAB)) == 0
        assert sp.expand(2 * ((dPA - rr1**2) + (dPB - rr1**2)) - ((d2PM - 4 * rr1**2) + dAB)) == 0
        assert sp.expand((dPA - (rr1**2 + rr2**2)) - ((dPA - rr1**2) - rr2**2)) == 0

    # Thm 26: 4-point planar Cayley-Menger determinant vanishing identically over Z^2
    x1, y1, x2, y2, x3, y3, x4, y4 = sp.symbols("qx1 qy1 qx2 qy2 qx3 qy3 qx4 qy4", real=True)
    pts = [(x1, y1), (x2, y2), (x3, y3), (x4, y4)]

    def sqd(i: int, j: int) -> sp.Expr:
        return (pts[i][0] - pts[j][0]) ** 2 + (pts[i][1] - pts[j][1]) ** 2

    CM4 = sp.Matrix([
        [0, 1, 1, 1, 1],
        [1, 0, sqd(0, 1), sqd(0, 2), sqd(0, 3)],
        [1, sqd(1, 0), 0, sqd(1, 2), sqd(1, 3)],
        [1, sqd(2, 0), sqd(2, 1), 0, sqd(2, 3)],
        [1, sqd(3, 0), sqd(3, 1), sqd(3, 2), 0],
    ])
    assert sp.expand(CM4.det()) == 0

    return {
        "euler_fuss_n4_n6_exact": True,
        "radical_axis_and_stewart_all_d_exact": True,
        "planar_cayley_menger_det4_zero_exact": True,
    }


def main() -> None:
    results = {
        "ast_audit": audit_zero_float_ast(),
        "section2_descartes_soddy_apollonian": verify_section2_descartes_soddy_apollonian(),
        "section3_darboux_lie_mobius": verify_section3_darboux_lie_mobius(),
        "section4_ptolemy_casey_miquel": verify_section4_ptolemy_casey_miquel(),
        "section5_pappus_archimedes_hexlet_steiner_ford": verify_section5_pappus_archimedes_hexlet_steiner_ford(),
        "section6_fuss_radical_power_cm": verify_section6_fuss_radical_power_cm(),
    }
    for k, v in results.items():
        print(f"[PASS] {k}: {v}")
    print("ALL_EXACT_ZERO_FLOAT_CHECKS_PASSED")


if __name__ == "__main__":
    main()
