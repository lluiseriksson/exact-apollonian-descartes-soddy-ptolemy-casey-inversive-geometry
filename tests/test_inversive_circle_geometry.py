"""Exact zero-float pytest suite for Exact Apollonian-Descartes-Soddy Sphere Packings,
Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry.
"""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.joinpath("scripts")))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_audit() -> None:
    for target in (
        ROOT.joinpath("scripts", "verify_zero_float.py"),
        ROOT.joinpath("tests", "test_inversive_circle_geometry.py"),
    ):
        res = vzf.audit_zero_float_ast(target)
        assert res["status"] == "ZERO_FLOAT_AST_CLEAN"
        assert res["violations"] == 0


def test_descartes_soddy_apollonian_exact() -> None:
    res = vzf.verify_section2_descartes_soddy_apollonian()
    assert res["apollonian_mod12_mod24_fsm_exact"] is True
    assert res["o31_matrix_and_coxeter_gram_exact"] is True

    # Concrete depth-6 BFS of fundamental gasket (-1, 2, 2, 3) verifying Q2 == 0 and mod-12/mod-24
    seen = {(-1, 2, 2, 3)}
    frontier = [(-1, 2, 2, 3)]
    allowed12 = {2, 3, 6, 11}
    allowed24 = {2, 3, 6, 11, 14, 15, 18, 23}
    for _ in range(6):
        nxt = []
        for q in frontier:
            a0, a1, a2, a3 = q
            assert 2 * (a0**2 + a1**2 + a2**2 + a3**2) == (a0 + a1 + a2 + a3) ** 2
            assert all(x % 12 in allowed12 for x in q)
            assert all(x % 24 in allowed24 for x in q)
            for cand in (
                (2 * (a1 + a2 + a3) - a0, a1, a2, a3),
                (a0, 2 * (a0 + a2 + a3) - a1, a2, a3),
                (a0, a1, 2 * (a0 + a1 + a3) - a2, a3),
                (a0, a1, a2, 2 * (a0 + a1 + a2) - a3),
            ):
                t = tuple(sorted(cand))
                if t not in seen:
                    seen.add(t)
                    nxt.append(t)
        frontier = nxt
    assert len(seen) > 100


def test_darboux_lie_mobius_exact() -> None:
    res = vzf.verify_section3_darboux_lie_mobius()
    assert res["mobius_cross_ratio_exact"] is True


def test_ptolemy_casey_miquel_exact() -> None:
    res = vzf.verify_section4_ptolemy_casey_miquel()
    assert res["ptolemy_concyclic_det_exact"] is True
    assert res["casey_det_and_stereographic_exact"] is True
    assert res["miquel_four_circle_exact"] is True


def test_pappus_archimedes_hexlet_steiner_ford_exact() -> None:
    res = vzf.verify_section5_pappus_archimedes_hexlet_steiner_ford()
    assert res["pappus_all_n_exact"] is True
    assert res["soddy_hexlet_period6_exact"] is True
    assert res["ford_farey_descartes_exact"] is True

    # Concrete integral Soddy hexlet check: A = -1, B = 2, C = 2, h1 = 3, h2 = 3 => Q3(-1,2,2,3,3) = 3*(1+4+4+9+9) - 9^2 = 81-81 = 0!
    A, B, C, h1, h2 = -1, 2, 2, 3, 3
    seq = [h1, h2]
    for _ in range(6):
        seq.append(A + B + C + seq[-1] - seq[-2])
    assert seq[6] == seq[0] and seq[7] == seq[1]
    assert seq[0] + seq[3] == seq[1] + seq[4] == seq[2] + seq[5] == 2 * (A + B + C)
    for k in range(6):
        b = [A, B, C, seq[k], seq[k + 1]]
        assert 3 * sum(x**2 for x in b) == sum(b) ** 2


def test_fuss_radical_power_cm_exact() -> None:
    res = vzf.verify_section6_fuss_radical_power_cm()
    assert res["euler_fuss_n4_n6_exact"] is True
    assert res["planar_cayley_menger_det4_zero_exact"] is True
