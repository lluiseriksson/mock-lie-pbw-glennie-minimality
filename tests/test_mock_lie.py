import json
import os
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SUMMARY_PATH = os.path.join(ROOT, "results", "verification_summary.json")


@pytest.fixture(scope="module")
def summary():
    with open(SUMMARY_PATH, encoding="utf-8") as f:
        return json.load(f)


def test_overall_status(summary):
    assert summary["status"] == "ALL_CHECKS_PASSED"


def test_free_3_deg8_hilbert_and_primes(summary):
    info = summary["free_3_deg8"]
    assert info["dim_A"] == 52
    assert info["hilbert_A"] == [3, 6, 8, 9, 9, 8, 6, 3]
    assert info["hilbert_A"] == list(reversed(info["hilbert_A"]))
    assert info["jacobi_pivot_primes"] == [2, 3]
    assert info["deg8_multidegrees"] == {
        "(2, 3, 3)": 1,
        "(3, 2, 3)": 1,
        "(3, 3, 2)": 1,
    }


def test_glennie_and_gl3_action(summary):
    assert summary["glennie_assoc_zero"] is True
    gl3 = summary["gl3_action_A8"]
    assert gl3["w_values"] == {"w1": -96, "w2": 96, "w3": -96}
    assert gl3["s3_signed_perm_covariance_verified"] is True
    assert len(gl3["transvections_verified"]) == 6
    assert set(gl3["transvections_verified"]) == {
        "E_12(t)", "E_13(t)", "E_21(t)", "E_23(t)", "E_31(t)", "E_32(t)"
    }


def test_imax_and_M44(summary):
    im = summary["imax_and_M44"]
    assert im["dim_M"] == 44
    assert im["hilbert_M"] == [3, 6, 8, 9, 8, 6, 3, 1]
    assert im["imax_dim"] == 8
    assert im["imax_pivot_primes"] == [2]
    assert im["center_M"] == {"(3, 3, 2)": 1}
    assert im["structure_constant_denominators"] == [1, 2, 4]
    assert len(im["imax_multidegrees"]) == 8
    assert sum(im["imax_multidegrees"].values()) == 8


def test_degree_le_6_all_29_partitions_certified(summary):
    d6 = summary["degree_le_6_speciality"]
    assert d6["num_partitions_checked"] == 29
    assert set(d6["all_jac_bad_primes"]) <= {2, 3}
    assert set(d6["all_det_primes"]) <= {2, 3}
    deg6_map = {tuple(p["partition"]): p for p in d6["partitions"] if p["deg"] == 6}
    assert len(deg6_map) == 11
    assert deg6_map[(1, 1, 1, 1, 1, 1)]["dim_T"] == 720
    assert deg6_map[(1, 1, 1, 1, 1, 1)]["rk_J"] == 545
    assert deg6_map[(1, 1, 1, 1, 1, 1)]["dim_MLie"] == 50
    assert deg6_map[(2, 2, 2)]["dim_MLie"] == 2
    assert deg6_map[(3, 2, 1)]["dim_MLie"] == 1
    assert deg6_map[(2, 2, 1, 1)]["dim_MLie"] == 7
    assert deg6_map[(3, 1, 1, 1)]["dim_MLie"] == 4
    assert deg6_map[(2, 1, 1, 1, 1)]["dim_MLie"] == 20
    for p in d6["partitions"]:
        if p["dim_MLie"] > 0:
            assert p["status"] == "certified_injective_Z"
            assert set(p["jac_bad_primes"]) <= {2, 3}
            assert set(p["det_primes"]) <= {2, 3}
        else:
            assert p["status"] == "trivial_zero"


def test_U_M_332_vanishes(summary):
    um = summary["U_M_332"]
    assert um["multideg"] == [3, 3, 2]
    assert um["dim_T"] == 560
    assert um["rank_J_over_Q_certified"] == 560
    assert all(v == 560 for v in um["prime_ranks_checked"].values())


def test_char3_pbw_tables(summary):
    pbw = summary["pbw_tables"]
    assert pbw["char3_idemp_assoc_checked"] == 729
    assert pbw["char3_unhalved_assoc_checked"] == 729


def test_boundary_no_float_in_verifier():
    import ast
    vpath = os.path.join(ROOT, "verify_zero_float.py")
    with open(vpath, encoding="utf-8") as f:
        tree = ast.parse(f.read())
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            bad.append(("float_literal", node.lineno))
        if isinstance(node, ast.Name) and node.id == "float":
            bad.append(("float_call", node.lineno))
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ("numpy", "scipy"):
                    bad.append(("import", alias.name))
        if isinstance(node, ast.ImportFrom) and node.module in ("numpy", "scipy"):
            bad.append(("importfrom", node.module))
    assert bad == [], bad
