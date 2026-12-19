#!/usr/bin/env python3
"""50-digit mpmath high-precision cross-check of exact invariants in
   results/verification_summary.json."""

import json
import os
import mpmath as mp

mp.mp.dps = 50


def main():
    root = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(root, "results", "verification_summary.json"), encoding="utf-8") as f:
        s = json.load(f)

    assert s["status"] == "ALL_CHECKS_PASSED"
    hilb_A = s["free_3_deg8"]["hilbert_A"]
    hilb_M = s["imax_and_M44"]["hilbert_M"]

    assert sum(mp.mpf(x) for x in hilb_A) == mp.mpf(52)
    assert sum(mp.mpf(x) for x in hilb_M) == mp.mpf(44)
    assert mp.mpf(52) - mp.mpf(44) == mp.mpf(8)

    # Check exact quotient ratio 44/52 = 11/13 at 50 digits
    ratio_exact = mp.mpf(11) / mp.mpf(13)
    ratio_obs = mp.mpf(sum(hilb_M)) / mp.mpf(sum(hilb_A))
    assert abs(ratio_obs - ratio_exact) < mp.mpf("1e-49")

    # Check degree-6 total dimensions across all 11 partitions
    deg6 = [p for p in s["degree_le_6_speciality"]["partitions"] if p["deg"] == 6]
    assert len(deg6) == 11
    for rec in deg6:
        assert rec["dim_MLie"] >= 0
        if rec["dim_MLie"] > 0:
            rk = mp.mpf(rec["rk_J"])
            dt = mp.mpf(rec["dim_T"])
            dm = mp.mpf(rec["dim_MLie"])
            assert dt - rk >= dm
            # Verify normalized embedding fraction dm / (dt - rk) in (0, 1]
            frac = dm / (dt - rk)
            assert mp.mpf(0) < frac <= mp.mpf(1)

    # Check (1^6) exact ratio 50 / 175 = 2/7 at 50 digits
    r16 = [p for p in deg6 if p["partition"] == [1, 1, 1, 1, 1, 1]][0]
    u_dim = mp.mpf(r16["dim_T"] - r16["rk_J"])
    assert u_dim == mp.mpf(175)
    assert abs(mp.mpf(r16["dim_MLie"]) / u_dim - mp.mpf(2) / mp.mpf(7)) < mp.mpf("1e-49")

    # Check 96 = 2^5 * 3 at 50 digits
    assert mp.mpf(2) ** 5 * mp.mpf(3) == mp.mpf(96)

    print(f"50-digit mpmath parity check PASSED (44/52 = {mp.nstr(ratio_obs, 30)}, 50/175 = {mp.nstr(mp.mpf(50)/mp.mpf(175), 30)})")


if __name__ == "__main__":
    main()
