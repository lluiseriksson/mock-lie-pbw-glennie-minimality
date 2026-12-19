#!/usr/bin/env python3
"""Generate publication figures from results/verification_summary.json."""

import json
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main():
    with open(os.path.join(ROOT, "results", "verification_summary.json"), encoding="utf-8") as f:
        s = json.load(f)

    hilb_A = s["free_3_deg8"]["hilbert_A"]
    hilb_M = s["imax_and_M44"]["hilbert_M"]
    ker = [a - m for a, m in zip(hilb_A, hilb_M)]
    degs = list(range(1, 9))

    deg6 = [
        p for p in s["degree_le_6_speciality"]["partitions"]
        if p["deg"] == 6 and p["dim_MLie"] > 0
    ]
    deg6.sort(key=lambda p: p["dim_MLie"])
    labels = ["(" + ",".join(str(x) for x in p["partition"]) + ")" for p in deg6]
    mlie_d = [p["dim_MLie"] for p in deg6]
    u_d = [p["dim_T"] - p["rk_J"] for p in deg6]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1))
    fig.patch.set_facecolor("white")

    # Panel (a): Hilbert profiles of A = F_3/F_3^9 vs M_44
    w = 0.36
    ax1.bar([d - w / 2 for d in degs], hilb_A, width=w, color="#1f4e79", label=r"$A = F_3 / F_3^9$ (dim 52)")
    ax1.bar([d + w / 2 for d in degs], hilb_M, width=w, color="#c0504d", label=r"$\mathfrak{M} = A / I_{\max}(\phi_3)$ (dim 44)")
    for d, k in zip(degs, ker):
        if k > 0:
            ax1.annotate(f"+{k}", xy=(d - w / 2, hilb_A[d - 1] + 0.25), ha="center", va="bottom",
                         fontsize=7.5, color="#1f4e79", fontweight="bold")
    ax1.set_xticks(degs)
    ax1.set_xlabel("Total degree $d$", fontsize=10)
    ax1.set_ylabel("Homogeneous dimension", fontsize=10)
    ax1.set_title("(a) Hilbert profiles of $A$ and $\\mathfrak{M}$", fontsize=10.5, pad=8)
    ax1.set_ylim(0, 11.2)
    ax1.grid(axis="y", linestyle="--", alpha=0.35)
    ax1.legend(frameon=False, fontsize=8.5, loc="upper right")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # Panel (b): Degree-6 speciality injectivity MLie_lambda -> U(MLie)_lambda
    y_pos = list(range(len(labels)))
    h = 0.36
    ax2.barh([y + h / 2 for y in y_pos], u_d, height=h, color="#4f81bd", label=r"$\dim U(\mathrm{MLie})_\lambda$")
    ax2.barh([y - h / 2 for y in y_pos], mlie_d, height=h, color="#2e7d32", label=r"$\dim \mathrm{MLie}_\lambda$ (100% injective)")
    for y, ud, md in zip(y_pos, u_d, mlie_d):
        ax2.text(ud + 2.5, y + h / 2, str(ud), va="center", fontsize=7.5, color="#2b4c7e")
        ax2.text(md + 2.5, y - h / 2, str(md), va="center", fontsize=7.5, color="#1b5e20")
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels, fontsize=8.5)
    ax2.set_xlabel("Dimension ($\\dim U_\\lambda$ over $\\mathbb{Q}$; injectivity uniform for $\\mathrm{char}\\,K\\neq 2,3$)", fontsize=8.8)
    ax2.set_title("(b) Degree-6 multidegrees: $\\mathrm{MLie}_\\lambda \\hookrightarrow U(\\mathrm{MLie})_\\lambda$", fontsize=10.5, pad=8)
    ax2.set_xlim(0, 205)
    ax2.grid(axis="x", linestyle="--", alpha=0.35)
    ax2.legend(frameon=False, fontsize=8.5, loc="lower right")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    fig.tight_layout(w_pad=2.4)
    out_dir = os.path.join(ROOT, "figures")
    os.makedirs(out_dir, exist_ok=True)
    fig.savefig(os.path.join(out_dir, "hilbert_and_speciality.pdf"), bbox_inches="tight")
    fig.savefig(os.path.join(out_dir, "hilbert_and_speciality.png"), dpi=200, bbox_inches="tight")
    print("Saved figures/hilbert_and_speciality.{pdf,png}")


if __name__ == "__main__":
    main()
