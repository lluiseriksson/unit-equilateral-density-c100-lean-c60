#!/usr/bin/env python3
"""
Generate 3 publication-quality 300-DPI STIX/Computer-Modern figures for the C_100 paper:
  1. fig1_probe_geometry.{pdf,png}      : Geometric embedding of P_21 subset Z[omega, eta] with all 20 shaded
                                          unit equilateral triangles & vertex-tier legend (P_14 / +4 Roe / +3 New).
  2. fig2_spectral_positivity.{pdf,png} : Bochner-Fourier spectral floor H(k) >= 0 on [0, 30] (showing DC Q2 > 0
                                          and near-zero touchpoints) + log-scale tail envelope comparison
                                          (our E(1)<3/4 sqrt(3/(4x)) vs 1/sqrt(x), cutting T=512 -> T=256).
  3. fig3_frontier_ladder.{pdf,png}     : Historical upper/lower bound progression on C_100 = m_Delta(R^2)
                                          from 2/3 down to our new world records on P_20 and P_21.
"""
import json
import math
import sys
import numpy as np
from scipy.special import j0
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
from matplotlib.lines import Line2D

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.8,
})

S3 = math.sqrt(3.0)
S11 = math.sqrt(11.0)
S33 = math.sqrt(33.0)


def to_xy(p):
    a, b, c, e = p
    x = a + 0.5 * b + (5.0 / 6.0) * c + ((5.0 - S33) / 12.0) * e
    y = (0.5 * S3) * b + (S11 / 6.0) * c + ((5.0 * S3 + S11) / 12.0) * e
    return (x, y)


def sqdist_q33(p, q):
    a, b, c, e = p[0] - q[0], p[1] - q[1], p[2] - q[2], p[3] - q[3]
    A = 12 * a + 6 * b + 10 * c + 5 * e
    D = 6 * b + 5 * e
    G = 2 * c + e
    return (A * A + 33 * e * e + 3 * D * D + 11 * G * G, 2 * (D * G - A * e))


def make_fig1(cert21, out_prefix):
    pts = [tuple(p) for p in cert21["probes"][0]]
    N = len(pts)
    xy = np.array([to_xy(p) for p in pts])
    # Center coordinates cleanly
    xy = xy - xy.mean(axis=0)

    edges = []
    tris = []
    for i in range(N):
        for j in range(i + 1, N):
            if sqdist_q33(pts[i], pts[j]) == (144, 0):
                edges.append((i, j))
                for k in range(j + 1, N):
                    if sqdist_q33(pts[i], pts[k]) == (144, 0) and sqdist_q33(pts[j], pts[k]) == (144, 0):
                        tris.append((i, j, k))

    fig, ax = plt.subplots(figsize=(6.4, 5.7), dpi=300)
    # Shade triangles: original 6 in light steel blue, Roe +7 in soft teal, our +7 in soft coral
    for (i, j, k) in tris:
        mx = max(i, j, k)
        if mx < 14:
            fc, al = "#4c72b0", 0.14
        elif mx < 18:
            fc, al = "#2ca02c", 0.16
        else:
            fc, al = "#d62728", 0.20
        poly = Polygon(xy[[i, j, k]], closed=True, facecolor=fc, edgecolor="none", alpha=al, zorder=1)
        ax.add_patch(poly)

    # Draw unit edges
    for (i, j) in edges:
        mx = max(i, j)
        col = "#3a4f6a" if mx < 14 else ("#1f7a3f" if mx < 18 else "#b22222")
        lw = 1.15 if mx < 18 else 1.55
        ax.plot([xy[i, 0], xy[j, 0]], [xy[i, 1], xy[j, 1]], color=col, lw=lw, alpha=0.85, zorder=2)

    # Plot vertices by tier
    idx14 = list(range(14))
    idx_roe = list(range(14, 18))
    idx_new = list(range(18, N))
    ax.scatter(xy[idx14, 0], xy[idx14, 1], s=75, c="#1f4e79", edgecolors="white", linewidths=0.9, marker="o", zorder=4, label=r"$P_{14}$ core (Czifra et al. 2026, 6 triangles)")
    ax.scatter(xy[idx_roe, 0], xy[idx_roe, 1], s=80, c="#1f8a4c", edgecolors="white", linewidths=0.9, marker="s", zorder=5, label=r"$+4$ vertices (Röhrig 2026, $+7$ triangles)")
    ax.scatter(xy[idx_new, 0], xy[idx_new, 1], s=105, c="#c62828", edgecolors="white", linewidths=0.9, marker="D", zorder=6, label=rf"$+{N-18}$ new vertices (this work, $+{len(tris)-13}$ triangles)")

    # Clean non-overlapping 0-based labels 0..N-1 (matching Appendix A.1 and Lean 4!)
    for i in range(N):
        dx, dy = 0.055, 0.055
        if i in (0, 5, 11, 14):
            dx, dy = -0.10, -0.09
        elif i in (1, 15, 18):
            dx, dy = -0.11, 0.06
        elif i in (6, 10, 19):
            dx, dy = 0.06, -0.09
        ax.annotate(str(i), (xy[i, 0], xy[i, 1]), xytext=(xy[i, 0] + dx, xy[i, 1] + dy),
                    fontsize=7.8, fontweight="bold" if i >= 18 else "normal",
                    color="#9b111e" if i >= 18 else "#222222", zorder=7)

    ax.set_aspect("equal", adjustable="box")
    ax.set_xlim(-1.82, 1.82)
    ax.set_ylim(-1.98, 1.24)
    ax.set_xlabel(r"$x$-coordinate in $\mathbb{R}^2$ (centered)")
    ax.set_ylabel(r"$y$-coordinate in $\mathbb{R}^2$ (centered)")
    ax.set_title(rf"Probe $P_{{{N}}} \subset \mathbb{{Z}}[\omega,\eta]$ ({N} vertices, {len(edges)} unit edges, {len(tris)} triangles)", pad=8)
    ax.grid(True, linestyle=":", alpha=0.35)
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.13), ncol=1, frameon=True, framealpha=0.96, edgecolor="#cccccc", fontsize=8.0)
    fig.tight_layout()
    fig.savefig(f"{out_prefix}.pdf")
    fig.savefig(f"{out_prefix}.png", dpi=300)
    plt.close(fig)


def make_fig2(cert, out_prefix):
    dists = cert["dists"]
    w = np.array(cert["w_int"], dtype=np.float64)
    a0 = float(cert["a0_int"])
    K = float(cert["K_int"])
    T = cert["T_cert"]
    r = np.array([math.sqrt((P + Q * S33) / 144.0) for (P, Q) in dists])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.6, 3.1), dpi=300)

    # Panel A: H(k) / K on [0, 32]
    ks = np.linspace(0.0, 32.0, 4000)
    Hk = (a0 + j0(np.outer(ks, r)) @ w) / K
    ax1.plot(ks, Hk, color="#1f4e79", lw=1.15, label=r"$H(k)/K$")
    ax1.axhline(0.0, color="#c62828", ls="--", lw=0.9, label="Positivity floor $0$")
    ax1.axhline(a0 / K, color="#777777", ls=":", lw=0.85, label=rf"$a_0/K = {a0/K:.4f}$")
    ax1.scatter([0.0], [Hk[0]], color="#c62828", s=28, zorder=6)
    ax1.annotate(rf"$Q_2/K = {Hk[0]:.4f} > 0$",
                 xy=(0.15, Hk[0] + 0.002), xytext=(6.8, 0.215),
                 arrowprops=dict(arrowstyle="->", color="#c62828", lw=0.9, connectionstyle="arc3,rad=0.16"),
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#c62828", lw=0.7, alpha=0.95),
                 fontsize=7.4, color="#9b111e", zorder=7)
    ax1.set_xlim(0, 32)
    ax1.set_ylim(-0.010, 0.265)
    ax1.set_xlabel(r"Radial frequency $k$")
    ax1.set_ylabel(r"Normalized spectrum $H(k)/K$")
    ax1.set_title(r"(a) Spectral positivity $H(k) \geq 0$ on $[0, 32]$")
    ax1.grid(True, linestyle=":", alpha=0.35)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.5)

    # Panel B: Asymptotic tail envelope on [16, 1024]
    kt = np.geomspace(16.0, 1024.0, 600)
    S_sum = float(np.sum(np.abs(w) / np.sqrt(r))) / K
    env_new = (math.sqrt(3.0) / 2.0) * S_sum / np.sqrt(kt)
    env_old = 1.0 * S_sum / np.sqrt(kt)
    ax2.loglog(kt, env_old, color="#888888", ls="--", lw=1.1, label=r"Standard $1/\sqrt{x}$ tail")
    ax2.loglog(kt, env_new, color="#1f4e79", lw=1.35, label=r"Tightened $\sqrt{3/(4x)}$ ODE-energy tail")
    ax2.axhline(a0 / K, color="#c62828", ls="-", lw=1.0, label=rf"Shift $a_0/K = {a0/K:.4f}$")
    ax2.axvline(T, color="#1f8a4c", ls=":", lw=1.1, label=rf"Certified cutoff $T = {T}$")
    ax2.set_xlim(16, 1024)
    ax2.set_xlabel(r"Radial frequency $k$ (log scale)")
    ax2.set_ylabel(r"Tail envelope / shift (log scale)")
    ax2.set_title(rf"(b) Exact ODE-energy tail ($k \geq {T}$)")
    ax2.grid(True, which="both", linestyle=":", alpha=0.3)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.3)

    fig.tight_layout()
    fig.savefig(f"{out_prefix}.pdf")
    fig.savefig(f"{out_prefix}.png", dpi=300)
    plt.close(fig)


def make_fig3(bound20, bound21, out_prefix):
    labels = [
        "Elementary\n(triangle avg.)",
        "[CSOSV2022]\n(rec. Lovász $\\theta$)",
        "[CDMVZ2026]\n(8-pt Moser)",
        "[Varga2026]\n[CDMVZ2026]\n(14-pt pure)",
        "[RoeTriangle2026]\n(18-pt Fourier*)",
        "This work ($P_{20}$)\n(20-pt, 18 tris)",
        "This work ($P_{21}$)\n(21-pt, 20 tris)",
    ]
    vals = [2.0/3.0, 0.64355, 0.625, 0.5625, 0.554087, bound20, bound21]
    colors = ["#8c8c8c", "#7f8c8d", "#6c7a89", "#4c72b0", "#2ca02c", "#d95f02", "#c62828"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.6, 3.2), dpi=300, gridspec_kw={"width_ratios": [1.35, 1.0]})

    # Panel A: Full historical progression
    x = np.arange(len(vals))
    bars = ax1.bar(x, vals, color=colors, width=0.62, edgecolor="#333333", linewidth=0.6, zorder=3)
    ax1.axhline(0.5, color="#111111", ls="--", lw=1.0, zorder=4, label="Lower bound 1/2 (Erdős et al. 1973)")
    ax1.set_ylim(0.48, 0.70)
    ax1.set_xticks(x)
    ax1.set_xticklabels(["Avg.", "CSOSV\n2022", "CDMVZ\n8-pt", "CDMVZ\n14-pt", "Röhrig\n18-pt*", "Ours\n$P_{20}$", "Ours\n$P_{21}$"], fontsize=7.6)
    ax1.set_ylabel(r"Upper bound on $C_{100} = m_\Delta(\mathbb{R}^2)$")
    ax1.set_title("(a) Historical upper bounds on $C_{100}$")
    for b, v in zip(bars, vals):
        lbl = f"{math.floor(v * 10000 + 0.5) / 10000:.4f}"
        ax1.text(b.get_x() + b.get_width()/2, v + 0.004, lbl, ha="center", va="bottom", fontsize=6.9, fontweight="bold" if v < 0.554 else "normal")
    ax1.grid(True, axis="y", linestyle=":", alpha=0.4, zorder=0)
    ax1.legend(loc="upper right", fontsize=7.6)

    # Panel B: Zoomed frontier [0.5515, 0.5665] with clean non-colliding x-ticks
    z_labels = ["CDMVZ 14-pt\n(pure 9/16)", "P20 pure\n(empirical)", "Röhrig 18-pt\n(Fourier*)", "Ours P20\n(Lean+ZF)", "Ours P21\n(Lean+ZF)"]
    z_vals = [0.5625, 0.562505, 0.554087, bound20, bound21]
    z_cols = ["#4c72b0", "#9db4d4", "#2ca02c", "#d95f02", "#c62828"]
    y = np.arange(len(z_vals))
    hbars = ax2.barh(y, z_vals, color=z_cols, height=0.56, edgecolor="#333333", linewidth=0.6, zorder=3)
    ax2.set_xlim(0.5515, 0.5668)
    ax2.set_xticks([0.552, 0.556, 0.560, 0.564])
    ax2.set_xticklabels(["0.552", "0.556", "0.560", "0.564"], fontsize=7.8)
    ax2.set_yticks(y)
    ax2.set_yticklabels(z_labels, fontsize=7.6)
    ax2.invert_yaxis()
    ax2.set_xlabel(r"Certified upper bound on $C_{100}$")
    ax2.set_title("(b) Zoomed frontier (Fourier jump)")
    for b, v in zip(hbars, z_vals):
        ax2.text(v + 0.00025, b.get_y() + b.get_height()/2, f"{v:.6f}", va="center", ha="left", fontsize=7.2, fontweight="bold" if v < 0.554 else "normal")
    ax2.grid(True, axis="x", linestyle=":", alpha=0.4, zorder=0)

    fig.tight_layout()
    fig.savefig(f"{out_prefix}.pdf")
    fig.savefig(f"{out_prefix}.png", dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    c20 = json.load(open(sys.argv[1]))
    c21 = json.load(open(sys.argv[2]))
    outdir = sys.argv[3]
    b20 = c20["bound_p"] / c20["bound_q"]
    b21 = c21["bound_p"] / c21["bound_q"]
    make_fig1(c21, f"{outdir}/fig1_probe_geometry")
    make_fig2(c21, f"{outdir}/fig2_spectral_positivity")
    make_fig3(b20, b21, f"{outdir}/fig3_frontier_ladder")
    print(f"Generated all 3 figures in {outdir} (P20={b20:.6f}, P21={b21:.6f}).")
