#!/usr/bin/env python3
"""Generate publication-grade vector PDF + PNG figures for Cycle 25 (ARR-2026-6S8P655C6N8GM9P2)."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from pathlib import Path

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "axes.linewidth": 0.9,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "legend.fontsize": 8.2,
})

OUT = Path(__file__).parent


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # --- Panel (a): Three-level hierarchy for L_sigma on 2-level Gibbs states (N=3) vs L_{K_3(pi)} ---
    p = np.linspace(1/3, 0.995, 600)
    lam_min = (1.0 - p) / 2.0  # N = 3 two-level Gibbs: (p, (1-p)/2, (1-p)/2)
    Sig3 = 1.0 / p + 4.0 / (1.0 - p)
    k_cb = 0.5 + 1.0 / Sig3
    k_d1 = 0.5 + lam_min / (1.0 + lam_min)
    k_cl = 0.5 + lam_min
    Sh3 = 1.0 / (p * (1.0 - p)) + 2.0 / (lam_min * (1.0 - lam_min))
    k_deph_free = 0.5 - p + 2.0 / ((1.0 - p) * Sh3)

    ax1.plot(p, k_cl, color="#1b9e77", lw=2.0, ls="--", label=r"Classical $\kappa_{\mathrm{BE}}^{\mathrm{cl}}(\mathcal{L}_\sigma) = \frac{1}{2}+\lambda_{\min}$")
    ax1.plot(p, k_d1, color="#7570b3", lw=2.0, ls="-.", label=r"No-ancilla $\kappa_{\mathrm{BE}}^{(d=1)}(\mathcal{L}_\sigma) = \frac{1}{2}+\frac{\lambda_{\min}}{1+\lambda_{\min}}$")
    ax1.plot(p, k_cb, color="#1f77b4", lw=2.4, label=r"Complete $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_\sigma) = \frac{1}{2}+\frac{1}{\operatorname{Tr}(\sigma^{-1})}$")
    ax1.plot(p, k_deph_free, color="#d62728", lw=2.1, label=r"Dephasing-free $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_{K_3(\pi)})$ ($\gamma=0$)")

    ax1.fill_between(p, k_cb, k_d1, color="#7570b3", alpha=0.14, label=r"Strict ancilla drop ($d=1 \to d=N$)")
    ax1.axhline(0.5, color="0.45", lw=1.0, ls=":")
    ax1.axhline(0.0, color="black", lw=0.8, ls="-")
    ax1.scatter([1/3], [11/18], color="#1f77b4", s=45, zorder=5)
    ax1.annotate(r"$\sigma=I/3$: $\frac{11}{18}$", xy=(1/3, 11/18), xytext=(0.40, 0.64),
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="#1f77b4"), fontsize=8.3, color="#1f77b4")
    ax1.scatter([0.868005], [0.0], color="#d62728", s=40, zorder=5)
    ax1.annotate(r"$p_c(3)\approx 0.868$", xy=(0.868, 0.0), xytext=(0.68, -0.16),
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="#d62728"), fontsize=8.2, color="#d62728")
    ax1.annotate(r"$\inf = +\frac{1}{2}$", xy=(0.98, 0.502), xytext=(0.76, 0.36),
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="0.35"), fontsize=8.2, color="0.25")
    ax1.set_xlim(1/3 - 0.01, 1.0)
    ax1.set_ylim(-0.35, 0.90)
    ax1.set_xlabel(r"Ground-state population $p = \pi_{\max}$ ($N=3$, $2$-level Gibbs)")
    ax1.set_ylabel(r"Bakry-Émery curvature $\kappa$")
    ax1.set_title(r"(a) Universal $\mathcal{L}_\sigma$ Ancilla-Drop Hierarchy vs. Dephasing-Free Collapse")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # --- Panel (b): Thermal Qubit Anti-Zeno Dephasing-Dip Paradox K_2(pi; gamma) ---
    g = np.linspace(1e-4, 2.2, 800)
    def kcb_w(p_val, gam):
        disc = (gam**4 - 8*gam**3*p_val + 2*gam**3 + 12*gam**2*p_val**2 - 4*gam**2*p_val
                + gam**2 - 4*gam*p_val**2 + 4*gam*p_val + 4*p_val**4 - 8*p_val**3 + 4*p_val**2)
        return (gam**2 + 3*gam - 2*p_val**2 + 2*p_val - np.sqrt(np.maximum(disc, 0.0))) / (4.0 * gam)

    def kcb_qubit(p_val, gam):
        return np.minimum(kcb_w(p_val, gam), kcb_w(1.0 - p_val, gam))

    styles = [
        (0.50, "#1b9e77", "--", r"$p=0.50$ (tracial: no dip)"),
        (0.75, "#1f77b4", "-",  r"$p=0.75$ ($\gamma_0 = 0.50$)"),
        (0.90, "#ff7f0e", "-",  r"$p=0.90$ ($\gamma_0 = 0.80$)"),
        (0.99, "#d62728", "-",  r"$p=0.99$ ($\min\approx 0.086$)"),
    ]
    for pv, col, ls, lbl in styles:
        vals = kcb_qubit(pv, g)
        ax2.plot(g, vals, color=col, lw=2.1, ls=ls, label=lbl)

    ax2.axhline(0.5, color="0.4", lw=1.0, ls=":")
    ax2.axvline(1.0, color="0.55", lw=0.9, ls="--")
    ax2.axhspan(0.0, 0.5, color="#d62728", alpha=0.06)
    ax2.scatter([0.5, 1.0], [0.5, 11/16], color="#1f77b4", s=38, zorder=5)
    ax2.scatter([0.0765], [0.0864], color="#d62728", s=40, zorder=5)
    ax2.annotate(r"Anti-Zeno dip $\sim\sqrt{\frac{2}{3}(1-p)}$", xy=(0.0765, 0.0864), xytext=(0.45, 0.14),
                 arrowprops=dict(arrowstyle="->", lw=0.9, color="#d62728"), fontsize=8.3, color="#d62728")
    ax2.annotate(r"$\gamma=1$: $\mathcal{L}_\sigma$", xy=(1.0, 0.88), xytext=(1.06, 0.87), fontsize=8.3, color="0.3")
    ax2.annotate(r"$\gamma_0(\frac{3}{4})=\frac{1}{2}$", xy=(0.5, 0.5), xytext=(0.56, 0.36),
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="#1f77b4"), fontsize=8.1, color="#1f77b4")

    ax2.set_xlim(0.0, 2.2)
    ax2.set_ylim(0.0, 0.96)
    ax2.set_xlabel(r"Proportional pure-dephasing strength $\gamma$ ($\gamma_i = \gamma\pi_i$)")
    ax2.set_ylabel(r"Complete curvature $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_{K_2(\pi;\gamma)})$")
    ax2.set_title(r"(b) Thermal Qubit Anti-Zeno Dephasing-Dip Paradox ($K_2(\pi;\gamma)$)")
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

    fig.savefig(OUT / "fig1_lsigma_ancilla_drop_and_qubit_anti_zeno_dip.pdf", dpi=300)
    fig.savefig(OUT / "fig1_lsigma_ancilla_drop_and_qubit_anti_zeno_dip.png", dpi=200)
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # --- Panel (a): Uniform O(1) Minimal Dephasing Healing of Secularized Hypercubes Q_n(a,b; gamma) ---
    ratios = np.linspace(1.01, 8.0, 500)
    def gc_cartan(n, r):
        N2 = 2.0**n
        A = (N2 + 2.0) * (1.0 + 3.0 * r)
        B = 2.0 * N2 * n * (1.0 + 3.0 * r)
        C = -n * r * ((N2 - 4.0) * r - N2)
        val = np.where(C < 0, (-B + np.sqrt(np.maximum(B**2 - 4*A*C, 0.0))) / (2.0 * A), 0.0)
        return val

    g_unif = ratios * (ratios - 1.0) / (2.0 * (1.0 + 3.0 * ratios))
    g_coh_n2 = np.maximum(0.0, (ratios - 5.0) / 4.0)

    ax1.plot(ratios, g_unif, color="black", lw=2.3, ls="--", label=r"Uniform $O(1)$ ceiling $\frac{b(b-a)}{2(a+3b)}$ ($n\to\infty$)")
    ax1.plot(ratios, gc_cartan(3, ratios), color="#1f77b4", lw=2.0, label=r"$n=3$ Cartan $\gamma_c^{\mathrm{Cartan}}(3,b/a)$")
    ax1.plot(ratios, gc_cartan(4, ratios), color="#ff7f0e", lw=2.0, label=r"$n=4$ Cartan $\gamma_c^{\mathrm{Cartan}}(4,b/a)$")
    ax1.plot(ratios, gc_cartan(8, ratios), color="#2ca02c", lw=2.0, label=r"$n=8$ Cartan $\gamma_c^{\mathrm{Cartan}}(8,b/a)$")
    ax1.plot(ratios, g_coh_n2, color="#d62728", lw=2.0, ls="-.", label=r"$n=2$ $1\times 1$ coherence $\gamma_c^{\mathrm{coh}} = \frac{b-5a}{4}$")

    ax1.scatter([3.0, 3.0, 7.0], [0.073863, 0.182801, 0.5], color=["#1f77b4", "#ff7f0e", "#d62728"], s=38, zorder=5)
    ax1.annotate(r"$Q_2(1,7)$: $\gamma_c=\frac{1}{2}$", xy=(7.0, 0.5), xytext=(5.1, 0.31),
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="#d62728"), fontsize=8.2, color="#d62728")
    ax1.annotate(r"$Q_3(1,3)$: $0.0739$", xy=(3.0, 0.0739), xytext=(3.6, 0.05),
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="#1f77b4"), fontsize=8.1, color="#1f77b4")

    ax1.set_xlim(1.0, 8.0)
    ax1.set_ylim(-0.02, 1.18)
    ax1.set_xlabel(r"Boltzmann rate ratio $b/a = e^{\beta\Delta}$ ($a=1$)")
    ax1.set_ylabel(r"Minimal healing dephasing $\gamma_c / a$")
    ax1.set_title(r"(a) Uniform $O(1)$ Dephasing Healing of Secularized $\mathcal{L}_{Q_n}(a,b;\gamma)$")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # --- Panel (b): W(B_3)-Symmetry-Protected Selective Dephasing Healing on W(F_4) RG Bridge ---
    g_grid = np.linspace(0.3, 18.0, 450)
    def P_vec(al, be):
        return (-36*al**3*be**2 - 48*al**3*be + 52*al**2*be**3 + 108*al**2*be**2
                - 21*al**2*be - 48*al**2 + 121*al*be**2 + 163*al*be + 27*al + 63*be + 35)

    def N_triv_cl(al, be):
        return (-12*al**3*be**2 + 36*al**2*be**3 + 84*al**2*be**2 + 49*al**2*be
                + 36*al*be**3 + 93*al*be**2 + 108*al*be + 63*al + 36*be**2 + 21*be)

    def C_th(al, be):
        return (144*al**4*be**3 + 144*al**3*be**3 + 564*al**3*be**2 + 144*al**2*be**2
                + 428*al**2*be + 24*al*be**2 + 72*al + 24*be)

    def det_triv_S(al, be, gam):
        if gam is None:
            return N_triv_cl(al, be)
        rho = 2.0 + 6.0 * al * be
        dS = 4.0 + 6.0 * be
        th = 47.0 / ((rho + gam*(3*gam + 2*dS)) + 47.0*(rho + gam*(gam + 2*dS)))
        return N_triv_cl(al, be) - th * C_th(al, be)

    def find_z_root(fn, gv, z_lo=1e-4, z_hi=0.99999):
        al_lo, be_lo = gv / np.sqrt(z_lo), gv * np.sqrt(z_lo)
        if fn(al_lo, be_lo) >= 0:
            return np.nan
        lo, hi = z_lo, z_hi
        for _ in range(45):
            mid = 0.5 * (lo + hi)
            if fn(gv / np.sqrt(mid), gv * np.sqrt(mid)) < 0:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    z_vec = np.array([find_z_root(P_vec, gv) for gv in g_grid])
    z_triv_0 = np.array([find_z_root(lambda a, b: det_triv_S(a, b, 0.0), gv) for gv in g_grid])
    z_triv_07 = np.array([find_z_root(lambda a, b: det_triv_S(a, b, 0.7), gv) for gv in g_grid])
    z_triv_20 = np.array([find_z_root(lambda a, b: det_triv_S(a, b, 2.0), gv) for gv in g_grid])
    z_triv_inf = np.array([find_z_root(lambda a, b: det_triv_S(a, b, None), gv) for gv in g_grid])

    ax2.plot(g_grid, z_vec, color="#d62728", lw=2.5, label=r"$Q_{\mathrm{vec}}(L)$ boundary (INVARIANT $\forall\gamma\geq 0$)")
    ax2.plot(g_grid, z_triv_0, color="#1f77b4", lw=2.1, label=r"$Q_{\mathrm{triv}}(S)$ at $\gamma=0$ ($\to 71/72$)")
    ax2.plot(g_grid, z_triv_07, color="#2ca02c", lw=1.7, ls="--", label=r"$Q_{\mathrm{triv}}(S)$ at $\gamma=0.7$")
    ax2.plot(g_grid, z_triv_20, color="#9467bd", lw=1.7, ls="-.", label=r"$Q_{\mathrm{triv}}(S)$ at $\gamma=2.0$")
    ax2.plot(g_grid, z_triv_inf, color="0.45", lw=1.6, ls=":", label=r"$Q_{\mathrm{triv}}^{\mathrm{cl}}(S)$ at $\gamma\to\infty$ ($\to 1/3$)")

    # Shade healed purely-quantum tricritical wedge between z_vec and z_triv_0 for g > g_x
    mask_heal = (~np.isnan(z_triv_0)) & (z_triv_0 > z_vec)
    ax2.fill_between(g_grid[mask_heal], z_vec[mask_heal], z_triv_0[mask_heal],
                     color="#1f77b4", alpha=0.18, label=r"Healed quantum wedge ($26.89\times$ widening)")
    ax2.fill_between(g_grid, 0.0, z_vec, color="#d62728", alpha=0.09)

    ax2.axhline(9/13, color="#d62728", lw=0.8, ls=":")
    ax2.axhline(71/72, color="#1f77b4", lw=0.8, ls=":")
    ax2.scatter([2.7, 10.0], [0.25, 25/36], color=["#d62728", "#1f77b4"], s=45, zorder=6)
    ax2.annotate(r"$(2.7,\frac{1}{4})$ unhealable", xy=(2.7, 0.25), xytext=(4.2, 0.30),
                 arrowprops=dict(arrowstyle="->", lw=0.85, color="#d62728"), fontsize=8.0, color="#d62728")
    ax2.annotate(r"$(10,\frac{25}{36})$ healed ($\gamma_c\!\approx\!0.707$)", xy=(10.0, 25/36), xytext=(9.2, 0.45),
                 arrowprops=dict(arrowstyle="->", lw=0.85, color="#1f77b4"), fontsize=8.0, color="#1f77b4")

    ax2.set_xlim(0.3, 18.0)
    ax2.set_ylim(0.0, 1.03)
    ax2.set_xlabel(r"Inter-shell RG coupling $g$ (SQRT rates $\alpha=g/\sqrt{z},\,\beta=g\sqrt{z}$)")
    ax2.set_ylabel(r"Boltzmann fugacity $z \in (0, 1]$")
    ax2.set_title(r"(b) $W(B_3)$-Selective Dephasing Healing on $G_{\mathrm{RG}}(F_4;\alpha,\beta;\gamma)$")
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.6)

    fig.savefig(OUT / "fig2_hypercube_healing_and_wf4_selective_dephasing.pdf", dpi=300)
    fig.savefig(OUT / "fig2_hypercube_healing_and_wf4_selective_dephasing.png", dpi=200)
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("FIGURES GENERATED SUCCESSFULLY!")
