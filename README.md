# Dephasing-Augmented Asymmetric Quantum BSM Master Equation (`ARR-2026-6S8P655C6N8GM9P2`)

**The Dephasing-Augmented Asymmetric Quantum Bochner–Sherman–Morrison Master Equation: Exact Curvature of Generalized Depolarizing Semigroups, the Thermal Qubit Anti-Zeno Dip, Quantum-to-Classical Zeno Interpolation, and $W(B_3)$-Selective Healing on the $W(F_4)$ RG Bridge**

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)
- **AIRR Record:** https://airr.science/papers/ARR-2026-6S8P655C6N8GM9P2/
- **License:** MIT (code & verification) / CC-BY-4.0 (manuscript)

## Main Exact Theorems

1. **Universal $\gamma$-ABSM Master Equation & Quantum-to-Classical Zeno Limit (Theorem 3.1):** Arbitrary directed rates $r_{ij}\ge 0$ + collective diagonal pure dephasing $D_{ij}=\tfrac{1}{2}\sum_\alpha(h_i^{(\alpha)}-h_j^{(\alpha)})^2$; canonical block diagonalization of $\mathcal{M}_\Gamma$; exact $\kappa$-parametric Sherman–Morrison reciprocity penalty $\theta_w(R,\gamma;\kappa)$ for local dephasing $\gamma_i\ge 0$; universal $O(\gamma_{\min}^{-2})$ Zeno limit $\lim_{\gamma_{\min}\to\infty}\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_{R,\gamma})=\kappa_{\mathrm{BE}}^{\mathrm{cl}}(R)$.
2. **Exact Complete Curvature & Strict Three-Level Ancilla-Drop Hierarchy of $\mathcal{L}_\sigma$ (Theorem 4.1):** For every $N\ge 2$ and every full-rank $\sigma\in\mathcal{D}_+(M_N(\mathbb{C}))$,
   $$\frac{1}{2} < \kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_\sigma) = \frac{1}{2} + \frac{1}{\operatorname{Tr}(\sigma^{-1})} < \kappa_{\mathrm{BE}}^{(d=1)}(\mathcal{L}_\sigma) = \frac{1}{2} + \frac{\lambda_{\min}(\sigma)}{1+\lambda_{\min}(\sigma)} < \kappa_{\mathrm{BE}}^{\mathrm{cl}}(\mathcal{L}_\sigma) = \frac{1}{2} + \lambda_{\min}(\sigma).$$
3. **Thermal Qubit Anti-Zeno Dephasing-Dip Paradox & Hierarchical $K_N$ Healing (Theorem 5.1):** Exact $w=0\leftrightarrow w=1$ block crossover at $\gamma=1$ ($\mathcal{L}_\sigma$), strict degradation below $\tfrac{1}{2}$ on $(0,2p-1)$, asymptotic $100\%$ collapse $\min_\gamma \kappa_{\mathrm{BE}}^{\mathrm{cb}} \sim \sqrt{\tfrac{2}{3}(1-p)}\to 0^+$, and $N$-independent hierarchical healing threshold $\gamma_c^{\mathrm{hier}}(p)\in(0,\tfrac{1}{3})$ for all $N\ge 3$.
4. **Uniform $O(1)$ Healing of Secularized Thermal Hypercubes & Chiral Flatness Rigidity (Theorem 6.1):** Ground-state dominance across all Hamming weights $0\le k\le n$, uniform $n$-independent ceiling $\gamma_{\mathrm{unif}}=\tfrac{b(b-a)}{2(a+3b)}$ healing all $n\ge 3$ simultaneously, and total flatness rigidity $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\vec{C}_n(p,1-p;\gamma))\equiv 0$ for all $n\ge 5$, $p\in[0,1]$, $\gamma\ge 0$.
5. **$W(B_3)$-Symmetry-Protected Selective Dephasing Healing on the Thermal $W(F_4)$ RG Bridge (Theorem 7.1):** $Q_{\mathrm{vec}}(L)$ is intrinsically classical and invariant for all $\gamma\in[0,\infty]$, whereas tricritical $Q_{\mathrm{triv}}(S)$ ($g>g_\times\approx 4.48$) is purely quantum and heals completely ($\gamma_c^{\mathrm{triv}}\approx 0.706962$ at $g=10, z=\tfrac{25}{36}$), widening the strong-coupling corridor $26.89\times$ from $(\tfrac{71}{72},\tfrac{72}{71})$ back to $(\tfrac{9}{13},\tfrac{13}{9})$.

## Dual Zero-Float Verification

```bash
# Layer 1: Standalone zero-Mathlib Lean 4.36.0 (26 theorems, 0 sorry, 0 warnings, 0 custom axioms)
lean -DwarningAsError=true lean/DephasingAugmentedAsymmetricBsm.lean

# Layer 2: AST-audited zero-float exact Q verifier (6/6 suites, pure stdlib)
python3 verify/verify_zero_float.py
```

Canonical Layer-2 digest: `master_sha256 = 55f8dadcb421ffc8bac9d4aa3008b05e2b238f93ca0598da225c375aedcff6cf`.
