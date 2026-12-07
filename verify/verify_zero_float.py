#!/usr/bin/env python3
"""
Cycle 25 (`ARR-2026-6S8P655C6N8GM9P2`): Zero-Float Exact Rational Verification Suite
==================================================================================
Pure Python standard library (`fractions.Fraction`, `ast`, `hashlib`, `json`) — ZERO floats.

Certifies all 6 verification suites:
  Suite 1: Exact N^3 x N^3 rational Choi verification of the Universal gamma-ABSM Master
           Equation (arbitrary directed rates R + non-uniform local dephasing gamma_i AND
           collective dephasing D_{ij} = (h_i - h_j)^2 / 2) + Quantum-to-Classical Zeno limit
  Suite 2: Exact N^3 x N^3 rational Choi certification of k_BE^cb(L_sigma) = 1/2 + 1/Tr(sigma^{-1})
           across 8 states (N=2,3,4), exact entangled witness saturation, & d=1 ancilla drop
  Suite 3: Exact rational Choi & 2x2 pencil verification of the Thermal Qubit Anti-Zeno
           Dephasing-Dip Paradox on L_{K_2(pi; gamma)} & Universal Hierarchical Healing of K_N
  Suite 4: Exact rational certification of Uniform O(1) Minimal Dephasing Healing of
           Secularized Thermal Hypercubes L_{Q_n}(a, b; gamma) (n=2,3,4, all Hamming weights)
           + full 64x64 Choi check of Q_2(1,7) at gamma=1/2 + Chiral C_{5..7} flatness rigidity
  Suite 5: Exact 14x14 rational LDL^T inertia certification of W(B_3)-Symmetry-Protected
           Selective Dephasing Healing on G_RG(F_4; al, be; gamma): unhealable Q_vec(L) at
           (g=27/10, z=1/4), healed tricritical Q_triv(S) at (g=10, z=25/36) bracketed in
           (7069/10000, 7070/10000), and strong-coupling g=20, z=4/5 corridor widening
  Suite 6: Strict AST zero-float self-audit (`ZERO_FLOAT_AST_CLEAN`) + canonical master_sha256
"""

import ast
import hashlib
import json
from fractions import Fraction
from pathlib import Path

ZERO = Fraction(0)
ONE = Fraction(1)
TWO = Fraction(2)
HALF = Fraction(1, 2)


# ==============================================================================
# EXACT RATIONAL LINEAR ALGEBRA (SYLVESTER LDL^T INERTIA)
# ==============================================================================

def symmetric_ldlt_inertia(mat):
    """Exact Bunch-Kaufman / Sylvester LDL^T inertia (n_pos, n_neg, n_zero) over Q."""
    n = len(mat)
    A = [[mat[i][j] for j in range(n)] for i in range(n)]
    n_pos = n_neg = n_zero = 0
    k = 0
    while k < n:
        piv = -1
        for i in range(k, n):
            if A[i][i] != ZERO:
                piv = i
                break
        if piv != -1:
            if piv != k:
                A[k], A[piv] = A[piv], A[k]
                for r in range(n):
                    A[r][k], A[r][piv] = A[r][piv], A[r][k]
            d = A[k][k]
            if d > ZERO:
                n_pos += 1
            else:
                n_neg += 1
            for i in range(k + 1, n):
                lik = A[i][k]
                if lik == ZERO:
                    continue
                fac = lik / d
                for j in range(i, n):
                    val = A[i][j] - fac * A[k][j]
                    A[i][j] = val
                    A[j][i] = val
            k += 1
        else:
            # All remaining diagonals are 0: look for nonzero off-diagonal 2x2 block
            p_i = p_j = -1
            for i in range(k, n):
                for j in range(i + 1, n):
                    if A[i][j] != ZERO:
                        p_i, p_j = i, j
                        break
                if p_i != -1:
                    break
            if p_i == -1:
                n_zero += n - k
                break
            if p_i != k:
                A[k], A[p_i] = A[p_i], A[k]
                for r in range(n):
                    A[r][k], A[r][p_i] = A[r][p_i], A[r][k]
                if p_j == k:
                    p_j = p_i
            if p_j != k + 1:
                A[k + 1], A[p_j] = A[p_j], A[k + 1]
                for r in range(n):
                    A[r][k + 1], A[r][p_j] = A[r][p_j], A[r][k + 1]
            # 2x2 block [[0, b], [b, 0]] has inertia (1, 1, 0)
            b = A[k][k + 1]
            n_pos += 1
            n_neg += 1
            for i in range(k + 2, n):
                v0 = A[i][k]
                v1 = A[i][k + 1]
                if v0 == ZERO and v1 == ZERO:
                    continue
                for j in range(i, n):
                    w0 = A[j][k]
                    w1 = A[j][k + 1]
                    val = A[i][j] - (v1 * w0 + v0 * w1) / b
                    A[i][j] = val
                    A[j][i] = val
            k += 2
    assert n_pos + n_neg + n_zero == n
    return (n_pos, n_neg, n_zero)


def exact_full_choi_dephasing_inertia(R, D_deph, kappa):
    """Exact N^3 x N^3 rational Choi inertia of M_{Gamma_2} - kappa * M_Gamma for (R, D_deph)."""
    N = len(R)
    d = [sum(R[i][j] for j in range(N) if j != i) for i in range(N)]

    def L_op(X):
        out = [[ZERO] * N for _ in range(N)]
        for i in range(N):
            out[i][i] = sum(R[i][k] * (X[k][k] - X[i][i]) for k in range(N) if k != i)
            for j in range(N):
                if i != j:
                    out[i][j] = -(HALF * (d[i] + d[j]) + D_deph[i][j]) * X[i][j]
        return out

    def mulT(A, B):
        return [[sum(A[k][i] * B[k][j] for k in range(N)) for j in range(N)] for i in range(N)]

    def Gam(A, B, LA, LB):
        T1 = L_op(mulT(A, B))
        T2 = mulT(LA, B)
        T3 = mulT(A, LB)
        return [[HALF * (T1[i][j] - T2[i][j] - T3[i][j]) for j in range(N)] for i in range(N)]

    E = [[[[ONE if (i == a and j == b) else ZERO for j in range(N)] for i in range(N)]
          for b in range(N)] for a in range(N)]
    LE = [[L_op(E[a][b]) for b in range(N)] for a in range(N)]
    L2E = [[L_op(LE[a][b]) for b in range(N)] for a in range(N)]

    dim = N * N * N
    M_diff = [[ZERO] * dim for _ in range(dim)]
    for a in range(N):
        for b in range(N):
            for c in range(N):
                for dd in range(N):
                    G = Gam(E[a][b], E[c][dd], LE[a][b], LE[c][dd])
                    LG = L_op(G)
                    G1 = Gam(LE[a][b], E[c][dd], L2E[a][b], LE[c][dd])
                    G2 = Gam(E[a][b], LE[c][dd], LE[a][b], L2E[c][dd])
                    for p in range(N):
                        i1 = (a * N + b) * N + p
                        for q in range(N):
                            i2 = (c * N + dd) * N + q
                            M_diff[i1][i2] = HALF * (LG[p][q] - G1[p][q] - G2[p][q]) - kappa * G[p][q]
    for i in range(dim):
        for j in range(i + 1, dim):
            assert M_diff[i][j] == M_diff[j][i], f"Asymmetric Choi at ({i},{j})"
    return symmetric_ldlt_inertia(M_diff)


def build_classical_S_and_D(R, w):
    """Return exact rational classical Cartan block S_cl^(w) (= 2*D^{1/2}(M_bare - M_2hop)D^{1/2}),
    D_diag = [r_{wj}], nbrs, rho_all, d_all."""
    N = len(R)
    d = [sum(R[i][j] for j in range(N) if j != i) for i in range(N)]
    R2 = [[sum(R[i][m] * R[m][j] for m in range(N)) for j in range(N)] for i in range(N)]
    rho = [R2[i][i] for i in range(N)]
    nbrs = [j for j in range(N) if j != w and R[w][j] > ZERO]
    non_nbrs = [k for k in range(N) if k != w and R[w][k] == ZERO]
    m = len(nbrs)
    S_cl = [[ZERO] * m for _ in range(m)]
    D_diag = [R[w][j] for j in nbrs]

    for a, j in enumerate(nbrs):
        S_cl[a][a] = R[w][j] * (Fraction(3) * d[j] - d[w]) * HALF + R[w][j] * R[w][j] + R2[w][j] * HALF
        for b, jp in enumerate(nbrs):
            if a != b:
                S_cl[a][b] = R[w][j] * R[w][jp] - R[w][j] * R[j][jp] - R[w][jp] * R[jp][j]
    for k in non_nbrs:
        denom = R2[w][k]
        if denom > ZERO:
            v = [R[w][j] * R[j][k] for j in nbrs]
            fac = TWO / denom
            for a in range(m):
                if v[a] == ZERO:
                    continue
                for b in range(m):
                    if v[b] == ZERO:
                        continue
                    S_cl[a][b] -= fac * v[a] * v[b]
    return S_cl, D_diag, nbrs, rho, d, R2


def gamma_absm_local_check(R, gamma_vec, kappa):
    """Exact gamma-ABSM Master Equation PSD check for arbitrary directed R and local dephasing gamma_i >= 0.
    Returns (is_psd, min_1x1_scalar, block_details)."""
    N = len(R)
    d = [sum(R[i][j] for j in range(N) if j != i) for i in range(N)]
    R2 = [[sum(R[i][m] * R[m][j] for m in range(N)) for j in range(N)] for i in range(N)]
    rho = [R2[i][i] for i in range(N)]

    # 1) Check all N(N-1)^2 1x1 off-diagonal coherence scalars
    min_1x1 = None
    for a in range(N):
        for b in range(N):
            if a == b:
                continue
            for p in range(N):
                if p == b or R[p][b] == ZERO:
                    continue
                val = d[a] + HALF * (d[b] - d[p]) + R2[p][b] / (TWO * R[p][b]) + gamma_vec[a] + gamma_vec[b]
                if min_1x1 is None or val < min_1x1:
                    min_1x1 = val
    if min_1x1 is not None and min_1x1 < kappa:
        return False, min_1x1, {"fail": "1x1_coherence"}

    # 2) Check all N Cartan-coherence blocks via exact kappa-parametric Sherman-Morrison!
    details = []
    for w in range(N):
        S_cl, D_diag, nbrs, _, _, _ = build_classical_S_and_D(R, w)
        m = len(nbrs)
        gw = gamma_vec[w]
        dw = d[w]
        phi_w = rho[w] + gw * (gw + TWO * dw - TWO * kappa)
        psi_list = [rho[mm] + gamma_vec[mm] * (gamma_vec[mm] + TWO * gw + TWO * dw - TWO * kappa)
                    for mm in range(N) if mm != w]
        # Check coherence block A'_coh - kappa G'_coh = (1/4)(diag(psi) + phi_w 1 1^T)
        if any(ps < ZERO for ps in psi_list):
            return False, min_1x1, {"fail": f"psi_neg_at_w={w}"}
        zeros_psi = [ps for ps in psi_list if ps == ZERO]
        if len(zeros_psi) > 0:
            # Singular coherence limit (e.g. gamma=0 with some rho_m=0)
            if phi_w < ZERO:
                return False, min_1x1, {"fail": f"phi_neg_singular_w={w}"}
            if rho[w] == ZERO:
                theta_w = ZERO
            else:
                if phi_w == ZERO:
                    return False, min_1x1, {"fail": f"singular_range_fail_w={w}"}
                theta_w = ONE / phi_w
        else:
            S_inv = sum(ONE / ps for ps in psi_list)
            den_sm = ONE + phi_w * S_inv
            if den_sm <= ZERO:
                return False, min_1x1, {"fail": f"coh_block_not_pd_w={w}"}
            theta_w = S_inv / den_sm
        u = [R[w][j] * R[j][w] for j in nbrs]
        S_shift = [[S_cl[a][b] - TWO * theta_w * u[a] * u[b] - (kappa * D_diag[a] if a == b else ZERO)
                    for b in range(m)] for a in range(m)]
        inert = symmetric_ldlt_inertia(S_shift)
        details.append({"w": w, "inertia": list(inert)})
        if inert[1] > 0:
            return False, min_1x1, {"fail": f"cartan_neg_w={w}", "inertia": list(inert)}
    return True, min_1x1, details


# ==============================================================================
# SUITE 1: EXACT N^3 x N^3 CHOI vs GAMMA-ABSM MASTER EQUATION & ZENO LIMIT
# ==============================================================================

def run_suite_1():
    out = {}
    cases = [
        ("asym_N3_nonunif_local",
         [[ZERO, Fraction(3, 2), Fraction(1, 2)],
          [Fraction(2, 1), ZERO, Fraction(3, 4)],
          [Fraction(1, 3), Fraction(5, 4), ZERO]],
         [Fraction(1, 2), Fraction(3, 4), Fraction(1, 5)],
         Fraction(109, 100), Fraction(110, 100)),
        ("chiral_C3_p4_5_local",
         [[ZERO, Fraction(4, 5), Fraction(1, 5)],
          [Fraction(1, 5), ZERO, Fraction(4, 5)],
          [Fraction(4, 5), Fraction(1, 5), ZERO]],
         [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)],
         Fraction(75, 100), Fraction(76, 100)),
        ("thermal_K3_6_3_1_gam_half",
         [[ZERO, Fraction(3, 10), Fraction(1, 10)],
          [Fraction(6, 10), ZERO, Fraction(1, 10)],
          [Fraction(6, 10), Fraction(3, 10), ZERO]],
         [Fraction(3, 10), Fraction(3, 20), Fraction(1, 20)],
         Fraction(405, 1000), Fraction(406, 1000)),
        ("unidirectional_C3_local",
         [[ZERO, ONE, ZERO], [ZERO, ZERO, ONE], [ONE, ZERO, ZERO]],
         [Fraction(1, 3), Fraction(1, 2), Fraction(2, 3)],
         ZERO, Fraction(1, 100)),
    ]
    for name, R, gvec, k_lo, k_hi in cases:
        N = len(R)
        D_loc = [[HALF * (gvec[i] + gvec[j]) if i != j else ZERO for j in range(N)] for i in range(N)]
        # Verify exact agreement between full N^3 x N^3 Choi and gamma-ABSM at BOTH k_lo (PSD) and k_hi (indef)!
        in_lo = exact_full_choi_dephasing_inertia(R, D_loc, k_lo)
        in_hi = exact_full_choi_dephasing_inertia(R, D_loc, k_hi)
        ok_lo, min1_lo, _ = gamma_absm_local_check(R, gvec, k_lo)
        ok_hi, min1_hi, _ = gamma_absm_local_check(R, gvec, k_hi)
        assert in_lo[1] == 0 and ok_lo, f"{name} k_lo mismatch: choi={in_lo}, absm={ok_lo}"
        assert in_hi[1] > 0 and (not ok_hi), f"{name} k_hi mismatch: choi={in_hi}, absm={ok_hi}"
        out[name] = {
            "k_lo": str(k_lo), "choi_lo": list(in_lo), "absm_lo": ok_lo,
            "k_hi": str(k_hi), "choi_hi": list(in_hi), "absm_hi": ok_hi,
        }

    # Collective (rank-1 Euclidean) dephasing check: H = diag(0, 1, 3) => D_{ij} = (h_i - h_j)^2 / 2
    h_vec = [ZERO, ONE, Fraction(3)]
    D_coll = [[HALF * (h_vec[i] - h_vec[j]) ** 2 for j in range(3)] for i in range(3)]
    R_k3 = [[ZERO, Fraction(3, 10), Fraction(1, 10)],
            [Fraction(6, 10), ZERO, Fraction(1, 10)],
            [Fraction(6, 10), Fraction(3, 10), ZERO]]
    in_c_lo = exact_full_choi_dephasing_inertia(R_k3, D_coll, Fraction(45, 100))
    in_c_hi = exact_full_choi_dephasing_inertia(R_k3, D_coll, Fraction(46, 100))
    assert in_c_lo[1] == 0 and in_c_hi[1] > 0
    out["collective_dephasing_H_0_1_3"] = {"in_lo": list(in_c_lo), "in_hi": list(in_c_hi)}

    # Zeno classical limit convergence on K_3(6/10, 3/10, 1/10): k_cl = 3/5 = 0.6000
    zeno = {}
    for g_val, k_test in [(Fraction(1), Fraction(59, 100)), (Fraction(10), Fraction(599, 1000)),
                          (Fraction(100), Fraction(59999, 100000))]:
        ok_z, _, _ = gamma_absm_local_check(R_k3, [g_val] * 3, k_test)
        ok_above, _, _ = gamma_absm_local_check(R_k3, [g_val] * 3, Fraction(6, 10))
        assert ok_z and (not ok_above), f"Zeno check failed at g={g_val}"
        zeno[f"g={g_val}"] = {"psd_at": str(k_test), "not_psd_at_kcl": True}
    out["zeno_classical_limit_K3"] = zeno
    return out


# ==============================================================================
# SUITE 2: EXACT UNIVERSAL k_BE^cb(L_sigma) = 1/2 + 1/Tr(sigma^{-1}) & ANCILLA DROP
# ==============================================================================

def run_suite_2():
    out = {}
    states = [
        ("N2_unif", [HALF, HALF]),
        ("N2_3_1", [Fraction(3, 4), Fraction(1, 4)]),
        ("N2_9_1", [Fraction(9, 10), Fraction(1, 10)]),
        ("N3_unif", [Fraction(1, 3)] * 3),
        ("N3_6_3_1", [Fraction(6, 10), Fraction(3, 10), Fraction(1, 10)]),
        ("N3_90_9_1", [Fraction(9, 10), Fraction(9, 100), Fraction(1, 100)]),
        ("N4_unif", [Fraction(1, 4)] * 4),
        ("N4_50_30_15_5", [Fraction(50, 100), Fraction(30, 100), Fraction(15, 100), Fraction(5, 100)]),
    ]
    eps = Fraction(1, 100000)
    for name, pi in states:
        N = len(pi)
        assert sum(pi) == ONE
        Sig = sum(ONE / p for p in pi)
        k_exact = HALF + ONE / Sig
        k_d1 = HALF + min(pi) / (ONE + min(pi))
        k_cl = HALF + min(pi)
        assert HALF < k_exact < k_d1 < k_cl
        R = [[pi[j] if i != j else ZERO for j in range(N)] for i in range(N)]
        D_s = [[HALF * (pi[i] + pi[j]) if i != j else ZERO for j in range(N)] for i in range(N)]
        # Full N^3 x N^3 Choi verification at EXACT k_exact (PSD!) and k_exact + eps (INDEFINITE!)
        in_ex = exact_full_choi_dephasing_inertia(R, D_s, k_exact)
        in_hi = exact_full_choi_dephasing_inertia(R, D_s, k_exact + eps)
        # Note: at exact k_exact, ALL N blocks hit zero simultaneously, adding N to nullity!
        assert in_ex[1] == 0, f"{name}: not PSD at exact k_exact={k_exact}: {in_ex}"
        assert in_hi[1] >= N, f"{name}: expected >= {N} neg eigs at k_exact+eps, got {in_hi}"
        # Also verify gamma-ABSM agrees identically!
        ok_lo, _, _ = gamma_absm_local_check(R, pi, k_exact - eps)
        ok_hi, _, _ = gamma_absm_local_check(R, pi, k_exact + eps)
        assert ok_lo and (not ok_hi)
        # Explicitly construct entangled witness X^(0) = sum_b pi_b^{-1} E_{0b} otimes |e_0><e_b| in M_N(M_N(Q))
        # and evaluate <Phi, Gamma_2^{L_sigma otimes id_N}(X^(0), X^(0)) Phi> / <Phi, Gamma^{L_sigma otimes id_N}(X^(0), X^(0)) Phi>
        # directly on |Phi> = sum_j |e_j> otimes |e_j> in exact Q arithmetic!
        dim_w = N * N
        Xw = [[ZERO] * dim_w for _ in range(dim_w)]
        for b in range(N):
            # Block (0, b) has entry (row=0, col=b) = 1/pi[b]
            Xw[0 * N + 0][b * N + b] = ONE / pi[b]

        def L_tens_id(A):
            # (L_sigma otimes id_N)(A) = (I_N otimes sum_i pi_i A_{ii}) - A
            B = [[ZERO] * N for _ in range(N)]
            for i in range(N):
                for r in range(N):
                    for c in range(N):
                        B[r][c] += pi[i] * A[i * N + r][i * N + c]
            res = [[ZERO] * dim_w for _ in range(dim_w)]
            for i in range(N):
                for r in range(N):
                    for c in range(N):
                        res[i * N + r][i * N + c] = B[r][c] - A[i * N + r][i * N + c]
            for i in range(N):
                for j in range(N):
                    if i != j:
                        for r in range(N):
                            for c in range(N):
                                res[i * N + r][j * N + c] = -A[i * N + r][j * N + c]
            return res

        def mat_mulT(A, B):
            return [[sum(A[k][i] * B[k][j] for k in range(dim_w)) for j in range(dim_w)] for i in range(dim_w)]

        def Gam_w(A, B):
            LA = L_tens_id(A)
            LB = L_tens_id(B)
            T1 = L_tens_id(mat_mulT(A, B))
            T2 = mat_mulT(LA, B)
            T3 = mat_mulT(A, LB)
            return [[HALF * (T1[i][j] - T2[i][j] - T3[i][j]) for j in range(dim_w)] for i in range(dim_w)]

        Gw = Gam_w(Xw, Xw)
        LXw = L_tens_id(Xw)
        T1_2 = L_tens_id(Gw)
        T2_2 = Gam_w(LXw, Xw)
        T3_2 = Gam_w(Xw, LXw)
        G2w = [[HALF * (T1_2[i][j] - T2_2[i][j] - T3_2[i][j]) for j in range(dim_w)] for i in range(dim_w)]
        # Evaluate <Phi, M Phi> for |Phi> = sum_j |e_j> otimes |e_j> (indices j*N + j)
        phi_idx = [j * N + j for j in range(N)]
        exp_G = sum(Gw[i][j] for i in phi_idx for j in phi_idx)
        exp_G2 = sum(G2w[i][j] for i in phi_idx for j in phi_idx)
        assert exp_G > ZERO and exp_G2 / exp_G == k_exact, f"{name}: witness ratio {exp_G2}/{exp_G} != {k_exact}"
        out[name] = {
            "Tr_sigma_inv": str(Sig),
            "k_cb_exact": str(k_exact),
            "k_d1_exact": str(k_d1),
            "k_cl_exact": str(k_cl),
            "witness_exp_G": str(exp_G),
            "witness_exp_G2": str(exp_G2),
            "witness_ratio": str(exp_G2 / exp_G),
            "choi_at_exact": list(in_ex),
            "choi_above_exact": list(in_hi),
        }
    return out


# ==============================================================================
# SUITE 3: THERMAL QUBIT ANTI-ZENO DIP PARADOX & K_N HIERARCHICAL HEALING
# ==============================================================================

def run_suite_3():
    out = {}
    # 3a) Full 8x8 Choi verification of thermal qubit K_2(pi; gamma) anti-Zeno dip!
    p34 = [Fraction(3, 4), Fraction(1, 4)]
    R2 = [[ZERO, Fraction(1, 4)], [Fraction(3, 4), ZERO]]
    dip_checks = {}
    for lbl, g_val, k_lo, k_hi in [
        ("g=0_const_half", ZERO, HALF, HALF + Fraction(1, 1000)),
        ("g=1_4_BELOW_HALF", Fraction(1, 4), Fraction(434, 1000), Fraction(436, 1000)),
        ("g=1_2_RECROSS_HALF", Fraction(1, 2), HALF, HALF + Fraction(1, 1000)),
        ("g=1_Lsigma_11_16", ONE, Fraction(11, 16), Fraction(11, 16) + Fraction(1, 1000)),
    ]:
        D2 = [[HALF * g_val * (p34[i] + p34[j]) if i != j else ZERO for j in range(2)] for i in range(2)]
        in_lo = exact_full_choi_dephasing_inertia(R2, D2, k_lo)
        in_hi = exact_full_choi_dephasing_inertia(R2, D2, k_hi)
        assert in_lo[1] == 0 and in_hi[1] > 0, f"{lbl}: lo={in_lo}, hi={in_hi}"
        dip_checks[lbl] = {"g": str(g_val), "k_lo": str(k_lo), "in_lo": list(in_lo), "k_hi": str(k_hi), "in_hi": list(in_hi)}
    # Deep low-temperature dip witness: p = 99/100, g = 8/100 -> k_cb < 9/100 (over 82% drop below 1/2!)
    p99 = [Fraction(99, 100), Fraction(1, 100)]
    R99 = [[ZERO, Fraction(1, 100)], [Fraction(99, 100), ZERO]]
    D99 = [[HALF * Fraction(8, 100) if i != j else ZERO for j in range(2)] for i in range(2)]
    in99_lo = exact_full_choi_dephasing_inertia(R99, D99, Fraction(86, 1000))
    in99_hi = exact_full_choi_dephasing_inertia(R99, D99, Fraction(87, 1000))
    assert in99_lo[1] == 0 and in99_hi[1] > 0
    dip_checks["p=99_100_g=8_100_deep_dip"] = {"in_lo_0.086": list(in99_lo), "in_hi_0.087": list(in99_hi)}
    out["thermal_qubit_anti_zeno_dip"] = dip_checks

    # 3b) Hierarchical K_3 healing under g_i = g*pi_i: pi = (3/4, 249/1000, 1/1000)
    pi_h = [Fraction(3, 4), Fraction(249, 1000), Fraction(1, 1000)]
    R_h = [[pi_h[j] if i != j else ZERO for j in range(3)] for i in range(3)]
    # At g=0: negative; at g=8/100: still negative; at g=9/100: HEALED (> 0)!
    ok_0, _, _ = gamma_absm_local_check(R_h, [ZERO] * 3, ZERO)
    ok_lo, _, _ = gamma_absm_local_check(R_h, [Fraction(8, 100) * p for p in pi_h], ZERO)
    ok_hi, _, _ = gamma_absm_local_check(R_h, [Fraction(9, 100) * p for p in pi_h], ZERO)
    assert (not ok_0) and (not ok_lo) and ok_hi
    out["K3_hierarchical_healing_p3_4"] = {
        "g=0_psd_at_0": ok_0, "g=0.08_psd_at_0": ok_lo, "g=0.09_psd_at_0": ok_hi
    }
    return out


# ==============================================================================
# SUITE 4: SECULARIZED HYPERCUBES L_{Q_n}(a, b; g) & CHIRAL CYCLE RIGIDITY
# ==============================================================================

def build_Qn_R(n, a, b):
    N = 1 << n
    R = [[ZERO] * N for _ in range(N)]
    for x in range(N):
        for bit in range(n):
            y = x ^ (1 << bit)
            R[x][y] = a if ((x >> bit) & 1) == 0 else b
    return R


def run_suite_4():
    out = {}
    # 4a) Full 64x64 exact rational Choi verification of Q_2(a=1, b=7; g) linear healing at g_c = 1/2!
    R_q2 = build_Qn_R(2, ONE, Fraction(7))
    q2_checks = {}
    for lbl, g_val, k_lo, k_hi in [
        ("g=0_neg1", ZERO, Fraction(-1), Fraction(-99, 100)),
        ("g=1_4_neg_half", Fraction(1, 4), Fraction(-1, 2), Fraction(-49, 100)),
        ("g=1_2_EXACT_HEAL", HALF, ZERO, Fraction(1, 100)),
        ("g=1_pos1", ONE, ONE, Fraction(101, 100)),
    ]:
        D_q2 = [[g_val if i != j else ZERO for j in range(4)] for i in range(4)]
        in_lo = exact_full_choi_dephasing_inertia(R_q2, D_q2, k_lo)
        in_hi = exact_full_choi_dephasing_inertia(R_q2, D_q2, k_hi)
        assert in_lo[1] == 0 and in_hi[1] > 0, f"Q2 {lbl}: lo={in_lo}, hi={in_hi}"
        q2_checks[lbl] = {"g": str(g_val), "k_lo": str(k_lo), "in_lo": list(in_lo), "in_hi": list(in_hi)}
    out["Q2_1_7_full_64x64_choi"] = q2_checks

    # 4b) Q_3(1,3) and Q_4(1,3) all-Hamming-weight Cartan healing brackets + uniform O(1) bound b(b-a)/(2(a+3b))!
    qn_heal = {}
    for n, a, b, g_lo, g_hi in [
        (3, ONE, Fraction(3), Fraction(738, 10000), Fraction(739, 10000)),
        (4, ONE, Fraction(3), Fraction(1828, 10000), Fraction(1829, 10000)),
    ]:
        R = build_Qn_R(n, a, b)
        N = 1 << n
        g_unif = b * (b - a) / (TWO * (a + Fraction(3) * b))  # = 3/10 for a=1, b=3
        ok_lo, _, _ = gamma_absm_local_check(R, [g_lo] * N, ZERO)
        ok_hi, _, _ = gamma_absm_local_check(R, [g_hi] * N, ZERO)
        ok_unif, _, _ = gamma_absm_local_check(R, [g_unif] * N, ZERO)
        assert (not ok_lo) and ok_hi and ok_unif
        qn_heal[f"Q_{n}({a},{b})"] = {
            "g_lo": str(g_lo), "psd_lo": ok_lo,
            "g_hi": str(g_hi), "psd_hi": ok_hi,
            "g_unif_O1": str(g_unif), "psd_unif": ok_unif,
        }
    out["Qn_all_k_healing"] = qn_heal

    # 4c) Chiral cycles C_5, C_6, C_7 flatness rigidity under arbitrary dephasing
    chiral = {}
    for n in [5, 6, 7]:
        for p in [HALF, Fraction(4, 5)]:
            q = ONE - p
            R = [[ZERO] * n for _ in range(n)]
            for i in range(n):
                R[i][(i + 1) % n] = p
                R[i][(i - 1) % n] = q
            S_cl, _, _, _, _, _ = build_classical_S_and_D(R, 0)
            in_cl = symmetric_ldlt_inertia(S_cl)
            assert in_cl == (1, 0, 1), f"C_{n}(p={p}) classical not rank-1 flat: {in_cl}"
            ok0, _, _ = gamma_absm_local_check(R, [Fraction(5)] * n, ZERO)
            ok_pos, _, _ = gamma_absm_local_check(R, [Fraction(5)] * n, Fraction(1, 1000))
            assert ok0 and (not ok_pos)
            chiral[f"C_{n}_p={p}"] = {"classical_inertia": list(in_cl), "g=5_psd_0": ok0, "g=5_psd_pos": ok_pos}
    out["chiral_flatness_rigidity"] = chiral
    return out


# ==============================================================================
# SUITE 5: W(B_3)-SYMMETRY-PROTECTED SELECTIVE DEPHASING HEALING ON W(F_4) RG
# ==============================================================================

def build_F4_exact():
    """Exact 48 roots of F_4 in Z^4 (24 long squared-norm 8, 24 short squared-norm 4)."""
    long_r = []
    for i in range(4):
        for j in range(i + 1, 4):
            for s1 in (-2, 2):
                for s2 in (-2, 2):
                    v = [0, 0, 0, 0]
                    v[i] = s1
                    v[j] = s2
                    long_r.append(tuple(v))
    short_r = []
    for i in range(4):
        for s in (-2, 2):
            v = [0, 0, 0, 0]
            v[i] = s
            short_r.append(tuple(v))
    for s0 in (-1, 1):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                for s3 in (-1, 1):
                    short_r.append((s0, s1, s2, s3))
    roots = long_r + short_r
    assert len(roots) == 48
    A_LL = [[0] * 48 for _ in range(48)]
    A_SS60 = [[0] * 48 for _ in range(48)]
    A_LS = [[0] * 48 for _ in range(48)]
    A_SL = [[0] * 48 for _ in range(48)]
    for i in range(48):
        for j in range(48):
            if i == j:
                continue
            dot = sum(roots[i][k] * roots[j][k] for k in range(4))
            if i < 24 and j < 24 and dot == 4:
                A_LL[i][j] = 1
            elif i >= 24 and j >= 24 and dot == 2:
                A_SS60[i][j] = 1
            elif i < 24 and j >= 24 and dot == 4:
                A_LS[i][j] = 1
            elif i >= 24 and j < 24 and dot == 4:
                A_SL[i][j] = 1
    return roots, A_LL, A_SS60, A_LS, A_SL


def build_RG_R(A_LL, A_SS60, A_LS, A_SL, al, be):
    return [[HALF * (A_LL[i][j] + A_SS60[i][j]) + al * A_LS[i][j] + be * A_SL[i][j]
             for j in range(48)] for i in range(48)]


def wf4_block_inertia_at_gamma(R, w, g_val):
    """Exact 14x14 rational LDL^T inertia of M^{(w)}(g; kap=0) on G_RG(F_4; al, be; g).
    Pass g_val=None for classical Zeno limit g -> infinity (theta = 0)."""
    S_cl, _, nbrs, rho, d, _ = build_classical_S_and_D(R, w)
    m = len(nbrs)
    if g_val is None:
        return symmetric_ldlt_inertia(S_cl)
    psi = rho[w] + g_val * (Fraction(3) * g_val + TWO * d[w])
    phi = rho[w] + g_val * (g_val + TWO * d[w])
    th_g = Fraction(47) / (psi + Fraction(47) * phi)
    u = [R[w][j] * R[j][w] for j in nbrs]
    S_g = [[S_cl[a][b] - TWO * th_g * u[a] * u[b] for b in range(m)] for a in range(m)]
    return symmetric_ldlt_inertia(S_g)


def run_suite_5():
    out = {}
    _, A_LL, A_SS60, A_LS, A_SL = build_F4_exact()

    # 5a) Unhealable classical Q_vec(L) phase: g = 27/10, z = 1/4 => al = 27/5, be = 27/20
    R_vec = build_RG_R(A_LL, A_SS60, A_LS, A_SL, Fraction(27, 5), Fraction(27, 20))
    vec_res = {}
    for lbl, gv in [("g=0", ZERO), ("g=1", ONE), ("g=10", Fraction(10)), ("g=inf_classical", None)]:
        inL = wf4_block_inertia_at_gamma(R_vec, 0, gv)
        inS = wf4_block_inertia_at_gamma(R_vec, 24, gv)
        assert inL == (11, 3, 0), f"Q_vec(L) must remain (11,3,0) at {lbl}, got {inL}"
        vec_res[lbl] = {"w_L": list(inL), "w_S": list(inS)}
    assert vec_res["g=0"]["w_S"] == [13, 1, 0] and vec_res["g=inf_classical"]["w_S"] == [14, 0, 0]
    out["unhealable_Qvec_phase_g27_10_z1_4"] = vec_res

    # 5b) Purely quantum tricritical Q_triv(S) phase: g = 10, z = 25/36 => al = 12, be = 25/3
    #     Certify exact healing bracket g_c^triv in (7069/10000, 7070/10000)!
    R_tc = build_RG_R(A_LL, A_SS60, A_LS, A_SL, Fraction(12), Fraction(25, 3))
    tc_res = {}
    for lbl, gv, expS in [
        ("g=0", ZERO, (13, 1, 0)),
        ("g=7069_10000_below", Fraction(7069, 10000), (13, 1, 0)),
        ("g=7070_10000_HEALED", Fraction(7070, 10000), (14, 0, 0)),
        ("g=inf_classical", None, (14, 0, 0)),
    ]:
        inL = wf4_block_inertia_at_gamma(R_tc, 0, gv)
        inS = wf4_block_inertia_at_gamma(R_tc, 24, gv)
        assert inL == (14, 0, 0) and inS == expS, f"Tricritical {lbl}: L={inL}, S={inS}"
        tc_res[lbl] = {"w_L": list(inL), "w_S": list(inS)}
    out["healed_tricritical_Qtriv_phase_g10_z25_36"] = tc_res

    # 5c) Strong-coupling corridor widening witness: g = 20, z = 81/100 (inside (9/13, 71/72)!)
    #     Rational sqrt(z) = 9/10 => z = 81/100 in (9/13=0.6923, 71/72=0.9861): al = 200/9, be = 18
    R_sc = build_RG_R(A_LL, A_SS60, A_LS, A_SL, Fraction(200, 9), Fraction(18))
    inL_0 = wf4_block_inertia_at_gamma(R_sc, 0, ZERO)
    inS_0 = wf4_block_inertia_at_gamma(R_sc, 24, ZERO)
    inL_inf = wf4_block_inertia_at_gamma(R_sc, 0, None)
    inS_inf = wf4_block_inertia_at_gamma(R_sc, 24, None)
    assert inL_0 == (14, 0, 0) and inS_0 == (13, 1, 0)
    assert inL_inf == (14, 0, 0) and inS_inf == (14, 0, 0)
    out["strong_coupling_corridor_widening_g20_z81_100"] = {
        "g=0_L": list(inL_0), "g=0_S": list(inS_0),
        "g=inf_L": list(inL_inf), "g=inf_S": list(inS_inf),
    }
    return out


# ==============================================================================
# SUITE 6: STRICT AST ZERO-FLOAT AUDIT
# ==============================================================================

def run_suite_6_ast_audit():
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    violations = []
    banned_names = {"float", "complex", "numpy", "np", "scipy", "math", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"Line {node.lineno}: float/complex literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_names:
                    violations.append(f"Line {node.lineno}: banned import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_names:
                violations.append(f"Line {node.lineno}: banned from-import {node.module}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in {"float", "complex"}:
                violations.append(f"Line {node.lineno}: banned call {node.func.id}()")
    assert not violations, f"AST zero-float audit FAILED: {violations}"
    return {"status": "ZERO_FLOAT_AST_CLEAN", "violations": 0}


def main():
    cert = {
        "arr_id": "ARR-2026-6S8P655C6N8GM9P2",
        "cycle": 25,
        "suite_1_gamma_absm_choi_and_zeno": run_suite_1(),
        "suite_2_exact_Lsigma_and_ancilla_drop": run_suite_2(),
        "suite_3_thermal_qubit_dip_and_KN_healing": run_suite_3(),
        "suite_4_hypercube_healing_and_chiral_rigidity": run_suite_4(),
        "suite_5_wf4_selective_dephasing_healing": run_suite_5(),
        "suite_6_ast_audit": run_suite_6_ast_audit(),
    }
    canonical = json.dumps(cert, sort_keys=True, separators=(",", ":")).encode("utf-8")
    master_sha256 = hashlib.sha256(canonical).hexdigest()
    cert["master_sha256"] = master_sha256
    out_path = Path(__file__).parent / "c25_exact_certificate.json"
    out_path.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("ALL 6 ZERO-FLOAT EXACT Q SUITES PASSED!")
    print(f"AST_AUDIT={cert['suite_6_ast_audit']['status']}")
    print(f"master_sha256={master_sha256}")


if __name__ == "__main__":
    main()
