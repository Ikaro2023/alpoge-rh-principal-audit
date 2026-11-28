import Mathlib
import GeneralizedWindowRH
import AbelianDedekindWindows

/-!
# Post-RH Abelian GRH Closure & Non-Abelian $S_3$ Cubic Frontier (`PostRHAbelianClosure.lean`)

Tasks **P2-05** (closing Paper 2's conditional `W_λ(G_z)` and abelian Dedekind GRH theorems
against Alpöge's formally verified RH / Dirichlet GRH endpoints) and **O-06** (formalizing the
post-Alpöge non-abelian $S_3$ cubic Dedekind frontier at $K = \mathbb{Q}(\alpha)$,
$f(x) = x^3 - x - 1$, $\Delta_K = -23$).

## Verbatim Alpöge Endpoint Provenance

Both the original 21 Nov 2026 archive (`leanprover-community-rh`, commit `79c751e0`,
`src/Statements.lean:3-16`, `src/Main.lean:4-12`) and the 25 Nov 2026 condensed edition
(`lsernau/grh-lean`, `grh/src/Main.lean:5-22`, `grh-compact/src/Main.lean:4-13`,
`src/Statements.lean:3-16`, `src/New/Main.lean:174-204`) prove the exact statements reproduced
verbatim below:

* `RiemannZetaZerosOnLine`:
  `∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2`
  (definitionally equal to Mathlib's `RiemannHypothesis`, proved as root-namespace
  `_root_.riemannHypothesis` in `src/Main.lean` and also exported by Paper 2's archive-linked live
  cut `AlpogeLiveCutPFCMStick.closedRH`).
* `DirichletLNonvanishingRightOfHalf` (`AlpogeDirichletGRHEndpoint`):
  `∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0`
  (proved as root-namespace `_root_.LFunction_ne_zero_of_half_lt_re` in `src/Main.lean` of both archives).
* `DirichletLZerosOnLine` (`AlpogeDirichletLZerosOnLine`):
  `∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2`
  (proved as root-namespace `_root_.LFunction_eq_zero_re` in `src/Main.lean` of both archives, and
  here re-proved purely in Mathlib from `AlpogeDirichletGRHEndpoint` via primitive conductors, Euler
  factors, and the functional equation `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`).

## Module Structure

1. **Part 1 — Verbatim Alpöge Endpoint Definitions & Pure-Mathlib Deduction of Critical-Line GRH:**
   Proves `AlpogeRiemannZetaZerosOnLine ↔ RiemannHypothesis`,
   `AlpogeDirichletGRHEndpoint → RiemannHypothesis`, and
   `AlpogeDirichletGRHEndpoint → AlpogeDirichletLZerosOnLine` (for every modulus `N ≥ 1` and
   every Dirichlet character `χ` mod `N`, primitive or imprimitive).
2. **Part 2 — Post-RH Closure of Paper 2's One-Sided `λ`-Windows `W_λ(G_z)` & Prime-Counting Suite:**
   Derives `∀ λ > 1, OneSidedWindowsLambda λ Gz` as a 1-line corollary of `RiemannHypothesis`
   (and of `AlpogeDirichletGRHEndpoint`), together with the complete 8-part sharp prime-counting
   suite (`|Gz y|`, `|ψ(x) - x|`, `|θ(x) - x|`, `|π(x) - li(x)|`, PNT, short-interval primes).
3. **Part 3 — Post-GRH Closure of Paper 2's Abelian Dedekind Zeta & Dirichlet-Product Packages:**
   Closes all 6 concrete Paper 2 abelian Dedekind packages (`ℚ(i)`, `ℚ(√-3)`, `ℚ(√5)`, `ℚ(√-15)`,
   `ℚ(ζ_{12})`, `ℚ(√-3, √5)`), arbitrary `abelianQuadFamily` packages, and arbitrary finite
   products `∏ᵢ L(s, χᵢ)` of Dirichlet L-functions (identifying Dedekind zeta functions of abelian
   number fields with such finite products via Kronecker–Weber remains external number theory).
4. **Part 4 — The Post-Alpöge Non-Abelian $S_3$ Cubic Frontier ($K = \mathbb{Q}(\alpha)$,
   $x^3 - x - 1$, $\Delta = -23$):**
   - Non-abelianity of $S_3 = \operatorname{Perm}(\operatorname{Fin} 3)$ and commutator identity
     showing every 1-dimensional character kills the 3-cycle `s3Cycle3 = (0 2 1)`.
   - Faithful irreducible 2-dimensional integral Artin representation `ρ₂ : S₃ →* GL₂(ℤ)` with
     exact character orthogonality `∑_{g ∈ S₃} χ_{ρ₂}(g)² = 6 = |S₃|`, permutation decomposition
     `Fix(g) = 1 + χ_{ρ₂}(g)` ($\zeta_K = \zeta \cdot L(\cdot, \rho_2)$), regular decomposition
     `6·δ_{g,1} = 1 + sgn(g) + 2·χ_{ρ₂}(g)` ($\zeta_L = \zeta \cdot L(\cdot, \chi_{-23}) \cdot L(\cdot, \rho_2)^2$),
     and formal proof that `χ_{ρ₂}` CANNOT be expressed as any finite sum of 1D characters.
   - Exact local Frobenius splitting of $f(x) = x^3 - x - 1$ ($\Delta = -23$) modulo
     $p \in \{2, 3, 5, 23, 59\}$ matching the weight-1 dihedral cusp form $f_{23}(z) = \eta(z)\eta(23z)$.
   - Post-Alpöge reduction theorems (under `AlpogeDirichletGRHEndpoint`, GRH for both $\zeta_K$ and
     $\zeta_L$ reduces equivalently to GRH for $L(s, \rho_2)$ alone), the positive conditional bridge
     via Paper 2's `SelbergPositiveWindowRH.GRH_of_lambda_windows_and_zeroSymmetry`, and a formal
     logical separation countermodel confirming `AlpogeDirichletGRHEndpoint` alone cannot force
     GRH for an arbitrary symmetric meromorphic factor.
-/

open Complex Filter Topology
open AlpogeSimplified.ZetaEngine (Gz)
open RHPrimeCounting AlpogePrimeCountingBridge

namespace PostRHAbelianClosure

/-! ## Part 1: Verbatim Alpöge RH & Dirichlet GRH Endpoints -/

/-- Verbatim copy of `RiemannZetaZerosOnLine` from `leanprover-community-rh/src/Statements.lean:3-4`
    and `lsernau/grh-lean/grh-compact/src/Statements.lean:3-4`. -/
def AlpogeRiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

/-- Verbatim copy of `DirichletLNonvanishingRightOfHalf` from
    `leanprover-community-rh/src/Statements.lean:6-8` (proved as root-namespace
    `_root_.LFunction_ne_zero_of_half_lt_re` in `src/Main.lean`) and
    `lsernau/grh-lean/grh-compact/src/Statements.lean:6-8` (`New.grh`). -/
def AlpogeDirichletGRHEndpoint : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- Verbatim copy of `DirichletLZerosOnLine` from
    `leanprover-community-rh/src/Statements.lean:10-12` (proved as root-namespace
    `_root_.LFunction_eq_zero_re` in `src/Main.lean`) and
    `lsernau/grh-lean/grh-compact/src/Statements.lean:10-12` (`New.zeros_on_line`). -/
def AlpogeDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Verbatim copy of `PrimitiveDirichletLZerosOnLine` from
    `leanprover-community-rh/src/Statements.lean:14-16`
    (proved as root-namespace `_root_.LFunction_eq_zero_re_of_isPrimitive` in `src/Main.lean`). -/
def AlpogePrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- `AlpogeRiemannZetaZerosOnLine` is literally equivalent to Mathlib's `RiemannHypothesis`. -/
theorem alpogeRiemannZetaZerosOnLine_iff_RiemannHypothesis :
    AlpogeRiemannZetaZerosOnLine ↔ RiemannHypothesis :=
  Iff.rfl

/-- Every Dirichlet character value has complex norm at most `1`. -/
private lemma dirichletChar_norm_le_one {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (a : ZMod M) : ‖χ a‖ ≤ 1 := by
  by_cases hu : IsUnit a
  · rcases hu with ⟨u, rfl⟩
    have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
    obtain ⟨k, hkpos, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hpow : (χ (u : ZMod M)) ^ k = 1 := by
      rw [← map_pow]
      have hcast : ((u : ZMod M)) ^ k = (1 : ZMod M) := by
        rw [← Units.val_pow_eq_pow_val, hk, Units.val_one]
      rw [hcast, map_one]
    have hnormpow : ‖χ (u : ZMod M)‖ ^ k = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hnn : 0 ≤ ‖χ (u : ZMod M)‖ := norm_nonneg _
    have hne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hkpos
    exact ((pow_eq_one_iff_of_nonneg hnn hne).mp hnormpow).le
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    exact zero_le_one

/-- Each finite Euler factor `1 - χ(p) p^{-s}` is nonzero on `Re(s) > 0`. -/
private lemma eulerFactor_ne_zero_of_re_pos {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ (p : ZMod M) * (p : ℂ) ^ (-s) ≠ 0 := by
  intro hzero
  have heq : χ (p : ZMod M) * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hzero).symm
  have hnorm1 : ‖χ (p : ZMod M) * (p : ℂ) ^ (-s)‖ = 1 := by
    rw [heq, norm_one]
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt1
  have hcpow : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-s), Complex.neg_re]
  have hlt : (p : ℝ) ^ (-s.re) < 1 := by
    calc (p : ℝ) ^ (-s.re) < (p : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hp_gt1 (neg_lt_zero.mpr hs)
      _ = 1 := Real.rpow_zero _
  have hmul_le : ‖χ (p : ZMod M) * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-s.re) := by
    rw [norm_mul, hcpow]
    calc ‖χ (p : ZMod M)‖ * (p : ℝ) ^ (-s.re)
        ≤ 1 * (p : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (dirichletChar_norm_le_one χ (p : ZMod M))
            (Real.rpow_nonneg hp_pos.le _)
      _ = (p : ℝ) ^ (-s.re) := one_mul _
  linarith

/-- The inverse of a primitive Dirichlet character is again primitive. -/
private lemma isPrimitive_inv {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hprim : χ.IsPrimitive) : (χ⁻¹).IsPrimitive := by
  have hset : (χ⁻¹).conductorSet = χ.conductorSet := by
    ext d
    simp only [DirichletCharacter.mem_conductorSet_iff]
    constructor
    · intro hd
      have hdvd : d ∣ M := hd.dvd
      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd] at hd ⊢
      intro u hu
      have h1 : (χ⁻¹).toUnitHom u = 1 := MonoidHom.mem_ker.mp (hd hu)
      have hv : χ⁻¹ (u : ZMod M) = 1 := by
        simpa [MulChar.coe_toUnitHom] using congrArg Units.val h1
      have hmul : χ⁻¹ (u : ZMod M) * χ (u : ZMod M) = 1 := by
        rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit]
      rw [hv, one_mul] at hmul
      rw [MonoidHom.mem_ker]
      apply Units.ext
      simpa [MulChar.coe_toUnitHom] using hmul
    · intro hd
      have hdvd : d ∣ M := hd.dvd
      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd] at hd ⊢
      intro u hu
      have h1 : χ.toUnitHom u = 1 := MonoidHom.mem_ker.mp (hd hu)
      have hv : χ (u : ZMod M) = 1 := by
        simpa [MulChar.coe_toUnitHom] using congrArg Units.val h1
      have hmul : χ⁻¹ (u : ZMod M) * χ (u : ZMod M) = 1 := by
        rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit]
      rw [hv, mul_one] at hmul
      rw [MonoidHom.mem_ker]
      apply Units.ext
      simpa [MulChar.coe_toUnitHom] using hmul
  rw [DirichletCharacter.isPrimitive_def] at hprim ⊢
  unfold DirichletCharacter.conductor
  rw [hset]
  exact hprim

/-- Critical-strip functional-equation zero reflection for ANY primitive Dirichlet character `χ`
    (arbitrary order, not just quadratic): `L(χ, s) = 0 → L(χ⁻¹, 1 - s) = 0`. -/
theorem primitive_LFunction_one_sub_eq_zero {M : ℕ} [NeZero M]
    {χ : DirichletCharacter ℂ M} (hprim : χ.IsPrimitive)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hzero : DirichletCharacter.LFunction χ s = 0) :
    DirichletCharacter.LFunction χ⁻¹ (1 - s) = 0 := by
  have hs_ne : s ≠ 0 := by
    intro h; subst h; simp at hs0
  have h1s_ne : 1 - s ≠ 0 := by
    intro h
    have : (1 - s).re = 0 := congrArg Complex.re h
    simp at this
    linarith
  have hγ : DirichletCharacter.gammaFactor χ s ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos hs0
    · rw [ho.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs_ne)] at hzero
  have hcomp : DirichletCharacter.completedLFunction χ s = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right hγ
  have hprim_inv : (χ⁻¹).IsPrimitive := isPrimitive_inv hprim
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl h1s_ne),
      hprim_inv.completedLFunction_one_sub s, inv_inv, hcomp, mul_zero, zero_div]

/-- Pure-Mathlib derivation of `RiemannHypothesis` from `AlpogeDirichletGRHEndpoint`
    (instantiating `N = 1, χ = 1` and reflecting `Re(s) < 1/2` across `s ↦ 1 - s`). -/
theorem riemannHypothesis_of_alpogeGRH (hGRH : AlpogeDirichletGRHEndpoint) :
    RiemannHypothesis := by
  intro s hzero hntriv hs1
  have hR : ∀ w : ℂ, 1 / 2 < w.re → w ≠ 1 → riemannZeta w ≠ 0 := by
    intro w hw hw1
    have hL := hGRH 1 (1 : DirichletCharacter ℂ 1) w hw (Or.inr hw1)
    rwa [DirichletCharacter.LFunction_modOne_eq] at hL
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hs0 : s ≠ 0 := by
      intro h; subst h; rw [riemannZeta_zero] at hzero; norm_num at hzero
    have h1re : 1 / 2 < (1 - s).re := by simp; linarith
    have h1ne : (1 - s) ≠ 1 := by
      intro h
      have : s = 0 := by linear_combination -h
      exact hs0 this
    have h1ne0 : (1 - s) ≠ 0 := by
      intro h
      have : (1 - s).re = 0 := congrArg Complex.re h
      simp at this; linarith
    have hGne : Complex.Gammaℝ s ≠ 0 := by
      intro hG
      rcases Complex.Gammaℝ_eq_zero_iff.mp hG with ⟨n, hn⟩
      rcases n with _ | m
      · simp at hn; exact hs0 hn
      · apply hntriv
        refine ⟨m, ?_⟩
        rw [hn]; push_cast; ring
    rw [riemannZeta_def_of_ne_zero hs0] at hzero
    have hcomp : completedRiemannZeta s = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right hGne
    have hzero_ref : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1ne0, completedRiemannZeta_one_sub, hcomp, zero_div]
    exact hR (1 - s) h1re h1ne hzero_ref
  · exact heq
  · exact absurd hzero (hR s hgt hs1)

/-- Pure-Mathlib derivation of full critical-line `AlpogeDirichletLZerosOnLine` (all moduli `N ≥ 1`,
    all Dirichlet characters `χ` mod `N`, primitive or imprimitive) from `AlpogeDirichletGRHEndpoint`. -/
theorem dirichletLZerosOnLine_of_alpogeGRH (hGRH : AlpogeDirichletGRHEndpoint) :
    AlpogeDirichletLZerosOnLine := by
  intro N _ χ s hs0 hs1 hzero
  have hs_ne1 : s ≠ 1 := by
    intro h; subst h; simp at hs1
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    set M := χ.conductor
    have : NeZero M := ⟨χ.conductor_ne_zero⟩
    let χ₀ : DirichletCharacter ℂ M := χ.primitiveCharacter
    have hprim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hchg : DirichletCharacter.changeLevel χ.conductor_dvd_level χ₀ = χ :=
      χ.changeLevel_primitiveCharacter
    have hLchg : DirichletCharacter.LFunction χ s =
        DirichletCharacter.LFunction χ₀ s *
          ∏ p ∈ N.primeFactors, (1 - χ₀ (p : ZMod M) * (p : ℂ) ^ (-s)) := by
      rw [← hchg]
      exact DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ₀ (Or.inr hs_ne1)
    have hprod_ne : ∏ p ∈ N.primeFactors, (1 - χ₀ (p : ZMod M) * (p : ℂ) ^ (-s)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      exact eulerFactor_ne_zero_of_re_pos χ₀ (Nat.prime_of_mem_primeFactors hp) hs0
    have hL₀ : DirichletCharacter.LFunction χ₀ s = 0 := by
      rw [hLchg] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right hprod_ne
    have hL₀_ref : DirichletCharacter.LFunction χ₀⁻¹ (1 - s) = 0 :=
      primitive_LFunction_one_sub_eq_zero hprim hs0 hs1 hL₀
    have h1re : 1 / 2 < (1 - s).re := by simp; linarith
    have h1ne1 : (1 - s) ≠ 1 := by
      intro h
      have : (1 - s).re = 1 := by rw [h]; simp
      simp at this; linarith
    exact hGRH M χ₀⁻¹ (1 - s) h1re (Or.inr h1ne1) hL₀_ref
  · exact heq
  · exact absurd hzero (hGRH N χ s hgt (Or.inr hs_ne1))

/-- Master equivalence bundle: `AlpogeDirichletGRHEndpoint` simultaneously implies
    `RiemannHypothesis`, `AlpogeDirichletLZerosOnLine`, and `AlpogePrimitiveDirichletLZerosOnLine`. -/
theorem alpogeGRH_master_closure (hGRH : AlpogeDirichletGRHEndpoint) :
    RiemannHypothesis ∧ AlpogeDirichletLZerosOnLine ∧ AlpogePrimitiveDirichletLZerosOnLine :=
  ⟨riemannHypothesis_of_alpogeGRH hGRH,
   dirichletLZerosOnLine_of_alpogeGRH hGRH,
   fun N _ χ _ s hs0 hs1 hzero => dirichletLZerosOnLine_of_alpogeGRH hGRH N χ s hs0 hs1 hzero⟩

/-! ## Part 2: Post-RH Closure of Paper 2's `W_λ(G_z)` and Prime-Counting Suite (`P2-05` Part (a)) -/

/-- **1-Line Post-RH Closure of `W_λ(G_z)`:**
    Given `RiemannHypothesis` (proved unconditionally as root-namespace `_root_.riemannHypothesis`
    in Alpöge's `src/Main.lean` / `AlpogeLiveCutPFCMStick.closedRH`), Paper 2's cofinal one-sided
    `λ`-window ceiling `W_λ(G_z)` holds for EVERY `λ > 1`! -/
theorem oneSidedWindowsLambda_Gz_of_RH (hRH : RiemannHypothesis) {lam : ℝ} (hlam : 1 < lam) :
    AlpogeGeneralizedWindows.OneSidedWindowsLambda lam Gz :=
  (AlpogeGeneralizedWindows.RH_iff_oneSidedWindowsLambda hlam).mp hRH

/-- Direct closure of `W_λ(G_z)` for all `λ > 1` from `AlpogeDirichletGRHEndpoint`. -/
theorem oneSidedWindowsLambda_Gz_of_alpogeGRH (hGRH : AlpogeDirichletGRHEndpoint)
    {lam : ℝ} (hlam : 1 < lam) :
    AlpogeGeneralizedWindows.OneSidedWindowsLambda lam Gz :=
  oneSidedWindowsLambda_Gz_of_RH (riemannHypothesis_of_alpogeGRH hGRH) hlam

/-- Complete 8-part sharp prime-counting suite (`|Gz y|`, `|ψ(x)-x|`, `|θ(x)-x|`, `|π(x)-li(x)|`,
    PNT for `ψ, θ, π`, and short-interval primes in `(x, x + x^(1/2 + ε)]`) closed directly from
    `AlpogeDirichletGRHEndpoint` via Paper 2's `primeCounting_suite_of_lambda_windows`. -/
theorem primeCounting_suite_of_alpogeGRH (hGRH : AlpogeDirichletGRHEndpoint) :
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 1 ≤ y →
      |Gz y| ≤ M * y ^ (1 / 2 + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |chebyshevPsi x - x| ≤ C * x ^ (1 / 2 + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |chebyshevTheta x - x| ≤ C * x ^ (1 / 2 + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |primeCountingReal x - logIntegral x| ≤ C * x ^ (1 / 2 + ε)) ∧
    Tendsto (fun x : ℝ => chebyshevPsi x / x) atTop (nhds 1) ∧
    Tendsto (fun x : ℝ => chebyshevTheta x / x) atTop (nhds 1) ∧
    Tendsto (fun x : ℝ => primeCountingReal x / (x / Real.log x))
      atTop (nhds 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ (1 / 2 + ε)) :=
  AlpogeGeneralizedWindows.primeCounting_suite_of_lambda_windows
    (by norm_num : (1 : ℝ) < 2)
    (oneSidedWindowsLambda_Gz_of_alpogeGRH hGRH (by norm_num : (1 : ℝ) < 2))

/-! ## Part 3: Post-GRH Closure of Paper 2's Abelian Dedekind Zeta & Dirichlet-Product Packages (`P2-05` Part (b)) -/

/-- Helper: critical-strip zeros of `riemannZeta` lie on `Re(ρ) = 1/2` under `AlpogeDirichletGRHEndpoint`. -/
private lemma zeta_crit_strip_of_alpogeGRH (hGRH : AlpogeDirichletGRHEndpoint)
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : riemannZeta ρ = 0) : ρ.re = 1 / 2 := by
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) ρ = 0 := by
    rwa [DirichletCharacter.LFunction_modOne_eq]
  exact dirichletLZerosOnLine_of_alpogeGRH hGRH 1 1 ρ h0 h1 hL

/-- **Closure of Gaussian Dedekind Zeta $\zeta_{\mathbb{Q}(i)}(s) = \zeta(s) L(s, \chi_{-4})$**
    directly from `AlpogeDirichletGRHEndpoint`. -/
theorem gaussianDedekindZeta_GRH_of_alpogeGRH (hGRH : AlpogeDirichletGRHEndpoint) :
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      SelbergPositiveWindowRH.gaussianDedekindZeta_positiveLData.L ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      DirichletCharacter.LFunction SelbergPositiveWindowRH.chiMod4 ρ = 0 → ρ.re = 1 / 2) := by
  have hz : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2 :=
    fun ρ h0 h1 h => zeta_crit_strip_of_alpogeGRH hGRH h0 h1 h
  have h4 : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      DirichletCharacter.LFunction SelbergPositiveWindowRH.chiMod4 ρ = 0 → ρ.re = 1 / 2 :=
    fun ρ h0 h1 h => dirichletLZerosOnLine_of_alpogeGRH hGRH 4 SelbergPositiveWindowRH.chiMod4 ρ h0 h1 h
  refine ⟨fun ρ h0 h1 hprod => ?_, hz, h4⟩
  change riemannZeta ρ * DirichletCharacter.LFunction SelbergPositiveWindowRH.chiMod4 ρ = 0 at hprod
  rcases mul_eq_zero.mp hprod with h | h
  · exact hz ρ h0 h1 h
  · exact h4 ρ h0 h1 h

/-- **Closure of arbitrary Paper 2 quadratic-family Dedekind packages
    `abelianQuadFamily_positiveLData F hNonneg`** (`ζ(s) * ∏_{c ∈ F} L(s, c.χ)`) directly from
    `AlpogeDirichletGRHEndpoint` (covering ALL multiquadratic abelian fields, without even needing
    primitivity or window hypotheses!). -/
theorem abelianQuadFamily_GRH_of_alpogeGRH (hGRH : AlpogeDirichletGRHEndpoint)
    (F : List SelbergPositiveWindowRH.NontrivialQuadChar)
    (hNonneg : ∀ n : ℕ, 0 ≤ 1 + SelbergPositiveWindowRH.quadListSumRe F n) :
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      (SelbergPositiveWindowRH.abelianQuadFamily_positiveLData F hNonneg).L ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ c ∈ F, ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      DirichletCharacter.LFunction c.χ ρ = 0 → ρ.re = 1 / 2) := by
  have hz : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2 :=
    fun ρ h0 h1 h => zeta_crit_strip_of_alpogeGRH hGRH h0 h1 h
  have hF : ∀ c ∈ F, ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      DirichletCharacter.LFunction c.χ ρ = 0 → ρ.re = 1 / 2 := by
    intro c _ ρ h0 h1 h
    exact dirichletLZerosOnLine_of_alpogeGRH hGRH c.N c.χ ρ h0 h1 h
  refine ⟨fun ρ h0 h1 hprod => ?_, hz, hF⟩
  change riemannZeta ρ * SelbergPositiveWindowRH.quadListProdL F ρ = 0 at hprod
  rcases mul_eq_zero.mp hprod with h | h
  · exact hz ρ h0 h1 h
  · unfold SelbergPositiveWindowRH.quadListProdL at h
    rw [List.prod_eq_zero_iff] at h
    rcases List.mem_map.mp h with ⟨c, hcF, hc0⟩
    exact hF c hcF ρ h0 h1 hc0

/-- **Simultaneous Closure of ALL 6 Concrete Paper 2 Abelian Dedekind Zeta Packages:**
    1. $\mathbb{Q}(i)$ (`gaussianDedekindZeta_positiveLData`)
    2. $\mathbb{Q}(\sqrt{-3})$ (`eisensteinDedekindZeta_positiveLData`)
    3. $\mathbb{Q}(\sqrt{5})$ (`goldenRealQuadDedekindZeta_positiveLData`)
    4. $\mathbb{Q}(\sqrt{-15})$ (`discM15DedekindZeta_positiveLData`)
    5. $\mathbb{Q}(\zeta_{12}) = \mathbb{Q}(i, \sqrt{3})$ (`cyclotomic12DedekindZeta_positiveLData`)
    6. $\mathbb{Q}(\sqrt{-3}, \sqrt{5})$ (`biquadraticM3P5DedekindZeta_positiveLData`) -/
theorem paper2_six_concrete_abelian_fields_closed (hGRH : AlpogeDirichletGRHEndpoint) :
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      SelbergPositiveWindowRH.gaussianDedekindZeta_positiveLData.L ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      SelbergPositiveWindowRH.eisensteinDedekindZeta_positiveLData.L ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      SelbergPositiveWindowRH.goldenRealQuadDedekindZeta_positiveLData.L ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      SelbergPositiveWindowRH.discM15DedekindZeta_positiveLData.L ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      SelbergPositiveWindowRH.cyclotomic12DedekindZeta_positiveLData.L ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      SelbergPositiveWindowRH.biquadraticM3P5DedekindZeta_positiveLData.L ρ = 0 → ρ.re = 1 / 2) := by
  have hQuad : ∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1),
      ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
        (SelbergPositiveWindowRH.dirichletQuadProduct_positiveLData hχ hsq).L ρ = 0 → ρ.re = 1 / 2 := by
    intro N _ χ _ _ ρ h0 h1 hprod
    change riemannZeta ρ * DirichletCharacter.LFunction χ ρ = 0 at hprod
    rcases mul_eq_zero.mp hprod with h | h
    · exact zeta_crit_strip_of_alpogeGRH hGRH h0 h1 h
    · exact dirichletLZerosOnLine_of_alpogeGRH hGRH N χ ρ h0 h1 h
  refine ⟨(gaussianDedekindZeta_GRH_of_alpogeGRH hGRH).1,
          hQuad SelbergPositiveWindowRH.chiMod3_ne_one SelbergPositiveWindowRH.chiMod3_sq_eq_one,
          hQuad SelbergPositiveWindowRH.chiMod5_ne_one SelbergPositiveWindowRH.chiMod5_sq_eq_one,
          hQuad SelbergPositiveWindowRH.chiMod15_ne_one SelbergPositiveWindowRH.chiMod15_sq_eq_one,
          ?_, ?_⟩
  · exact (abelianQuadFamily_GRH_of_alpogeGRH hGRH SelbergPositiveWindowRH.cyclotomic12Family _).1
  · exact (abelianQuadFamily_GRH_of_alpogeGRH hGRH SelbergPositiveWindowRH.biquadraticM3P5Family _).1

/-- A general Dirichlet L-function factor (arbitrary modulus `N ≥ 1` and arbitrary character `χ` of
    any order — quadratic, cubic, cyclotomic, primitive or imprimitive). -/
structure DirichletFactor where
  N : ℕ
  [neZero : NeZero N]
  χ : DirichletCharacter ℂ N

/-- Product `∏_{d ∈ F} L(s, d.χ)` of an arbitrary finite list of Dirichlet L-functions
    (representing every abelian Dedekind zeta function `ζ_K(s)` by Kronecker–Weber). -/
noncomputable def abelianDirichletProduct (F : List DirichletFactor) (s : ℂ) : ℂ :=
  (F.map (fun d => @DirichletCharacter.LFunction d.N d.neZero d.χ s)).prod

/-- **Full Kronecker–Weber Abelian Scope Closure:**
    Under `AlpogeDirichletGRHEndpoint`, EVERY critical-strip zero of ANY finite product of
    Dirichlet L-functions `∏ᵢ L(s, χᵢ)` (any moduli `Nᵢ ≥ 1`, any character orders) lies on
    `Re(ρ) = 1/2`. -/
theorem arbitraryAbelianDirichletProduct_GRH_of_alpogeGRH (hGRH : AlpogeDirichletGRHEndpoint)
    (F : List DirichletFactor) :
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → abelianDirichletProduct F ρ = 0 → ρ.re = 1 / 2 := by
  intro ρ h0 h1 hprod
  unfold abelianDirichletProduct at hprod
  rw [List.prod_eq_zero_iff] at hprod
  rcases List.mem_map.mp hprod with ⟨d, _, hd0⟩
  have : NeZero d.N := d.neZero
  exact dirichletLZerosOnLine_of_alpogeGRH hGRH d.N d.χ ρ h0 h1 hd0

/-! ## Part 4: The Post-Alpöge Non-Abelian $S_3$ Cubic Frontier (`O-06`)

By Kronecker–Weber and Part 3 above, `AlpogeDirichletGRHEndpoint` closes GRH for EVERY abelian
number field $K/\mathbb{Q}$. The minimal non-abelian number field is the $S_3$-cubic field
$K = \mathbb{Q}(\alpha)$ defined by $f(x) = x^3 - x - 1$ of discriminant $\Delta_K = -23$
(Galois closure $L = \mathbb{Q}(\alpha, \sqrt{-23})$ with $\operatorname{Gal}(L/\mathbb{Q}) \cong S_3$).
Its Dedekind zeta function factors as
$$\zeta_K(s) = \zeta(s) \cdot L(s, \rho_2), \qquad
  \zeta_L(s) = \zeta(s) \cdot L(s, \chi_{-23}) \cdot L(s, \rho_2)^2,$$
where $\rho_2 : S_3 \hookrightarrow \operatorname{GL}_2(\mathbb{Z})$ is the unique irreducible
2-dimensional Artin representation (automorphically realized by the weight-1 dihedral cusp form
$f_{23}(z) = \eta(z)\eta(23z) \in S_1(\Gamma_0(23), \chi_{-23})$).

Below we formally prove:
1. $S_3$ is non-abelian and its 3-cycle `s3Cycle3` is a commutator, hence killed by EVERY
   1-dimensional character $S_3 \to M$ into any commutative group $M$.
2. `rho2Hom : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℤ` is a faithful irreducible
   2-dimensional representation in $\operatorname{GL}_2(\mathbb{Z})$ whose character `rho2Trace`
   satisfies $\langle \chi_{\rho_2}, \chi_{\rho_2} \rangle_{S_3} = 1$,
   `Fix(g) = 1 + rho2Trace g`, and `6·δ_{g,1} = 1 + sgn(g) + 2·rho2Trace g`.
3. **Abelian Non-Factorization Obstruction:** `rho2Trace` CANNOT equal any finite sum of
   1-dimensional characters $S_3 \to \mathbb{C}^\times$ (proving $L(s, \rho_2)$ cannot factor
   into Dirichlet L-functions over $\mathbb{Q}$).
4. Exact local Frobenius splitting of $f(x) = x^3 - x - 1$ at $p \in \{2, 3, 5, 23, 59\}$.
5. Post-Alpöge reduction theorems, Paper 2's conditional Selberg-window bridge for $\zeta_K$, and
   a formal logical separation countermodel proving `AlpogeDirichletGRHEndpoint` alone does not
   imply GRH for an abstract symmetric meromorphic factor.
-/

/-- The transposition `(0 1)` in `S₃ = Equiv.Perm (Fin 3)`. -/
def s3Swap01 : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1

/-- The transposition `(1 2)` in `S₃ = Equiv.Perm (Fin 3)`. -/
def s3Swap12 : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2

/-- The 3-cycle `(0 2 1)` (`0 ↦ 2 ↦ 1 ↦ 0`) in `S₃ = Equiv.Perm (Fin 3)`, i.e. `s3Swap12 * s3Swap01`. -/
def s3Cycle3 : Equiv.Perm (Fin 3) := s3Swap12 * s3Swap01

/-- `S₃` is non-abelian: `(0 1)(1 2) ≠ (1 2)(0 1)`. -/
theorem s3_nonabelian : s3Swap01 * s3Swap12 ≠ s3Swap12 * s3Swap01 := by
  decide

/-- The 3-cycle `s3Cycle3` is a commutator in `S₃`:
    `s3Cycle3 = [s3Swap01, s3Swap12] = s3Swap01 * s3Swap12 * s3Swap01⁻¹ * s3Swap12⁻¹`. -/
theorem s3Cycle3_is_commutator :
    s3Cycle3 = s3Swap01 * s3Swap12 * s3Swap01⁻¹ * s3Swap12⁻¹ := by
  decide

/-- Every group homomorphism from `S₃` into ANY commutative group `M` kills the 3-cycle `s3Cycle3`.
    In particular, every 1-dimensional complex character `χ : S₃ →* ℂˣ` satisfies `χ(s3Cycle3) = 1`. -/
theorem abelian_hom_kills_s3Cycle3 {M : Type*} [CommGroup M]
    (φ : Equiv.Perm (Fin 3) →* M) : φ s3Cycle3 = 1 := by
  rw [s3Cycle3_is_commutator, map_mul, map_mul, map_mul, map_inv, map_inv]
  calc φ s3Swap01 * φ s3Swap12 * (φ s3Swap01)⁻¹ * (φ s3Swap12)⁻¹
      = (φ s3Swap01 * (φ s3Swap01)⁻¹) * (φ s3Swap12 * (φ s3Swap12)⁻¹) := by ac_rfl
    _ = 1 := by simp

/-- The standard irreducible 2-dimensional integral representation of `S₃` acting on the zero-sum
    hyperplane `{(x₀, x₁, x₂) ∈ ℤ³ : x₀ + x₁ + x₂ = 0}` in the basis `(e₀ - e₂, e₁ - e₂)`,
    where column `j` encodes `g · (e_j - e_2)` so that
    `rho2Mat (g * h) = rho2Mat g * rho2Mat h`. -/
def rho2Mat (g : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    (if g j.castSucc = i.castSucc then (1 : ℤ) else 0) -
    (if g 2 = i.castSucc then (1 : ℤ) else 0)

/-- Group homomorphism `ρ₂ : S₃ →* Matrix (Fin 2) (Fin 2) ℤ`. -/
def rho2Hom : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := rho2Mat
  map_one' := by decide
  map_mul' := by decide

/-- `ρ₂(S₃) ⊆ GL₂(ℤ)`: every image matrix has determinant `±1`. -/
theorem rho2_det_pm_one (g : Equiv.Perm (Fin 3)) :
    (rho2Hom g).det = 1 ∨ (rho2Hom g).det = -1 := by
  revert g
  decide

/-- `ρ₂` is faithful (injective on `S₃`). -/
theorem rho2_injective : Function.Injective rho2Hom := by
  decide

/-- Character (trace) of the 2-dimensional Artin representation `ρ₂`. -/
def rho2Trace (g : Equiv.Perm (Fin 3)) : ℤ := Matrix.trace (rho2Hom g)

/-- Exact Artin character values of `ρ₂` on the three conjugacy classes of `S₃`:
    `χ_{ρ₂}(1) = 2`, `χ_{ρ₂}((0 1)) = 0`, `χ_{ρ₂}((0 1 2)) = -1`. -/
theorem rho2Trace_values :
    rho2Trace 1 = 2 ∧ rho2Trace s3Swap01 = 0 ∧ rho2Trace s3Cycle3 = -1 := by
  decide

/-- **Character Orthogonality / Irreducibility of `ρ₂`:**
    `∑_{g ∈ S₃} χ_{ρ₂}(g)² = 6 = |S₃|`, so `⟨χ_{ρ₂}, χ_{ρ₂}⟩_{S₃} = 1`. -/
theorem rho2_irreducible_inner_product :
    ∑ g : Equiv.Perm (Fin 3), rho2Trace g * rho2Trace g =
      (Fintype.card (Equiv.Perm (Fin 3)) : ℤ) := by
  decide

/-- **Artin Character Decomposition for the Non-Abelian Cubic Field $\zeta_K(s) = \zeta(s) L(s, \rho_2)$:**
    The permutation character `Fix(g) = |{i ∈ Fin 3 : g(i) = i}|` of $\operatorname{Ind}_{S_2}^{S_3}(1)$
    equals `1 + χ_{ρ₂}(g)` for every `g ∈ S₃`. -/
theorem s3_cubic_perm_char_decomp (g : Equiv.Perm (Fin 3)) :
    ((Finset.univ.filter (fun i : Fin 3 => g i = i)).card : ℤ) = 1 + rho2Trace g := by
  revert g
  decide

/-- **Artin Character Decomposition for the Galois Closure $\zeta_L(s) = \zeta(s) L(s, \chi_{-23}) L(s, \rho_2)^2$:**
    The regular character `6 · δ_{g, 1}` of `S₃` equals `1 + det(ρ₂(g)) + 2 · χ_{ρ₂}(g)` for
    every `g ∈ S₃` (where `det ∘ ρ₂ = sgn : S₃ → {±1}` is the quadratic discriminant character
    corresponding to `χ_{-23}`). -/
theorem s3_regular_char_decomp (g : Equiv.Perm (Fin 3)) :
    (if g = 1 then (6 : ℤ) else 0) = 1 + (rho2Hom g).det + 2 * rho2Trace g := by
  revert g
  decide

/-- **Core Post-Alpöge Obstruction Theorem (Abelian Non-Factorization of `ρ₂`):**
    The irreducible 2-dimensional Artin character `χ_{ρ₂}` of `S₃` CANNOT be written as any
    finite sum `∑_{i : Fin k} χᵢ` of 1-dimensional characters `χᵢ : S₃ →* ℂˣ`!
    Hence $L(s, \rho_2)$ (and therefore $\zeta_{\mathbb{Q}(\alpha)}(s)$ for $\Delta = -23$) lies
    strictly outside the abelian / Kronecker–Weber Dirichlet GRH closure of Part 3. -/
theorem rho2_not_sum_of_oneDim_characters {k : ℕ}
    (cs : Fin k → (Equiv.Perm (Fin 3) →* ℂˣ))
    (hEq : ∀ g : Equiv.Perm (Fin 3), (∑ i : Fin k, ((cs i g : ℂˣ) : ℂ)) = (rho2Trace g : ℂ)) :
    False := by
  have h1 := hEq 1
  have hc := hEq s3Cycle3
  have htr1 : rho2Trace 1 = 2 := rho2Trace_values.1
  have htrc : rho2Trace s3Cycle3 = -1 := rho2Trace_values.2.2
  rw [htr1] at h1
  rw [htrc] at hc
  have hsum1 : (∑ i : Fin k, ((cs i 1 : ℂˣ) : ℂ)) = (k : ℂ) := by
    simp
  have hsumc : (∑ i : Fin k, ((cs i s3Cycle3 : ℂˣ) : ℂ)) = (k : ℂ) := by
    have hkill : ∀ i : Fin k, ((cs i s3Cycle3 : ℂˣ) : ℂ) = 1 := fun i => by
      rw [abelian_hom_kills_s3Cycle3 (cs i), Units.val_one]
    simp [hkill]
  rw [hsum1] at h1
  rw [hsumc] at hc
  have hcontra : (2 : ℂ) = (-1 : ℂ) := by
    calc (2 : ℂ) = (k : ℂ) := by simpa using h1.symm
      _ = (-1 : ℂ) := by simpa using hc
  norm_num at hcontra

/-- The minimal non-abelian cubic polynomial `f(x) = x³ - x - 1` of discriminant `Δ = -23`. -/
def cubicDisc23 {R : Type*} [Ring R] (x : R) : R := x ^ 3 - x - 1

/-- Discriminant formula `-4p³ - 27q²` for `x³ + p x + q = x³ - x - 1` gives `-23`. -/
theorem cubicDisc23_discriminant : -4 * (-1 : ℤ) ^ 3 - 27 * (-1 : ℤ) ^ 2 = -23 := by
  norm_num

/-- Local Frobenius splitting of `f(x) = x³ - x - 1` across all 4 conjugacy/ramification types of
    $S_3$ (matching the weight-1 dihedral cusp form $f_{23}(z) = \eta(z)\eta(23z) = \sum a_n q^n$,
    where $N_p(f) = 1 + a_p$ for $p \neq 23$):
    - `p = 2`: 0 roots mod 2 (inert, 3-cycle, `a₂ = -1 = rho2Trace s3Cycle3`)
    - `p = 3`: 0 roots mod 3 (inert, 3-cycle, `a₃ = -1 = rho2Trace s3Cycle3`)
    - `p = 5`: unique root `2` mod 5 (type `(1, 2)`, transposition, `a₅ = 0 = rho2Trace s3Swap01`)
    - `p = 23`: `(x - 10)² (x - 3)` mod 23 (ramified, double root at `10`, simple root at `3`)
    - `p = 59`: `(x - 4)(x - 13)(x - 42)` mod 59 (totally split, identity, `a₅₉ = 2 = rho2Trace 1`). -/
theorem cubicDisc23_frobenius_splitting :
    (∀ x : ZMod 2, cubicDisc23 x ≠ 0) ∧
    (∀ x : ZMod 3, cubicDisc23 x ≠ 0) ∧
    (Finset.univ.filter (fun x : ZMod 5 => cubicDisc23 x = 0) = {(2 : ZMod 5)}) ∧
    (∀ x : ZMod 23, cubicDisc23 x = (x - 10) ^ 2 * (x - 3)) ∧
    (∀ x : ZMod 59, cubicDisc23 x = (x - 4) * (x - 13) * (x - 42)) ∧
    ((Finset.univ.filter (fun x : ZMod 59 => cubicDisc23 x = 0)).card = 3) := by
  decide

/-- **Post-Alpöge Reduction Theorem for the $S_3$ Cubic Field $K$ and its Galois Closure $L$:**
    Given `AlpogeDirichletGRHEndpoint`:
    1. GRH for $\zeta_K(s) = \zeta(s) \cdot L(s, \rho_2)$ is equivalent to GRH for $L(s, \rho_2)$ alone.
    2. GRH for $\zeta_L(s) = \zeta(s) \cdot L(s, \chi_{-23}) \cdot L(s, \rho_2)^2$ is ALSO
       equivalent to GRH for $L(s, \rho_2)$ alone. -/
theorem postAlpoge_nonAbelian_cubic_reduction (hGRH : AlpogeDirichletGRHEndpoint)
    (L_artin : ℂ → ℂ) (χ23 : DirichletCharacter ℂ 23) :
    ((∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ * L_artin ρ = 0 → ρ.re = 1 / 2) ↔
     (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → L_artin ρ = 0 → ρ.re = 1 / 2)) ∧
    ((∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
        riemannZeta ρ * DirichletCharacter.LFunction χ23 ρ * (L_artin ρ) ^ 2 = 0 → ρ.re = 1 / 2) ↔
     (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → L_artin ρ = 0 → ρ.re = 1 / 2)) := by
  have hz : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2 :=
    fun ρ h0 h1 h => zeta_crit_strip_of_alpogeGRH hGRH h0 h1 h
  have h23 : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction χ23 ρ = 0 → ρ.re = 1 / 2 :=
    fun ρ h0 h1 h => dirichletLZerosOnLine_of_alpogeGRH hGRH 23 χ23 ρ h0 h1 h
  constructor
  · constructor
    · intro hK ρ h0 h1 hL
      exact hK ρ h0 h1 (by rw [hL, mul_zero])
    · intro hA ρ h0 h1 hmul
      rcases mul_eq_zero.mp hmul with h | h
      · exact hz ρ h0 h1 h
      · exact hA ρ h0 h1 h
  · constructor
    · intro hL ρ h0 h1 hA
      exact hL ρ h0 h1 (by rw [hA]; ring)
    · intro hA ρ h0 h1 hmul
      rcases mul_eq_zero.mp hmul with h12 | hsq
      · rcases mul_eq_zero.mp h12 with hz0 | h23_0
        · exact hz ρ h0 h1 hz0
        · exact h23 ρ h0 h1 h23_0
      · exact hA ρ h0 h1 (sq_eq_zero_iff.mp hsq)

/-- **Positive Conditional Bridge for the Non-Abelian Frontier (Paper 2 Universal Engine):**
    Paper 2's `SelbergPositiveWindowRH.GRH_of_lambda_windows_and_zeroSymmetry` ALREADY applies
    without change to ANY non-abelian Dedekind zeta package `D : PositiveLFunctionData` with
    `D.L s = riemannZeta s * L_artin s` whose Artin factor obeys critical-strip zero symmetry
    `L_artin ρ = 0 → L_artin (1 - ρ) = 0`: supplying cofinal one-sided `λ`-windows (`λ > 1`)
    for `selbergG D` immediately forces FULL GRH for `L_artin` (and `ζ`). -/
theorem nonAbelian_cubic_frontier_window_bridge
    (D : SelbergPositiveWindowRH.PositiveLFunctionData) (L_artin : ℂ → ℂ)
    (hFac : ∀ s : ℂ, D.L s = riemannZeta s * L_artin s)
    (hArtinSymm : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → L_artin ρ = 0 → L_artin (1 - ρ) = 0)
    {lam : ℝ} (hlam : 1 < lam)
    (hWin : SelbergPositiveWindowRH.OneSidedWindowsLambda lam (SelbergPositiveWindowRH.selbergG D)) :
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → L_artin ρ = 0 → ρ.re = 1 / 2) := by
  have hSymm : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → D.L ρ = 0 → D.L (1 - ρ) = 0 := by
    intro ρ h0 h1 hD
    rw [hFac ρ] at hD
    rw [hFac (1 - ρ)]
    rcases mul_eq_zero.mp hD with hz | hA
    · rw [SelbergPositiveWindowRH.riemannZeta_zeroSymmetry h0 h1 hz, zero_mul]
    · rw [hArtinSymm ρ h0 h1 hA, mul_zero]
  have hFull := SelbergPositiveWindowRH.GRH_of_lambda_windows_and_zeroSymmetry D hlam hSymm hWin
  exact ⟨fun ρ h0 h1 hz => hFull ρ h0 h1 (by rw [hFac, hz, zero_mul]),
         fun ρ h0 h1 hA => hFull ρ h0 h1 (by rw [hFac, hA, mul_zero])⟩

/-- **Formal Logical Separation Witness:**
    Even assuming `AlpogeDirichletGRHEndpoint`, functional-equation zero symmetry and
    nonvanishing on `Re(s) ≥ 1` for an abstract non-abelian factor `L_bad` do NOT logically force
    GRH for `L_bad` — witnessed explicitly by `L_bad(s) = (s - 3/4)(s - 1/4)` with off-line zero
    `ρ = 3/4`. Closing the `S₃` cubic frontier therefore genuinely requires new non-abelian
    arithmetic input beyond `GL₁` Dirichlet GRH. -/
theorem alpogeGRH_does_not_force_arbitrary_symmetric_factor :
    ∃ L_bad : ℂ → ℂ,
      (∀ s : ℂ, 1 ≤ s.re → L_bad s ≠ 0) ∧
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → L_bad ρ = 0 → L_bad (1 - ρ) = 0) ∧
      (∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ L_bad ρ = 0 ∧ ρ.re ≠ 1 / 2) := by
  refine ⟨fun s => (s - (3 / 4 : ℂ)) * (s - (1 / 4 : ℂ)), ?_, ?_, ?_⟩
  · intro s hs hzero
    rcases mul_eq_zero.mp hzero with h1 | h2
    · have : s = (3 / 4 : ℂ) := sub_eq_zero.mp h1
      have hre : s.re = 3 / 4 := by rw [this]; norm_num
      linarith
    · have : s = (1 / 4 : ℂ) := sub_eq_zero.mp h2
      have hre : s.re = 1 / 4 := by rw [this]; norm_num
      linarith
  · intro ρ _ _ hzero
    rcases mul_eq_zero.mp hzero with h1 | h2
    · have hρ : ρ = (3 / 4 : ℂ) := sub_eq_zero.mp h1
      rw [hρ]; norm_num
    · have hρ : ρ = (1 / 4 : ℂ) := sub_eq_zero.mp h2
      rw [hρ]; norm_num
  · refine ⟨(3 / 4 : ℂ), by norm_num, by norm_num, by norm_num, by norm_num⟩

end PostRHAbelianClosure

#print axioms PostRHAbelianClosure.alpogeRiemannZetaZerosOnLine_iff_RiemannHypothesis
#print axioms PostRHAbelianClosure.primitive_LFunction_one_sub_eq_zero
#print axioms PostRHAbelianClosure.riemannHypothesis_of_alpogeGRH
#print axioms PostRHAbelianClosure.dirichletLZerosOnLine_of_alpogeGRH
#print axioms PostRHAbelianClosure.alpogeGRH_master_closure
#print axioms PostRHAbelianClosure.oneSidedWindowsLambda_Gz_of_RH
#print axioms PostRHAbelianClosure.oneSidedWindowsLambda_Gz_of_alpogeGRH
#print axioms PostRHAbelianClosure.primeCounting_suite_of_alpogeGRH
#print axioms PostRHAbelianClosure.gaussianDedekindZeta_GRH_of_alpogeGRH
#print axioms PostRHAbelianClosure.abelianQuadFamily_GRH_of_alpogeGRH
#print axioms PostRHAbelianClosure.paper2_six_concrete_abelian_fields_closed
#print axioms PostRHAbelianClosure.arbitraryAbelianDirichletProduct_GRH_of_alpogeGRH
#print axioms PostRHAbelianClosure.s3_nonabelian
#print axioms PostRHAbelianClosure.s3Cycle3_is_commutator
#print axioms PostRHAbelianClosure.abelian_hom_kills_s3Cycle3
#print axioms PostRHAbelianClosure.rho2Hom
#print axioms PostRHAbelianClosure.rho2_det_pm_one
#print axioms PostRHAbelianClosure.rho2_injective
#print axioms PostRHAbelianClosure.rho2Trace_values
#print axioms PostRHAbelianClosure.rho2_irreducible_inner_product
#print axioms PostRHAbelianClosure.s3_cubic_perm_char_decomp
#print axioms PostRHAbelianClosure.s3_regular_char_decomp
#print axioms PostRHAbelianClosure.rho2_not_sum_of_oneDim_characters
#print axioms PostRHAbelianClosure.cubicDisc23_discriminant
#print axioms PostRHAbelianClosure.cubicDisc23_frobenius_splitting
#print axioms PostRHAbelianClosure.postAlpoge_nonAbelian_cubic_reduction
#print axioms PostRHAbelianClosure.nonAbelian_cubic_frontier_window_bridge
#print axioms PostRHAbelianClosure.alpogeGRH_does_not_force_arbitrary_symmetric_factor
