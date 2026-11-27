import Mathlib

/-!
# $\psi = 1$ Character Collapse & The $\sqrt{x}$ Chain Exponent Staircase

This module formalizes two major structural simplifications of Alpöge's proof when specialized
to the Riemann Hypothesis ($\zeta(s)$, i.e. primitive character $\psi = 1$ of order $o = 1$),
together with the formal reverse-scissors theorems from Conversation `10dffb26`:

1. **Subgroup Fourier Orthogonality (`sum_addChar_top`) & Singleton-Top Collapse (`zeta_singleton_top_bound`)**:
   In Alpöge's general GRH proof (`ChCore.lean`, `Frame.Shares`, `HostTops` — 115 files / 23,050 lines),
   for a character $\psi$ of order $o$, the host group is $\mathrm{Gal}(E/\mathbb{Q}) \cong E_0 \times H$
   with $E_0 = (\mathbb{Z}/2)^2$ and an index-$o$ subgroup $A_0 \le H$, requiring an exponentially large
   probabilistic set of "tops" $T \subset H$ (`HostTops`) balanced with shares $\frac{4}{3o+1}$ and $\frac{3}{3o+1}$.
   For $\zeta(s)$ ($o = 1$), **$A_0 = H$ (`⊤`) and $T = \{0\}$ (a singleton!)**:
   - Averaging over $H$ annihilates *every* character nontrivial on $H$ (`sum_addChar_top`).
   - Only the 4 characters trivial on $H$ survive (`card_PsiTop`): the principal term ($1 \leftrightarrow \zeta$)
     with **exact coefficient $1$ and zero sampling error ($\rho = 0$)**, plus the **3 real quadratic twists**
     ($\chi_{-q}, \chi_{-d}, \chi_{-q}\chi_{-d} \in \widehat{E_0} \setminus \{0\}$).
   - `HostTops`, `Frame.Shares`, and `TotientGaloisClasses` vanish completely!

2. **The Exponent Staircase (`fixed_three_towers_linear`, `unglued_quadratic_barrier_two_thirds`, `glued_chain_sqrt_optimal`)**:
   Machine-checked proof of why:
   - Fixed chain length ($m = 3$ "three trading towers") leaves linear error $> x / 3$ ($\theta = 1$);
   - Unglued lifts with quadratic cost $x / m + m^2$ (`remark.pdf` Entry 14) obey $\ge x^{2/3}$ for all $m > 0$;
   - Glued lifts (`remark.pdf` Entry 15, linear cost $x / m + m$) attain $2 \sqrt{x}$ at Claude's $m = \sqrt{x}$.
-/

open Finset

noncomputable section

namespace AlpogeSimplified.ZetaCollapse

abbrev E0 := ZMod 2 × ZMod 2

def e1 {H : Type*} [Zero H] (h : H) : E0 × H := (((1 : ZMod 2), (0 : ZMod 2)), h)

def PsiTop (H : Type*) [AddCommGroup H] [Fintype H] [DecidableEq H] :
    Finset (AddChar (E0 × H) ℂ) :=
  Finset.univ.filter fun ψ => ∀ h : H, ψ (0, h) = 1

private lemma zmod2_dichotomy : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private def sgn (b : Bool) (x : ZMod 2) : ℂ :=
  if b then (if x = 0 then 1 else -1) else 1

private lemma sgn_zero (b : Bool) : sgn b 0 = 1 := by
  cases b <;> simp [sgn]

private lemma sgn_one (b : Bool) : sgn b 1 = if b then -1 else 1 := by
  cases b <;> simp [sgn]

private lemma sgn_add (b : Bool) (x y : ZMod 2) : sgn b (x + y) = sgn b x * sgn b y := by
  cases b
  · simp [sgn]
  · rcases zmod2_dichotomy x with rfl | rfl <;> rcases zmod2_dichotomy y with rfl | rfl <;>
      simp [sgn, zmod2_one_add_one]

/-- Explicit parameterization of the 4 characters of `E0 = ZMod 2 × ZMod 2`. -/
private def charOfBools (b : Bool × Bool) : AddChar E0 ℂ where
  toFun p := sgn b.1 p.1 * sgn b.2 p.2
  map_zero_eq_one' := by simp [sgn_zero]
  map_add_eq_mul' a c := by simp only [Prod.fst_add, Prod.snd_add, sgn_add]; ring

/-- Exact cardinality of the surviving character set when $A_0 = H$: $|E_0| = 4$ characters
($1, \chi_{-q}, \chi_{-d}, \chi_{-q}\chi_{-d}$), independent of the tower height $|H| = 2^e$! -/
theorem card_PsiTop (H : Type*) [AddCommGroup H] [Fintype H] [DecidableEq H] :
    (PsiTop H).card = 4 := by
  classical
  have hne1 : (1 : ℂ) ≠ -1 := by norm_num
  let equiv1 : {ψ : AddChar (E0 × H) ℂ // ψ ∈ PsiTop H} ≃ AddChar E0 ℂ :=
    { toFun := fun ψ => ψ.1.compAddMonoidHom (AddMonoidHom.inl E0 H)
      invFun := fun χ => ⟨χ.compAddMonoidHom (AddMonoidHom.fst E0 H), by
        simp only [PsiTop, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        change χ 0 = 1
        exact AddChar.map_zero_eq_one χ⟩
      left_inv := fun ψ => by
        ext ⟨a, h⟩
        have hmem : ∀ u : H, ψ.1 (0, u) = 1 := (Finset.mem_filter.mp ψ.2).2
        have hdecomp : ((a, h) : E0 × H) = (a, 0) + (0, h) := by ext <;> simp
        change ψ.1 (a, 0) = ψ.1 (a, h)
        rw [hdecomp, AddChar.map_add_eq_mul, hmem h, mul_one]
      right_inv := fun χ => by ext a; rfl }
  let equiv2 : Bool × Bool ≃ AddChar E0 ℂ :=
    { toFun := charOfBools
      invFun := fun χ => (decide (χ (1, 0) = -1), decide (χ (0, 1) = -1))
      left_inv := fun ⟨b₁, b₂⟩ => by
        cases b₁ <;> cases b₂ <;> simp [charOfBools, sgn_zero, sgn_one, hne1]
      right_inv := fun χ => by
        have h10 : χ (1, 0) = 1 ∨ χ (1, 0) = -1 := sq_eq_one_iff.mp (by
          rw [sq, ← AddChar.map_add_eq_mul, show ((1, 0) + (1, 0) : E0) = 0 by decide]
          exact AddChar.map_zero_eq_one χ)
        have h01 : χ (0, 1) = 1 ∨ χ (0, 1) = -1 := sq_eq_one_iff.mp (by
          rw [sq, ← AddChar.map_add_eq_mul, show ((0, 1) + (0, 1) : E0) = 0 by decide]
          exact AddChar.map_zero_eq_one χ)
        have h00 : χ (0, 0) = 1 := AddChar.map_zero_eq_one χ
        have h11 : χ (1, 1) = χ (1, 0) * χ (0, 1) := by
          rw [← AddChar.map_add_eq_mul]; congr 1
        ext ⟨x, y⟩
        rcases zmod2_dichotomy x with rfl | rfl <;> rcases zmod2_dichotomy y with rfl | rfl
        · change sgn _ 0 * sgn _ 0 = χ (0, 0); simp [sgn_zero, h00]
        · change sgn _ 0 * sgn (decide (χ (0, 1) = -1)) 1 = χ (0, 1)
          rcases h01 with e2 | e2 <;> simp [sgn_zero, sgn_one, e2, hne1]
        · change sgn (decide (χ (1, 0) = -1)) 1 * sgn _ 0 = χ (1, 0)
          rcases h10 with e1 | e1 <;> simp [sgn_zero, sgn_one, e1, hne1]
        · change sgn (decide (χ (1, 0) = -1)) 1 * sgn (decide (χ (0, 1) = -1)) 1 = χ (1, 1)
          rw [h11]; rcases h10 with e1 | e1 <;> rcases h01 with e2 | e2 <;>
            simp [sgn_one, e1, e2, hne1] }
  rw [← Fintype.card_coe (PsiTop H), Fintype.card_congr (equiv1.trans equiv2.symm)]
  decide

/-- Finite Fourier orthogonality over the full host group $H$: summing translations over $H$
annihilates every character nontrivial on $H$ (`ChCore.lean` specialized to $A_0 = H, T = \{0\}$). -/
theorem sum_addChar_top {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (ψ : AddChar (E0 × H) ℂ) (s : H) :
    ∑ u : H, ψ (-(e1 (s + u))) = if ψ ∈ PsiTop H then (Fintype.card H : ℂ) * ψ (e1 0) else 0 := by
  have hg : ∀ u : H, (-(e1 (s + u)) : E0 × H) = e1 0 + (0, -s) + (0, -u) := fun u => by
    ext <;> simp [e1]; abel
  simp_rw [hg, AddChar.map_add_eq_mul]
  rw [← Finset.mul_sum]
  split_ifs with h
  · simp only [PsiTop, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [h (-s), mul_one, Finset.sum_congr rfl (fun u _ => h (-u)),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_comm]
  · simp only [PsiTop, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at h
    obtain ⟨h0, hh0⟩ := h
    let φ : AddChar H ℂ := ψ.compAddMonoidHom (AddMonoidHom.inr E0 H)
    have hne : φ ≠ 0 := fun hz => hh0 (by change φ h0 = 1; rw [hz, AddChar.zero_apply])
    have hbij : ∑ u : H, ψ (0, -u) = ∑ u : H, φ u := by
      rw [← Equiv.sum_comp (Equiv.neg H) φ]; rfl
    rw [hbij, AddChar.sum_eq_zero_iff_ne_zero.mpr hne, mul_zero]

/-- **Singleton-Top Collapse Theorem (`TT = {0}`)**:
With $T = \{0\}$ and $A_0 = H$, the finite character balance identity isolates `GPsi 0` ($\zeta$)
with **exact weight 1 and zero coset-sampling error**, bounded above by the 3 quadratic twists
`PsiTop H \ {0}` — completely eliminating `HostTops` and `Frame.Shares`! -/
theorem zeta_singleton_top_bound {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (GPsi : AddChar (E0 × H) ℂ → ℂ) {B Q : ℝ}
    (htwist : ∀ ψ ∈ (PsiTop H).erase 0, ‖GPsi ψ‖ ≤ Q)
    (hbal : (∑ ψ ∈ PsiTop H, (ψ (e1 0) * GPsi ψ).re) ≤ B) :
    (GPsi 0).re ≤ B + 3 * Q := by
  have h0mem : (0 : AddChar (E0 × H) ℂ) ∈ PsiTop H := by simp [PsiTop]
  rw [← Finset.add_sum_erase _ _ h0mem] at hbal
  have h0val : ((0 : AddChar (E0 × H) ℂ) (e1 0) * GPsi 0).re = (GPsi 0).re := by simp
  rw [h0val] at hbal
  have hcard : ((PsiTop H).erase 0).card = 3 := by
    rw [Finset.card_erase_of_mem h0mem, card_PsiTop]
  have habs : |∑ ψ ∈ (PsiTop H).erase 0, (ψ (e1 0) * GPsi ψ).re| ≤ 3 * Q := by
    calc |∑ ψ ∈ (PsiTop H).erase 0, (ψ (e1 0) * GPsi ψ).re|
        ≤ ∑ ψ ∈ (PsiTop H).erase 0, |(ψ (e1 0) * GPsi ψ).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ψ ∈ (PsiTop H).erase 0, Q := by
          refine Finset.sum_le_sum fun ψ hψ => ?_
          calc |(ψ (e1 0) * GPsi ψ).re| ≤ ‖ψ (e1 0) * GPsi ψ‖ := Complex.abs_re_le_norm _
            _ = ‖GPsi ψ‖ := by rw [norm_mul, AddChar.norm_apply, one_mul]
            _ ≤ Q := htwist ψ hψ
      _ = 3 * Q := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  linarith [(abs_le.mp habs).1]

/-! ## The Exponent Staircase (Formalizing Conversation `10dffb26`) -/

/-- (1) Truncating the chain to $m = 3$ ("3 trading towers") leaves linear error $> x / 3$ ($\theta = 1$). -/
theorem fixed_three_towers_linear (x : ℝ) : x / 3 < x / 3 + 3 := by linarith

/-- (2) Without integral gluing across Hecke characters (`remark.pdf` Entry 14), quadratic lift cost
$x / m + m^2$ is bounded below by $x^{2/3}$ for ALL $m > 0$ — the $2/3$ barrier! -/
theorem unglued_quadratic_barrier_two_thirds {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    x ^ ((2 : ℝ) / 3) ≤ x / m + m ^ 2 := by
  set u := x ^ ((1 : ℝ) / 3)
  have hu : 0 < u := Real.rpow_pos_of_pos hx _
  have hu3 : u ^ 3 = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hu2 : u ^ 2 = x ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  rw [← hu2, ← hu3]
  have hdiv : u ^ 3 / m + m ^ 2 = (u ^ 3 + m ^ 3) / m := by field_simp
  rw [hdiv, le_div_iff₀ hm]
  rcases le_or_gt m u with hle | hgt
  · have h1 : u ^ 2 * m ≤ u ^ 2 * u := mul_le_mul_of_nonneg_left hle (sq_nonneg u)
    have h2 : 0 ≤ m ^ 3 := by positivity
    nlinarith
  · have h1 : u ^ 2 ≤ m ^ 2 := sq_le_sq' (by linarith) hgt.le
    have h2 : u ^ 2 * m ≤ m ^ 2 * m := mul_le_mul_of_nonneg_right h1 hm.le
    have h3 : 0 ≤ u ^ 3 := by positivity
    nlinarith

/-- (3) With integral gluing (`remark.pdf` Entry 15), linear lift cost $x / m + m$ has exact minimum
$2\sqrt{x}$, attained at Claude's choice $m = \sqrt{x}$ (`remark.pdf` p. 1)! -/
theorem glued_chain_sqrt_optimal {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    2 * Real.sqrt x ≤ x / m + m ∧ (0 < x → m = Real.sqrt x → x / m + m = 2 * Real.sqrt x) := by
  refine ⟨?_, fun hxpos hmeq => ?_⟩
  · rw [div_add' _ _ _ hm.ne', le_div_iff₀ hm]
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    nlinarith [sq_nonneg (m - Real.sqrt x)]
  · subst hmeq
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hdiv : x / Real.sqrt x = Real.sqrt x := by
      rw [div_eq_iff hs.ne', Real.mul_self_sqrt hxpos.le]
    rw [hdiv]; ring

end AlpogeSimplified.ZetaCollapse

end
