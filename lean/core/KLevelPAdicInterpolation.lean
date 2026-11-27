import Mathlib

/-!
# Spin-Off A2: $K$-Level $p$-adic Interpolation, General $K \times K$ Adjugate Ideal Divisibility (`KeyMinorDvdK`), Constructive CRT Lifting, and Exact $K = 3$ Elementary-Divisor Obstruction (`KLevelPAdicInterpolation.lean`)

Standalone, pure-Mathlib, 5-checker-verifiable Lean 4.33.1 formalization advancing Spin-Off A2
of Alpöge's Footnote 7 (`ConstLiftWordK K` beyond the archive's `K = 2` wall in `ThmEFull.lean`):

## Main Theorems Proved (Zero `sorry`, Only `[propext, Classical.choice, Quot.sound]`)
1. `keyMinorDvdK`: **General $K \times K$ Adjugate/Cramer Ideal Divisibility** over ANY commutative
   ring `R`: if `(A.mulVec x) i ∈ I` for all `i : Fin K`, then `A.det * x j ∈ I` for all `j : Fin K`
   (generalizing the archive's 509-file `2 × 2` `KeyMinorDvd` to arbitrary `K ≥ 1`).
2. `keyMinorDvdK_submatrix`: Rectangular submatrix generalization for any `m × n` system.
3. `vandermonde_ideal_dvdK`: Exact Vandermonde specialization: if `∑ k, c k * α i ^ k ∈ I` for all
   `i : Fin K`, then `(∏ i < j, (α j - α i)) * c k ∈ I` for all `k : Fin K`.
4. `constLift_two_ideal_iff`: **Exact `K = 2` Equivalence** — two target residues `(c₀, c₁)` admit a
   simultaneous lift `f - c₀ ∈ I₀ ∧ f - c₁ ∈ I₁` iff `c₁ - c₀ ∈ I₀ + I₁` (capturing `WordDD` in
   `ThmEFull.lean` via a single two-generator ideal invariant).
5. `kLevel_constLift_of_pairwise_power` & `kLevel_constLift_asymmetric`:
   **Constructive $K$-Level Pairwise-Resultant Lifting Theorem** over ANY commutative ring `R`
   (specializing to `𝒪[[X]]`): if `ϖ ^ d ∈ I i + I j` for every `i ≠ j : Fin K`, then for EVERY
   tuple `c : Fin K → R` there exists a global lift `f : R` satisfying
   `f - ϖ ^ ((K - 1) * d) * c i ∈ I i` for all `i : Fin K` (with exact asymmetric product bound
   `∏ j ≠ i, ϖ ^ (d i j)` when pairwise exponents vary).
6. `k3_pairwise_compatible_not_globally_liftable` & `k3_scaled_lift_exists`:
   **Exact `K = 3` Elementary-Divisor Obstruction** in `ℤ[X]` (embedding into `ℤ₂[[X]]`) for
   `I₀ = (X)`, `I₁ = (X - 2)`, `I₂ = (X - 4)`: the target `(0, 2, 0)` satisfies ALL THREE pairwise
   sum conditions `c_j - c_i ∈ I_i + I_j`, YET admits NO global lift `f ∈ ℤ[X]` (because `f(0) = f(4) = 0`
   forces `4 ∣ f(2)`, contradicting `f(2) = 2`), whereas scaling by the second elementary divisor `2`
   lifts via `f(X) = -X(X - 4)`! This formally separates `K ≥ 3` multi-generator lifting from `K = 2`'s
   single-invariant `Ideal.mem_span_pair`.
-/

open Finset Matrix Polynomial

namespace KLevelPAdicInterpolation

/-! ## Part 1: General $K \times K$ Adjugate/Cramer Ideal Divisibility (`KeyMinorDvdK`) -/

/-- **General $K \times K$ Ideal Divisibility (`KeyMinorDvdK`):**
    Over ANY commutative ring `R`, if `A : Matrix (Fin K) (Fin K) R`, `x : Fin K → R`, and
    every entry `(A.mulVec x) i` belongs to an ideal `I : Ideal R`, then `A.det * x j ∈ I`
    for every `j : Fin K`. -/
theorem keyMinorDvdK {R : Type*} [CommRing R] {K : ℕ}
    (I : Ideal R) (A : Matrix (Fin K) (Fin K) R) (x : Fin K → R)
    (hAx : ∀ i : Fin K, A.mulVec x i ∈ I) (j : Fin K) :
    A.det * x j ∈ I := by
  have hmul : (A.adjugate.mulVec (A.mulVec x)) j = A.det * x j := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul]
  rw [← hmul]
  simp only [Matrix.mulVec, dotProduct]
  exact I.sum_mem (fun i _ => I.mul_mem_left (A.adjugate j i) (hAx i))

/-- Rectangular submatrix version of `KeyMinorDvdK`: extracting any `K × K` submatrix from an
    `m × n` linear system whose right-hand side vanishes modulo `I`. -/
theorem keyMinorDvdK_submatrix {R : Type*} [CommRing R] {m n K : ℕ}
    (I : Ideal R) (M : Matrix (Fin m) (Fin n) R) (x : Fin n → R)
    (rowIdx : Fin K → Fin m) (colIdx : Fin K → Fin n)
    (hcol_zero : ∀ j : Fin n, (∀ k : Fin K, colIdx k ≠ j) → x j ∈ I)
    (hMx : ∀ i : Fin m, M.mulVec x i ∈ I) (hInj : Function.Injective colIdx) (k₀ : Fin K) :
    (M.submatrix rowIdx colIdx).det * x (colIdx k₀) ∈ I := by
  let A : Matrix (Fin K) (Fin K) R := M.submatrix rowIdx colIdx
  let y : Fin K → R := fun k => x (colIdx k)
  refine keyMinorDvdK I A y (fun r => ?_) k₀
  have hfull : M.mulVec x (rowIdx r) ∈ I := hMx (rowIdx r)
  have hdiff : M.mulVec x (rowIdx r) - A.mulVec y r ∈ I := by
    simp only [Matrix.mulVec, dotProduct, A, y, Matrix.submatrix_apply]
    have hImg : ∑ k : Fin K, M (rowIdx r) (colIdx k) * x (colIdx k) =
        ∑ j ∈ Finset.univ.image colIdx, M (rowIdx r) j * x j := by
      rw [Finset.sum_image (fun a _ b _ h => hInj h)]
    rw [hImg, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image colIdx)), add_sub_cancel_right]
    refine I.sum_mem (fun j hj => ?_)
    have hnot : ∀ k : Fin K, colIdx k ≠ j := by
      intro k hk
      have hmem : j ∈ Finset.univ.image colIdx := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
      exact (Finset.mem_sdiff.mp hj).2 hmem
    exact I.mul_mem_left (M (rowIdx r) j) (hcol_zero j hnot)
  have heq : A.mulVec y r = M.mulVec x (rowIdx r) - (M.mulVec x (rowIdx r) - A.mulVec y r) := by ring
  rw [heq]
  exact I.sub_mem hfull hdiff

/-- **Vandermonde Ideal Divisibility (`K`-Point Polynomial Interpolation):**
    If a degree `< K` polynomial `∑ k, c k * X^k` evaluates into `I` at `K` points `α 0, ..., α (K-1)`,
    then `(∏ i < j, (α j - α i)) * c k ∈ I` for every coefficient `c k`. -/
theorem vandermonde_ideal_dvdK {R : Type*} [CommRing R] {K : ℕ}
    (I : Ideal R) (α c : Fin K → R)
    (heval : ∀ i : Fin K, ∑ k : Fin K, α i ^ (k : ℕ) * c k ∈ I) (k : Fin K) :
    (∏ i : Fin K, ∏ j ∈ Finset.Ioi i, (α j - α i)) * c k ∈ I := by
  have hdet : (Matrix.vandermonde α).det = ∏ i : Fin K, ∏ j ∈ Finset.Ioi i, (α j - α i) :=
    Matrix.det_vandermonde α
  rw [← hdet]
  refine keyMinorDvdK I (Matrix.vandermonde α) c (fun i => ?_) k
  simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using heval i

/-! ## Part 2: Exact `K = 2` Equivalence and Constructive $K$-Level CRT Lifting -/

/-- **Exact `K = 2` Constant-Gluing Equivalence:**
    Two residues `(c₀, c₁)` admit a simultaneous lift `f - c₀ ∈ I₀ ∧ f - c₁ ∈ I₁`
    IF AND ONLY IF `c₁ - c₀ ∈ I₀ + I₁`. -/
theorem constLift_two_ideal_iff {R : Type*} [CommRing R] (I₀ I₁ : Ideal R) (c₀ c₁ : R) :
    (∃ f : R, f - c₀ ∈ I₀ ∧ f - c₁ ∈ I₁) ↔ c₁ - c₀ ∈ I₀ + I₁ := by
  constructor
  · rintro ⟨f, h0, h1⟩
    have heq : c₁ - c₀ = (f - c₀) + (-(f - c₁)) := by ring
    rw [heq]
    exact Submodule.add_mem_sup h0 (I₁.neg_mem h1)
  · intro hmem
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, v, hv, huv⟩
    refine ⟨c₀ + u, ?_, ?_⟩
    · simpa using hu
    · have heq : c₀ + u - c₁ = -v := by
        have h1 : u - (c₁ - c₀) = -v := by
          calc u - (c₁ - c₀) = u - (u + v) := by rw [huv]
            _ = -v := by ring
        calc c₀ + u - c₁ = u - (c₁ - c₀) := by ring
          _ = -v := h1
      rw [heq]
      exact I₁.neg_mem hv

/-- Helper: product of elements congruent to `a j` modulo an ideal `I` is congruent to `∏ a j` mod `I`. -/
private lemma prod_sub_prod_mem_ideal {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (I : Ideal R) (s : Finset ι) (a b : ι → R) (h : ∀ j ∈ s, a j - b j ∈ I) :
    (∏ j ∈ s, a j) - (∏ j ∈ s, b j) ∈ I := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have h1 : a x - b x ∈ I := h x (Finset.mem_insert_self x t)
    have h2 : (∏ j ∈ t, a j) - (∏ j ∈ t, b j) ∈ I :=
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have heq : a x * (∏ j ∈ t, a j) - b x * (∏ j ∈ t, b j) =
        (a x - b x) * (∏ j ∈ t, a j) + b x * ((∏ j ∈ t, a j) - (∏ j ∈ t, b j)) := by ring
    rw [heq]
    exact I.add_mem (I.mul_mem_right _ h1) (I.mul_mem_left _ h2)

/-- **Asymmetric Constructive $K$-Level Constant Lifting Theorem:**
    Over ANY commutative ring `R`, given `K` ideals `I : Fin K → Ideal R` and elements
    `r : Fin K → Fin K → R` such that `r i j ∈ I i + I j` for every `i ≠ j`,
    ANY target tuple `c : Fin K → R` admits a global lift `f : R` matching `(∏ j ≠ i, r i j) * c i`
    modulo `I i` simultaneously for ALL `i : Fin K`! -/
theorem kLevel_constLift_asymmetric {R : Type*} [CommRing R] {K : ℕ}
    (I : Fin K → Ideal R) (r : Fin K → Fin K → R)
    (hr : ∀ i j : Fin K, i ≠ j → r i j ∈ I i + I j)
    (c : Fin K → R) :
    ∃ f : R, ∀ i : Fin K, f - (∏ j ∈ Finset.univ.erase i, r i j) * c i ∈ I i := by
  classical
  have hsplit : ∀ i j : Fin K, i ≠ j → ∃ uv : R × R, uv.1 ∈ I i ∧ uv.2 ∈ I j ∧ uv.1 + uv.2 = r i j := by
    intro i j hij
    rcases Submodule.mem_sup.mp (hr i j hij) with ⟨u, hu, v, hv, huv⟩
    exact ⟨(u, v), hu, hv, huv⟩
  let u : Fin K → Fin K → R := fun i j =>
    if h : i ≠ j then (Classical.choose (hsplit i j h)).1 else 0
  let v : Fin K → Fin K → R := fun i j =>
    if h : i ≠ j then (Classical.choose (hsplit i j h)).2 else 0
  have hu_mem : ∀ i j : Fin K, i ≠ j → u i j ∈ I i := fun i j hij => by
    change (if h : i ≠ j then (Classical.choose (hsplit i j h)).1 else 0) ∈ I i
    rw [dif_pos hij]
    exact (Classical.choose_spec (hsplit i j hij)).1
  have hv_mem : ∀ i j : Fin K, i ≠ j → v i j ∈ I j := fun i j hij => by
    change (if h : i ≠ j then (Classical.choose (hsplit i j h)).2 else 0) ∈ I j
    rw [dif_pos hij]
    exact (Classical.choose_spec (hsplit i j hij)).2.1
  have huv_eq : ∀ i j : Fin K, i ≠ j → u i j + v i j = r i j := fun i j hij => by
    change (if h : i ≠ j then (Classical.choose (hsplit i j h)).1 else 0) +
           (if h : i ≠ j then (Classical.choose (hsplit i j h)).2 else 0) = r i j
    rw [dif_pos hij, dif_pos hij]
    exact (Classical.choose_spec (hsplit i j hij)).2.2
  -- Constructive Lagrange-CRT idempotent weights `e i = ∏ j ≠ i, v i j`
  let e : Fin K → R := fun i => ∏ j ∈ Finset.univ.erase i, v i j
  have he_off : ∀ i m : Fin K, i ≠ m → e i ∈ I m := by
    intro i m him
    have hm_mem : m ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨him.symm, Finset.mem_univ m⟩
    have hfac : e i = v i m * ∏ j ∈ (Finset.univ.erase i).erase m, v i j := by
      dsimp [e]
      exact (Finset.mul_prod_erase (Finset.univ.erase i) (v i) hm_mem).symm
    rw [hfac]
    exact (I m).mul_mem_right _ (hv_mem i m him)
  have he_diag : ∀ m : Fin K, e m - ∏ j ∈ Finset.univ.erase m, r m j ∈ I m := by
    intro m
    refine prod_sub_prod_mem_ideal (I m) (Finset.univ.erase m) (v m) (r m) (fun j hj => ?_)
    have hmj : m ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hsub : v m j - r m j = -u m j := by
      have hsum := huv_eq m j hmj
      calc v m j - r m j = v m j - (u m j + v m j) := by rw [hsum]
        _ = -u m j := by ring
    rw [hsub]
    exact (I m).neg_mem (hu_mem m j hmj)
  refine ⟨∑ i : Fin K, e i * c i, fun m => ?_⟩
  have hsplit_sum : (∑ i : Fin K, e i * c i) - (∏ j ∈ Finset.univ.erase m, r m j) * c m =
      (e m - ∏ j ∈ Finset.univ.erase m, r m j) * c m +
      ∑ i ∈ Finset.univ.erase m, e i * c i := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => e i * c i) (Finset.mem_univ m)]
    ring
  rw [hsplit_sum]
  refine (I m).add_mem ((I m).mul_mem_right (c m) (he_diag m)) ?_
  refine (I m).sum_mem (fun i hi => ?_)
  have him : i ≠ m := (Finset.mem_erase.mp hi).1
  exact (I m).mul_mem_right (c i) (he_off i m him)

/-- **Uniform-Power $K$-Level Constant Lifting Theorem (`ConstLiftWordK` Budget):**
    If every distinct pair of ideals `(I i, I j)` satisfies `ϖ ^ d ∈ I i + I j` (uniform pairwise
    resultant exponent `d`), then EVERY `K`-tuple `c : Fin K → R` lifts globally with exact loss
    `ϖ ^ ((K - 1) * d)` — linear in `K - 1`! -/
theorem kLevel_constLift_of_pairwise_power {R : Type*} [CommRing R] {K : ℕ}
    (I : Fin K → Ideal R) (ϖ : R) (d : ℕ)
    (hpair : ∀ i j : Fin K, i ≠ j → ϖ ^ d ∈ I i + I j)
    (c : Fin K → R) :
    ∃ f : R, ∀ i : Fin K, f - ϖ ^ ((K - 1) * d) * c i ∈ I i := by
  obtain ⟨f, hf⟩ := kLevel_constLift_asymmetric I (fun _ _ => ϖ ^ d) hpair c
  refine ⟨f, fun i => ?_⟩
  have hprod : (∏ _j ∈ Finset.univ.erase i, ϖ ^ d) = ϖ ^ ((K - 1) * d) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
        ← pow_mul, mul_comm]
  simpa [hprod] using hf i

/-! ## Part 3: Exact `K = 3` Elementary-Divisor Obstruction in `ℤ[X]` -/

/-- Principal ideal `(X - a)` in `ℤ[X]`. -/
noncomputable def evalIdeal (a : ℤ) : Ideal ℤ[X] := Ideal.span {X - C a}

private lemma mem_evalIdeal_iff (a : ℤ) (f : ℤ[X]) :
    f ∈ evalIdeal a ↔ f.eval a = 0 := by
  rw [evalIdeal, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]

private lemma const_sub_mem_evalIdeal_sup (a b : ℤ) :
    C (b - a) ∈ evalIdeal a + evalIdeal b := by
  have heq : C (b - a) = (X - C a) + (-(X - C b)) := by
    rw [map_sub]; ring
  rw [heq]
  exact Submodule.add_mem_sup (Ideal.subset_span (Set.mem_singleton _))
    ((evalIdeal b).neg_mem (Ideal.subset_span (Set.mem_singleton _)))

/-- **Exact `K = 3` Elementary-Divisor Obstruction Theorem:**
    Consider the three principal ideals `I₀ = (X)`, `I₁ = (X - 2)`, `I₂ = (X - 4)` in `ℤ[X]`
    (embedding directly into `ℤ₂[[X]]`) and the constant target triple `(c₀, c₁, c₂) = (0, 2, 0)`.
    1. ALL THREE pairwise compatibility conditions `c_j - c_i ∈ I_i + I_j` HOLD (`2 ∈ I₀ + I₁`,
       `-2 ∈ I₁ + I₂`, `0 ∈ I₀ + I₂`).
    2. YET NO global lift `f ∈ ℤ[X]` satisfies `f - c_i ∈ I_i` for `i = 0, 1, 2`!
    3. Multiplying by the second elementary divisor `2` (giving `(0, 4, 0)`) DOES lift globally
       via `f(X) = -X(X - 4)`. -/
theorem k3_pairwise_compatible_not_globally_liftable :
    (C (2 : ℤ) - C (0 : ℤ) ∈ evalIdeal 0 + evalIdeal 2) ∧
    (C (0 : ℤ) - C (2 : ℤ) ∈ evalIdeal 2 + evalIdeal 4) ∧
    (C (0 : ℤ) - C (0 : ℤ) ∈ evalIdeal 0 + evalIdeal 4) ∧
    ¬ ∃ f : ℤ[X], f - C 0 ∈ evalIdeal 0 ∧ f - C 2 ∈ evalIdeal 2 ∧ f - C 0 ∈ evalIdeal 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using const_sub_mem_evalIdeal_sup 0 2
  · have h := (evalIdeal 2 + evalIdeal 4).neg_mem (const_sub_mem_evalIdeal_sup 2 4)
    simpa [show (4 : ℤ) - 2 = 2 by norm_num] using h
  · simp
  · rintro ⟨f, h0, h2, h4⟩
    rw [mem_evalIdeal_iff] at h0 h2 h4
    simp only [Polynomial.eval_sub, Polynomial.eval_C, sub_zero] at h0 h2 h4
    have hd0 : (X - C (0 : ℤ)) ∣ f := Polynomial.dvd_iff_isRoot.mpr h0
    rcases hd0 with ⟨q, hq⟩
    have hq4 : (4 : ℤ) * q.eval 4 = 0 := by
      have := congrArg (Polynomial.eval 4) hq
      simp only [h4, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_zero] at this
      exact this.symm
    have hq4_zero : q.eval 4 = 0 := by omega
    have hd4 : (X - C (4 : ℤ)) ∣ q := Polynomial.dvd_iff_isRoot.mpr hq4_zero
    rcases hd4 with ⟨r, hr⟩
    have hf2 : f.eval 2 = -4 * r.eval 2 := by
      rw [hq, hr]
      simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X]
      ring
    have hf2_eq : f.eval 2 = 2 := by linarith
    omega

/-- Scaling `(0, 2, 0)` by the second elementary divisor `2` lifts cleanly via `f(X) = -X(X - 4)`. -/
theorem k3_scaled_lift_exists :
    ∃ f : ℤ[X], f - C (2 * 0) ∈ evalIdeal 0 ∧ f - C (2 * 2) ∈ evalIdeal 2 ∧
      f - C (2 * 0) ∈ evalIdeal 4 := by
  refine ⟨-(X * (X - C 4)), ?_, ?_, ?_⟩ <;>
    (rw [mem_evalIdeal_iff]; simp)

end KLevelPAdicInterpolation

#print axioms KLevelPAdicInterpolation.keyMinorDvdK
#print axioms KLevelPAdicInterpolation.keyMinorDvdK_submatrix
#print axioms KLevelPAdicInterpolation.vandermonde_ideal_dvdK
#print axioms KLevelPAdicInterpolation.constLift_two_ideal_iff
#print axioms KLevelPAdicInterpolation.kLevel_constLift_asymmetric
#print axioms KLevelPAdicInterpolation.kLevel_constLift_of_pairwise_power
#print axioms KLevelPAdicInterpolation.k3_pairwise_compatible_not_globally_liftable
#print axioms KLevelPAdicInterpolation.k3_scaled_lift_exists
