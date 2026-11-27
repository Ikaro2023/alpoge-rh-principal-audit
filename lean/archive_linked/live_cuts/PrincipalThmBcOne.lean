import Development.AutomorphicArithmetic.AutomorphicVarieties.OddResidueBounds.ThmBcOfPsiBound
import PrincipalCounts
import PrincipalLog
import Development.AutomorphicArithmetic.AutomorphicVarieties.CMFieldExponentialBounds.AdmissibleOfPageN

/-!
# Mission C3, cut 1 -- the Stickelberger bound is NOT needed at the principal character

`ThmBc Ct` / `ThmBcFree` (archive: `PrimeSetBoundDataOfPrimitiveChar.lean:59-67`) quantify over ALL `M : AbF`;
the archive proves them (`ThmBcOfPsiBound.lean:147-295`) from `deg`, `StickBound`, `PrimeBound`, and `StickBound`
is used ONLY for primes `l ∣ finrank ℚ E`, which `deg` forces to divide `M.deg`.
The principal-character path (`PrincipalVWinIII.lean:73`) instantiates `ThmBc` ONLY at `M := AbF.ofChar PChar.one`,
whose degree is `1` (so no odd prime divides `M.deg`, the Stickelberger branch is empty).

This file (compiled against the UNMODIFIED, read-only archive oleans, nothing imported from the project layer)
proves exactly that:

* `deg_ofChar_one`            : `(AbF.ofChar PChar.one).deg = 1`
* `thmBcFreeAt_of`            : the free form of `ThmBc` for ONE `M` with `M.deg = 1`, from `deg` and `PrimeBound` only
* `ThmBcAt`, `thmBcAt_of_free`: the `Ct`-form for one `M` (same reduction as the archive's `thmBc_iff.2`)
* `thmBcAtOne_of_psiBound`    : `ThmBcAt (AbF.ofChar PChar.one) Ct` from `PsiBound` -- NO `stickBound`
* `ThmBc.toAt`                : `ThmBc Ct → ThmBcAt M₀ Ct` (so the new hypothesis is weaker: a drop-in for consumers)

The proof of `thmBcFreeAt_of` is the archive's private `thmBc_of` with the Stickelberger branch replaced by the
(vacuous) degree argument; `log_bnd_le_mul_log'` is a verbatim copy of the archive's private lemma.
-/

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd

namespace C3Check

theorem deg_ofChar_one : (AbF.ofChar Formalism.HC.PChar.one).deg = 1 := by
  unfold AbF.deg
  rw [Subgroup.index_eq_one]
  ext x
  simp only [Subgroup.mem_top, iff_true]
  have hsub : Subsingleton (ZMod (AbF.ofChar Formalism.HC.PChar.one).m)ˣ := by
    show Subsingleton (ZMod 1)ˣ
    infer_instance
  have hx : x = 1 := hsub.elim x 1
  rw [hx]
  exact Subgroup.one_mem _

/-- verbatim copy of the archive's private `log_bnd_le_mul_log` (`ThmBcOfPsiBound.lean:110-145`) -/
theorem log_bnd_le_mul_log' (F t e : ℕ) (hF : 0 < F) (ht : 2 ≤ t) (he : e + 1 ≤ t) :
    Real.log (bnd F (e + 1)) ≤ (2 * t + 5) * Real.log (t * F) := by
  have htF : 2 ≤ t * F := le_trans ht (Nat.le_mul_of_pos_right t hF)
  have h1 : 16 ≤ (t * F) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (t * F) ^ 4 := Nat.pow_le_pow_left htF 4
  have h2 : F ^ (e + 1 + 1) ≤ (t * F) ^ (t + 1) :=
    calc F ^ (e + 1 + 1) ≤ (t * F) ^ (e + 1 + 1) :=
          Nat.pow_le_pow_left (Nat.le_mul_of_pos_left F (by omega)) _
      _ ≤ (t * F) ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (e + 1).factorial ≤ (t * F) ^ t :=
    calc (e + 1).factorial ≤ (e + 1) ^ (e + 1) := Nat.factorial_le_pow _
      _ ≤ t ^ (e + 1) := Nat.pow_le_pow_left he _
      _ ≤ t ^ t := Nat.pow_le_pow_right (by omega) he
      _ ≤ (t * F) ^ t := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right t hF) _
  have hnat : 16 * F ^ (e + 1 + 1) * (e + 1).factorial ≤ (t * F) ^ (2 * t + 5) := by
    calc 16 * F ^ (e + 1 + 1) * (e + 1).factorial
        ≤ (t * F) ^ 4 * (t * F) ^ (t + 1) * (t * F) ^ t :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = (t * F) ^ (2 * t + 5) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
  have hF' : (0 : ℝ) < F := by exact_mod_cast hF
  have hreal : bnd F (e + 1) ≤ ((t : ℝ) * F) ^ (2 * t + 5) := by
    unfold bnd
    exact_mod_cast hnat
  have hpos : 0 < bnd F (e + 1) := by
    unfold bnd
    positivity
  calc Real.log (bnd F (e + 1)) ≤ Real.log (((t : ℝ) * F) ^ (2 * t + 5)) :=
        Real.log_le_log hpos hreal
    _ = (2 * t + 5) * Real.log (t * F) := by
        rw [Real.log_pow]
        push_cast
        ring

/-- The free form of `ThmBc` for ONE `M` of degree 1: no Stickelberger input (`StickBound`) at all. -/
theorem thmBcFreeAt_of (M : AbF) (hdeg1 : M.deg = 1)
    (hD : ∀ (e q d : ℕ), PrimePair M.m q d → ∀ (E : Type) [Field E] [NumberField E], IsCompField M e q d E →
      ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ Module.finrank ℚ E → l ∣ M.deg)
    (hP : PrimeBound) :
    ∃ C : ℝ, ∀ (e t q d : ℕ), 2 ≤ e → 2 ≤ t → PrimePair M.m q d →
      ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E], IsCompField M e q d E →
        VVminusLe E t (minusBound C M.deg (Module.finrank ℚ E) (condF E) t) := by
  refine ⟨0, ?_⟩
  intro e t q d he ht hpp E _ _ _ hcomp
  have hmem : condF E ∈ {N : ℕ | 0 < N ∧ Nonempty (E →ₐ[ℚ] CyclotomicField N ℚ)} := by
    unfold condF
    apply Nat.sInf_mem
    unfold IsCompField at hcomp
    obtain ⟨N, hN0, j, -⟩ := hcomp
    exact ⟨N, Nat.pos_of_ne_zero hN0.out, ⟨j⟩⟩
  obtain ⟨hFpos, hemb⟩ := hmem
  have hdvd : ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ Module.finrank ℚ E → l ∣ M.deg :=
    hD e q d hpp E hcomp
  -- the Stickelberger branch (`l ∣ finrank ℚ E`, `l ≠ 2`) is EMPTY because `M.deg = 1`
  have hnone : ∀ l : ℕ, l.Prime → l ≠ 2 → ¬ l ∣ Module.finrank ℚ E := by
    intro l hl hl2 hld
    have h1 := hdvd l hl hl2 hld
    rw [hdeg1] at h1
    exact hl.not_dvd_one h1
  unfold VVminusLe minusBound
  intro Ω _ _ _ ld
  set F := condF E with hFdef
  set dE := Module.finrank ℚ E with hdE
  refine ⟨?_, ?_⟩
  · intro p hpF e' hp2 he' _
    exact (hP E Ω F hFpos hemb ld e' he').1 p hp2 (hnone p hpF.out hp2)
  · intro S hS2
    rw [← Finset.sum_filter_add_sum_filter_not S (fun l : Nat.Primes => ¬ (l : ℕ) ∣ dE)]
    have hF1 : (1 : ℝ) ≤ F := by exact_mod_cast hFpos
    have ht1 : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have hlogtF : 0 ≤ Real.log ((t : ℝ) * F) := Real.log_nonneg (by nlinarith)
    have hd0 : (0 : ℝ) ≤ dE := Nat.cast_nonneg _
    have hA : ∑ l ∈ S.filter (fun l : Nat.Primes => ¬ (l : ℕ) ∣ dE),
        Real.log ((l : ℕ) : ℝ) * ∑ e' ∈ Finset.Ico 1 t, ((minusLen (ld (l : ℕ)) e').toNat : ℝ) ≤
        3 * dE * t ^ 2 * Real.log (t * F) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ e' ∈ Finset.Ico 1 t, ∑ l ∈ S.filter (fun l : Nat.Primes => ¬ (l : ℕ) ∣ dE),
            Real.log ((l : ℕ) : ℝ) * ((minusLen (ld (l : ℕ)) e').toNat : ℝ)
          ≤ ∑ e' ∈ Finset.Ico 1 t, (dE : ℝ) * ((2 * t + 5) * Real.log (t * F)) := by
            apply Finset.sum_le_sum
            intro e' he'
            rw [Finset.mem_Ico] at he'
            have hb := (hP E Ω F hFpos hemb ld e' he'.1).2
              (S.filter (fun l : Nat.Primes => ¬ (l : ℕ) ∣ dE)) (by
                intro l hl
                rw [Finset.mem_filter] at hl
                exact ⟨hS2 l hl.1, hl.2⟩)
            calc _ ≤ (dE : ℝ) * Real.log (bnd F (e' + 1)) := hb
              _ ≤ _ := mul_le_mul_of_nonneg_left
                  (log_bnd_le_mul_log' F t e' hFpos ht (by omega)) hd0
        _ = ((t - 1 : ℕ) : ℝ) * ((dE : ℝ) * ((2 * t + 5) * Real.log (t * F))) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ 3 * dE * t ^ 2 * Real.log (t * F) := by
            rw [Nat.cast_sub (by omega : 1 ≤ t)]
            push_cast
            have key : ((t : ℝ) - 1) * (2 * t + 5) ≤ 3 * t ^ 2 := by nlinarith
            have := mul_le_mul_of_nonneg_right key (mul_nonneg hd0 hlogtF)
            nlinarith
    have hB : ∑ l ∈ S.filter (fun l : Nat.Primes => ¬ ¬ (l : ℕ) ∣ dE),
        Real.log ((l : ℕ) : ℝ) * ∑ e' ∈ Finset.Ico 1 t, ((minusLen (ld (l : ℕ)) e').toNat : ℝ) ≤
        (0 : ℝ) * ∑ l ∈ M.deg.primeFactors.erase 2,
          (l : ℝ) * (dE : ℝ) ^ 2 * (t : ℝ) ^ 2 * Real.log (t * l * F) ^ 2 := by
      have hempty : S.filter (fun l : Nat.Primes => ¬ ¬ (l : ℕ) ∣ dE) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr (fun l hl hnn => ?_)
        exact hnone l l.2 (hS2 l hl) (not_not.mp hnn)
      rw [hempty, Finset.sum_empty, zero_mul]
    exact add_le_add hA hB

/-- `ThmBc Ct` restricted to a single `M₀` (what the principal-character path actually consumes). -/
def ThmBcAt (M₀ : AbF) (Ct : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (A1 : ℝ) (e t : ℝ → ℕ), admitted A1 Ct e t → ∀ x ≥ (2 : ℝ), ∀ q d : ℕ, PrimePair M₀.m q d →
    ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E], IsCompField M₀ (e x) q d E →
      VVminusLe E (t x) (minusBound C M₀.deg (Module.finrank ℚ E) (condF E) (t x))

theorem ThmBc.toAt {Ct : ℝ} (M₀ : AbF) (h : ThmBc Ct) : ThmBcAt M₀ Ct := by
  obtain ⟨C, H⟩ := h
  exact ⟨C, fun A1 e t ha x hx q d hp E _ _ _ hE => H M₀ A1 e t ha x hx q d hp E hE⟩

theorem thmBcAt_of_free (M₀ : AbF) {Ct : ℝ}
    (H : ∃ C : ℝ, ∀ (e t q d : ℕ), 2 ≤ e → 2 ≤ t → PrimePair M₀.m q d →
      ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E], IsCompField M₀ e q d E →
        VVminusLe E t (minusBound C M₀.deg (Module.finrank ℚ E) (condF E) t)) :
    ThmBcAt M₀ Ct := by
  obtain ⟨C, H⟩ := H
  exact ⟨C, fun A1 e t ha x hx q d hp E _ _ _ hE =>
    H _ _ q d (ha x hx).1 (ha x hx).2.2.1 hp E hE⟩

/-- MAIN: `ThmBc` at the principal character, from `PsiBound` only (no `stickBound`, no `StickBound`). -/
theorem thmBcAtOne_of_psiBound {Ct : ℝ} (h : PsiBound) :
    ThmBcAt (AbF.ofChar Formalism.HC.PChar.one) Ct :=
  thmBcAt_of_free _ (thmBcFreeAt_of _ deg_ofChar_one
    (fun e q d hp E _ _ hE l hl h2 hd => UpperTheory.V.Odd.deg _ e q d hp E hE l hl h2 hd)
    (primeBound_of h))

end C3Check

/-! ## Project layer (PRJ = Alpoge_aritmetika/lean): the three consumers re-pointed from `ThmBc Ct` to `ThmBcAt (ofChar one) Ct`

The bodies below are the project's own `PrincipalVWinIII.principal_vwin_no_caseIII` (PrincipalVWinIII.lean:9-89) and
`PrincipalCountWindow.window_of_principal_counts` (PrincipalCountWindow.lean:7-12) with exactly two changes:
the hypothesis `hc : ThmBc Ct` becomes `hc : ThmBcAt (AbF.ofChar PChar.one) Ct`, and the application
`hCb (AbF.ofChar PChar.one) 4 e t ...` becomes `hCb 4 e t ...` (the `M` argument is now fixed). -/

noncomputable section
open NumberField Formalism.HC UpperTheory.Top
namespace UpperTheory.V

theorem principal_vwin_no_caseIII_at {Ct : ℝ} (hC : 1 ≤ Ct) (hJ : PrincipalSelmer.JointAt PChar.one Ct)
    (hc : C3Check.ThmBcAt (AbF.ofChar PChar.one) Ct) : VWinAt PChar.one Ct := by
  intro eps h0 h1 e he
  set t : ℝ → ℕ := fun x => ⌊x ^ Ct⌋₊ with ht
  have hadm : admitted 4 Ct e t := admissible_of_pageN h0 h1 hC he
  obtain ⟨J, C, P, XJ, hJ0, hmain⟩ := hJ eps 4 h0 h1 e t hadm
  obtain ⟨Cb, hCb⟩ := hc
  obtain ⟨K, hK0, hK⟩ := minusBound_le_exp_of_log_le Cb (AbF.ofChar PChar.one).deg
  obtain ⟨xT, hxT⟩ := error_terms_le_sqrt_exp_rpow eps K C h0
  obtain ⟨xN, hxN⟩ := PrincipalConductor.log_height eps Ct h0 hC
  obtain ⟨Y0, hY0⟩ := log_mul_le_rpow_of_winPair eps h0
  obtain ⟨J', hJ'1, hJJ'⟩ : ∃ J' : ℝ, 1 ≤ J' ∧ J ≤ J' := ⟨max J 1, le_max_right _ _, le_max_left _ _⟩
  have hJ'0 : 0 < J' := by linarith
  obtain ⟨XB, hXB⟩ := eventually_winPair_gt_power eps J' Ct P h0 hJ'0
  obtain ⟨L, hxTL, hxNL, hY0L, h2L⟩ : ∃ L : ℝ, xT ≤ L ∧ xN ≤ L ∧ Y0 ≤ L ∧ 2 ≤ L :=
    ⟨max (max xT xN) (max Y0 2), le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  refine ⟨J', hJ'1, max (max XJ XB) (L ^ J'), ?_⟩
  intro X hX q d hw
  have hXJ : XJ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXB' : XB ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXL : L ^ J' ≤ X := le_trans (le_max_right _ _) hX
  have hLX : L ≤ X ^ (1 / J') := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hL0 _) hXL (le_of_lt (one_div_pos.mpr hJ'0))
    rwa [← Real.rpow_mul hL0, mul_one_div_cancel hJ'0.ne', Real.rpow_one] at this
  have hX1 : 1 ≤ X := by
    have : 1 ≤ L ^ J' := Real.one_le_rpow hL1 hJ'0.le
    linarith
  have hX0 : (0 : ℝ) ≤ X := by linarith
  obtain ⟨hq3, hd3, hPq, hPd⟩ := hXB X hXB' q d hw
  have hlog := hY0 _ (hY0L.trans hLX) q d hw
  have hpow : (X ^ (1 / J')) ^ (eps / 4) = X ^ (eps / (4 * J')) := by
    rw [← Real.rpow_mul hX0]
    congr 1
    field_simp
  have hmono : X ^ (eps / (4 * J')) ≤ X ^ (eps / (4 * J)) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (div_le_div_of_nonneg_left h0.le (by positivity) (by linarith))
  have hlogBase := hlog
  have hlogJ : Real.log (↑q * ↑d) ≤ X ^ (eps / (4 * J)) := by
    rw [hpow] at hlog
    exact hlog.trans hmono
  have hpp : PrimePair 1 q d :=
    ⟨hw.q_prime, hw.q_mod, hw.d_prime, hw.d_mod, Nat.coprime_one_right _⟩
  obtain ⟨Y, ⟨hYlo, hYhi⟩, hY⟩ :=
    hmain X hXJ q d hpp hq3 hd3 hPq hPd hlogJ
  have hWY : X ^ (1 / J') ≤ Y :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hX1 (one_div_le_one_div_of_le (by linarith) hJJ')) hYlo
  refine ⟨Y, hWY, hYhi, ?_⟩
  intro x hxY hxY2
  have hWx : X ^ (1 / J') ≤ x := hWY.trans hxY
  have hLx : L ≤ x := hLX.trans hWx
  have hx2 : 2 ≤ x := h2L.trans hLx
  obtain ⟨hBa, hHV⟩ := hY x hxY hxY2
  intro E _ _ hE
  have hq0 : 0 < q := hw.q_prime.pos
  have hd0 : 0 < d := hw.d_prime.pos
  have hq4 : q % 4 = 3 := by
    have := hw.q_mod
    omega
  have : IsCMField E := isCMField_of_isChiField PChar.one (e x) q d hw.q_prime hq4 E hE
  have hE' : IsCompField (AbF.ofChar PChar.one) (e x) q d E := (isCompField_ofChar PChar.one (e x) q d E).2 hE
  have h2 := hBa E hE'
  have hp := hHV E hE
  have hm := hCb 4 e t hadm x hx2 q d hpp E hE'
  obtain ⟨hc1, hc2, hc3⟩ := conductor_bounds_of_isChiField PChar.one (e x) q d hq0 hd0 E hE
  obtain ⟨-, hpage, ht2, htle⟩ := hadm x hx2
  have ht1 : 1 ≤ t x := by omega
  have hWpos : (0 : ℝ) ≤ X ^ (1 / J') := Real.rpow_nonneg hX0 _
  have hqd : Real.log (↑q * ↑d) ≤ x ^ (eps / 4) := by
    exact hlogBase.trans (Real.rpow_le_rpow hWpos hWx (by linarith))
  have hNt := hxN x (hxNL.trans hLx) (condF E) (t x) (e x) q d hc1 ht1 hq0 hd0 (by simpa [PChar.one] using hc2) hpage htle hqd
  have hmb := hK (Module.finrank ℚ E) (condF E) (t x) (x ^ (eps / 4)) hc1 ht1 hc3 hNt
  have hm' := VVminusLe.mono hm hmb
  have hv := vvle_of_parts h2 hm' hp
  have hu1 : (1 : ℝ) ≤ ↑(condF E) * ↑(t x) := by
    have a : (1 : ℝ) ≤ condF E := by exact_mod_cast hc1
    have b : (1 : ℝ) ≤ t x := by exact_mod_cast ht1
    nlinarith
  have htot := hxT x (hxTL.trans hLx) _ hu1 hNt
  exact VVle.mono hv le_rfl htot

end UpperTheory.V

namespace PrincipalSelmer
open Formalism.HC UpperTheory.Top UpperTheory.V UpperTheory.V.HV

theorem window_of_principal_counts_at {K : BConst} (hB : ThmBab K 401)
    (hin : SumIn) (hi : CountI) (hZ : CountZ) (hii : CountII) (hbc : C3Check.ThmBcAt (AbF.ofChar PChar.one) 401) :
    VWinAt PChar.one 401 := by
  apply principal_vwin_no_caseIII_at (by norm_num) _ hbc
  exact jointAt PChar.one (by norm_num) hB
    (hvAt PChar.one (pointAt PChar.one hin (sumOutOne PChar.one rfl hi hZ hii)) K 401 (by norm_num))

end PrincipalSelmer
