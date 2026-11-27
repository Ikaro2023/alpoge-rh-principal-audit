import Development.AutomorphicArithmetic.CharacterBoxes.FieldChi
import Development.AutomorphicArithmetic.CharacterBoxes.WinPairs

open Formalism.HC Formalism.FrobeniusOrbits UpperTheory.Top HostParam.Seam

namespace PrincipalArithmetic

private theorem groupCard :
    Nat.card (Subgroup.zpowers PChar.one.χ) = 1 := by
  change Nat.card (Subgroup.zpowers (1 : DirichletCharacter ℂ 1)) = 1
  rw [Subgroup.zpowers_one_eq_bot, Subgroup.card_bot]

/-- The index is one. The elementary frame bounds therefore agree at every exponent. -/
theorem frameOrder (e : ℕ) :
    (AnyGrp.frame (Subgroup.zpowers PChar.one.χ) e).ord = 2 ^ e := by
  let φ := AnyGrp.frame (Subgroup.zpowers PChar.one.χ) e
  have ho : φ.o = 1 := (AnyGrp.o_eq _ e).trans groupCard
  have hu := φ.ord_le_o_mul_two_pow
  rw [ho, one_mul] at hu
  change φ.ord = 2 ^ φ.e
  exact le_antisymm hu φ.two_pow_le_ord

/-- Principal fields start at exponent two and have exactly dyadic order. -/
theorem fieldOne (e : ℕ) (he : 2 ≤ e) (q d b : ℕ) (hH : HostHyp q d) (hq3 : q ≠ 3)
    (hsplit : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ b → jacobiSym (-(d : ℤ)) p = 1) :
    ∃ (φ : Frame) (H : HostAx φ), φ.e = e ∧ φ.ord = 2 ^ e ∧ H.q = q ∧ H.d = d ∧
      φ.o = (Level.cyc PChar.one).o ∧ FieldRows H.toHostRaw b ∧ H.QS ∣ 2 ^ (e + 2) ∧
      H.QS ≤ 4 * φ.ord ∧ H.KeptInXp (Level.cyc PChar.one).KEPT ∧
      H.ExceptionalCharacterKept (Level.cyc PChar.one).KEPT (Level.cyc PChar.one).psK ∧
      KerChi PChar.one H.toHostRaw ∧ TwistForm PChar.one H.toHostRaw := by
  let Ξ := Subgroup.zpowers PChar.one.χ
  have hs : ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ PChar.one.N → jacobiSym (-(d : ℤ)) l = 1 :=
    fun l hl _ hdvd => (hl.not_dvd_one hdvd).elim
  have hc : Nat.Coprime PChar.one.N (q * d) := Nat.coprime_one_left _
  have hdvd : EvenGrp.QS Ξ e ∣ 2 ^ (e + 2) := by
    have h := EvenGrp.QS_dvd Ξ e
    change EvenGrp.QS Ξ e ∣ Nat.lcm (2 ^ (e + 2)) 1 at h
    simpa using h
  have h4 : 4 * PChar.one.N ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  refine ⟨AnyGrp.frame Ξ e, HostAx.ofRaw (AnyGrp.host Ξ e hH hc he hs), rfl, frameOrder e,
    rfl, rfl, AnyGrp.o_eq _ e, ?_, hdvd, ?_, AnyGrp.keptInXp _ e hH hc he hs,
    AnyGrp.exceptional_character_condition _ e hH hc he hs,
    kerChiAny PChar.one e q d hH hc he hs, twistAny PChar.one e q d hH hc he hs⟩
  · refine ⟨AnyGrp.psQ _ e hH hc he hs, AnyGrp.exists_sqq _ e hH hc he hs,
      AnyGrp.exact _ e hH hc he hs, AnyGrp.QS_le _ e h4, ?_, hq3, hsplit, ?_⟩
    · rw [AnyGrp.o_eq, show Nat.card Ξ = 1 from groupCard, one_pow]
      exact Nat.one_le_two_pow
    · intro l hl hne hlQ
      exact (hne ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
        (hl.dvd_of_dvd_pow (hlQ.trans hdvd)))).elim
  · rw [frameOrder]
    exact (Nat.le_of_dvd (by positivity) hdvd).trans_eq (by ring)

/-- With scaling coefficient one, the cohomological window itself supplies the pair window. -/
theorem pairsOne {eps : ℝ} (hp : 0 < eps) (h52 : eps < 1 / 52)
    (hV : VWinAt PChar.one 401) (hP : PairEx) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ y : ℝ, ∃ W : ℝ, y ≤ W ∧ ∀ x : ℝ, W ≤ x → x ≤ W ^ ((3 : ℝ) / 2) →
      ∃ (Y : ℝ) (q d e : ℕ), WinDatum PChar.one eps J 1 x Y q d e := by
  obtain ⟨e, he⟩ := exists_pageN eps hp
  obtain ⟨J, hJ, X0, hv⟩ := hV eps hp h52 e he
  obtain ⟨Y1, hY1⟩ := hP 1 one_pos eps J hp h52 hJ
  refine ⟨J, hJ, fun y => ?_⟩
  let M := max 1 (max y Y1)
  let X := max X0 (M ^ J)
  have hM : 1 ≤ M := le_max_left _ _
  have h0 : 0 < J := by linarith
  have hX : 0 ≤ X := (Real.rpow_nonneg (zero_le_one.trans hM) _).trans (le_max_right _ _)
  have hmY : M ≤ X ^ (1 / J) := by
    calc M = (M ^ J) ^ (1 / J) := by rw [one_div, Real.rpow_rpow_inv (zero_le_one.trans hM) h0.ne']
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hM) _) (le_max_right _ _) (by positivity)
  have hYX : (X ^ (1 / J)) ^ J = X := by rw [one_div, Real.rpow_inv_rpow hX h0.ne']
  obtain ⟨q, d, hg⟩ := hY1 _ ((le_max_right y Y1).trans ((le_max_right 1 _).trans hmY))
  obtain ⟨W, hW, hWX, hb⟩ := hv X (le_max_left _ _) q d hg.pair
  have hmW := hmY.trans hW
  have hone := hM.trans hmW
  refine ⟨W, (le_max_left y Y1).trans ((le_max_right 1 _).trans hmW), fun x hwx hx => ?_⟩
  have hx2 := hx.trans (Real.rpow_le_rpow_of_exponent_le hone (by norm_num : (3 : ℝ) / 2 ≤ 2))
  have hx1 := hone.trans hwx
  have hxX := hx2.trans hWX
  have page := he x hx1
  refine ⟨X ^ (1 / J), q, d, e x, Real.rpow_le_rpow (zero_le_one.trans hx1) hxX (by positivity),
    hW.trans hwx, hg.mono (by rwa [hYX]), by simpa using page.1, by simpa using page.2, ?_⟩
  intro E _ _ hE
  exact (hb x hwx hx2 E hE).mono (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))) le_rfl

end PrincipalArithmetic
