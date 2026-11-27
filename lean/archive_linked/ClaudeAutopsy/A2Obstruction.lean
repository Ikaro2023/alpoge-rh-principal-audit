import Formalism.DistinguishedUnitIdeals.DistinguishedOrderProofs.ThmEFull
import Formalism.DistinguishedUnitIdeals.FinalArcProps
import Formalism.SharpRestriction.LevelLetterCocycles.AdmBoundsBOfAdm
import Development.AbelianVarietyTheory.Definitions.GaloisGeometry.Alternates

/-!
# Machine-checked companions to the A2 (Footnote 7 / Behrend) autopsy

Everything here is compiled against the UNMODIFIED archive `.olean`s (read-only) and imports
nothing but archive modules.  Three groups:

* `obstruction`  : the archive's word hypotheses force at most two non-thin letters per arc
                   as soon as one `down` letter is present (chain I), and at most two
                   consecutive thick letters when `up` alternates (chain II).
* `calibration`  : the uniform "at most `K` non-thin letters" statement specialises, at `K = 2`,
                   to a THEOREM of the archive (`Full.constLift_of_word` + `word_constants_holds`).
* `combinatorics`: the purely combinatorial bridges generalise verbatim from `2` to `K`.
-/

namespace ClaudeAutopsy

open Formalism.ExponentWindows Formalism.ExponentWindows.E PowerSeries

/-- The non-thin positions of an arc of length `ell`. -/
def nonThin (ell : ℕ) (kind : ℕ → Kind) : Finset ℕ :=
  (Finset.range ell).filter fun s => kind s ≠ Kind.thin

section obstruction

private theorem card_le_two_of_two {ell : ℕ} {kind : ℕ → Kind} (t₀ t₁ : ℕ)
    (ht : ∀ s < ell, s ≠ t₀ → s ≠ t₁ → kind s = Kind.thin) : (nonThin ell kind).card ≤ 2 := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_le_two (a := t₀) (b := t₁))
  intro s hs
  simp only [nonThin, Finset.mem_filter, Finset.mem_range] at hs
  by_contra hne
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  exact hs.2 (ht s hs.1 hne.1 hne.2)

/-- OBSTRUCTION (chain I, text form).  `TextWord` -- the word hypothesis of the archive's
`ThmEFinal` -- allows at most two non-thin letters in an arc. -/
theorem textWord_card_le_two {ℓ ell a₀ : ℕ} {b : ℕ → ℕ} {kind : ℕ → Kind}
    (h : TextWord ℓ ell a₀ b kind) : (nonThin ell kind).card ≤ 2 := by
  obtain ⟨⟨t₀, t₁, ht⟩, -⟩ := h
  exact card_le_two_of_two t₀ t₁ ht

/-- OBSTRUCTION (chain I, primitive form).  `PrimWord` -- the five-shape disjunction consumed by
the archive's primitive Theorem E -- allows at most two non-thin letters as soon as the arc
contains one `down` letter.  (With no `down` letter, `WordNone`, any number of `up`s is allowed.) -/
theorem primWord_card_le_two_of_down {ℓ ell a₀ : ℕ} {b : ℕ → ℕ} {kind : ℕ → Kind}
    (h : PrimWord ℓ ell a₀ b kind) (hd : ∃ s < ell, kind s = Kind.down) :
    (nonThin ell kind).card ≤ 2 := by
  rcases h with h | h | h | h | h
  · obtain ⟨s, hs, hk⟩ := hd
    exact absurd hk (h s hs)
  · obtain ⟨s₁, -, -, h3⟩ := h
    exact card_le_two_of_two s₁ s₁ fun s hs h1 _ => h3 s hs h1
  · obtain ⟨s₀, s₁, -, -, -, -, h4, -⟩ := h
    exact card_le_two_of_two s₀ s₁ h4
  · obtain ⟨s₀, s₁, -, -, -, -, h4⟩ := h
    exact card_le_two_of_two s₀ s₁ h4
  · obtain ⟨s₀, s₁, -, -, -, -, h4, -⟩ := h
    exact card_le_two_of_two s₀ s₁ h4

/-- Same statement for the localisation-level disjunction `ArcWord` that is case-split in
`Formalism.ExponentWindows.E.Full.constLift_of_word`. -/
theorem arcWord_card_le_two_of_down {O : Type} [CommRing O] {r₁ r₂ : ℕ} {ϖ : O} {ℓ ell a₀ : ℕ}
    {p : ℕ → PowerSeries O} {b : ℕ → ℕ} {kind : ℕ → Kind} {U₁ : ℕ → Submodule O (Fin r₁ → O)}
    {U₂ : ℕ → Submodule O (Fin r₂ → O)} {prL : (Fin r₁ → O) →ₗ[O] (Fin r₂ → O)}
    (h : ArcWord ϖ ℓ ell a₀ p b kind U₁ U₂ prL) (hd : ∃ s < ell, kind s = Kind.down) :
    (nonThin ell kind).card ≤ 2 := by
  rcases h with h | h | h | h | h
  · obtain ⟨s, hs, hk⟩ := hd
    exact absurd hk (h s hs)
  · obtain ⟨s₁, -, -, h3⟩ := h
    exact card_le_two_of_two s₁ s₁ fun s hs h1 _ => h3 s hs h1
  · obtain ⟨s₀, s₁, -, -, -, -, h4, -⟩ := h
    exact card_le_two_of_two s₀ s₁ h4
  · obtain ⟨s₀, s₁, -, -, -, -, h4, -⟩ := h
    exact card_le_two_of_two s₀ s₁ h4
  · obtain ⟨s₀, s₁, -, -, -, -, h4, -⟩ := h
    exact card_le_two_of_two s₀ s₁ h4

/-- The alternating three-letter word `down, up, down` (what three consecutive thick letters
look like at an inert prime) is outside the scope of the primitive Theorem E, whatever the sizes. -/
theorem not_primWord_down_up_down (ℓ a₀ : ℕ) (b : ℕ → ℕ) :
    ¬ PrimWord ℓ 3 a₀ b (fun s => if s % 2 = 0 then Kind.down else Kind.up) := by
  intro h
  have h2 := primWord_card_le_two_of_down h ⟨0, by norm_num, by simp⟩
  have h3 : nonThin 3 (fun s => if s % 2 = 0 then Kind.down else Kind.up) = Finset.range 3 := by
    ext s
    simp only [nonThin, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro _
    split_ifs <;> simp
  rw [h3] at h2
  simp at h2

/-- Three `down` letters are likewise outside its scope. -/
theorem not_primWord_three_down (ℓ a₀ : ℕ) (b : ℕ → ℕ) :
    ¬ PrimWord ℓ 3 a₀ b (fun _ => Kind.down) := by
  intro h
  have h2 := primWord_card_le_two_of_down h ⟨0, by norm_num, rfl⟩
  have h3 : nonThin 3 (fun _ => Kind.down) = Finset.range 3 := by
    ext s
    simp [nonThin]
  rw [h3] at h2
  simp at h2

end obstruction

section calibration

/-- The uniform `K`-letter word hypothesis: at most `K` non-thin letters in the arc, plus the
archive's own pairwise size conditions. -/
def TextWordK (K ℓ ell a₀ : ℕ) (b : ℕ → ℕ) (kind : ℕ → Kind) : Prop :=
  (nonThin ell kind).card ≤ K ∧
  ∀ s₀ s₁ : ℕ, s₀ < s₁ → s₁ < ell →
    (kind s₁ = Kind.down → kind s₀ = Kind.up → b s₀ < ℓ * b s₁) ∧
    (kind s₁ = Kind.up → kind s₀ = Kind.down → 2 * b s₀ ≤ ℓ * b s₁ ∧ 2 * a₀ < b s₁)

private theorem exists_two_of_card_le {s : Finset ℕ} (h : s.card ≤ 2) : ∃ a b : ℕ, s ⊆ {a, b} := by
  have h3 : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases h3 with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    exact ⟨0, 0, by simp [h0]⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    exact ⟨a, a, by simp⟩
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.1 h2
    exact ⟨a, b, subset_rfl⟩

/-- `TextWord` is exactly the `K = 2` instance of `TextWordK`. -/
theorem textWord_iff_textWordK_two {ℓ ell a₀ : ℕ} {b : ℕ → ℕ} {kind : ℕ → Kind} :
    TextWord ℓ ell a₀ b kind ↔ TextWordK 2 ℓ ell a₀ b kind := by
  constructor
  · intro h
    exact ⟨textWord_card_le_two h, h.2⟩
  · rintro ⟨hc, hw⟩
    obtain ⟨t₀, t₁, ht⟩ := exists_two_of_card_le hc
    refine ⟨⟨t₀, t₁, fun s hs h0 h1 => ?_⟩, hw⟩
    by_contra hne
    have hmem : s ∈ nonThin ell kind := by
      simp only [nonThin, Finset.mem_filter, Finset.mem_range]
      exact ⟨hs, hne⟩
    have := ht hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega

/-- The `K`-letter generalisation of `Full.constLift_of_word` ("lifting modulo constants" for an
arc whose word has at most `K` non-thin letters), with a loss `c * a₀` allowed to depend on `K`.
For `K ≥ 3` NO such theorem exists in the archive; this is the exact missing statement. -/
def ConstLiftWordK (K : ℕ) : Prop :=
  ∃ c : ℕ, ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O),
    Irreducible ϖ →
    ∀ (ℓ ell r₁ r₂ a₀ rr : ℕ) (p : ℕ → PowerSeries O) (H b : ℕ → ℕ) (kind : ℕ → Kind)
      (U₁ : ℕ → Submodule O (Fin r₁ → O)) (U₂ : ℕ → Submodule O (Fin r₂ → O))
      (prL : (Fin r₁ → O) →ₗ[O] (Fin r₂ → O)),
      LevelModelSetting ϖ ℓ ell p H b kind U₁ U₂ → LLift ℓ rr prL → rr ≤ 2 * a₀ →
      TextWordK K ℓ ell a₀ b kind → (∀ s < ell, kind s ≠ Kind.thin → 1 ≤ b s) →
      (∀ s < ell, kind s = Kind.up → CLift ℓ a₀ (U₁ s) (U₂ s) prL) →
      ConstLift ϖ ℓ p H b kind U₁ U₂ ell (c * a₀) prL

/-- At most two non-thin letters always fall into one of the archive's five word shapes. -/
theorem arcWord_of_textWordK_two {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) {ℓ ell r₁ r₂ a₀ : ℕ} {p : ℕ → PowerSeries O} {H b : ℕ → ℕ}
    {kind : ℕ → Kind} {U₁ : ℕ → Submodule O (Fin r₁ → O)} {U₂ : ℕ → Submodule O (Fin r₂ → O)}
    {prL : (Fin r₁ → O) →ₗ[O] (Fin r₂ → O)}
    (hS : LevelModelSetting ϖ ℓ ell p H b kind U₁ U₂) (hW : TextWordK 2 ℓ ell a₀ b kind)
    (hb : ∀ s < ell, kind s ≠ Kind.thin → 1 ≤ b s)
    (hC : ∀ s < ell, kind s = Kind.up → CLift ℓ a₀ (U₁ s) (U₂ s) prL) :
    ArcWord ϖ ℓ ell a₀ p b kind U₁ U₂ prL := by
  obtain ⟨⟨t₀, t₁, hthin⟩, hw⟩ := textWord_iff_textWordK_two.2 hW
  have hWC := word_constants_holds O ϖ hϖ ℓ ell p b hS.1 hS.2.1
  by_cases hd : ∀ s < ell, kind s ≠ Kind.down
  · exact Or.inl hd
  simp only [not_forall, not_not] at hd
  obtain ⟨sd, hsd, hkd⟩ := hd
  have hso : ∃ so, ∀ s < ell, s ≠ sd → s ≠ so → kind s = Kind.thin := by
    by_cases h0 : sd = t₀
    · exact ⟨t₁, fun s hs h1 h2 => hthin s hs (h0 ▸ h1) h2⟩
    · by_cases h1 : sd = t₁
      · exact ⟨t₀, fun s hs h2 h3 => hthin s hs h3 (h1 ▸ h2)⟩
      · exact absurd (hthin sd hsd h0 h1) (by rw [hkd]; decide)
  obtain ⟨so, hso⟩ := hso
  by_cases hx : so < ell ∧ so ≠ sd ∧ kind so ≠ Kind.thin
  · obtain ⟨h1, h2, h3⟩ := hx
    rcases lt_or_gt_of_ne h2 with hlt | hgt
    · cases hk : kind so with
      | thin => exact absurd hk h3
      | up =>
        exact Or.inr (Or.inr (Or.inl ⟨so, sd, hlt, hsd, hkd, hk, fun s hs a b' => hso s hs b' a,
          (hw so sd hlt hsd).1 hkd hk⟩))
      | down =>
        obtain ⟨ρ, fρ, e1, e2, e3, e4⟩ := (hWC so sd hlt hsd).1
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨so, sd, hlt, hsd, hkd, hk,
          fun s hs a b' => hso s hs b' a, ρ, fρ, e1, e2, e3, e4⟩)))
    · cases hk : kind so with
      | thin => exact absurd hk h3
      | up =>
        obtain ⟨c, α, β, e1, e2⟩ := (hWC sd so hgt h1).2 (hb sd hsd (by rw [hkd]; decide))
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨sd, so, hgt, h1, hk, hkd, hso, hC so h1 hk,
          c, α, β, e1, e2⟩)))
      | down =>
        obtain ⟨ρ, fρ, e1, e2, e3, e4⟩ := (hWC sd so hgt h1).1
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨sd, so, hgt, h1, hk, hkd, hso,
          ρ, fρ, e1, e2, e3, e4⟩)))
  · refine Or.inr (Or.inl ⟨sd, hsd, hkd, fun s hs hne => ?_⟩)
    by_cases hs' : s = so
    · subst hs'
      by_contra hk
      exact hx ⟨hs, hne, hk⟩
    · exact hso s hs hne hs'

/-- CALIBRATION.  The `K = 2` instance of `ConstLiftWordK` is a theorem of the archive, with no
extra loss (`c = 1`).  Replacing `2` by `K ≥ 3` is exactly what the archive does not prove. -/
theorem constLiftWordK_two : ConstLiftWordK 2 := by
  refine ⟨1, ?_⟩
  intro O _ _ _ ϖ hϖ ℓ ell r₁ r₂ a₀ rr p H b kind U₁ U₂ prL hS hL hr hW hb hC
  rw [one_mul]
  exact Full.constLift_of_word hϖ hS hL hr (arcWord_of_textWordK_two hϖ hS hW hb hC)

end calibration

section combinatorics

open GlobalTheory.HTW

/-- At most `K` marked positions among any `L` consecutive ones (`WindowTwo` is `K = 2`). -/
def WindowK {n : ℕ} (th : ZMod n → Prop) (L K : ℕ) : Prop :=
  ∀ (i : ZMod n) (s : Finset ℕ), (∀ a ∈ s, a < L ∧ th (i + a)) → s.card ≤ K

/-- No `R` consecutive marked positions (`NoThree` is `R = 3`). -/
def NoRun {n : ℕ} (th : ZMod n → Prop) (R : ℕ) : Prop :=
  ∀ i : ZMod n, ¬ ∀ t : ℕ, t < R → th (i + t)

theorem noThree_iff_noRun_three {n : ℕ} (th : ZMod n → Prop) : NoThree th ↔ NoRun th 3 := by
  constructor
  · intro h i hall
    refine h i ⟨?_, ?_, ?_⟩
    · simpa using hall 0 (by norm_num)
    · simpa using hall 1 (by norm_num)
    · simpa using hall 2 (by norm_num)
  · rintro h i ⟨h0, h1, h2⟩
    refine h i fun t ht => ?_
    interval_cases t
    · simpa using h0
    · simpa using h1
    · simpa using h2

/-- `WindowK` implies the archive's `WindowTwo` when `K = 2`. -/
theorem windowTwo_of_windowK_two {n : ℕ} (th : ZMod n → Prop) (L : ℕ) (h : WindowK th L 2) :
    WindowTwo th L := by
  intro i a b c hab hbc hcL ⟨ha, hb, hc⟩
  have := h i {a, b, c} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by omega, ha⟩
    · exact ⟨by omega, hb⟩
    · exact ⟨hcL, hc⟩)
  have h3 : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp <;> omega
  omega

/-- The `K`-version of `GlobalTheory.noThree_of_windowTwo`: this bridge is NOT where `2` is rigid. -/
theorem noRun_of_windowK {n : ℕ} (th : ZMod n → Prop) (L K : ℕ) (hL : K + 1 ≤ L)
    (h : WindowK th L K) : NoRun th (K + 1) := by
  intro i hall
  have := h i (Finset.range (K + 1)) fun a ha =>
    ⟨by have := Finset.mem_range.1 ha; omega, hall a (Finset.mem_range.1 ha)⟩
  simp at this

/-- The second alternative of the archive's `One` hypothesis (constant `up`) is literally `NoRun`,
so Theorem B is ALREADY stated for arbitrary run length `R` there; only the alternating
alternative `Alt` is frozen at run length `< 3`. -/
theorem one_iff {n : ℕ} (b η R : ℕ) (up : ZMod n → Bool) (size : ZMod n → ℕ) :
    Formalism.MainNotions.N.Ln17.One b η R up size ↔
      (∀ i, up i = up 0) ∧
        NoRun (Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size) R :=
  Iff.rfl

theorem alt_iff {n : ℕ} (b η : ℕ) (up : ZMod n → Bool) (size : ZMod n → ℕ) :
    Formalism.MainNotions.N.Ln17.Alt b η up size ↔
      (∀ i, up (i + 1) ≠ up i) ∧
        NoRun (Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size) 3 := by
  unfold Formalism.MainNotions.N.Ln17.Alt
  rw [← noThree_iff_noRun_three]
  constructor
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  · rintro ⟨h1, h2⟩ i
    exact ⟨h1 i, h2 i⟩

end combinatorics

end ClaudeAutopsy

#print axioms ClaudeAutopsy.textWord_card_le_two
#print axioms ClaudeAutopsy.primWord_card_le_two_of_down
#print axioms ClaudeAutopsy.arcWord_card_le_two_of_down
#print axioms ClaudeAutopsy.not_primWord_down_up_down
#print axioms ClaudeAutopsy.not_primWord_three_down
#print axioms ClaudeAutopsy.textWord_iff_textWordK_two
#print axioms ClaudeAutopsy.constLiftWordK_two
#print axioms ClaudeAutopsy.noRun_of_windowK
#print axioms ClaudeAutopsy.windowTwo_of_windowK_two
#print axioms ClaudeAutopsy.alt_iff
#print axioms ClaudeAutopsy.one_iff
