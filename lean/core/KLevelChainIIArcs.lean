import Mathlib

/-!
# `KLevelChainIIArcs` — the R-general arc layer of Alpöge's Chain II (Theorem B), pure Mathlib

Standalone re-proofs (no archive imports) of the *combinatorial and numerical* layer that sits between
the per-cut lifting proposition (`arc_proposition_alternative` / `arc_single_type_bound`) and the
global colength bound (`sumAltW` / `sumOneW` in `LogbHBNonneg.lean`):

* `lenT`, `lenT_spec`, `sum_lenT`, `lenT_le_R`         (archive: `LenTLeThree.lean:238-354`)
* `arc_cost_le`  :  `ro * (len+1) ≤ (R+1) * len`  for `ro ≤ len ≤ R`, and the global sum
                     `∑_c len c * (len c + 1) ≤ (R+1) * n`   (archive: `LogbHBNonneg.lean:196-326`)
* `kappa_quadratic` : `ℓ + (ℓ+1) * |JS| ≤ 3 R² (S+1)`-type window count (archive: `kappa_bound_window_sum`)
* `shape` layer: the type-word skeleton of the archive's `WordOK` (`LocalTheoryWindows.lean:72`,
  excluding size inequalities), proved to cover ALL type words on ≤ 2 thick letters, exactly 4 of
  the `2^k` words at the formally counted lengths `k ∈ {3, 4, 5}`, and NO alternating word with
  ≥ 3 thick letters.

Nothing here assumes anything about p-adic Hodge theory; it is the part of Chain II that is *independent of
the alternating hypothesis and of R*.
-/

open Finset Classical

namespace KLevelChainIIArcs

/-! ## Part 1: arcs of a cyclic thick/thin pattern -/

section Arcs

variable {n : ℕ} [NeZero n] (th : ZMod n → Prop)

open Classical in
/-- length of the arc ending at the cut `c` (archive `lenT`): least `d ≥ 1` with `c - d + 1` thin. -/
noncomputable def lenT (c : ZMod n) : ℕ := sInf {d : ℕ | 1 ≤ d ∧ ¬ th (c - (d : ZMod n) + 1)}

theorem lenT_spec (c : ZMod n) (hc : ¬ th (c + 1)) :
    1 ≤ lenT th c ∧ lenT th c ≤ n ∧ ¬ th (c - (lenT th c : ZMod n) + 1) ∧
      ∀ d : ℕ, 1 ≤ d → d < lenT th c → th (c - (d : ZMod n) + 1) := by
  classical
  have hn : (n : ZMod n) = 0 := by simp
  have hmem : n ∈ {d : ℕ | 1 ≤ d ∧ ¬ th (c - (d : ZMod n) + 1)} := by
    simp only [Set.mem_ofPred_eq]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (NeZero.ne n), ?_⟩
    rw [hn, sub_zero]; exact hc
  have hs : 1 ≤ lenT th c ∧ ¬ th (c - (lenT th c : ZMod n) + 1) :=
    Nat.sInf_mem (s := {d : ℕ | 1 ≤ d ∧ ¬ th (c - (d : ZMod n) + 1)}) ⟨n, hmem⟩
  refine ⟨hs.1, Nat.sInf_le hmem, hs.2, ?_⟩
  intro d hd hdl
  by_contra hcon
  have hd' : d ∈ {d : ℕ | 1 ≤ d ∧ ¬ th (c - (d : ZMod n) + 1)} := by
    simp only [Set.mem_ofPred_eq]; exact ⟨hd, hcon⟩
  exact absurd (Nat.sInf_le hd') (not_le.mpr hdl)

/-- THE R-general arc-length bound (archive `lenT_le_R`): no `R` consecutive thick positions ⇒ every arc has
length `≤ R`.  `R = 3` is the archive's `Alt` case (`lenT_le_three`); the statement does not mention `up`. -/
theorem lenT_le_R (c : ZMod n) (hc : ¬ th (c + 1)) (R : ℕ)
    (hone : ∀ i : ZMod n, ¬ ∀ u : ℕ, u < R → th (i + (u : ZMod n))) : lenT th c ≤ R := by
  obtain ⟨-, -, -, hlt⟩ := lenT_spec th c hc
  by_contra hcon
  push Not at hcon
  apply hone (c - (R : ZMod n) + 1)
  intro u hu
  have hth := hlt (R - u) (by omega) (by omega)
  have e : c - (R : ZMod n) + 1 + (u : ZMod n) = c - ((R - u : ℕ) : ZMod n) + 1 := by
    rw [Nat.cast_sub hu.le]; ring
  rw [e]; exact hth

/-- the `Alt` special case `R = 3`. -/
theorem lenT_le_three (c : ZMod n) (hc : ¬ th (c + 1))
    (halt : ∀ i, ¬ (th i ∧ th (i + 1) ∧ th (i + 2))) : lenT th c ≤ 3 := by
  refine lenT_le_R th c hc 3 (fun i hall => halt i ⟨?_, ?_, ?_⟩)
  · simpa using hall 0 (by norm_num)
  · simpa using hall 1 (by norm_num)
  · simpa using hall 2 (by norm_num)

/-- the arcs partition the circle: `∑ len = n` (archive `sum_lenT`). -/
theorem sum_lenT (hne : ∃ i, ¬ th i) :
    ∑ c ∈ Finset.univ.filter (fun c => ¬ th (c + 1)), lenT th c = n := by
  classical
  obtain ⟨j, hj⟩ := hne
  let S : ZMod n → Set ℕ := fun i => {e : ℕ | ¬ th (i + (e : ZMod n) + 1)}
  have hE : ∀ i : ZMod n, (S i).Nonempty := by
    intro i
    refine ⟨(j - i - 1).val, ?_⟩
    show ¬ th (i + (((j - i - 1).val : ℕ) : ZMod n) + 1)
    rw [ZMod.natCast_zmod_val]
    have e0 : i + (j - i - 1) + 1 = j := by ring
    rw [e0]; exact hj
  let e : ZMod n → ℕ := fun i => sInf (S i)
  have he1 : ∀ i, ¬ th (i + (e i : ZMod n) + 1) := fun i => Nat.sInf_mem (hE i)
  have he3 : ∀ i (k : ℕ), ¬ th (i + (k : ZMod n) + 1) → e i ≤ k :=
    fun i k hk => Nat.sInf_le (s := S i) hk
  have he2 : ∀ i (k : ℕ), k < e i → th (i + (k : ZMod n) + 1) := by
    intro i k hk
    by_contra hc
    exact absurd (he3 i k hc) (not_le.mpr hk)
  have hκ : ∀ i ∈ (Finset.univ : Finset (ZMod n)),
      (fun i => i + (e i : ZMod n)) i ∈ Finset.univ.filter (fun c => ¬ th (c + 1)) := by
    intro i _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, he1 i⟩
  have hcard := Finset.card_eq_sum_card_fiberwise hκ
  rw [Finset.card_univ, ZMod.card] at hcard
  refine (Finset.sum_congr rfl (fun c hc => ?_)).trans hcard.symm
  rw [Finset.mem_filter] at hc
  obtain ⟨hL1, hLn, hLf, hLt⟩ := lenT_spec th c hc.2
  have hfib : Finset.univ.filter (fun i => i + (e i : ZMod n) = c) =
      (Finset.range (lenT th c)).image (fun k : ℕ => c - (k : ZMod n)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hi
      refine ⟨e i, ?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have h1 : e i - lenT th c < e i := by omega
        have h2 := he2 i _ h1
        have h3 : i + ((e i - lenT th c : ℕ) : ZMod n) + 1 = c - (lenT th c : ZMod n) + 1 := by
          rw [Nat.cast_sub hlt, ← hi]; ring
        rw [h3] at h2
        exact hLf h2
      · rw [← hi]; ring
    · rintro ⟨k, hk, rfl⟩
      have hek : e (c - (k : ZMod n)) = k := by
        apply le_antisymm
        · apply he3
          have e4 : c - (k : ZMod n) + (k : ZMod n) + 1 = c + 1 := by ring
          rw [e4]; exact hc.2
        · by_contra hlt
          push Not at hlt
          apply he1 (c - (k : ZMod n))
          have hth := hLt (k - e (c - (k : ZMod n))) (by omega) (by omega)
          have e5 : c - (k : ZMod n) + ((e (c - (k : ZMod n)) : ℕ) : ZMod n) + 1 =
              c - ((k - e (c - (k : ZMod n)) : ℕ) : ZMod n) + 1 := by
            rw [Nat.cast_sub hlt.le]; ring
          rw [e5]; exact hth
      rw [hek]; ring
  rw [hfib, Finset.card_image_of_injOn, Finset.card_range]
  intro k hk k' hk' hkk
  simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
  have h' : c - (k : ZMod n) = c - (k' : ZMod n) := hkk
  have h'' : (k : ZMod n) = (k' : ZMod n) := by linear_combination -h'
  have h3 := congrArg ZMod.val h''
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h3

end Arcs

/-! ## Part 2: R-general cost accounting (the `(R+1)` and `R²` factors) -/

section Cost

/-- per-arc exceptional-class count `m * ro * (len + 1)` is at most `(R+1) * m * len` when `ro ≤ len ≤ R`
(this is the inequality behind `Z.card ≤ (R+1) n m` in `sumOneW`, and `≤ 4 n m` in `sumAltW`). -/
theorem arc_cost_le (m ro len R : ℕ) (hro : ro ≤ len) (hlen : len ≤ R) :
    m * ro * (len + 1) ≤ (R + 1) * m * len := by
  calc m * ro * (len + 1) ≤ m * len * (len + 1) := by gcongr
    _ ≤ m * len * (R + 1) := by gcongr
    _ = (R + 1) * m * len := by ring

/-- global sum: `∑_c m * ro_c * (len_c + 1) ≤ (R+1) * m * n` whenever the arc lengths sum to `n`. -/
theorem global_cost_le {ι : Type*} (s : Finset ι) (m R n : ℕ) (ro len : ι → ℕ)
    (hro : ∀ c ∈ s, ro c ≤ len c) (hlen : ∀ c ∈ s, len c ≤ R) (hsum : ∑ c ∈ s, len c = n) :
    ∑ c ∈ s, m * ro c * (len c + 1) ≤ (R + 1) * m * n := by
  calc ∑ c ∈ s, m * ro c * (len c + 1) ≤ ∑ c ∈ s, (R + 1) * m * len c :=
        Finset.sum_le_sum fun c hc => arc_cost_le m (ro c) (len c) R (hro c hc) (hlen c hc)
    _ = (R + 1) * m * ∑ c ∈ s, len c := by rw [Finset.mul_sum]
    _ = (R + 1) * m * n := by rw [hsum]

/-- the `Alt` instance `R = 3` of `global_cost_le` has constant `4`. -/
theorem global_cost_le_three {ι : Type*} (s : Finset ι) (m n : ℕ) (ro len : ι → ℕ)
    (hro : ∀ c ∈ s, ro c ≤ len c) (hlen : ∀ c ∈ s, len c ≤ 3) (hsum : ∑ c ∈ s, len c = n) :
    ∑ c ∈ s, m * ro c * (len c + 1) ≤ 4 * m * n :=
  global_cost_le s m 3 n ro len hro hlen hsum

/-- quadratic `R²` shape of the jump-set cost: with `card JS ≤ len * S` and `len ≤ R`,
`len + (len+1) * card JS ≤ 2 R² S + R` (the `padicValInt`-free part of `kapC`). -/
theorem kappa_window_card (len R S card : ℕ) (hlen : len ≤ R) (hcard : card ≤ len * S) :
    len + (len + 1) * card ≤ R + (R + 1) * (R * S) := by
  have h1 : card ≤ R * S := hcard.trans (Nat.mul_le_mul_right S hlen)
  calc len + (len + 1) * card ≤ R + (R + 1) * card := by gcongr
    _ ≤ R + (R + 1) * (R * S) := by gcongr

/-- the `R²` loss is sharp for the counting argument: `len = R`, `card = R * S` attains `R + (R+1) R S`. -/
theorem kappa_window_card_sharp (R S : ℕ) :
    R + (R + 1) * (R * S) = R + R ^ 2 * S + R * S := by ring

end Cost

/-! ## Part 3: type-word shapes of the archive's general arc statement (`WordOK`, LocalTheoryWindows.lean:72)

`WordOK` for an arc with thick letters at depths `0..k-1` (depth `s` = letter `c - s`), letter types
`t : Fin k → Bool` (`true = up`, `false = down`, depth `0` = the cut itself) allows exactly:
 (1) all `down`; (2) all `up`; (3) a single `down` at the deepest depth `k-1`, all others `up`;
 (4) a single `up` at the deepest depth `k-1`, all others `down`.
(The size inequalities of (3) and (4) are automatically satisfied by thick letters of comparable size;
they are not part of this combinatorial skeleton.) -/

section Shapes

/-- the four `WordOK` shapes, on a type word indexed by depth. -/
def WordShape {k : ℕ} (t : Fin k → Bool) : Prop :=
  (∀ s, t s = false) ∨ (∀ s, t s = true) ∨
  (∃ g : Fin k, g.val + 1 = k ∧ t g = false ∧ ∀ s, s ≠ g → t s = true) ∨
  (∃ g : Fin k, g.val + 1 = k ∧ t g = true ∧ ∀ s, s ≠ g → t s = false)

instance wordShapeDecidable {k : ℕ} (t : Fin k → Bool) : Decidable (WordShape t) := by
  unfold WordShape; infer_instance

/-- the alternating word: depth `s` has type `t₀ xor (s odd)`. -/
def altWord (k : ℕ) (t₀ : Bool) : Fin k → Bool := fun s => if s.val % 2 = 0 then t₀ else !t₀

/-- **K = 2 is complete.**  Every type word on `≤ 2` thick letters is one of the four `WordOK` shapes. -/
theorem wordShape_of_card_le_two {k : ℕ} (hk : k ≤ 2) (t : Fin k → Bool) : WordShape t := by
  interval_cases k
  · left; intro s; exact s.elim0
  · cases h : t 0
    · left; intro s; have : s = 0 := Subsingleton.elim _ _
      subst this; exact h
    · right; left; intro s; have : s = 0 := Subsingleton.elim _ _
      subst this; exact h
  · -- k = 2: four words
    have key : ∀ a b : Bool, t 0 = a → t 1 = b → WordShape t := by
      intro a b ha hb
      cases a <;> cases b
      · left; intro s; fin_cases s <;> simp [ha, hb]
      · -- depth 0 = down, depth 1 = up  (up at deepest)
        right; right; right
        refine ⟨1, rfl, hb, ?_⟩
        intro s hs; fin_cases s
        · simpa using ha
        · exact absurd rfl hs
      · -- depth 0 = up, depth 1 = down (down at deepest)
        right; right; left
        refine ⟨1, rfl, hb, ?_⟩
        intro s hs; fin_cases s
        · simpa using ha
        · exact absurd rfl hs
      · right; left; intro s; fin_cases s <;> simp [ha, hb]
    exact key (t 0) (t 1) rfl rfl

/-- **No alternating word with ≥ 3 thick letters is a `WordOK` shape.**  This is the precise combinatorial
reason the archive's general arc interface (and `ThickLe2`) stops at two thick letters in the alternating
regime. -/
theorem altWord_not_shape {k : ℕ} (hk : 3 ≤ k) (t₀ : Bool) : ¬ WordShape (altWord k t₀) := by
  intro h
  have h0 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h1 : (⟨1, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h2 : (⟨0, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have a0 : altWord k t₀ ⟨0, by omega⟩ = t₀ := by simp [altWord]
  have a1 : altWord k t₀ ⟨1, by omega⟩ = !t₀ := by simp [altWord]
  have a2 : altWord k t₀ ⟨2, by omega⟩ = t₀ := by simp [altWord]
  rcases h with h | h | ⟨g, hg, hgt, hrest⟩ | ⟨g, hg, hgt, hrest⟩
  · have := h ⟨0, by omega⟩; have := h ⟨1, by omega⟩; simp_all
  · have := h ⟨0, by omega⟩; have := h ⟨1, by omega⟩; simp_all
  · -- deepest letter g = k-1 ≥ 2 differs from depths 0,1,2 ... at least two of {0,1,2} are ≠ g with
    -- different values, but the shape forces them equal
    have hg0 : (⟨0, by omega⟩ : Fin k) ≠ g := by intro e; have := congrArg Fin.val e; simp at this; omega
    have hg1 : (⟨1, by omega⟩ : Fin k) ≠ g := by intro e; have := congrArg Fin.val e; simp at this; omega
    have e0 := hrest _ hg0
    have e1 := hrest _ hg1
    rw [a0] at e0; rw [a1] at e1; simp_all
  · have hg0 : (⟨0, by omega⟩ : Fin k) ≠ g := by intro e; have := congrArg Fin.val e; simp at this; omega
    have hg1 : (⟨1, by omega⟩ : Fin k) ≠ g := by intro e; have := congrArg Fin.val e; simp at this; omega
    have e0 := hrest _ hg0
    have e1 := hrest _ hg1
    rw [a0] at e0; rw [a1] at e1; simp_all

/-- constant words (the `One` alternative: `up` constant) are always `WordShape`, for every length. -/
theorem const_word_shape {k : ℕ} (b : Bool) : WordShape (fun _ : Fin k => b) := by
  cases b
  · left; intro s; rfl
  · right; left; intro s; rfl

/-- exactly four of the `2^k` type words of length `k ≥ 2` are shapes (here `k = 3`: 4 of 8). -/
theorem card_shapes_three :
    (Finset.univ.filter (fun t : Fin 3 → Bool => WordShape t)).card = 4 := by
  classical
  decide +kernel

theorem card_nonshapes_three :
    (Finset.univ.filter (fun t : Fin 3 → Bool => ¬ WordShape t)).card = 4 := by
  classical
  decide +kernel

theorem card_shapes_four :
    (Finset.univ.filter (fun t : Fin 4 → Bool => WordShape t)).card = 4 := by
  classical
  decide +kernel

theorem card_shapes_five :
    (Finset.univ.filter (fun t : Fin 5 → Bool => WordShape t)).card = 4 := by
  classical
  decide +kernel

end Shapes

/-! ## Part 4: R-general global arithmetic (generalises `arith_one`, FrobeniusStatementOfFontaine.lean:92)

If the per-cut lifting exponent is `E₁ ≤ c₁ * Sg + η * bd` for all arcs of length `≤ R`, then the exponent
`e = rr + 2σ + (σ + κ + E₁)` of `sumOneW`/`sumAltW` satisfies `e ≤ (12 + c₁) Sg + κ + η bd`, and the final
`ColLeR` bound holds with the *R-independent* constant `C = c₁ + 15`, the only `R`-dependence being the explicit
factors `R²` (from `κ ≤ 3R²(S+1+lg)`) and `(R+1)` (from `|Z| ≤ (R+1) n m`). -/

section Global

/-- exponent bookkeeping of `sumOneW` (LogbHBNonneg.lean:148,178): `e = rr + 2σ + (σ + κ + E₁)`. -/
theorem exp_budget (rr σ κ E₁ : ℕ) (Sg c₁ X K : ℝ)
    (h1 : (rr : ℝ) ≤ 3 * Sg) (h2 : (σ : ℝ) ≤ 3 * Sg) (hκ : (κ : ℝ) ≤ K) (hE : (E₁ : ℝ) ≤ c₁ * Sg + X) :
    ((rr + 2 * σ + (σ + κ + E₁) : ℕ) : ℝ) ≤ (12 + c₁) * Sg + K + X := by
  push_cast
  linarith

theorem arith_R {C N r m e z e' a b' S lg η bd Sgv R c₁ : ℝ}
    (hN : 0 ≤ N) (hr : 0 ≤ r) (hm : 0 ≤ m) (he' : 0 ≤ e') (ha : 0 ≤ a) (hb' : 0 ≤ b')
    (hS : 0 ≤ S) (hlg : 0 ≤ lg) (hη : 0 ≤ η) (hbd : 0 ≤ bd) (hR : 1 ≤ R) (hc₁ : 0 ≤ c₁)
    (hSg : Sgv ≤ a + b' + S + 1 + lg)
    (he : e ≤ (12 + c₁) * Sgv + 3 * R ^ 2 * (S + 1 + lg) + η * bd)
    (hz : z ≤ (R + 1) * N * m) (hC : c₁ + 15 ≤ C) :
    (N + 1) * r * e + z * e' ≤
      C * (N + 1) * r * (a + b' + R ^ 2 * (S + 1 + lg) + η * bd) + C * N * m * R ^ 2 * e' := by
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hU : 0 ≤ S + 1 + lg := by linarith
  have hRU : S + 1 + lg ≤ R ^ 2 * (S + 1 + lg) := by nlinarith
  have h1 : 0 ≤ η * bd := mul_nonneg hη hbd
  have hRUnn : 0 ≤ R ^ 2 * (S + 1 + lg) := by positivity
  have hY0 : 0 ≤ a + b' + R ^ 2 * (S + 1 + lg) + η * bd := by positivity
  have hSg0 : Sgv ≤ a + b' + R ^ 2 * (S + 1 + lg) := by linarith
  have hc12 : 0 ≤ 12 + c₁ := by linarith
  have hA : (12 + c₁) * Sgv ≤ (12 + c₁) * (a + b' + R ^ 2 * (S + 1 + lg)) :=
    mul_le_mul_of_nonneg_left hSg0 hc12
  have hB3 : 3 * R ^ 2 * (S + 1 + lg) ≤ 3 * (a + b' + R ^ 2 * (S + 1 + lg)) := by nlinarith
  have hC0 : 0 ≤ C := by linarith
  have hX : e ≤ C * (a + b' + R ^ 2 * (S + 1 + lg) + η * bd) := by
    have hW : 0 ≤ a + b' + R ^ 2 * (S + 1 + lg) := by positivity
    have h15 : (15 + c₁) * (a + b' + R ^ 2 * (S + 1 + lg) + η * bd) ≤
        C * (a + b' + R ^ 2 * (S + 1 + lg) + η * bd) :=
      mul_le_mul_of_nonneg_right (by linarith) hY0
    nlinarith
  have hNr : 0 ≤ (N + 1) * r := by positivity
  have h4 : (N + 1) * r * e ≤ (N + 1) * r * (C * (a + b' + R ^ 2 * (S + 1 + lg) + η * bd)) :=
    mul_le_mul_of_nonneg_left hX hNr
  have hNm : 0 ≤ N * m := mul_nonneg hN hm
  have h6 : R + 1 ≤ C * R ^ 2 := by nlinarith
  have h5 : z * e' ≤ C * N * m * R ^ 2 * e' := by
    have : z ≤ C * N * m * R ^ 2 := by
      calc z ≤ (R + 1) * (N * m) := by linarith
        _ ≤ (C * R ^ 2) * (N * m) := mul_le_mul_of_nonneg_right h6 hNm
        _ = C * N * m * R ^ 2 := by ring
    exact mul_le_mul_of_nonneg_right this he'
  nlinarith

/-- the archive's `R = 3` alternating instance (`arith_alt`, LogbHBNonneg's sibling at
FrobeniusStatementOfFontaine.lean:57) has `c₁ = 40`, hence `C = 55 ≥ 40 + 15`; the archive's `C0 = 320` is far from
tight for this step. -/
theorem arith_R_three {C N r m e z e' a b' S lg η bd Sgv : ℝ}
    (hN : 0 ≤ N) (hr : 0 ≤ r) (hm : 0 ≤ m) (he' : 0 ≤ e') (ha : 0 ≤ a) (hb' : 0 ≤ b')
    (hS : 0 ≤ S) (hlg : 0 ≤ lg) (hη : 0 ≤ η) (hbd : 0 ≤ bd)
    (hSg : Sgv ≤ a + b' + S + 1 + lg)
    (he : e ≤ 52 * Sgv + 27 * (S + 1 + lg) + η * bd)
    (hz : z ≤ 4 * N * m) (hC : 55 ≤ C) :
    (N + 1) * r * e + z * e' ≤
      C * (N + 1) * r * (a + b' + 9 * (S + 1 + lg) + η * bd) + C * N * m * 9 * e' := by
  have := arith_R (C := C) (N := N) (r := r) (m := m) (e := e) (z := z) (e' := e') (a := a) (b' := b')
    (S := S) (lg := lg) (η := η) (bd := bd) (Sgv := Sgv) (R := 3) (c₁ := 40) hN hr hm he' ha hb' hS hlg hη hbd
    (by norm_num) (by norm_num) hSg (by nlinarith) (by nlinarith) (by linarith)
  nlinarith

end Global

end KLevelChainIIArcs

#print axioms KLevelChainIIArcs.lenT_spec
#print axioms KLevelChainIIArcs.lenT_le_R
#print axioms KLevelChainIIArcs.sum_lenT
#print axioms KLevelChainIIArcs.arc_cost_le
#print axioms KLevelChainIIArcs.global_cost_le
#print axioms KLevelChainIIArcs.kappa_window_card
#print axioms KLevelChainIIArcs.kappa_window_card_sharp
#print axioms KLevelChainIIArcs.wordShape_of_card_le_two
#print axioms KLevelChainIIArcs.altWord_not_shape
#print axioms KLevelChainIIArcs.card_shapes_three
#print axioms KLevelChainIIArcs.card_shapes_five
#print axioms KLevelChainIIArcs.lenT_le_three
#print axioms KLevelChainIIArcs.global_cost_le_three
#print axioms KLevelChainIIArcs.const_word_shape
#print axioms KLevelChainIIArcs.card_nonshapes_three
#print axioms KLevelChainIIArcs.card_shapes_four
#print axioms KLevelChainIIArcs.exp_budget
#print axioms KLevelChainIIArcs.arith_R
#print axioms KLevelChainIIArcs.arith_R_three
