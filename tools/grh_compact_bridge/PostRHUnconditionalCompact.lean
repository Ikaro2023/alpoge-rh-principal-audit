import Main
import PostRHAbelianClosure

/-!
# Uncompiled Lean 4.35.0 Bridge Template to `lsernau/grh-lean` (`grh-compact`)

**License:** Apache-2.0 (matching `lsernau/grh-lean`, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, and Paper 2 release `v2.2.0`).

**Purpose:** Illustrates a Lean 4.35.0 bridge module importing the unconditionally proved
Dirichlet GRH theorem `_root_.LFunction_ne_zero_of_half_lt_re` (declared in the root namespace of
`lsernau/grh-lean`'s `grh-compact/src/Main.lean` and `grh/src/Main.lean`, Lean `v4.35.0` / Mathlib
`56a00585`) to discharge the hypothesis `AlpogeDirichletGRHEndpoint` of Paper 2's
`PostRHAbelianClosure.lean` with zero `sorry` and only `{propext, Classical.choice, Quot.sound}`.

**Compilation Prerequisites (NOT compiled in Paper 2's Lean 4.33.1 bundle; open item `T6-M1`):**
1. Clone `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207` and build
   `grh-compact/` (`112,827` raw / `95,030` non-blank / `76,149` non-comment code lines,
   Lean `v4.35.0`, Mathlib `56a00585`; upstream README notes ~1-2 h on 12 cores / 24 GB RAM).
2. Port `PostRHAbelianClosure` together with its complete 11-module local transitive dependency
   closure (12 modules total) from Lean `v4.33.1` / Mathlib `0df444a3` to Lean `v4.35.0` /
   Mathlib `56a00585`:
   - `AlpogeSimplified.CoreGeometricLemmas`
   - `AlpogeSimplified.Footnote7NoBehrend`
   - `AlpogeSimplified.ZetaAnalyticEngine`
   - `AlpogeSimplified.ZetaCharacterCollapse`
   - `AlpogeSimplified.ArchitectureSimplified`
   - `RHPrimeCounting`
   - `AlpogePrimeCountingBridge`
   - `SelbergPositiveWindowRH`
   - `DedekindAndDirichletWindows`
   - `AbelianDedekindWindows`
   - `GeneralizedWindowRH`
   - `PostRHAbelianClosure`
3. Place this file alongside the ported modules with `grh-compact` on `LEAN_PATH` and run
   `lean PostRHUnconditionalCompact.lean`.

Note that `grh-compact/src/Statements.lean` (lines 6-8) defines verbatim:
```lean
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0
```
which matches `PostRHAbelianClosure.AlpogeDirichletGRHEndpoint` textually and binder-for-binder.
In `grh-compact/src/Main.lean` (lines 4-13), `riemannHypothesis` and
`LFunction_ne_zero_of_half_lt_re` are declared in the root namespace (not inside `namespace Main`).
-/

namespace PostRHUnconditionalCompact

/-- Definitional check (`rfl`) that `grh-compact`'s `_root_.DirichletLNonvanishingRightOfHalf`
    equals `PostRHAbelianClosure.AlpogeDirichletGRHEndpoint`. -/
theorem endpoint_eq :
    _root_.DirichletLNonvanishingRightOfHalf = PostRHAbelianClosure.AlpogeDirichletGRHEndpoint :=
  rfl

/-- Unconditional discharge of `PostRHAbelianClosure.AlpogeDirichletGRHEndpoint` via
    `lsernau/grh-lean`'s root-namespace theorem `_root_.LFunction_ne_zero_of_half_lt_re`. -/
theorem unconditional_alpogeGRH : PostRHAbelianClosure.AlpogeDirichletGRHEndpoint :=
  _root_.LFunction_ne_zero_of_half_lt_re

/-- Unconditional one-sided `λ`-windows `W_λ(G_z)` for every `λ > 1`. -/
theorem unconditional_oneSidedWindowsLambda_Gz {lam : ℝ} (hlam : 1 < lam) :
    AlpogeGeneralizedWindows.OneSidedWindowsLambda lam AlpogeSimplified.ZetaEngine.Gz :=
  PostRHAbelianClosure.oneSidedWindowsLambda_Gz_of_RH _root_.riemannHypothesis hlam

/-- Unconditional three-part critical-line endpoint closure: Mathlib's `RiemannHypothesis`,
    `AlpogeDirichletLZerosOnLine` (all primitive/imprimitive characters), and
    `AlpogePrimitiveDirichletLZerosOnLine` (matching `PostRHAbelianClosure.alpogeGRH_master_closure`;
    sibling theorems in `PostRHAbelianClosure` derive prime counting and finite Dirichlet products). -/
theorem unconditional_master_closure :
    RiemannHypothesis ∧
      PostRHAbelianClosure.AlpogeDirichletLZerosOnLine ∧
      PostRHAbelianClosure.AlpogePrimitiveDirichletLZerosOnLine :=
  PostRHAbelianClosure.alpogeGRH_master_closure unconditional_alpogeGRH

end PostRHUnconditionalCompact
