import Development.AutomorphicArithmetic.AutomorphicVarieties.HeightAndVanishing.HostComp
import Development.AutomorphicArithmetic.AutomorphicVarieties.HeightAndVanishing.Counts

open Formalism.HC UpperTheory.V.Base
namespace UpperTheory.V.HV

/-- In a principal host both auxiliary primes are allowed. Every odd-order
character in the even set is trivial, so the third Selmer-count case is empty. -/
theorem principal_not_caseIII (h : Host) (hchi : h.chi = PChar.one)
    {l : ℕ} [Fact l.Prime] (c : Coef l) (e : ℕ) (ψ : DirichletCharacter c.O h.N)
    (hψ : ψ ∈ h.X c e) : ¬ h.CaseIII l e ψ := by
  rintro ⟨_, _, hodd, hnontrivial⟩
  have hord := (hostComp h c.O ψ (h.mem_X.mp hψ).1).1
  have hcop : Nat.Coprime (orderOf ψ) (2 ^ (h.ex + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
  have hdiv : orderOf ψ ∣ h.o := hcop.dvd_of_dvd_mul_left hord
  have ho : h.o = 1 := by
    change orderOf h.chi.χ = 1
    rw [hchi]
    exact orderOf_one
  exact hnontrivial (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (ho ▸ hdiv)))

end UpperTheory.V.HV

#print axioms UpperTheory.V.HV.principal_not_caseIII
