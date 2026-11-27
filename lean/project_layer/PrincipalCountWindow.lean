import PrincipalVWinIII

open Formalism.HC UpperTheory.Top UpperTheory.V UpperTheory.V.HV

namespace PrincipalSelmer

theorem window_of_principal_counts {K : BConst} (hB : ThmBab K 401)
    (hin : SumIn) (hi : CountI) (hZ : CountZ) (hii : CountII) (hbc : ThmBc 401) :
    VWinAt PChar.one 401 := by
  apply principal_vwin_no_caseIII (by norm_num) _ hbc
  exact jointAt PChar.one (by norm_num) hB
    (hvAt PChar.one (pointAt PChar.one hin (sumOutOne PChar.one rfl hi hZ hii)) K 401 (by norm_num))

end PrincipalSelmer
#print axioms PrincipalSelmer.window_of_principal_counts
