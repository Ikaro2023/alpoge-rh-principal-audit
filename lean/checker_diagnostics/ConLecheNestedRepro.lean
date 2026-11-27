/-!
Minimal 24-line reproducer for the `con-leche` / `con-ron` v4.36.0 nested-inductive
rejection observed on `PrincipalizationCertificate` in the Alpöge RH archive.

`con-leche` v4.36.0 explicitly models `Lean.Syntax` in-process, but rejects user-defined
nested inductives (inductives whose constructor arguments apply `List`/`Array` recursively
to the inductive type itself), whereas `lean.exe`, `leanchecker.exe`, and `nanoda_bin.exe`
all accept the declaration.
-/
namespace ConLecheNestedRepro

inductive PrincipalizationCert where
  | trivial (dim : Nat) : PrincipalizationCert
  | blowup (dim : Nat) (charts : List PrincipalizationCert) : PrincipalizationCert

def sampleCert : PrincipalizationCert :=
  .blowup 2 [.trivial 1, .blowup 1 [.trivial 0]]

theorem sample_cert_nonempty : Nonempty PrincipalizationCert :=
  ⟨sampleCert⟩

theorem sample_cert_is_blowup :
    match sampleCert with
    | .blowup d _ => d = 2
    | .trivial _ => False := rfl

end ConLecheNestedRepro
