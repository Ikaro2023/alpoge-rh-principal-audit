/-!
Minimal ~25-line reproducer for the `con-leche` / `con-ron` v4.36.0 mutual/nested inductive
verification limitation observed on `PrincipalizationCertificate` in the Alpöge RH archive.

Expected behavior:
  - `lean.exe` (4.33.1)       : exit 0 (accepted)
  - `leanchecker.exe` (4.33.1): exit 0 (accepted)
  - `nanoda_bin.exe` (4.36.0) : exit 0 (accepted)
  - `con-leche.exe --verified` (4.36.0): triggers mutual/nested inductive error
-/
namespace ConLecheRepro

mutual
  inductive CertTree (α : Type u) : Nat → Type u where
    | leaf (a : α) : CertTree α 0
    | node (n : Nat) (children : CertForest α n) : CertTree α (n + 1)

  inductive CertForest (α : Type u) : Nat → Type u where
    | nil : CertForest α 0
    | cons (n : Nat) (head : CertTree α n) (tail : CertForest α n) : CertForest α n
end

def sampleTree : CertTree Nat 1 :=
  CertTree.node 0 (CertForest.cons 0 (CertTree.leaf 42) CertForest.nil)

theorem sampleTree_nonempty : Nonempty (CertTree Nat 1) :=
  ⟨sampleTree⟩

end ConLecheRepro
