import EarlyWarning.Background.Parameters

/-! # The queries and answers of `G` and `F`, as words -/

namespace EarlyWarning

def oracleG : hashes.Name := HashName.G
def oracleF : hashes.Name := HashName.F

instance : ∀ o, Residues (hashes.Query o)
  | .G => inferInstanceAs (Residues (Seed × Fin k × Fin k))
  | .F => inferInstanceAs (Residues HashInput)

instance : ∀ o, Residues (hashes.Answer o)
  | .G => inferInstanceAs (Residues 𝔽)
  | .F => inferInstanceAs (Residues (Tag × Key))

instance : ∀ o, Finite (hashes.Query o)
  | .G => inferInstanceAs (Finite (Seed × Fin k × Fin k))
  | .F => inferInstanceAs (Finite HashInput)

instance : ∀ o, Finite (hashes.Answer o)
  | .G => inferInstanceAs (Finite 𝔽)
  | .F => inferInstanceAs (Finite (Tag × Key))

instance (o) : Nonempty (hashes.Answer o) := ⟨Words.read 0⟩

instance : Finite hashes.Name :=
  .of_surjective (fun b : Bool => if b then oracleG else oracleF) fun | .G => ⟨true, rfl⟩ | .F => ⟨false, rfl⟩

theorem size_query_G : size (hashes.Query oracleG) = 18 := show size (Seed × Fin k × Fin k) = 18 by simp
theorem size_answer_G : size (hashes.Answer oracleG) = 1 := size_zmod q
theorem size_query_F : size (hashes.Query oracleF) = 983297 := size_hashInput
theorem size_answer_F : size (hashes.Answer oracleF) = 48 := show size (Tag × Key) = 48 by simp

end EarlyWarning
