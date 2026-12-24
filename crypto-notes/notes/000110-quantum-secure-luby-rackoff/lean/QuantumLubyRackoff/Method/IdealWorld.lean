import QuantumLubyRackoff.Method.Hybrid
import Shared.Quantum.Permutation.Degree

/-! # Databases for a random permutation (Section 8)

Carolan's databases and Kim's embedding W (Lemma 8.4) are defined and proved in `Shared.Quantum.Permutation`, for one
permutation and for a family of them. Here they are put in the form that the hybrid argument uses. -/

noncomputable section
namespace QuantumLubyRackoff
open Matrix Finset Shared.Quantum
variable {Φ X Y E K M : Type} [Fintype E] [DecidableEq E] (O : IdealOracle Φ X Y E)

/-- The compressed oracle. A database is a set of entries, and it is decompressed by pC_x. -/
@[simps] def databases : DatabaseOracle X Y (Finset E) where
  empty := ∅
  decompress := O.compress
  isUnitary x := O.isUnitary_compress x
  lookup I x := O.lookup x I

/-- What the proofs use about a state of the ideal world after `t` queries: it is valid at the query point `x`, and it is
supported on databases with at most `t` entries. -/
structure IdealState (x : X) (t : ℕ) (ψ : Ket (Finset E)) : Prop where
  valid : ValidAlong (O.forget x) ψ
  isDatabase : ∀ {I}, ψ I ≠ 0 → O.IsDatabase I
  card_le : ∀ {I}, ψ I ≠ 0 → #I ≤ t

variable {O} [DecidableEq Y] {t q : ℕ} {δ : ℝ}

omit [Fintype E] [DecidableEq E] in
theorem DegreeLE.mem {ψ : Ket Φ} (h : DegreeLE O.answer t ψ) : ψ ∈ O.degreeLE t := by
  induction h with
  | const t c => exact IdealOracle.const_mem_degreeLE c t
  | add _ _ hφ hψ => exact add_mem hφ hψ
  | @test t ψ x y _ ih =>
    have product : (fun φ => if O.answer φ x = y then ψ φ else 0) = ψ * O.completions {O.entry x y} := by
      ext φ
      by_cases h : O.answer φ x = y <;> simp [IdealOracle.completions, IdealOracle.Contains, O.has_entry, h]
    exact product ▸ IdealOracle.mul_mem_degreeLE ih (IdealOracle.completions_mem_degreeLE (card_singleton _).le)

variable [Fintype Φ] [DecidableEq Φ]

@[simps] def embed (e : O.Embedding) : Translation O.answer (databases O) where
  map := e.W
  mapAt := e.Wz
  map_start := e.uniform
  lookup_mapAt x I φ h := (e.isDatabase_at x I φ h).lookup_eq_some.2 (e.read x I φ h)

theorem isEmbedding_embed {e : O.Embedding} (close : e.Close q δ) (nonneg : 0 ≤ δ) : (embed e).IsEmbedding q δ where
  isIsometry := e.isIsometry
  nonneg := nonneg
  error_le x ψ degree := by
    rw [Translation.error, sub_mulVec, ← mulVec_mulVec]
    exact close x ψ degree.mem

theorem DegreeLE.ideal {ψ : Ket Φ} (h : DegreeLE O.answer t ψ) (e : O.Embedding) (x : X) : IdealState O x t (e.W *ᵥ ψ) where
  valid := e.valid x ψ
  isDatabase {I} ne := by
    obtain ⟨φ, -, hφ⟩ := exists_ne_zero_of_sum_ne_zero ne
    exact e.isDatabase I φ (left_ne_zero_of_mul hφ)
  card_le := e.size t ψ h.mem _

end QuantumLubyRackoff
