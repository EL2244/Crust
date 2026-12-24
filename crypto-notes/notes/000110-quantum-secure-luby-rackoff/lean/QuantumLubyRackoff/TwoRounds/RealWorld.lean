import QuantumLubyRackoff.TwoRounds.Graph
import QuantumLubyRackoff.Method.IdealWorld
import Shared.Quantum.Permutation.Commute
import Shared.Quantum.Permutation.Soundness

/-! # The real world in terms of databases (equation (9.3))

A query to the cipher at `x` decompresses the first round at `x`, finds the middle word `b`, and decompresses the other round
at `b`. Kim's embedding is sound for this query too, with three times the error. -/

noncomputable section
namespace QuantumLubyRackoff.EvenMansour
open Matrix Finset Shared.Quantum IdealOracle
variable {G : Type} {s : Bool} {x : G}

/-- The cipher goes from one side to the middle, and on to the other side. The permutation `φ none` is not used. -/
def realAnswer (φ : Option Bool → Equiv.Perm G) : Endpoint G → G
  | (none, s, x) => (triangle G).answer φ (some (!s), true, (triangle G).answer φ (some s, false, x))
  | (some s, z) => (triangle G).answer φ (some s, z)

def realLookup (D : Graph G) : Endpoint G → Option G
  | (none, s, x) => ((triangle G).lookup (some s, false, x) D).bind fun b => (triangle G).lookup (some (!s), true, b) D
  | (some s, z) => (triangle G).lookup (some s, z) D

variable [Fintype G] [DecidableEq G]

/-- A real database gives the answers that its reading records. This is equation (9.4). -/
theorem IsReal.realLookup_eq {D : Graph G} (real : IsReal D) {y : G} : ∀ {p}, edge p y ∈ reading D → realLookup D p = some y
  | (none, _, _), mem => (edge_mem_reading.1 mem).elim fun b path =>
    Option.bind_eq_some_iff.2 ⟨b, real.isDatabase.lookup_eq_some.2 path.1, real.isDatabase.lookup_eq_some.2 path.2⟩
  | (some _, d, _), mem => real.isDatabase.lookup_eq_some.2 (by cases d <;> exact (round_mem_reading.1 mem).1)

/-! ## Decompressing the second edge of a path -/

/-- If `x` has a neighbor `b`, applies pC_b in the other round. -/
def compressNext (s : Bool) (x : G) : Op (Graph G) := of fun D =>
  (((triangle G).lookup (some s, false, x) D).elim 1 fun b => (triangle G).compress (some (!s), true, b) : Op (Graph G)) D

theorem isUnitary_compressNext (s : Bool) (x : G) : IsUnitary (compressNext s x) := by
  let U (b : Option G) : Op (Graph G) := b.elim 1 fun b => (triangle G).compress (some (!s), true, b)
  let next := (triangle G).lookup (some s, false, x)
  have unitary : ∀ b, IsUnitary (U b) := fun | none => isUnitary_one | some _ => isUnitary_compress _ _
  have keeps {D D'} (ne : next D ≠ next D') : ∀ b, U b D D' = 0 := fun
    | none => one_apply_ne fun same => ne (congrArg next same)
    | some _ => not_not.1 fun h => ne (lookup_eq_of_compress_ne_zero (by simp) h)
  ext D D'
  rw [← (unitary (next D)).conjTranspose_mul]
  refine sum_congr rfl fun I _ => ?_
  show star (U (next I) I D) * U (next I) I D' = star (U (next D) I D) * U (next D) I D'
  by_cases same : next I = next D
  · rw [same]
  · simp only [keeps same, star_zero, zero_mul]

/-- It can be analyzed one middle word at a time. -/
theorem normSq_compressNext_le {u u' : Ket (Graph G)} (v v' : G → Ket (Graph G))
    (without : ∀ D, (triangle G).lookup (some s, false, x) D = none → u D = u' D)
    (agree : ∀ D b, (triangle G).lookup (some s, false, x) D = some b → u D = v b D ∧ u' D = v' b D) :
    normSq (compressNext s x *ᵥ u - u') ≤ ∑ b, normSq ((triangle G).compress (some (!s), true, b) *ᵥ v b - v' b) := by
  simp only [normSq]
  rw [sum_comm]
  refine sum_le_sum fun D _ => ?_
  have row : (compressNext s x *ᵥ u) D = ((((triangle G).lookup (some s, false, x) D).elim 1 fun b =>
    (triangle G).compress (some (!s), true, b) : Op (Graph G)) *ᵥ u) D := rfl
  rcases found : (triangle G).lookup (some s, false, x) D with _ | b
  · rw [Pi.sub_apply, row, found, Option.elim_none, one_mulVec, without D found, sub_self, norm_zero, zero_pow two_ne_zero]
    positivity
  · refine le_of_eq_of_le ?_ (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ b))
    rw [Pi.sub_apply, Pi.sub_apply, row, found, Option.elim_some, (agree D b found).2]
    refine congrArg (‖· - _‖ ^ 2) (sum_congr rfl fun D' _ => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun ne => ?_))
    exact (agree D' b ((lookup_eq_of_compress_ne_zero (by simp) ne).symm.trans found)).1

/-- The operator A_x. -/
def decompress : Endpoint G → Op (Graph G)
  | (none, s, x) => compressNext s x * (triangle G).compress (some s, false, x)
  | (some s, z) => (triangle G).compress (some s, z)

variable (G) in
def realOracle : DatabaseOracle (Endpoint G) G (Graph G) where
  empty := ∅
  decompress := decompress
  isUnitary
    | (none, s, x) => (isUnitary_compressNext s x).mul (isUnitary_compress _ _)
    | (some _, _) => isUnitary_compress _ _
  lookup := realLookup

/-! ## The embedding of the real world -/

variable (e : (triangle G).Embedding) {q : ℕ} {δ : ℝ} {ψ : Ket (Option Bool → Equiv.Perm G)}

/-- Compresses the permutations everywhere except on the path from `x`. -/
def embedPath (s : Bool) (x : G) : Matrix (Graph G) (Option Bool → Equiv.Perm G) ℂ := of fun D φ =>
  if (triangle G).lookup (some s, false, x) D = some ((triangle G).answer φ (some s, false, x)) then
    ((triangle G).compress (some s, false, x) * e.Wz (some (!s), true, (triangle G).answer φ (some s, false, x))) D φ
  else 0

def embedReal : Translation realAnswer (realOracle G) where
  map := e.W
  mapAt
    | (none, s, x) => embedPath e s x
    | (some s, z) => e.Wz (some s, z)
  map_start := e.uniform
  lookup_mapAt
    | (none, s, x), D, φ, ne => by
      obtain ⟨first, ne⟩ := ite_ne_right_iff.1 ne
      obtain ⟨D', -, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
      exact Option.bind_eq_some_iff.2 ⟨_, first,
        (lookup_eq_of_compress_ne_zero (by simp) (left_ne_zero_of_mul ne)).trans (e.lookup_eq (right_ne_zero_of_mul ne))⟩
    | (some _, _), _, _, ne => e.lookup_eq ne

variable {e}

/-- Two points of different rounds can be decompressed in either order. -/
theorem decompress_both (close : e.Close q δ) {p p' : Endpoint G} (ne : p.1 ≠ p'.1) (degree : ψ ∈ (triangle G).degreeLE q) :
    ‖(triangle G).compress p' *ᵥ e.Wz p *ᵥ ψ - (triangle G).compress p *ᵥ e.Wz p' *ᵥ ψ‖₂ ≤ 2 * δ * ‖ψ‖₂ := by
  have first := close p ψ degree
  have second := close p' ψ degree
  rw [norm₂_sub_comm, ← (isUnitary_compress (triangle G) p').norm₂_mulVec, mulVec_sub] at first
  rw [← (isUnitary_compress (triangle G) p).norm₂_mulVec, mulVec_sub, compress_comm ne] at second
  exact (norm₂_triangle _ _ _).trans ((add_le_add first second).trans_eq (by ring))

theorem embedPath_close (close : e.Close (q + 1) δ) (nonneg : 0 ≤ δ) (degree : DegreeLE (triangle G).answer q ψ) :
    ‖compressNext s x *ᵥ e.Wz (some s, false, x) *ᵥ ψ - embedPath e s x *ᵥ ψ‖₂ ≤ 2 * δ * ‖ψ‖₂ := by
  let part (b : G) : Ket _ := fun φ => if (triangle G).answer φ (some s, false, x) = b then ψ φ else 0
  have total : ∑ b, normSq (part b) = normSq ψ := by
    rw [← sum_outcomeProb ψ fun φ => (triangle G).answer φ (some s, false, x)]
    exact sum_congr rfl fun b _ => sum_congr rfl fun φ _ => by dsimp only [part]; split_ifs <;> simp
  refine (norm₂_le_sqrt_mul (c := (2 * δ) ^ 2) (ψ := ψ) ?_).trans_eq (by rw [Real.sqrt_sq (by positivity)])
  rw [← total, mul_sum]
  refine (normSq_compressNext_le (fun b => e.Wz (some s, false, x) *ᵥ part b)
    (fun b => ((triangle G).compress (some s, false, x) * e.Wz (some (!s), true, b)) *ᵥ part b)
    (fun D found => sum_congr rfl fun φ _ => ?_)
    fun D b found => ⟨sum_congr rfl fun φ _ => ?_, sum_congr rfl fun φ _ => ?_⟩).trans (sum_le_sum fun b _ => ?_)
  · have zero : e.Wz (some s, false, x) D φ = 0 := not_not.1 fun ne => by simpa [found] using e.lookup_eq ne
    simp [embedPath, found, zero]
  · exact mul_eq_mul_left_iff.2 <| or_iff_not_imp_right.2 fun ne =>
      (ite_eq_left (Option.some.inj ((e.lookup_eq ne).symm.trans found))).symm
  · rcases eq_or_ne b ((triangle G).answer φ (some s, false, x)) with rfl | ne
    · simp [embedPath, found, part]
    · simp [embedPath, found, part, ne, ne.symm]
  · rw [← norm₂_sq, ← norm₂_sq, ← mul_pow, ← mulVec_mulVec]
    exact pow_le_pow_left₀ (norm₂_nonneg _) (decompress_both close (by simp) (degree.test _ b).mem) 2

/-- A query to the cipher reads two values. -/
theorem degreeLE_of_realAnswer (h : DegreeLE realAnswer q ψ) : DegreeLE (triangle G).answer (2 * q) ψ := by
  induction h with
  | const => exact .const _ _
  | add _ _ hφ hψ => exact hφ.add hψ
  | test p y _ ih =>
    obtain ⟨_ | s, d, x⟩ := p
    · have both := DegreeLE.sum univ fun b => (ih.test (some (!d), true, b) y).test (some d, false, x) b
      simp only [sum_ite_eq, mem_univ, ite_true] at both
      exact both
    · exact (ih.test (some s, d, x) y).mono (Nat.le_succ _)

theorem isEmbedding_embedReal (close : e.Close (2 * q + 1) δ) (nonneg : 0 ≤ δ) : (embedReal e).IsEmbedding q (3 * δ) := by
  refine ⟨e.isIsometry, by positivity, fun p ψ degree => ?_⟩
  have degree := degreeLE_of_realAnswer degree
  have one (p) := close p ψ (degree.mono (Nat.le_succ _)).mem
  obtain ⟨_ | s, d, x⟩ := p <;> simp only [Translation.error, embedReal, realOracle, decompress, sub_mulVec, ← mulVec_mulVec]
  · have first := one (some d, false, x)
    rw [← (isUnitary_compressNext d x).norm₂_mulVec, mulVec_sub] at first
    exact (norm₂_triangle _ _ _).trans ((add_le_add first (embedPath_close close nonneg degree)).trans_eq (by ring))
  · linarith [one (some s, d, x), mul_nonneg nonneg (norm₂_nonneg ψ)]

end QuantumLubyRackoff.EvenMansour
