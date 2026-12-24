import QuantumOracleQueries.Fakes.Conditioning
import Shared.Quantum.Circuits.Gates
import Shared.Quantum.Queries.PolynomialMethod

/-!
# One query gate

A query gate reads a position from the qubits `source`, and adds the oracle's value there to the qubits `target`. A position that
is too short is padded, so that in Section 8 one table can answer queries of several lengths.

Two facts about the gate are needed. It notices a change in the oracle only at the position that it asks for, and each entry of
its matrix depends on one value of the oracle.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Function Shared.Quantum

variable {n m q k : ℕ}

/-- The first `n` bits of `w 1 0 0 …`. -/
def pad (n : ℕ) (w : List Bool) : BitString n := fun i => (w ++ [true]).getD i.val false

@[simp] theorem pad_ofFn (x : BitString n) : pad n (List.ofFn x) = x := by
  ext i
  simp [pad, List.getElem?_append_left]

/-- The position that the qubits `source` hold. -/
def position (n : ℕ) (source : List ℕ) (z : BitString q) : BitString n := pad n (source.map fun i => (List.ofFn z).getD i false)

/-- What a query to `H` does to a basis state. It never writes to a qubit of `source`, so it is reversible for any two lists. -/
def answer (H : Oracle n m) (source target : List ℕ) (z : BitString q) : BitString q := fun i =>
  xor (z i) (decide (i.val ∉ source ∧ ∃ j : Fin m, target[j.val]? = some i.val ∧ H (position n source z) j = true))

variable (H H' : Oracle n m) (source target : List ℕ)

@[simp] theorem position_answer (z : BitString q) : position n source (answer H source target z) = position n source z := by
  refine congrArg (pad n) (List.map_congr_left fun i hi => ?_)
  by_cases h : i < q <;> simp [h, answer, hi]

theorem answer_involutive : Involutive (answer (q := q) H source target) := fun z => funext fun i => by
  rw [answer, position_answer, answer, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- On distinct qubits, this is the usual query gate. -/
theorem basisMap_answer (w : Fin k ⊕ Fin m ↪ Fin q) :
    basisMap (answer H (List.ofFn fun i => (w (.inl i)).val) (List.ofFn fun j => (w (.inr j)).val)) =
      onWires w (xorOracle fun x => H (pad n (List.ofFn x))) := by
  have reads (z : BitString q) :
      position n (List.ofFn fun i => (w (.inl i)).val) z = pad n (List.ofFn ((z ∘ w) ∘ Sum.inl)) := by
    simp [position, List.map_ofFn, comp_def]
  rw [xorOracle, onWires_basisMap]
  refine congrArg basisMap (funext fun z => (eq_overwrite_iff ..).2 ⟨fun i outside => ?_, funext fun i => ?_⟩)
  · have : ∀ j, w (.inr j) ≠ i := fun j e => outside ⟨_, e⟩
    simp [answer, Fin.val_inj, this]
  · cases i <;> simp [answer, reads, Fin.val_inj]

/-- A query can tell two oracles apart only in so far as it asks for a position where they differ. -/
theorem norm_query_sub_le (ψ : Ket (BitString q)) :
    ‖(basisMap (answer H source target) - basisMap (answer H' source target)) *ᵥ ψ‖₂ ≤
      2 * √(outcomeProb ψ fun z => H (position n source z) ≠ H' (position n source z)) := by
  rw [sqrt_outcomeProb]
  generalize hφ : (proj fun z => H (position n source z) ≠ H' (position n source z)) *ᵥ ψ = φ
  have only : (basisMap (answer H source target) - basisMap (answer H' source target)) *ᵥ ψ =
      basisMap (answer H source target) *ᵥ φ - basisMap (answer H' source target) *ᵥ φ := by
    ext z
    simp only [sub_mulVec, basisMap_mulVec_of_involutive (answer_involutive _ _ _), Pi.sub_apply, Function.comp_apply, ← hφ,
      proj_mulVec, position_answer]
    split_ifs with differ
    · rfl
    · rw [show answer H source target z = answer H' source target z by unfold answer; rw [not_not.1 differ], sub_self, sub_self]
  rw [only, two_mul]
  refine (norm₂_sub_le _ _).trans_eq ?_
  simp only [(isIsometry_basisMap (answer_involutive _ _ _).injective).norm₂_mulVec]

/-- Each entry of a query to a reprogrammed oracle depends on one value of the original. -/
theorem degreeIn_query (ρ : List (BitString n × BitString m)) :
    DegreeIn (fun G : Oracle n m => G) 1 fun G => basisMap (answer (q := q) (reprogram ρ G) source target) :=
  .matrix fun y z => .reads {position n source z} (Finset.card_singleton _).le fun G G' agree => by
    have same : reprogram ρ G (position n source z) = reprogram ρ G' (position n source z) := by
      by_cases read : position n source z ∈ dom ρ
      · exact reprogram_of_mem read G G'
      · simpa only [reprogram_of_notMem read] using agree _ (Finset.mem_singleton_self _)
    simp only [basisMap_apply]
    unfold answer
    rw [same]

end QuantumOracleQueries
