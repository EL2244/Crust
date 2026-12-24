import QuantumIdealCipher.Gates.Codes
import QuantumIdealCipher.Background.Blocks
import Shared.Complexity.PolyTime

/-! # Circuits whose oracle has a memory

An attacker's circuit is an arbitrary list of gates, so it is first cleared of the gates that do nothing. Then its
queries can be answered by an oracle with a memory, such as a simulator. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity
open scoped Kronecker
variable {M : Type} [Fintype M] {k N N' : ℕ} {O : QGate}

theorem pad_ofFn_append (u : Fin k → Bool) (l : List Bool) : pad (k + N) (List.ofFn u ++ l) = Fin.append u (pad N l) :=
  funext (Fin.addCases (by simp [pad_append]) fun i => by rw [pad_append]; simp [pad])

theorem pad_ofFn (u : Fin k → Bool) : pad (k + N) (List.ofFn u) = Fin.append u fun _ => false :=
  funext (Fin.addCases (by simp [pad]) (by simp [pad]))

/-! ## An operator on some qubits and a memory -/

/-- `U` on the qubits `w` and on a memory. -/
def onWiresWith (w : Fin k ↪ Fin N) (U : Op ((Fin k → Bool) × M)) : Op ((Fin N → Bool) × M) :=
  of fun y x => onWires w (U.submatrix (·, y.2) (·, x.2)) y.1 x.1

theorem onWiresWith_mulVec (w : Fin k ↪ Fin N) (U : Op ((Fin k → Bool) × M)) (ψ p) :
    (onWiresWith w U *ᵥ ψ) p = (U *ᵥ fun x => ψ (overwrite w x.1 p.1, x.2)) (p.1 ∘ w, p.2) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun μ _ => onWires_mulVec w (U.submatrix (·, p.2) (·, μ)) (fun x => ψ (x, μ)) p.1

theorem actsOn_onWiresWith (w : Fin k ↪ Fin N) (U : Op ((Fin k → Bool) × M)) (y) :
    ActsOn (onWiresWith w U) (fun p => (overwrite w p.1 y, p.2)) U := fun ψ p => by
  simp only [onWiresWith_mulVec, overwrite_overwrite, overwrite_comp]

/-- Some of the qubits, and the others. -/
def wiresEquiv (w : Fin k ↪ Fin N) :
    (Fin k → Bool) × {y : Fin N → Bool // y ∘ w = fun _ => false} ≃ (Fin N → Bool) where
  toFun p := overwrite w p.1 p.2
  invFun y := (y ∘ w, ⟨overwrite w _ y, overwrite_comp ..⟩)
  left_inv p := Prod.ext (overwrite_comp ..) <| Subtype.ext <|
    (overwrite_overwrite ..).trans ((congrArg (overwrite w · _) p.2.2.symm).trans (overwrite_self ..))
  right_inv y := by simp

variable [DecidableEq M]

theorem isUnitary_onWiresWith (w : Fin k ↪ Fin N) {U : Op ((Fin k → Bool) × M)} (unitary : IsUnitary U) :
    IsUnitary (onWiresWith w U) := isIsometry_of_normSq fun ψ => by
  have split (ψ : Ket ((Fin N → Bool) × M)) :
      normSq ψ = ∑ y, normSq fun p : _ × M => ψ (wiresEquiv w (p.1, y), p.2) := by
    rw [normSq_eq_sum_fst, ← (wiresEquiv w).sum_comp, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun y _ => (normSq_eq_sum_fst fun p : _ × M => ψ (wiresEquiv w (p.1, y), p.2)).symm
  rw [split, split ψ]
  exact Finset.sum_congr rfl fun y _ =>
    (congrArg normSq (funext (actsOn_onWiresWith w U y.1 ψ))).trans (unitary.normSq_mulVec _)

namespace Code

/-! ## Leaving out gates that do nothing -/

/-- The circuit mentions only the first `N` qubits. -/
def Below (code : Code) (N : ℕ) : Prop := ∀ g ∈ code, ∀ i ∈ g.2, i < N

/-- Every query is on `k` distinct qubits. -/
def Tidy (code : Code) (k : ℕ) : Prop := ∀ g ∈ code, g.1 = none → g.2.length = k ∧ g.2.Nodup

/-- Leaves out the gates that mention a qubit outside the first `N`. -/
def trim (N : ℕ) (code : Code) : Code := code.filter fun g => g.2.all (· < N)

/-- Leaves out the queries that are not on `k` distinct qubits. -/
def tidy (k : ℕ) (code : Code) : Code := code.filter fun g => g.1 = none → g.2.length = k ∧ g.2.Nodup

theorem below_trim (N : ℕ) (code : Code) : (code.trim N).Below N := fun g h => by simpa using (List.mem_filter.1 h).2

theorem tidy_tidy (code : Code) : (code.tidy k).Tidy k := fun _ h => of_decide_eq_true (List.mem_filter.1 h).2

theorem Below.tidy {code : Code} (below : code.Below N) : (code.tidy k).Below N :=
  fun g h => below g (List.mem_of_mem_filter h)

theorem exists_wires_iff {l : List ℕ} :
    (∃ w : Fin k ↪ Fin N, l = List.ofFn fun i => (w i).val) ↔ (l.length = k ∧ l.Nodup) ∧ ∀ i ∈ l, i < N := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨by simp, List.nodup_ofFn.2 (Fin.val_injective.comp w.injective)⟩, by simp⟩
  · rintro ⟨⟨rfl, nodup⟩, lt⟩
    exact ⟨⟨fun i => ⟨l[i], lt _ (List.getElem_mem _)⟩,
      fun i j h => Fin.ext ((List.getElem_inj nodup).1 (congrArg Fin.val h))⟩, by simp⟩

theorem matrix_filter (keep : Option (Fin 12) × List ℕ → Bool)
    (keeps : ∀ g, (g.2.length = (g.1.elim O (numberedGate ·)).arity ∧ g.2.Nodup) ∧ (∀ i ∈ g.2, i < N) → keep g)
    (code : Code) : matrix (code.filter keep) O N = code.matrix O N := by
  induction code with
  | nil => rfl
  | cons g code ih =>
    rw [List.filter_cons]
    split_ifs with kept
    · rw [matrix_cons, matrix_cons, ih]
    · rw [matrix_cons, ih, gateAt, dite_eq_right fun wires => kept (keeps g (exists_wires_iff.1 wires)), Matrix.mul_one]

theorem matrix_trim (N : ℕ) (code : Code) : (code.trim N).matrix O N = code.matrix O N :=
  matrix_filter _ (fun g h => by simpa using h.2) code

theorem matrix_tidy (code : Code) : (code.tidy O.arity).matrix O N = code.matrix O N :=
  matrix_filter _ (fun g h => decide_eq_true fun query => by simpa [query] using h.1) code

/-! ## Renumbering the qubits -/

def rename (ρ : ℕ → ℕ) (code : Code) : Code := code.map fun g => (g.1, g.2.map ρ)

theorem matrix_rename {ρ : ℕ → ℕ} (E : Fin N ↪ Fin N') (hE : ∀ i, (E i).val = ρ i) {code : Code}
    (below : code.Below N) : (code.rename ρ).matrix O N' = onWires E (code.matrix O N) := by
  induction code with
  | nil => exact (onWires_one E).symm
  | cons g code ih =>
    rw [rename, List.map_cons, matrix_cons, matrix_cons, onWires_mul, ← ih fun g h => below g (.tail _ h)]
    refine congrArg _ ?_
    by_cases wires : ∃ w : Fin (g.1.elim O (numberedGate ·)).arity ↪ Fin N, g.2 = List.ofFn fun i => (w i).val
    · obtain ⟨w, hw⟩ := wires
      rw [hw, gateAt_ofFn, onWires_onWires, ← gateAt_ofFn]
      simp [Function.comp_def, hE]
    · rw [gateAt, gateAt, dite_eq_right wires, onWires_one, dite_eq_right]
      rw [exists_wires_iff] at wires ⊢
      exact fun h => wires ⟨⟨by simpa using h.1.1, h.1.2.of_map _⟩, below g (.head _)⟩

/-! ## Running a circuit against an oracle with a memory -/

open Classical in
/-- The operator of a circuit whose queries are answered by `U j`, `U (j + 1)` and so on. -/
def withMemory (N : ℕ) (U : ℕ → Op ((Fin k → Bool) × M)) : Code → ℕ → Op ((Fin N → Bool) × M)
  | [], _ => 1
  | (some g, l) :: code, j => withMemory N U code j * gateAt N (numberedGate g) l ⊗ₖ 1
  | (none, l) :: code, j => withMemory N U code (j + 1) *
      if h : ∃ w : Fin k ↪ Fin N, l = List.ofFn fun i => (w i).val then onWiresWith h.choose (U j) else 1

@[simp] theorem queries_gate (g : Fin 12) (l : List ℕ) (code : Code) : queries ((some g, l) :: code) = code.queries := by
  simp [queries]

@[simp] theorem queries_query (l : List ℕ) (code : Code) : queries ((none, l) :: code) = code.queries + 1 := by
  simp [queries]

theorem isUnitary_gate (g : Fin 12) (l : List ℕ) : IsUnitary (gateAt N (numberedGate g) l) := by
  simpa [matrix_cons, matrix_nil] using isUnitary_matrix (O := ⟨0, 1⟩) (N := N) isUnitary_one [(some g, l)]

theorem isUnitary_withMemory {U : ℕ → Op ((Fin k → Bool) × M)} (unitary : ∀ j, IsUnitary (U j)) :
    ∀ (code : Code) (j), IsUnitary (code.withMemory N U j)
  | [], _ => isUnitary_one
  | (some g, l) :: code, j =>
    IsIsometry.mul (isUnitary_withMemory unitary code j) ((isUnitary_gate g l).kronecker isUnitary_one)
  | (none, l) :: code, j => IsIsometry.mul (isUnitary_withMemory unitary code _) <| by
    split_ifs
    exacts [isUnitary_onWiresWith _ (unitary j), isUnitary_one]

/-- A part without queries leaves the memory alone. -/
theorem withMemory_append (O : QGate) (U : ℕ → Op ((Fin k → Bool) × M)) :
    ∀ {code : Code}, (∀ g ∈ code, g.1 ≠ none) → ∀ (rest : Code) (j),
      (code ++ rest).withMemory N U j = rest.withMemory N U j * code.matrix O N ⊗ₖ 1
  | [], _, rest, j => by rw [matrix_nil, one_kronecker_one, Matrix.mul_one, List.nil_append]
  | (none, l) :: _, silent, _, _ => (silent _ (.head _) rfl).elim
  | (some g, l) :: code, silent, rest, j => by
    rw [List.cons_append, withMemory, withMemory_append O U fun g mem => silent g (.tail _ mem), Matrix.mul_assoc,
      ← mul_kronecker_mul, Matrix.mul_one]
    rfl

/-- If the oracle acts as the gate `O` while its memory is `μ`, then the circuit runs as with that gate. -/
theorem actsOn_withMemory {U : ℕ → Op ((Fin O.arity → Bool) × M)} {μ : M} (acts : ∀ j, ActsOn (U j) (·, μ) O.matrix) :
    ∀ (code : Code) (j), ActsOn (code.withMemory N U j) (·, μ) (code.matrix O N)
  | [], _ => .one
  | (some g, l) :: code, j => (actsOn_withMemory acts code j).mul (.left _ μ)
  | (none, l) :: code, j => (actsOn_withMemory acts code (j + 1)).mul <| by
    show ActsOn _ _ (gateAt N O l)
    unfold gateAt
    split_ifs
    · exact fun ψ x => by rw [onWiresWith_mulVec, onWires_mulVec]; exact acts j _ _
    · exact .one

end Code
end QuantumIdealCipher
