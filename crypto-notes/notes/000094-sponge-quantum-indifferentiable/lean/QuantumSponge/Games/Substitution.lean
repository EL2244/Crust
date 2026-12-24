import QuantumSponge.Games.InPlace
import QuantumSponge.Parties.Scripts

/-! # Replacing each permutation gate of a circuit by the simulator's circuit -/

noncomputable section
namespace QuantumSponge
open Matrix Shared.Quantum
open scoped Kronecker
variable {K N ι κ V : Type} {F : N → Type} {b : ℕ}

/-- The register of a permutation query. -/
abbrev PermutationQuery (b : ℕ) : Type := (Bool × Word b) × Word b

namespace PermutationQuery

def qubits : PermutationQuery b ≃ (PermutationQubits b → Bool) where
  toFun := permutationCode
  invFun y := ((y (.inl none), .ofQubits fun i => y (.inl (some i))), .ofQubits fun i => y (.inr i))
  left_inv x := Prod.ext (Prod.ext rfl (Word.ofQubits_toQubits x.1.2)) (Word.ofQubits_toQubits x.2)
  right_inv y := funext fun i => by rcases i with (_ | i) | i <;> simp [permutationCode, Word.toQubits_ofQubits]

theorem gate_eq (φ : Equiv.Perm (Word b)) (x y : PermutationQuery b) :
    permutationGate φ () (qubits y) (qubits x) = standardOracle (bothWays φ) y x := by
  refine if_congr (Iff.trans (iff_of_eq (congrArg _ (funext fun i => ?_))) qubits.injective.eq_iff) rfl rfl
  rcases i with i | i
  · rfl
  show xor (decide (x.2 i = 1)) (decide (bothWays φ (x.1.1, Word.ofQubits x.1.2.toQubits) i = 1)) = decide (x.2 i + bothWays φ x.1 i = 1)
  rw [Word.ofQubits_toQubits]
  exact (by decide : ∀ a a' : Bit, xor (decide (a = 1)) (decide (a' = 1)) = decide (a + a' = 1)) _ _

/-- Splits the qubits into the query on `w` and the others. -/
def split (w : PermutationQubits b ↪ ι) : (ι → Bool) ≃ PermutationQuery b × {y : ι → Bool // y ∘ w = fun _ => false} where
  toFun y := (qubits.symm (y ∘ w), ⟨overwrite w (fun _ => false) y, overwrite_comp ..⟩)
  invFun x := overwrite w (qubits x.1) x.2.1
  left_inv y := by simp
  right_inv x := Prod.ext (by simp) (Subtype.ext (((overwrite_overwrite ..).trans (congrArg (overwrite w · _) x.2.2.symm)).trans
    (overwrite_self ..)))

theorem onWires_gate [Fintype ι] (w : PermutationQubits b ↪ ι) (φ : Equiv.Perm (Word b)) :
    (standardOracle (bothWays φ) ⊗ₖ 1).submatrix (split w) (split w) = onWires w (permutationGate φ ()) := by
  ext y x
  have same : (split w y).2 = (split w x).2 ↔ ∀ i, i ∉ Set.range w → y i = x i :=
    Subtype.ext_iff.trans ((eq_overwrite_iff w (fun _ => false) (overwrite w (fun _ => false) y) x).trans
      ((and_iff_left (overwrite_comp ..)).trans
      (forall₂_congr fun i hi => by rw [overwrite_of_notMem _ _ _ hi])))
  show standardOracle (bothWays φ) (qubits.symm (y ∘ w)) (qubits.symm (x ∘ w)) * (1 : Op _) (split w y).2 (split w x).2 = _
  by_cases agree : (split w y).2 = (split w x).2
  · rw [onWires_of_agree _ _ (same.1 agree), agree, one_apply_eq, mul_one, ← gate_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rw [onWires_of_not_agree _ _ (mt same.2 agree), one_apply_ne agree, mul_zero]

end PermutationQuery

namespace Script
variable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] (layout : V ≃ (ι → Bool))

/-- A circuit with permutation gates, as a script on a register that is laid out on its qubits. -/
def ofCircuit : QOracleCircuit (gatesOn 2) (fun _ : Unit => PermutationQubits b) ι → Script (PermutationQuery b) V
  | [] => stop
  | .gate g :: C => unitary (g.op.submatrix layout layout)
      (by rw [IsUnitary, IsIsometry, conjTranspose_submatrix, submatrix_mul_equiv, PlacedGate.op,
        (IsIsometry.onWires g.mem.2 g.wires).conjTranspose_mul, submatrix_one_equiv]) (ofCircuit C)
  | .query _ w :: C => query (layout.trans (PermutationQuery.split w)) (ofCircuit C)

variable (C : QOracleCircuit (gatesOn 2) (fun _ : Unit => PermutationQubits b) ι)

theorem queries_ofCircuit : (ofCircuit layout C).queries = C.queries := by
  induction C with
  | nil => rfl
  | cons g C ih => cases g <;> simp [ofCircuit, queries, ih]

theorem op_ofCircuit (φ : Equiv.Perm (Word b)) :
    (ofCircuit layout C).op (standardOracle (bothWays φ)) = (C.op (permutationGate φ)).submatrix layout layout := by
  induction C with
  | nil => exact (submatrix_one_equiv layout).symm
  | cons g C ih =>
    cases g with
    | gate g => rw [ofCircuit, op, ih, submatrix_mul_equiv]; rfl
    | query _ w => rw [QOracleCircuit.op, ← submatrix_mul_equiv _ _ _ layout, ← PermutationQuery.onWires_gate, ← ih]; rfl

/-- The simulator keeps its memory on the extra qubits `κ`, and each of its first `T` calls has `s` gates. -/
theorem inPlace_ofCircuit [∀ a, Fintype (F a)] [Fintype κ] [DecidableEq κ] {O : K → ∀ a, Op (F a → Bool)}
    {S : Party K (PermutationQuery b)} (store : ∀ t, S.Memory t → κ → Bool) {T s n : ℕ}
    (calls : ∀ t < T, InPlace O (fun x => Sum.elim (permutationCode x.1) (store t x.2))
      (fun x => Sum.elim (permutationCode x.1) (store (t + 1) x.2)) (fun k => S.call k t) s n) :
    ∀ t, t + C.queries ≤ T → InPlace O (fun x => Sum.elim (layout x.1) (store t x.2))
      (fun x => Sum.elim (layout x.1) (store ((ofCircuit layout C).after t) x.2)) (fun k => (ofCircuit layout C).run S k t)
      (gateCount C + s * C.queries) (n * C.queries) := by
  induction C with
  | nil => exact fun t _ => InPlace.one (In := V × S.Memory t)
  | cons g C ih =>
    intro t budget
    cases g with
    | gate g =>
      rw [QOracleCircuit.queries_gate] at budget ⊢
      have alone : InPlace O id id (fun _ => g.op) 1 0 := .gate g (by rw [basisMap_id, mul_one, one_mul])
      have first := ((alone.submatrix layout layout).beside .inl fun μ => Sum.elim (fun _ => false) (store t μ)).congr le_rfl le_rfl
        (fun _ => overwrite_inl ..) (fun _ => overwrite_inl ..) fun _ => rfl
      exact (first.trans (ih t budget)).congr (Nat.add_assoc _ _ _).ge (Nat.zero_add _).le (fun _ => rfl) (fun _ => rfl) fun _ => rfl
    | query _ w =>
      rw [QOracleCircuit.queries_query] at budget ⊢
      have code (y : ι → Bool) (z : κ → Bool) :
          overwrite (w.sumMap (.refl κ)) (Sum.elim (PermutationQuery.qubits (PermutationQuery.qubits.symm (y ∘ w))) z)
            (Sum.elim (overwrite w (fun _ => false) y) fun _ => false) = Sum.elim y z := by
        rw [Equiv.apply_symm_apply]
        refine ((eq_overwrite_iff ..).2 ⟨?_, funext fun i => by cases i <;> rfl⟩).symm
        rintro (i | i) hi
        exacts [(overwrite_of_notMem w _ y fun ⟨j, e⟩ => hi ⟨.inl j, congrArg Sum.inl e⟩).symm, (hi ⟨.inr i, rfl⟩).elim]
      let wires := layout.trans (PermutationQuery.split w)
      have first : InPlace O (fun x => Sum.elim (layout x.1) (store t x.2)) (fun x => Sum.elim (layout x.1) (store (t + 1) x.2))
          (fun k => wired wires (S.call k t)) s n :=
        (((calls t (by omega)).beside (w.sumMap (.refl κ)) fun y : {y : ι → Bool // y ∘ w = fun _ => false} =>
          Sum.elim y.1 fun _ => false).submatrix (nextToMemory wires _) (nextToMemory wires _)).congr le_rfl le_rfl
          (fun _ => code _ _) (fun _ => code _ _) fun _ => rfl
      refine (first.trans (ih (t + 1) (by omega))).congr ?_ (Nat.add_comm _ _).le (fun _ => rfl) (fun _ => rfl) fun _ => rfl
      show _ ≤ Fintype.card (PermutationQubits b) + gateCount C + (s * QOracleCircuit.queries C + s)
      omega

end Script

end QuantumSponge
