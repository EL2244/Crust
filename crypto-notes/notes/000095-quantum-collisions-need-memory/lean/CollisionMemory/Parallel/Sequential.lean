import CollisionMemory.Model.Cutting
import CollisionMemory.Model.Outputs
import Shared.LinearAlgebra.Projections
import Shared.Quantum.Algorithms.Gram

/-!
# A round of parallel queries, one query at a time

To simulate a round of `w` queries, we load its `w` values into further registers, apply its unitary, and unload them again.
The round asks for its positions in superposition, and its unitary does not change them, so the registers come back empty.
-/

noncomputable section
namespace CollisionMemory.Parallel
open Matrix Shared.Quantum Finset Function
open scoped Kronecker
variable {X Y J Z L E R R' : Type} [Fintype X] [Fintype L] [DecidableEq L] [Fintype E] [DecidableEq E] {n w : ℕ}

/-! ## Building a computation step by step -/

variable (E) in
/-- After `n` queries of some computation, the memory that goes with the record `r` is `G f r`. The record is written in
entries of type `E`, and may be padded. -/
def Reaches (n : ℕ) (G : (X → Y) → R → Ket L) : Prop :=
  ∃ (start : Ket (L × E)) (unit : IsState start) (query : ℕ → Query X Y L) (step : ℕ → Matrix (L × E) L ℂ)
    (isometry : ∀ t, IsIsometry (step t)) (write : R → Fin (n + 1) → E), Injective write ∧
    ∀ f r m, Computation.state ⟨L, E, start, unit, query, step, isometry⟩ n f (m, write r) = G f r m

namespace Reaches
variable {G : (X → Y) → R → Ket L} {G' : (X → Y) → R' → Ket L}

theorem comp (h : Reaches E n G) {τ : R' → R} (hτ : Injective τ) (eq : ∀ f r, G f (τ r) = G' f r) : Reaches E n G' :=
  let ⟨start, unit, query, step, isometry, write, injective, same⟩ := h
  ⟨start, unit, query, step, isometry, write ∘ τ, injective.comp hτ, fun f r m => (same f _ m).trans (congrFun (eq f r) m)⟩

theorem step (h : Reaches E n G) (Q : Query X Y L) {V : Matrix (L × E) L ℂ} (hV : IsIsometry V) :
    Reaches E (n + 1) fun f (r : R × E) m => (V *ᵥ Q.op f *ᵥ G f r.1) (m, r.2) := by
  obtain ⟨start, unit, query, step, isometry, write, injective, same⟩ := h
  have isometry' (t) : IsIsometry (update step n V t) := by rw [update_apply]; split_ifs; exacts [hV, isometry t]
  let A : Computation X Y := ⟨L, E, start, unit, query, step, isometry⟩
  let A' : Computation X Y := ⟨L, E, start, unit, update query n Q, update step n V, isometry'⟩
  have past (f) (t) (le : t ≤ n) : A'.state t f = A.state t f := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have earlier : update step n V t * (update query n Q t).op f = step t * (query t).op f := by
        rw [update_of_ne (by omega), update_of_ne (by omega)]
      exact funext fun z => congrArg₂ (fun (O : Matrix (L × E) L ℂ) (ψ : Ket (L × (Fin (t + 1) → E))) =>
        (O *ᵥ fun m => ψ (m, Fin.init z.2)) (z.1, z.2 (Fin.last _))) earlier (ih (by omega))
  refine ⟨start, unit, update query n Q, _, isometry', fun r => Fin.snoc (write r.1) r.2, fun r r' eq => ?_, fun f r m => ?_⟩
  · exact Prod.ext (injective (Fin.snoc_injective2 eq).1) (Fin.snoc_injective2 eq).2
  · have now : update step n V n * (update query n Q n).op f = V * Q.op f := by rw [update_self, update_self]
    simp only [mulVec_mulVec]
    exact (A'.state_succ n f m (write r.1) r.2).trans
      (congrArg₂ (fun (O : Matrix (L × E) L ℂ) (ψ : Ket L) => (O *ᵥ ψ) (m, r.2)) now
        (funext fun m => (congrFun (past f n le_rfl) _).trans (same f r.1 m)))

/-- A unitary is a step that writes a blank entry. -/
theorem unitary (h : Reaches E n G) (Q : Query X Y L) {U : Op L} (hU : IsUnitary U) :
    Reaches E (n + 1) fun f r => U *ᵥ Q.op f *ᵥ G f r := by
  obtain ⟨-, blank⟩ := let ⟨_, unit, _⟩ := h; unit.nonempty
  have pad {α : Type} : Injective fun a : α => (a, blank) := Prod.mk_left_injective blank
  refine (h.step Q ((isIsometry_basisMap pad).mul hU)).comp pad fun f r => funext fun m => ?_
  rw [← mulVec_mulVec]
  exact basisMap_mulVec_image pad _ m

end Reaches

/-! ## Values beside the positions -/

section Stored
variable [Fintype J] [Fintype Z] [DecidableEq Z] (Q : Query J Z L)

/-- A further register holds `z j` in the part of `ψ` that asks for `j`. -/
def stored (z : J → Z) (ψ : Ket L) : Ket (Z × L) := ∑ j, tensor (ket (z j)) (Q.P j *ᵥ ψ)

omit [Fintype Z] in
theorem stored_const (z : Z) (ψ : Ket L) : stored Q (fun _ => z) ψ = tensor (ket z) ψ := by
  conv_rhs => rw [← Q.sum_mulVec ψ]
  ext p
  simp only [stored, Finset.sum_apply, tensor_apply, Finset.mul_sum]

/-- When the register holds the value, the query no longer needs the input. -/
theorem controlled_mulVec_stored (z : J → Z) (ψ : Ket L) :
    controlled (fun y => Q.op fun _ => y) *ᵥ stored Q z ψ = stored Q z (Q.op z *ᵥ ψ) := by
  rw [stored, mulVec_sum]
  refine sum_congr rfl fun j _ => funext fun p => ?_
  rw [controlled_mulVec]
  change (Q.op _ *ᵥ ket (z j) p.1 • Q.P j *ᵥ ψ) p.2 = _
  by_cases h : p.1 = z j <;> simp [ket_def, h, Q.op_mul_P, Q.P_mul_op]

/-- One query adds a function of one value to the register. -/
theorem exists_query_add [AddCommGroup Z] (source : J → X) (a : Y → Z) :
    ∃ Q' : Query X Y (Z × L), ∀ f z ψ, Q'.op f *ᵥ stored Q z ψ = stored Q (fun j => z j + a (f (source j))) ψ := by
  have := Classical.decEq X
  let add : Query J Z (Z × L) :=
    { P j := (1 : Op Z) ⊗ₖ Q.P j
      isProjection j := (IsStarProjection.one _).kronecker (Q.isProjection j)
      sum_eq_one := by
        rw [← one_kronecker_one, ← Q.sum_eq_one]
        ext p q
        simp [Matrix.sum_apply, Finset.mul_sum]
      O _ y := basisMap (· + y) ⊗ₖ (1 : Op L)
      isUnitary _ y := (isIsometry_basisMap (add_left_injective y)).kronecker isUnitary_one
      commute _ _ := by simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] }
  refine ⟨add.substitute source fun _ => a, fun f z ψ => ?_⟩
  rw [Query.op_substitute, stored, mulVec_sum]
  refine sum_congr rfl fun j _ => ?_
  have asks : add.P j *ᵥ tensor (ket (z j)) (Q.P j *ᵥ ψ) = tensor (ket (z j)) (Q.P j *ᵥ ψ) := by
    rw [kronecker_mulVec_tensor, one_mulVec, mulVec_mulVec, (Q.isProjection j).mul_self]
  rw [← asks, mulVec_mulVec, add.op_mul_P, ← mulVec_mulVec, asks, kronecker_mulVec_tensor, basisMap_mulVec_ket, one_mulVec]

end Stored

/-! ## The simulation -/

variable [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- Loading or unloading the values of a round takes `w` queries. -/
theorem Reaches.load {Q : Query (Fin w → X) (Fin w → Y) L} {z : (X → Y) → (Fin w → X) → Fin w → Y} {ψ : (X → Y) → R → Ket L}
    (h : Reaches E n fun f r => stored Q (z f) (ψ f r)) (sign : Y → Y) :
    Reaches E (n + w) fun f r => stored Q (fun j k => z f j k + sign (f (j k))) (ψ f r) := by
  suffices some : ∀ s : Finset (Fin w),
      Reaches E (n + s.card) fun f r => stored Q (fun j k => z f j k + if k ∈ s then sign (f (j k)) else 0) (ψ f r) by
    simpa using some univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert k s fresh ih =>
    obtain ⟨Q', adds⟩ := exists_query_add Q (· k) fun y l => if l = k then sign y else 0
    rw [card_insert_of_notMem fresh]
    refine (ih.unitary Q' isUnitary_one).comp injective_id fun f r => ?_
    rw [one_mulVec, adds]
    exact congrArg (stored Q · _) (funext₂ fun j l => by by_cases eq : l = k <;> simp [eq, fresh])

variable [Nonempty X]

/-- One round and the step after it. Two of the `2w + 2` queries are dummies. -/
theorem Reaches.round {ψ : (X → Y) → R → Ket L} (h : Reaches E n fun f r => tensor (ket (0 : Fin w → Y)) (ψ f r))
    (Q : Query (Fin w → X) (Fin w → Y) L) {V : Matrix (L × E) L ℂ} (hV : IsIsometry V) :
    Reaches E (n + (2 * w + 2)) fun f (r : R × E) =>
      tensor (ket (0 : Fin w → Y)) fun m => (V *ᵥ Q.op (f ∘ ·) *ᵥ ψ f r.1) (m, r.2) := by
  obtain ⟨dummy, idle⟩ := exists_query_add Q (fun _ => Classical.arbitrary X) fun _ : Y => 0
  simp only [add_zero] at idle
  simp only [← stored_const Q] at h
  have applied := (h.load id).unitary dummy (isIsometry_controlled fun y => Q.isUnitary_op fun _ => y)
  simp only [idle, controlled_mulVec_stored, Pi.zero_apply, zero_add, id] at applied
  have final := (applied.load (-·)).step dummy ((isIsometry_basisMap (Equiv.prodAssoc (Fin w → Y) L E).symm.injective).mul
    (isUnitary_one.kronecker hV))
  simp only [idle, add_neg_cancel] at final
  simp only [stored_const, ← mulVec_mulVec, kronecker_mulVec_tensor, one_mulVec, basisMap_equiv_mulVec] at final
  rw [show n + (2 * w + 2) = n + w + 1 + w + 1 by omega]
  exact final

theorem reaches_state (A : Computation (Fin w → X) (Fin w → Y)) (t : ℕ) :
    Reaches A.Entry (t * (2 * w + 2)) fun (f : X → Y) record =>
      tensor (ket (0 : Fin w → Y)) fun m => A.state t (f ∘ ·) (m, record) := by
  induction t with
  | zero =>
    obtain ⟨-, blank⟩ := A.start_isState.nonempty
    obtain ⟨dummy, -⟩ := exists_query_add (A.query 0) (fun _ => Classical.arbitrary X) fun _ : Y => 0
    rw [zero_mul]
    exact ⟨tensor (ket 0) A.start ∘ Equiv.prodAssoc _ _ _,
      (normSq_comp_equiv _ _).trans ((isState_ket _).tensor A.start_isState), fun _ => dummy, fun _ => basisMap (·, blank),
      fun _ => isIsometry_basisMap (Prod.mk_left_injective blank), id, injective_id, fun _ _ _ => rfl⟩
  | succ t ih =>
    rw [Nat.succ_mul]
    refine (ih.round (A.query t) (A.step_isIsometry t)).comp (τ := fun r => (Fin.init r, r (Fin.last _)))
      (fun _ _ eq => funext (Fin.lastCases (Prod.mk.inj eq).2 (congrFun (Prod.mk.inj eq).1))) fun f record => ?_
    rw [mulVec_mulVec]
    rfl

/-- **`d` rounds of `w` queries are simulated by `d (2w + 2)` queries,** with room for `w` more values. -/
theorem exists_program {F Out : Type} [Fintype F] [Fintype Out] {d D : ℕ} {G : ((Fin w → X) → Fin w → Y) → Ket F}
    (state : QueryState d D G) (out : F → Out) :
    ∃ P : Program X Y Out, P.queries ≤ d * (2 * w + 2) ∧ Fintype.card P.Memory ≤ Fintype.card Y ^ w * D ∧
      ∀ f event, P.prob f event = outcomeProb (G (f ∘ ·)) fun e => event (out e) := by
  have := Classical.decEq F
  obtain ⟨e₀⟩ := (state.isState 0).nonempty
  obtain ⟨A, t, V, ht, space, hV, rfl⟩ := state
  obtain ⟨start, unit, query, step, isometry, write, injective, same⟩ := reaches_state A t
  let B : Computation X Y := ⟨(Fin w → Y) × A.Memory, A.Entry, start, unit, query, step, isometry⟩
  let Big := ((Fin w → Y) × A.Memory) × (Fin (t * (2 * w + 2) + 1) → A.Entry)
  have simulation : QueryState (E := Big) (d * (2 * w + 2)) (Fintype.card Y ^ w * D) (B.state (t * (2 * w + 2))) :=
    B.queryState (Nat.mul_le_mul_right _ ht) ((Fintype.card_prod _ _).trans_le (Nat.mul_le_mul (by simp) space))
  have embeds : Injective (β := Big) fun z : A.Memory × (Fin (t + 1) → A.Entry) => ((0, z.1), write z.2) := fun _ _ eq =>
    Prod.ext (congrArg (·.1.2) eq) (injective (congrArg (·.2) eq))
  have padded (f : X → Y) := eq_basisMap_mulVec embeds (A.isState_state t (f ∘ ·)) (simulation.isState f) fun z =>
    (same f z.2 (0, z.1)).trans (by simp)
  -- The final states of the two computations have the same inner products, so a unitary turns one into the other.
  have left := isIsometry_basisMap (Sum.inl_injective (α := F) (β := Big))
  have right := isIsometry_basisMap (Sum.inr_injective (α := F) (β := Big))
  obtain ⟨U, unitary, maps⟩ := exists_unitary_of_gram_eq (ι := F ⊕ Big)
    (φ := fun f => basisMap (ι := Big) Sum.inr *ᵥ B.state (t * (2 * w + 2)) f)
    (ψ := fun f => basisMap Sum.inl *ᵥ V *ᵥ A.state t (f ∘ ·)) (funext₂ fun f g => by
      simp only [Shared.Quantum.gram, padded, right.braket_mulVec, left.braket_mulVec, hV.braket_mulVec,
        (isIsometry_basisMap embeds).braket_mulVec])
  obtain ⟨P, queries, memory, prob⟩ := ((simulation.isometry right).isometry unitary).exists_program
    (Sum.elim out fun _ => out e₀)
  refine ⟨P, queries, memory, fun f event => ?_⟩
  rw [prob, maps]
  beta_reduce
  generalize V *ᵥ A.state t (f ∘ ·) = ψ
  classical
  simp [outcomeProb, Fintype.sum_sum_type, basisMap, mulVec, dotProduct]

end CollisionMemory.Parallel
