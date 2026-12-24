import OneWayToHiding.Circuits.Layers
import OneWayToHiding.Circuits.Unpredictable

/-! # The forward–backward run (Definition 12.1)

The run tests her queries one at a time. For a layer this is the same as one test of the whole layer, so the run does not
depend on how the queries are grouped. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum Function
variable {a b : ℕ} {Q : Type}

theorem isUnitary_signFlip [Fintype Q] [DecidableEq Q] (t : Q) : IsUnitary (signFlip t) :=
  isUnitary_diagonal fun v => by split_ifs <;> simp

theorem conjTranspose_signFlip [Fintype Q] (t : Q) : (signFlip t)ᴴ = signFlip t := by
  rw [signFlip, diagonal_conjTranspose]
  congr 1; ext z; cases h : z t <;> simp [h]

/-- Her circuit, then the change of sign of the states that she accepts, then her circuit backwards. -/
def Attacker.thereAndBack (A : Attacker a b) : Circuit a b A.Qubit :=
  A.circuit ++ [.gate (gateOf (signFlip A.output))] ++ A.circuit.inv

theorem Attacker.queries_thereAndBack (A : Attacker a b) : A.thereAndBack.queries = 2 * A.circuit.queries := by
  simp [thereAndBack, Operation.queries, two_mul]

theorem Attacker.cost_thereAndBack (A : Attacker a b) (p : Prices) : A.thereAndBack.cost p = 2 * A.circuit.cost p + 1 := by
  simp [thereAndBack, Operation.cost]; omega

theorem Attacker.access_mem_thereAndBack (A : Attacker a b) (m : Access A.Qubit) (h : .access m ∈ A.thereAndBack) :
    .access m ∈ A.circuit := by simpa [thereAndBack] using h

/-- The operation is a query whose input lies in `S`. -/
def Operation.Crucial (S : Set (Bits a)) : Operation a b Q → (Q → Bool) → Prop
  | .query w => (input w · ∈ S)
  | _ => fun _ => False

variable [Fintype Q] [DecidableEq Q] (O side : Oracle a b) (S : Set (Bits a))

namespace Circuit

/-- What the measured run has done to the state if it has not stopped. -/
def watched : Circuit a b Q → Op (Q → Bool)
  | [] => 1
  | o :: C => watched C * (o.op O side * (1 - proj (o.Crucial S)))

/-- The probability P that the measured run stops. -/
def caught (C : Circuit a b Q) (ψ : Ket (Q → Bool)) : ℝ := normSq ψ - normSq (C.watched O side S *ᵥ ψ)

/-- The sum, over the queries of the run without measurements, of the probability that the input lies in `S`.
This bounds the paper's W. -/
def weight : Circuit a b Q → Ket (Q → Bool) → ℝ
  | [], _ => 0
  | o :: C, ψ => outcomeProb ψ (o.Crucial S) + weight C (o.op O side *ᵥ ψ)

end Circuit

theorem Operation.op_mul_proj (o : Operation a b Q) : o.op O side * proj (o.Crucial S) = proj (o.Crucial S) * o.op O side := by
  cases o with
  | query w => rw [op_query]; exact basisMap_mul_proj fun z => by simp [Crucial]
  | _ => simp [Crucial, proj]

omit [Fintype Q] [DecidableEq Q] in
theorem Operation.crucial_inv (o : Operation a b Q) : o.inv.Crucial S = o.Crucial S := by cases o <;> rfl

theorem normSq_one_sub_proj {ι : Type} [Fintype ι] [DecidableEq ι] (E : ι → Prop) (ψ : Ket ι) :
    normSq ((1 - proj E) *ᵥ ψ) = normSq ψ - outcomeProb ψ E := by
  rw [one_sub_proj, ← outcomeProb_eq_normSq]; exact eq_sub_of_add_eq' (outcomeProb_add_not ψ E)

theorem outcomeProb_of_commute {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → Prop} {U : Op ι} (hU : IsUnitary U)
    (h : U * proj E = proj E * U) (ψ : Ket ι) : outcomeProb (U *ᵥ ψ) E = outcomeProb ψ E := by
  rw [outcomeProb_eq_normSq, mulVec_mulVec, ← h, ← mulVec_mulVec, IsIsometry.normSq_mulVec hU, outcomeProb_eq_normSq]

namespace Circuit
variable (C C' : Circuit a b Q) (ψ : Ket (Q → Bool))

theorem watched_append : watched O side S (C ++ C') = C'.watched O side S * C.watched O side S := by
  induction C with
  | nil => simp [watched]
  | cons o C ih => simp only [List.cons_append, watched, ih, Matrix.mul_assoc]

theorem watched_inv : C.inv.watched O side S = (C.watched O side S)ᴴ := by
  induction C with
  | nil => simp [watched]
  | cons o C ih =>
    have comm : o.op O side * (1 - proj (o.Crucial S)) = (1 - proj (o.Crucial S)) * o.op O side := by
      simp only [mul_sub, sub_mul, o.op_mul_proj, mul_one, one_mul]
    simp only [inv_cons, watched_append, watched, ih, comm, Operation.op_inv, Operation.crucial_inv, one_mul, conjTranspose_mul,
      conjTranspose_sub, conjTranspose_one, conjTranspose_proj]

theorem watched_of_no_queries {C : Circuit a b Q} (h : C.queries = 0) : C.watched O side S = C.op O side := by
  induction C with
  | nil => rfl
  | cons o C ih => cases o <;> simp_all [watched, op_cons, Operation.Crucial, Operation.queries, proj]

@[simp] theorem caught_nil : caught O side S [] ψ = 0 := by simp [caught, watched]

theorem caught_cons (o : Operation a b Q) : caught O side S (o :: C) ψ =
    outcomeProb ψ (o.Crucial S) + C.caught O side S (o.op O side *ᵥ (1 - proj (o.Crucial S)) *ᵥ ψ) := by
  simp only [caught, watched, ← mulVec_mulVec, IsIsometry.normSq_mulVec (o.isUnitary_op O side), normSq_one_sub_proj]
  ring

theorem caught_append :
    caught O side S (C ++ C') ψ = C.caught O side S ψ + C'.caught O side S (C.watched O side S *ᵥ ψ) := by
  simp only [caught, watched_append, ← mulVec_mulVec]; ring

theorem caught_nonneg : 0 ≤ C.caught O side S ψ := by
  induction C generalizing ψ with
  | nil => simp
  | cons o C ih => rw [caught_cons]; exact add_nonneg (outcomeProb_nonneg ..) (ih _)

theorem weight_append : weight O side S (C ++ C') ψ = C.weight O side S ψ + C'.weight O side S (C.op O side *ᵥ ψ) := by
  induction C generalizing ψ with
  | nil => simp [weight]
  | cons o C ih => simp only [List.cons_append, weight, ih, op_cons, ← mulVec_mulVec, add_assoc]

theorem weight_nonneg : 0 ≤ C.weight O side S ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons o C ih => exact add_nonneg (outcomeProb_nonneg ..) (ih _)

theorem weight_inv : C.inv.weight O side S (C.op O side *ᵥ ψ) = C.weight O side S ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons o C ih =>
    rw [inv_cons, weight_append, op_cons, ← mulVec_mulVec, ih, op_inv, mulVec_mulVec _ _ (op O side C),
      IsIsometry.conjTranspose_mul (isUnitary_op O side C), one_mulVec]
    simp only [weight, Operation.crucial_inv, outcomeProb_of_commute (o.isUnitary_op O side) (o.op_mul_proj O side S)]
    ring

/-- **Lemma 12.7:** P ≤ 4W. The distance between the runs with and without measurements pays for the difference. -/
theorem caught_le_weight : C.caught O side S ψ ≤ 4 * C.weight O side S ψ := by
  suffices h : ∀ ψ', C.caught O side S ψ' ≤ 4 * C.weight O side S ψ + 2 * normSq (ψ - ψ') by simpa using h ψ
  induction C generalizing ψ with
  | nil => exact fun ψ' => by simpa [weight] using normSq_nonneg _
  | cons o C ih =>
    intro ψ'
    have next := ih (o.op O side *ᵥ ψ) (o.op O side *ᵥ (1 - proj (o.Crucial S)) *ᵥ ψ')
    rw [← mulVec_sub, IsIsometry.normSq_mulVec (o.isUnitary_op O side)] at next
    have step : outcomeProb ψ' (o.Crucial S) + 2 * normSq (ψ - (1 - proj (o.Crucial S)) *ᵥ ψ') ≤
        4 * outcomeProb ψ (o.Crucial S) + 2 * normSq (ψ - ψ') := by
      classical
      simp only [outcomeProb, normSq, Finset.mul_sum, ← Finset.sum_add_distrib, one_sub_proj, Pi.sub_apply, proj_mulVec]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases h : o.Crucial S z <;> simp [h]
      have := norm_sub_le (ψ z) (ψ z - ψ' z)
      rw [sub_sub_cancel] at this
      linarith [pow_le_pow_left₀ (norm_nonneg _) this 2, sq_nonneg (‖ψ z‖ - ‖ψ z - ψ' z‖)]
    rw [caught_cons, weight]; linarith

end Circuit

theorem Attacker.watched_turn (A : Attacker a b) :
    Circuit.watched O side S [.gate (gateOf (signFlip A.output))] = signFlip A.output := by
  rw [Circuit.watched_of_no_queries _ _ _ rfl]; exact (one_mul _).trans (isGate_signFlip _).op_gateOf

theorem Attacker.caught_thereAndBack (A : Attacker a b) (ψ : Ket (A.Qubit → Bool)) : A.thereAndBack.caught O side S ψ =
    A.circuit.caught O side S ψ + A.circuit.inv.caught O side S (signFlip A.output *ᵥ A.circuit.watched O side S *ᵥ ψ) := by
  simp only [thereAndBack, Circuit.caught, Circuit.watched_append, watched_turn, ← mulVec_mulVec,
    IsIsometry.normSq_mulVec (isUnitary_signFlip _)]
  ring

/-! ## A layer as a whole -/

omit [Fintype Q] [DecidableEq Q] in
theorem crucial_cons (v : Fin a ⊕ Fin b ↪ Q) (L : List (Fin a ⊕ Fin b ↪ Q)) :
    Crucial S (v :: L) = fun z => input v z ∈ S ∨ Crucial S L z := by ext z; simp [Crucial]

theorem query_mul_proj_crucial {v : Fin a ⊕ Fin b ↪ Q} {L : List (Fin a ⊕ Fin b ↪ Q)} (h : ∀ w ∈ L, ∀ i j, v i ≠ w j) :
    (Operation.query v).op O side * proj (Crucial S L) = proj (Crucial S L) * (Operation.query v).op O side := by
  rw [Operation.op_query]
  exact basisMap_mul_proj fun z => exists_congr fun w => and_congr_right fun hw => by rw [input_answer_of_disjoint (h w hw)]

theorem IsLayer.watched {L : List (Fin a ⊕ Fin b ↪ Q)} (hL : IsLayer L) :
    Circuit.watched O side S (L.map .query) = Circuit.op O side (L.map .query) * (1 - proj (Crucial S L)) := by
  induction hL with
  | nil => simp [Circuit.watched, Crucial, proj]
  | @cons v L head _ ih =>
    have both : 1 - proj (Crucial S (v :: L)) = (1 - proj (Crucial S L)) * (1 - proj ((Operation.query v).Crucial S)) := by
      simp only [one_sub_proj, proj_mul_proj, crucial_cons, Operation.Crucial, not_or, and_comm]
    have comm : (1 - proj (Crucial S L)) * (Operation.query v).op O side =
        (Operation.query v).op O side * (1 - proj (Crucial S L)) := by
      simp only [mul_sub, sub_mul, query_mul_proj_crucial O side S head, mul_one, one_mul]
    rw [List.map_cons, Circuit.watched, ih, Circuit.op_cons, both, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - _), comm]
    simp only [Matrix.mul_assoc]

theorem IsLayer.le_weight {L : List (Fin a ⊕ Fin b ↪ Q)} (hL : IsLayer L) (ψ : Ket (Q → Bool)) :
    outcomeProb ψ (Crucial S L) ≤ Circuit.weight O side S (L.map .query) ψ := by
  induction hL generalizing ψ with
  | nil => simp [Circuit.weight, Crucial, outcomeProb]
  | @cons v L head _ ih =>
    rw [crucial_cons]
    refine (outcomeProb_or_le ..).trans (add_le_add le_rfl (le_trans ?_ (ih _)))
    rw [outcomeProb_of_commute (Operation.isUnitary_op O side _) (query_mul_proj_crucial O side S head)]

/-! ## An unpredictable set has little weight -/

theorem Unpredictable.weight_le {A : Attacker a b} {μ : Law (Setting A)} {p : ℝ} (h : Unpredictable μ p)
    (C : Circuit a b A.Qubit) : (μ.ex fun s => C.weight s.O s.side s.S s.start) ≤ C.queries * p := by
  induction C using List.reverseRecOn with
  | nil => simp [Circuit.weight]
  | append_singleton C o ih =>
    simp only [Circuit.weight_append, Law.ex_add, Circuit.queries_append, Nat.cast_add, add_mul]
    refine add_le_add ih ?_
    cases o with
    | query w =>
      have unit (s : Setting A) : normSq (Circuit.op s.O s.side C *ᵥ s.start) = 1 :=
        IsIsometry.isState_mulVec (Circuit.isUnitary_op ..) s.start_isState
      simpa [unit, Circuit.weight, Operation.Crucial, Operation.queries] using
        h.outcomeProb_le (fun ψ O side => Circuit.op O side C *ᵥ ψ) (input w)
    | _ => simp [Circuit.weight, Operation.Crucial, Operation.queries]

/-- **Corollary 12.8,** first half. -/
theorem Unpredictable.caught_le {A : Attacker a b} {μ : Law (Setting A)} {p : ℝ} (h : Unpredictable μ p) :
    (μ.ex fun s => A.thereAndBack.caught s.O s.side s.S s.start) ≤ 8 * A.circuit.queries * p :=
  calc _ ≤ μ.ex fun s => 4 * A.thereAndBack.weight s.O s.side s.S s.start := μ.ex_mono fun s => Circuit.caught_le_weight ..
    _ ≤ 4 * (A.thereAndBack.queries * p) := by rw [Law.ex_const_mul]; linarith [h.weight_le A.thereAndBack]
    _ = 8 * A.circuit.queries * p := by rw [A.queries_thereAndBack]; push_cast; ring

end OneWayToHiding
