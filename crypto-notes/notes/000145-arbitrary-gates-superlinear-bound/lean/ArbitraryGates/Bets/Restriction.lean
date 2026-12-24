import ArbitraryGates.Statements
import Superlinear.Gates.Numbers
import Shared.Complexity.Boolean.Basic
import Shared.Complexity.Boolean.DecisionTree
import Shared.Complexity.Circuit.Bool

/-! # The three models are closed under fixing inputs

In a *projection* (`IsProj`) every output bit is an input bit or a constant. Projections before and after a function
cost nothing in any of the models. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset ProofSystems Real Superlinear

/-! ## Strings and truth values -/

/-- The string with the given truth values. -/
def ofTruthValues (α : Type) [Strings α] (v : Idx α → Bool) : α := ofBits α fun i => F2.ofBool (v i)

@[simp] theorem ofTruthValues_truthValues {α : Type} [Strings α] (x : α) : ofTruthValues α (truthValues x) = x :=
  ext_bits fun i => (bit_ofBits _ i).trans (F2.ofBool_toBool (bit i x))

theorem isProj_ofTruthValues {α : Type} [Strings α] : IsProj (ofTruthValues α) := fun i =>
  .inl ⟨⟨i, ()⟩, funext fun v => (bit_ofBits (fun i => F2.ofBool (v i)) i).symm⟩

variable {α β γ δ : Type} [Bits α] [Bits β] [Bits γ] [Bits δ] {d k k' m r s s' : ℕ}

theorem isProj_truthValues : IsProj (truthValues : α → Idx α → Bool) := IsProj.pi fun i => (IsProj.id.bit i).toBool

/-- Each bit of a projection has a source, which is a bit of the input or a constant. -/
theorem exists_sources {p : γ → α} (h : IsProj p) :
    ∃ source : Idx α → Idx γ ⊕ Bool, ∀ x, truthValues (p x) = fun i => (source i).elim (truthValues x) id := by
  have each (i : Idx α) : ∃ w : Idx γ ⊕ Bool, ∀ x, truthValues (p x) i = w.elim (truthValues x) id := by
    rcases h i with ⟨j, same⟩ | ⟨c, same⟩
    · exact ⟨.inl j, fun x => congrArg F2.toBool (congrFun same x).symm⟩
    · exact ⟨.inr (F2.toBool c), fun x => congrArg F2.toBool (congrFun same x).symm⟩
  choose source eq using each
  exact ⟨source, fun x => funext fun i => eq i x⟩

variable {f : α → β} {g : γ → δ} {input : γ → α} {output : β → δ}

/-! ## Arbitrary gates -/

theorem HasWires.mono (h : HasWires f s) (le : s ≤ s') : HasWires f s' := h.imp fun _ h => ⟨h.1.trans le, h.2⟩

/-- No map needs more wires than this, since each output can read the whole input. -/
theorem hasWires_of_any {α : Type} [Strings α] (f : α → β) : HasWires f (len β * len α) := by
  obtain ⟨C, _, -, -, wires, -, eval⟩ := Circuit.exists_of_graph (ι := Idx α)
    (fun o : Idx β => ⟨len α, fun y => truthValues (f (ofTruthValues α fun i => y (place α i))) o⟩)
    (fun _ a => .inl ((place α).symm a)) (fun o : Idx β => .inr (.inr o)) (fun _ => 0) (by simp)
    (fun x => truthValues (f (ofTruthValues α x))) (by simp)
  exact ⟨C, by simp [wires, card_idx], fun x => by simp [eval]⟩

/-- Copies of a circuit, side by side, between two projections. -/
theorem HasWires.side_by_side (h : HasWires f s) {T : Type} [Fintype T] {input : T → γ → α} {output : (T → β) → δ}
    (before : ∀ t, IsProj (input t)) (after : IsProj output) (eq : ∀ x, output (fun t => f (input t x)) = g x) :
    HasWires g (Fintype.card T * s) := by
  obtain ⟨C, few, computes⟩ := h
  choose inputs reads using fun t => exists_sources (before t)
  obtain ⟨outputs, writes⟩ := exists_sources after
  -- The new gates are the pairs of a copy and an old gate. `copy t` says where each wire of the copy `t` comes from.
  let copy (t : T) : Source (Idx α) C.size → Idx γ ⊕ Bool ⊕ T × Fin C.size
    | .input i => (inputs t i).elim .inl fun b => .inr (.inl b)
    | .const b => .inr (.inl b)
    | .gate j => .inr (.inr (t, j))
  let value (x : Idx γ → Bool) (v : T × Fin C.size) : Bool := C.value (fun i => (inputs v.1 i).elim x id) v.2
  have same (x t w) : (copy t w).elim x (Sum.elim id (value x)) = C.wire (fun i => (inputs t i).elim x id) w := by
    rcases w with i | _ | _
    · cases h : inputs t i <;> simp [copy, h]
    all_goals rfl
  have acyclic (v : T × Fin C.size) (a u) (h : copy v.1 (C.arg v.2 a) = .inr (.inr u)) : u.2.val < v.2.val := by
    rcases source : C.arg v.2 a with i | _ | j <;> simp only [copy, source] at h
    · cases e : inputs v.1 i <;> simp [e] at h
    · simp at h
    · cases h
      exact C.acyclic _ _ _ source
  obtain ⟨D, _, -, -, wires, -, eval⟩ := Circuit.exists_of_graph (fun v : T × Fin C.size => C.gate v.2)
    (fun v a => copy v.1 (C.arg v.2 a))
    (fun o => (outputs o).elim (fun i : Σ _ : T, Idx β => copy i.1 (C.out i.2)) fun b => .inr (.inl b))
    (fun v => v.2.val) acyclic value fun x v => by simp only [same]; exact C.value_eq _ _
  refine ⟨D, ?_, fun x => funext fun o => ?_⟩
  · simpa [wires, Fintype.sum_prod_type, ← C.wires_eq_sum] using Nat.mul_le_mul_left (Fintype.card T) few
  · simp only [eval, ← eq, writes]
    rcases outputs o with ⟨t, i⟩ | b
    · exact (same _ _ _).trans (by rw [← reads, ← C.eval_eq, computes]; rfl)
    · rfl

theorem HasWires.restrict (h : HasWires f s) (before : IsProj input) (after : IsProj output)
    (eq : ∀ x, output (f (input x)) = g x) : HasWires g s :=
  (h.side_by_side (fun _ : Unit => before) (after.comp (IsProj.apply (δ := fun _ => β) ())) eq).mono (by simp)

/-! ## Common bits -/

/-- Each value of the common bits gives a map that is computed by shallow trees, and on every input one of these maps is
right. -/
theorem hasProbes_iff : HasProbes f r d ↔ ∃ trees : (Fin r → Bool) → (Idx α → Bool) → Idx β → Bool,
    (∀ y i, HasDecisionTree (fun x => trees y x i) d) ∧ ∀ x, ∃ y, trees y (truthValues x) = truthValues (f x) := by
  constructor
  · rintro ⟨common, tree, shallow, right⟩
    exact ⟨fun y x i => (tree y i).eval x, fun y i => ⟨_, shallow y i, rfl⟩, fun x => ⟨common x, funext (right x)⟩⟩
  · rintro ⟨trees, shallow, right⟩
    choose tree depth eval using shallow
    choose common right using right
    exact ⟨common, tree, depth, fun x i => by rw [eval, ← right]⟩

theorem HasProbes.mono {d' : ℕ} (h : HasProbes f r d) (le : d ≤ d') : HasProbes f r d' :=
  let ⟨common, tree, shallow, right⟩ := h
  ⟨common, tree, fun y i => (shallow y i).trans le, right⟩

theorem HasProbes.restrict (h : HasProbes f r d) (before : IsProj input) (after : IsProj output)
    (eq : ∀ x, output (f (input x)) = g x) : HasProbes g r d := by
  obtain ⟨trees, shallow, right⟩ := hasProbes_iff.1 h
  obtain ⟨inputs, reads⟩ := exists_sources before
  obtain ⟨outputs, writes⟩ := exists_sources after
  refine hasProbes_iff.2 ⟨fun y x o => (outputs o).elim (trees y fun i => (inputs i).elim x id) id, fun y o => ?_,
    fun x => (right (input x)).imp fun y right => by simp only [← eq, writes, ← right, reads]⟩
  dsimp only
  rcases outputs o with i | b
  · refine ((shallow y i).comp (e := 1) (G := fun x i => (inputs i).elim x id) fun i => ?_).mono (by omega)
    rcases inputs i with i | b
    exacts [.input i, .const b]
  · exact .const b

/-! ## CNFs -/

/-- A clause with a true constant is dropped, and so is a false constant in a clause. -/
theorem exists_substituted_cnf {ι κ : Type} (ψ : CNF ι) (narrow : ψ.WidthAtMost k) (source : ι → κ ⊕ Bool) :
    ∃ ψ' : CNF κ, ψ'.WidthAtMost k ∧ ∀ x, ψ'.Holds x ↔ ψ.Holds fun i => (source i).elim x id := by
  classical
  let rest (C : Clause ι) : Clause κ := C.filterMap fun l => (source l.1).elim (fun v => some (v, l.2)) fun _ => none
  have clause (C : Clause ι) (x : κ → Bool) :
      C.Holds (fun i => (source i).elim x id) ↔ (∃ l ∈ C, source l.1 = .inr l.2) ∨ (rest C).Holds x := by
    induction C with
    | nil => simp [rest, Clause.Holds]
    | cons l C ih =>
      simp only [Clause.Holds, rest, List.filterMap_cons, List.mem_cons, exists_eq_or_imp] at ih ⊢
      rw [ih]
      cases source l.1 <;> simp only [Sum.elim_inl, Sum.elim_inr, List.mem_cons, exists_eq_or_imp, reduceCtorEq,
        Sum.inr.injEq, id, false_or, or_assoc, or_left_comm]
  refine ⟨(ψ.filter fun C => ¬∃ l ∈ C, source l.1 = .inr l.2).map rest,
    List.forall_mem_map.2 fun C hC => (List.length_filterMap_le _ _).trans (narrow C (List.mem_filter.1 hC).1),
    fun x => ?_⟩
  simp only [CNF.Holds, List.forall_mem_map, List.mem_filter, decide_eq_true_eq, and_imp, clause, or_iff_not_imp_left]

variable {f : α → F2} {g : γ → F2}

theorem IsThresholdOfCNFs.mono (h : IsThresholdOfCNFs f k m) (le : k ≤ k') : IsThresholdOfCNFs f k' m :=
  let ⟨r, ψ, weight, θ, narrow, rest⟩ := h
  ⟨r, ψ, weight, θ, fun i C hC => (narrow i C hC).trans le, rest⟩

theorem IsThresholdOfCNFs.restrict (h : IsThresholdOfCNFs f k m) (before : IsProj input) (eq : ∀ x, f (input x) = g x) :
    IsThresholdOfCNFs g k m := by
  obtain ⟨r, ψ, weight, θ, narrow, light, right⟩ := h
  obtain ⟨inputs, reads⟩ := exists_sources before
  choose ψ' narrow' same using fun i => exists_substituted_cnf (ψ i) (narrow i) inputs
  refine ⟨r, ψ', weight, θ, narrow', light, fun x => ?_⟩
  rw [← eq, right, reads]
  exact iff_of_eq (congrArg _ (sum_congr rfl fun i _ => by rw [propext (same i _)]))

/-- A disjunction is a threshold function with weights 1. -/
theorem IsOrOfCNFs.threshold (h : IsOrOfCNFs f k m) : IsThresholdOfCNFs f k m := by
  classical
  obtain ⟨r, few, ψ, narrow, right⟩ := h
  refine ⟨r, ψ, fun _ => 1, 1, narrow, by simpa using few, fun x => ?_⟩
  rw [right, sum_boole, Nat.one_le_cast, Nat.succ_le_iff, card_pos, filter_nonempty_iff]
  simp

/-- Negating a threshold function negates its weights. -/
theorem IsThresholdOfCNFs.of_negation (h : IsThresholdOfCNFs (fun x => 1 + f x) k m) : IsThresholdOfCNFs f k m := by
  obtain ⟨r, ψ, weight, θ, narrow, light, right⟩ := h
  refine ⟨r, ψ, fun i => -weight i, 1 - θ, narrow, by simpa using light, fun x => ?_⟩
  rw [(by decide : ∀ b : F2, b = 1 ↔ ¬1 + b = 1), right, ← neg_le_neg_iff (b := θ), ← sum_neg_distrib]
  simp only [neg_ite, neg_zero]
  omega

variable {n : ℕ} {ε c : ℝ}

/-- So of the three claims about CNFs, it is enough to prove the one about threshold functions. -/
theorem NeedsManyCNFs.of_threshold (h : ∀ k m : ℕ, k ≤ c * logb 2 (logb 2 n) / logb 2 (logb 2 (logb 2 n)) →
    m ≤ (2 : ℝ) ^ (ε * n) → ¬IsThresholdOfCNFs f k m) : NeedsManyCNFs f n ε c := fun k m narrow light =>
  have none := h k m narrow light
  ⟨fun h => none h.threshold, fun h => none h.threshold.of_negation, none⟩

end ArbitraryGates
