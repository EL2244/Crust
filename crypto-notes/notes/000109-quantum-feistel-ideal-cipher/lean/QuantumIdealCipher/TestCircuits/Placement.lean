import QuantumIdealCipher.TestCircuits.Costs
import QuantumIdealCipher.TestCircuits.Operators

/-! # Running a circuit on some of the registers

A circuit can be placed among further registers, and controlled by them. Its operator is then tensored with the
identity, and in a symbolic execution the other words count as known outside. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker

/-- The control register `C'` consists of `C` and `R`, and the words `W'` consist of `W` and `O`. -/
structure Placement (C W R O C' W' : Type) where
  control : C × R ≃ C'
  word : W ⊕ O ≃ W'

variable {C W R O C' W' A V : Type} (p : Placement C W R O C' W')

namespace Placement

/-- A state of all the registers, from a state of the circuit's registers and a state of the others. -/
def join : (C × (W → A)) × (R × (O → A)) ≃ C' × (W' → A) where
  toFun s := (p.control (s.1.1, s.2.1), fun i => Sum.elim s.1.2 s.2.2 (p.word.symm i))
  invFun s :=
    (((p.control.symm s.1).1, fun i => s.2 (p.word (.inl i))), ((p.control.symm s.1).2, fun i => s.2 (p.word (.inr i))))
  left_inv s := by simp
  right_inv s := by
    refine Prod.ext (by simp) (funext fun i => ?_)
    obtain ⟨i | i, rfl⟩ := p.word.surjective i <;> simp

@[simp] theorem join_fst (s : (C × (W → A)) × (R × (O → A))) : (p.join s).1 = p.control (s.1.1, s.2.1) := rfl

@[simp] theorem join_snd_word (s : (C × (W → A)) × (R × (O → A))) (i : W ⊕ O) :
    (p.join s).2 (p.word i) = Sum.elim s.1.2 s.2.2 i := congrArg (Sum.elim _ _) (p.word.symm_apply_apply i)

/-- A form on the circuit's words, as a form on all the words. -/
def form (a : Form W) : Form W' := fun i => Sum.elim a 0 (p.word.symm i)

/-- Applies `π` to the circuit's control register if the rest of the control register satisfies a condition. -/
def perm (cond : R → Bool) (π : Equiv.Perm C) : Equiv.Perm C' :=
  p.control.permCongr (.prodCongrLeft fun r => if cond r then π else 1)

@[simp] theorem perm_control (cond : R → Bool) (π : Equiv.Perm C) (c : C) (r : R) :
    p.perm cond π (p.control (c, r)) = p.control (if cond r then π c else c, r) := by
  by_cases h : cond r <;> simp [perm, h]

variable [Fintype W] [DecidableEq W] [Fintype O] [Fintype W'] [DecidableEq W'] [AddCommGroup V] [Module F2 V]

omit [DecidableEq W] [DecidableEq W'] in
theorem combine_form (x : W' → V) (a : Form W) :
    combine x (p.form a) = combine (fun i => x (p.word (.inl i))) a := by
  rw [combine_eq_sum, ← p.word.sum_comp]
  simp [form, combine_eq_sum]

/-- The rows of `M`, and the identity on the other words. -/
def rows (M : (Matrix W W F2)ˣ) (i : W') : Form W' :=
  Sum.elim (fun j => p.form (M.val j)) (fun _ => .reg i) (p.word.symm i)

theorem combine_rows (M : (Matrix W W F2)ˣ) (x : W' → V) (i : W ⊕ O) :
    combine x (p.rows M (p.word i)) =
      Sum.elim (act M fun j => x (p.word (.inl j))) (fun j => x (p.word (.inr j))) i := by
  rcases i with i | i <;> simp [rows, combine_form, act]

/-- The matrix `M` on the circuit's words. -/
def matrix (M : (Matrix W W F2)ˣ) : (Matrix W' W' F2)ˣ :=
  matrixOf (p.rows M) <| by
    refine Function.LeftInverse.injective (g := fun x i => combine x (p.rows M⁻¹ i)) fun x => funext fun i => ?_
    obtain ⟨i | i, rfl⟩ := p.word.surjective i <;> simp only [combine_rows, Sum.elim_inl, Sum.elim_inr]
    exact congrFun (act_inv_act M _) i

end Placement

variable [Fintype W] [DecidableEq W] [Fintype O] [Fintype W'] [DecidableEq W'] [AddCommGroup V] [Module F2 V]
  (cond : R → Bool)

namespace Step

/-- The step, run on the registers that `p` selects if the rest of the control register satisfies `cond`. -/
def placeIf : Step C W → Step C' W'
  | .linear π M =>
    .linear (p.perm cond π) fun c => if cond (p.control.symm c).2 then p.matrix (M (p.control.symm c).1) else 1
  | .test kind tree stays =>
    .test kind
      (fun c =>
        if cond (p.control.symm c).2 then (tree (p.control.symm c).1).relabel p.form (p.perm fun _ => true)
        else .leaf 1)
      fun c o => by
        obtain ⟨⟨c, r⟩, rfl⟩ := p.control.surjective c
        by_cases h : cond r <;> simp [h, stays]

theorem next_placeIf (S : Step C W) (o : TestKind → Form W' → Prop) (c : C) (r : R) :
    (S.placeIf p cond).next o (p.control (c, r)) =
      p.control (if cond r then S.next (fun k a => o k (p.form a)) c else c, r) := by
  cases S <;> by_cases h : cond r <;> simp [placeIf, next, h]

theorem depth_placeIf (S : Step C W) (kind : TestKind) (c : C) (r : R) :
    (S.placeIf p cond).depth kind (p.control (c, r)) ≤ S.depth kind c := by
  cases S <;> by_cases h : cond r <;> simp [placeIf, depth, h]

theorem run_placeIf (S : Step C W) (s : C × (W → V)) (r : R × (O → V))
    {passes : TestKind → (W → V) → Form W → Prop} {passes' : TestKind → (W' → V) → Form W' → Prop}
    (h : ∀ k a, passes' k (p.join (s, r)).2 (p.form a) ↔ passes k s.2 a) :
    (S.placeIf p cond).run passes' (p.join (s, r)) = p.join (if cond r.1 then S.run passes s else s, r) := by
  simp only [run_eq]
  refine Prod.ext ?_ (funext fun i => ?_)
  · by_cases hr : cond r.1 <;> simp [next_placeIf, h, hr]
  · obtain ⟨i, rfl⟩ := p.word.surjective i
    cases S <;> by_cases hr : cond r.1 <;> simp [placeIf, matrix, hr, Placement.matrix, Placement.combine_rows]

end Step

namespace TestCircuit
variable (T : TestCircuit C W)

/-- The circuit, run on the registers that `p` selects if the rest of the control register satisfies `cond`. -/
def placeIf : TestCircuit C' W' := T.map (Step.placeIf p cond)

abbrev place : TestCircuit C' W' := T.placeIf p fun _ => true

theorem placeIf_cons (S : Step C W) : placeIf p cond (S :: T) = S.placeIf p cond :: T.placeIf p cond := rfl

/-! ## Symbolic execution -/

omit [DecidableEq W] [DecidableEq W'] in
/-- For a test of the circuit's words, the other words count as known outside. -/
theorem _root_.QuantumIdealCipher.Placement.passes_form (K : Submodule F2 V) (s : C × (W → V)) (r : R × (O → V))
    (kind : TestKind) (a : Form W) :
    Passes K kind (p.join (s, r)).2 (p.form a) ↔ Passes (K ⊔ .span F2 (Set.range r.2)) kind s.2 a := by
  cases kind
  · simp [Passes, p.combine_form]
  · refine exists_congr fun f => ?_
    have kills : (∀ v ∈ K ⊔ .span F2 (Set.range r.2), f v = 0) ↔ (∀ v ∈ K, f v = 0) ∧ ∀ i, f (r.2 i) = 0 :=
      (sup_le_iff (c := LinearMap.ker f)).trans (and_congr_right' (Submodule.span_le.trans Set.range_subset_iff))
    rw [kills, p.word.surjective.forall, Sum.forall]
    simp only [p.join_snd_word, Placement.form, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    tauto

theorem run_placeIf (K : Submodule F2 V) (s : C × (W → V)) (r : R × (O → V)) :
    (T.placeIf p cond).run K (p.join (s, r)) =
      p.join (if cond r.1 then T.run (K ⊔ .span F2 (Set.range r.2)) s else s, r) := by
  induction T generalizing s with
  | nil => simp [placeIf]
  | cons S T ih =>
    rw [placeIf_cons, run_cons, S.run_placeIf p cond s r (p.passes_form K s r), ih]
    split_ifs <;> rfl

theorem run_place (K : Submodule F2 V) (s : C × (W → V)) (r : R × (O → V)) :
    (T.place p).run K (p.join (s, r)) = p.join (T.run (K ⊔ .span F2 (Set.range r.2)) s, r) :=
  T.run_placeIf p _ K s r

/-! ## Costs -/

/-- The control values whose own part lies in `P` if the condition holds, and in `P₀` if not, and whose rest lies in
`B`. -/
abbrev _root_.QuantumIdealCipher.Placement.controls (P P₀ : Set C) (B : Set R) : Set C' :=
  {c | (p.control.symm c).1 ∈ (if cond (p.control.symm c).2 then P else P₀) ∧ (p.control.symm c).2 ∈ B}

theorem Costs.placeIf_controls {T : TestCircuit C W} {P Q : Set C} {a : TestKind → ℝ} (h : T.Costs P Q a) (P₀ : Set C)
    (B : Set R) : (T.placeIf p cond).Costs (p.controls cond P P₀ B) (p.controls cond Q P₀ B) a := by
  induction T generalizing P a with
  | nil =>
    refine ⟨fun c ⟨own, rest⟩ => ⟨?_, rest⟩, h.2⟩
    split_ifs at own ⊢
    · exact h.1 own
    · exact own
  | cons S T ih =>
    obtain ⟨M, d, sends, depth, later⟩ := h
    refine ⟨_, d, fun c start passes => ?_, fun c start kind => ?_, ih later⟩
    · obtain ⟨⟨c, r⟩, rfl⟩ := p.control.surjective c
      by_cases runs : cond r <;> simp [runs] at start
      · simp [Step.next_placeIf, runs, sends c start.1, start.2]
      · simp [Step.next_placeIf, runs, start]
    · obtain ⟨⟨c, r⟩, rfl⟩ := p.control.surjective c
      by_cases runs : cond r <;> simp [runs] at start
      · exact (S.depth_placeIf p cond kind c r).trans (depth c start.1 kind)
      · cases S <;> simp [Step.placeIf, Step.depth, runs]

theorem Costs.placeIf {T : TestCircuit C W} {P Q : Set C} {a : TestKind → ℝ} (h : T.Costs P Q a) (B : Set R) :
    (T.placeIf p cond).Costs {c | (p.control.symm c).1 ∈ P ∧ (p.control.symm c).2 ∈ B} (p.controls cond Q P B) a := by
  simpa only [Placement.controls, ite_self] using h.placeIf_controls p cond P B

theorem Costs.place {T : TestCircuit C W} {P Q : Set C} {a : TestKind → ℝ} (h : T.Costs P Q a) :
    (T.place p).Costs {c | (p.control.symm c).1 ∈ P} {c | (p.control.symm c).1 ∈ Q} a := by
  simpa [Placement.controls] using h.placeIf p (fun _ => true) .univ

/-- A placed circuit does not change the rest of the control register. -/
theorem preserves_placeIf (B : Set R) : (T.placeIf p cond).Preserves {c | (p.control.symm c).2 ∈ B} := by
  intro S' hS' c hc o
  obtain ⟨S, -, rfl⟩ := List.mem_map.1 hS'
  obtain ⟨⟨c, r⟩, rfl⟩ := p.control.surjective c
  simpa [Step.next_placeIf] using hc

theorem cost_placeIf [Fintype C] [Fintype C'] (kind : TestKind) : (T.placeIf p cond).cost kind ≤ T.cost kind := by
  induction T with
  | nil => exact le_rfl
  | cons S T ih =>
    refine add_le_add (Real.sqrt_le_sqrt (Nat.cast_le.2 (Finset.sup_le fun c _ => ?_))) ih
    obtain ⟨⟨c, r⟩, rfl⟩ := p.control.surjective c
    exact (S.depth_placeIf p cond kind c r).trans (Finset.le_sup (f := fun c => S.depth kind c) (Finset.mem_univ c))

end TestCircuit

end QuantumIdealCipher
