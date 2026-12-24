import Vrf.Vole.Sound.Proof.Calls
/-! # Counts of calls in the seed trees -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Gadget Shape
variable {Z Salt : Type} {V : Z → Type}

section LeanForm
variable {H : Type} {T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H)} (hT : ∀ n p s, Brief (T n p s) 1)
include hT
theorem brief_split (n skip x) : Brief (split T n skip x) (2 ^ (n + 1)) :=
  (Brief.all fun p => .ite (.pure _ 1) (hT n p _)).bind_le (fun _ => .pure _ 0) (by simp [ZMod.card])
theorem brief_growTree (a δ n) : Brief (growTree T a δ n) (2 ^ (n + 1)) := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih => exact ih.bind_le (fun _ => brief_split hT ..) (by omega)
theorem brief_revealTree (a δ n j) : Brief (revealTree T a δ n j) (2 ^ (n + 1)) := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih =>
    have := Nat.one_le_two_pow (n := n + 1)
    exact (ih _).bind_le (fun _ => (hT ..).bind fun _ => .pure _ 0) (by omega)
theorem brief_regrowTree (n hid sib) : Brief (regrowTree T n hid sib) (2 ^ (n + 1)) := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih => exact ((ih ..).bind fun _ => brief_split hT ..).bind_le (fun _ => .pure _ 0) (by omega)
end LeanForm

namespace Tr
variable {P ι Seed : Type} {X : P → Seed → Prog Z V (Seed × Seed)}
theorem nodes_lt_leaves (t : Tr P ι) : t.nodes.length < t.leaves.length := by
  induction t with
  | leaf x => simp [nodes, leaves]
  | node p l r a b => simp [nodes, leaves]; omega
theorem Formed.nodes_le [Fintype ι] {t : Tr P ι × Tr P ι} (h : Formed t) :
    t.1.nodes.length + t.2.nodes.length ≤ Fintype.card ι := by
  have := h.1.length_le_card; have := t.1.nodes_lt_leaves; have := t.2.nodes_lt_leaves
  simp at *; omega
variable (hX : ∀ p s, Brief (X p s) 1)
include hX
theorem brief_grow (t : Tr P ι) (s) : Brief (t.grow X s) t.nodes.length := by
  induction t generalizing s with
  | leaf x => exact .pure _ _
  | node p l r a b =>
    exact (hX ..).bind_le (fun _ => (a _).bind fun _ => (b _).bind fun _ => .pure _ 0) (by simp [nodes]; omega)
theorem brief_reveal (hid) (t : Tr P ι) (s) : Brief (t.reveal X hid s) t.nodes.length := by
  induction t generalizing s with
  | leaf x => exact .pure _ _
  | node p l r a b =>
    exact .ite (.pure _ _)
      ((hX ..).bind_le (fun _ => (a _).bind fun _ => (b _).bind fun _ => .pure _ 0) (by simp [nodes]; omega))
theorem brief_regrow (hid) (t : Tr P ι) (o) : Brief (t.regrow X hid o) t.nodes.length := by
  induction t generalizing o with
  | leaf x => exact .pure _ _
  | node p l r a b =>
    refine .ite ?_ ((a o).bind_le (b := r.nodes.length) (fun y => ?_) (by simp [nodes]))
    · cases o.head? with
      | none => exact .pure _ _
      | some s => exact (brief_grow hX _ s).map _
    · rcases y with _ | ⟨x, o⟩
      · exact .pure _ _
      · refine (b o).bind (b := 0) fun y => ?_
        rcases y with _ | ⟨x, o⟩ <;> exact .pure _ _
end Tr
end Vrf.Vole
