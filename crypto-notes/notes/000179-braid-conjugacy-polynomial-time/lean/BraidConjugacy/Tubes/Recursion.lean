import Shared.Complexity.PolyTime

/-!
# Recursion in polynomial time

A recursive function takes polynomial time if it has polynomially many levels of polynomially many calls, and all the
arguments and results are short. We list the calls of each level, and fill in their results from the deepest level up.
-/

noncomputable section

namespace BraidConjugacy

open Complexity

variable {α β γ : Type} [Coded α] [Coded β] [Coded γ]

/-- A polynomial-time function takes short arguments to short results. -/
theorem smallIf_image {P : α → β → Prop} {g : β → γ} (h : SmallIf enc P) (hg : PolyTime g) :
    SmallIf enc fun a y => ∃ x, P a x ∧ g x = y := by
  obtain ⟨k, hk, le⟩ := h
  obtain ⟨b, hb, le'⟩ := PBound.uniform (m := fun _ x => (enc (g x)).size) (hg.onVar (enc : α → _)).size hk
  exact ⟨b, hb, fun a _ ⟨x, hx, e⟩ => e ▸ le' a x (le a x hx)⟩

theorem smallIf_mem {P : α → List β → Prop} (h : SmallIf enc P) : SmallIf enc fun a x => ∃ l, P a l ∧ x ∈ l :=
  h.imp fun _ h => ⟨h.1, fun a _ ⟨l, hl, mem⟩ => (size_enc_le_of_mem mem).trans (h.2 a l hl)⟩

theorem smallIf_sublist {P : α → List β → Prop} (h : SmallIf enc P) :
    SmallIf enc fun a (s : List β) => ∃ l, P a l ∧ s.Sublist l :=
  h.imp fun _ h => ⟨h.1, fun a _ ⟨l, hl, sub⟩ => (size_enc_le_of_sublist sub).trans (h.2 a l hl)⟩

/-- The call `b` is made, directly or not, in the course of the call `a`. -/
abbrev Calls (children : α → List α) : α → α → Prop := Relation.ReflTransGen fun a b => b ∈ children a

/-- Suppose that `combine` computes `f a` from any table that has the values of `f` at the children of `a`. A `depth`
that falls with each call bounds the number of levels, and a `weight` that is shared out among the children bounds the
number of calls on each level. -/
theorem polyTime_of_recursion {f : α → β} {children : α → List α} {combine : α → List (α × β) → β}
    (depth weight : α → ℕ)
    (eq : ∀ a (l : List α), (∀ b ∈ children a, b ∈ l) → f a = combine a (l.map fun b => (b, f b)))
    (deeper : ∀ a, ∀ b ∈ children a, depth b < depth a) (pos : ∀ a, 0 < weight a)
    (lighter : ∀ a, ((children a).map weight).sum ≤ weight a)
    (arguments : SmallIf enc (Calls children)) (results : SmallIf enc fun a y => ∃ b, Calls children a b ∧ f b = y)
    (hchildren : PolyTime children) (hcombine : PolyTime fun x : α × List (α × β) => combine x.1 x.2)
    (hdepth : PolyTime depth) (hweight : PolyTime weight) : PolyTime f := by
  obtain ⟨level, hlevel⟩ : ∃ level : α → ℕ → List α, level = fun a k => (·.flatMap children)^[k] [a] := ⟨_, rfl⟩
  have succ (a k) : level a (k + 1) = (level a k).flatMap children := by
    rw [hlevel]; exact Function.iterate_succ_apply' ..
  have calls (a k) : ∀ b ∈ level a k, Calls children a b ∧ depth b + k ≤ depth a := by
    induction k with
    | zero => simpa [hlevel] using .refl
    | succ k ih =>
      rw [succ]
      exact List.forall_mem_flatMap.2 fun b hb c hc =>
        ⟨(ih b hb).1.tail hc, by have := (ih b hb).2; have := deeper b c hc; omega⟩
  have few (a k) : (level a k).length ≤ weight a := by
    have total (l : List α) : ((l.flatMap children).map weight).sum ≤ (l.map weight).sum := by
      rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
      exact List.sum_le_sum fun b _ => lighter b
    rw [← List.length_map weight]
    refine (List.length_le_sum_of_one_le _ (List.forall_mem_map.2 fun b _ => pos b)).trans ?_
    induction k with
    | zero => simp [hlevel]
    | succ k ih => rw [succ]; exact (total _).trans ih
  have levels : PolyTime fun x : α × ℕ => level x.1 x.2 := by
    obtain ⟨b, hb, le⟩ := SmallIf.list hweight.ptime.pbound arguments
    subst hlevel
    exact PTime.polyTime <| .iterate_of_small (b := fun x => b x.1) (by polytime) (by polytime) (by polytime)
      (hb.pull Prod.fst (PTime.self (α := α × ℕ)).fst) fun x k _ => le x.1 _ ⟨few x.1 k, fun b h => (calls x.1 k b h).1⟩
  -- After `i` steps we have the table of the `i`-th level from the bottom. The bottom level is empty.
  have table : PolyTime fun a => (level a (depth a + 1 - (depth a + 1))).map fun b => (b, f b) := by
    obtain ⟨b, hb, le⟩ := SmallIf.list hweight.ptime.pbound (arguments.prod results)
    refine PTime.polyTime <| .recurrence_of_small (σ := fun a i => (level a (depth a + 1 - i)).map fun b => (b, f b))
      (f := fun a i table => (level a (depth a - i)).map fun b => (b, combine b table)) (n := fun a => depth a + 1)
      (fun a i lt => ?_) (by polytime) ((PTime.const []).congr fun a => ?_) (by polytime) hb fun a i _ => le a _ ?_
    · rw [Nat.add_sub_add_right, show depth a + 1 - i = depth a - i + 1 by omega, succ]
      exact List.map_congr_left fun b hb => by rw [← eq b _ fun c hc => List.mem_flatMap.2 ⟨b, hb, hc⟩]
    · exact List.map_eq_nil_iff.2 (List.eq_nil_iff_forall_not_mem.2 fun b h => by have := (calls _ _ b h).2; omega)
    · exact ⟨by simpa using few .., List.forall_mem_map.2 fun b h => ⟨(calls _ _ b h).1, b, (calls _ _ b h).1, rfl⟩⟩
  have : PTime enc fun a => some (a, f a) := table.ptime.head?.congr fun a => by simp [hlevel]
  exact (PTime.of_some this).snd.polyTime

end BraidConjugacy
