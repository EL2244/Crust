import SumOfPermutations.Programming.Steps

/-!
# The count of steps is honest

No program is free, so every branch and every pass through a loop is paid for by its test. Every query is a step. And
the numbers in a program stay short, so an operation on numbers cannot hide much work.
-/

namespace SumOfPermutations
open Metered
variable {X Y s t : Shape} {G K : Type}

/-- A property that the test and the body preserve holds after a loop. -/
private theorem countDown_invariant {α : Type} {test : α → Metered Bool} {body : α → Metered α} (I : α → Cost → Prop)
    (ht : ∀ a c, I a c → ∀ out ∈ ((test a).run c).support, I a out.2)
    (hb : ∀ a c, I a c → ∀ out ∈ ((body a).run c).support, I out.1 out.2) (n : ℕ) {a : α} {c : Cost} (start : I a c) :
    ∀ out ∈ ((countDown test body n a).run c).support, out.1.1 ≤ n ∧ I out.1.2 out.2 := by
  induction n generalizing a c with
  | zero => exact fun out mem => mem_support_pure.1 mem ▸ ⟨le_rfl, start⟩
  | succ n ih =>
    intro out mem
    obtain ⟨⟨_ | _, c'⟩, tested, mem⟩ := mem_support_bind.1 mem
    · exact mem_support_pure.1 mem ▸ ⟨le_rfl, ht a c start _ tested⟩
    · obtain ⟨mid, passed, mem⟩ := mem_support_bind.1 mem
      exact (ih (hb a c' (ht a c start _ tested) mid passed) out mem).imp_left Nat.le_succ_of_le

private theorem mem_support_operation [AddGroup G] [Fintype G] {F : X.Value G K → Y.Value G K} {o : Operation s t} {a c out} :
    out ∈ (((Program.operation o).run G K F a).run c).support ↔
      ∃ b ∈ (o.run G K a).support, (b, ⟨c.steps + 1, c.queries⟩) = out :=
  Law.mem_support_map

/-- Every program takes at least one step, and at least one step for each query. -/
theorem Program.run_spends [AddGroup G] [Fintype G] (p : Program X Y s t) (F : X.Value G K → Y.Value G K) (a : s.Value G K)
    (c : Cost) : ∀ out ∈ ((p.run G K F a).run c).support,
      c.steps < out.2.steps ∧ out.2.queries + c.steps ≤ c.queries + out.2.steps := by
  induction p generalizing c <;> intro out mem
  case operation o =>
    obtain ⟨b, -, rfl⟩ := mem_support_operation.1 mem
    dsimp only; omega
  case query =>
    obtain rfl := (mem_support_pure (a := F a) (c := ⟨c.steps + 1, c.queries + 1⟩)).1 mem
    dsimp only; omega
  case andThen first second | switch first second =>
    obtain ⟨mid, h, h'⟩ := mem_support_bind.1 mem
    have := first _ _ _ h
    first | have := second _ _ _ h' | have := second _ _ _ _ h'
    omega
  case both first second =>
    obtain ⟨mid, h, mem⟩ := mem_support_bind.1 mem
    obtain ⟨last, h', mem⟩ := mem_support_bind.1 mem
    obtain rfl := mem_support_pure.1 mem
    have := first _ _ _ h
    have := second _ _ _ h'
    dsimp only; omega
  case loop first second =>
    exact (countDown_invariant (fun _ c' => c.steps < c'.steps ∧ c'.queries + c.steps ≤ c.queries + c'.steps)
      (fun b c' _ out h => by have := first b c' out h; omega) (fun b c' _ out h => by have := second b c' out h; omega) a.1
      (a := a.2) (c := ⟨c.steps + 1, c.queries⟩) (by dsimp only; omega) out mem).2

/-- No number in the value exceeds `B`. -/
def Shape.Bounded (B : ℕ) : ∀ s : Shape, s.Value G K → Prop
  | .word .number, n => n ≤ B
  | .pair s t, a => s.Bounded B a.1 ∧ t.Bounded B a.2
  | .table _ t, entries => ∀ address, t.Bounded B (entries address)
  | _, _ => True

theorem Shape.Bounded.mono {B B' : ℕ} {a : s.Value G K} (h : s.Bounded B a) (le : B ≤ B') : s.Bounded B' a := by
  induction s with
  | word w => cases w; exacts [le_trans h le, trivial, trivial]
  | choice => trivial
  | pair s t first second => exact ⟨first h.1, second h.2⟩
  | table w t ih => exact fun address => ih (h address)

theorem Operation.bounded (o : Operation s t) : ∃ k : ℕ, ∀ (G K : Type) [AddGroup G] [Fintype G], ∀ B ≥ k * Fintype.card G,
    ∀ a : s.Value G K, s.Bounded B a → ∀ b ∈ (o.run G K a).support, t.Bounded (B + 1) b := by
  cases o
  case numeral x y z =>
    refine ⟨x + y + z, fun G K _ _ B large a _ b mem => ?_⟩
    obtain rfl := Finset.mem_singleton.1 (Law.support_pure _ ▸ mem)
    have := Nat.mul_le_mul_left y (Nat.log_le_self 2 (Fintype.card G))
    have := Nat.le_mul_of_pos_right z (Fintype.card_pos (α := G))
    rw [add_mul, add_mul] at large
    show x * Fintype.card G + y * Nat.log 2 (Fintype.card G) + z ≤ B + 1
    omega
  case randomNumber =>
    refine ⟨0, fun G K _ _ B _ a h b mem => ?_⟩
    obtain ⟨j, rfl⟩ := mem_support_law.1 mem
    exact j.2.le.trans (Nat.succ_le_succ h)
  case randomElement => exact ⟨0, by intros; trivial⟩
  all_goals
    refine ⟨0, fun G K _ _ B _ a h b mem => ?_⟩
    obtain rfl := Finset.mem_singleton.1 (Law.support_pure _ ▸ mem)
    have h' := h.mono B.le_succ
  case copy => exact h'
  case first => exact h'.1
  case second => exact h'.2
  case increment => exact Nat.succ_le_succ h
  case subtract => exact (Nat.sub_le _ _).trans h'.1
  case divide => exact (Nat.div_le_self _ _).trans h'.1
  case newTable => exact fun _ => h'
  case read => exact h'.1 _
  case write =>
    intro address
    classical
    rw [Function.update_apply]
    split_ifs
    exacts [h'.2.2, h'.1 _]
  all_goals trivial

/-- If the numbers in the argument and in the answers of `F` are at most `B = O(|G|)`, then after any number of steps,
no number exceeds `B` plus the number of steps. -/
theorem Program.bounded (p : Program X Y s t) : ∃ k : ℕ, ∀ (G K : Type) [AddGroup G] [Fintype G], ∀ B ≥ k * Fintype.card G,
    ∀ F : X.Value G K → Y.Value G K, (∀ x, Y.Bounded B (F x)) → ∀ a (c : Cost), s.Bounded (B + c.steps) a →
      ∀ out ∈ ((p.run G K F a).run c).support, t.Bounded (B + out.2.steps) out.1 := by
  have split {k k' N B : ℕ} (h : (k + k') * N ≤ B) : k * N ≤ B ∧ k' * N ≤ B := by rw [add_mul] at h; omega
  induction p with
  | operation o =>
    refine o.bounded.imp fun k h G K _ _ B large F _ a c small out mem => ?_
    obtain ⟨b, result, rfl⟩ := mem_support_operation.1 mem
    exact h G K _ (le_add_right large) a small b result
  | query =>
    refine ⟨0, fun G K _ _ B _ F answers a c _ out mem => ?_⟩
    obtain rfl := (mem_support_pure (a := F a) (c := ⟨c.steps + 1, c.queries + 1⟩)).1 mem
    exact (answers a).mono le_self_add
  | andThen p p' first second =>
    obtain ⟨⟨k, first⟩, k', second⟩ := And.intro first second
    refine ⟨k + k', fun G K _ _ B large F answers a c small out mem => ?_⟩
    obtain ⟨mid, h, h'⟩ := mem_support_bind.1 mem
    exact second G K B (split large).2 F answers _ _ (first G K B (split large).1 F answers a c small mid h) out h'
  | both p p' first second =>
    obtain ⟨⟨k, first⟩, k', second⟩ := And.intro first second
    refine ⟨k + k', fun G K _ _ B large F answers a c small out mem => ?_⟩
    obtain ⟨mid, h, mem⟩ := mem_support_bind.1 mem
    obtain ⟨last, h', mem⟩ := mem_support_bind.1 mem
    obtain rfl := mem_support_pure.1 mem
    exact ⟨(first G K B (split large).1 F answers a c small mid h).mono (Nat.add_le_add_left (p'.run_spends F a _ _ h').1.le B),
      second G K B (split large).2 F answers a _ (small.mono (Nat.add_le_add_left (p.run_spends F a _ _ h).1.le B)) last h'⟩
  | switch test branch _ each =>
    choose k each using each
    obtain ⟨most, le⟩ := (Set.finite_range k).bddAbove
    refine ⟨most, fun G K _ _ B large F answers a c small out mem => ?_⟩
    obtain ⟨mid, h, h'⟩ := mem_support_bind.1 mem
    exact each mid.1 G K B ((Nat.mul_le_mul_right _ (le ⟨_, rfl⟩)).trans large) F answers a _
      (small.mono (Nat.add_le_add_left (test.run_spends F a _ _ h).1.le B)) out h'
  | @loop s test body _ pass =>
    refine pass.imp fun k pass G K _ _ B large F answers a c small out mem => ?_
    obtain ⟨counter, rest⟩ := countDown_invariant (fun b c' => s.Bounded (B + c'.steps) b)
      (fun b c' small out h => small.mono (Nat.add_le_add_left (test.run_spends F b c' out h).1.le B))
      (pass G K B large F answers) a.1 (a := a.2) (c := ⟨c.steps + 1, c.queries⟩) (small.2.mono (Nat.le_succ _)) out mem
    exact ⟨(counter.trans small.1).trans (Nat.add_le_add_left ((loop test body).run_spends F a c out mem).1.le B), rest⟩

end SumOfPermutations
