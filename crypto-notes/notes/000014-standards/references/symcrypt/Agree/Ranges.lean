import Standards.Pseudocode
import Aeneas

/-! A loop over one of Aeneas's three kinds of range stops after a number of steps that it computes from the range.
That number suffices: the loop runs over all values of the library's `loop`, which has no such bound. -/
namespace Agree.Ranges
open Standards Aeneas

variable {m : Type → Type} [Monad m] {β : Type}

private theorem enough {c : Nat → Prop} [DecidablePred c] {s μ : Nat → Nat} {I : Nat → Prop}
    (h : ∀ i, I i → c i → I (s i) ∧ μ (s i) < μ i) (f : (i : Nat) → I i ∧ c i → β → m (ForInStep β))
    (run : Nat → β → (i : Nat) → I i → m β) (zero : ∀ b i hi, run 0 b i hi = pure b)
    (succ : ∀ n b i hi, run (n + 1) b i hi = if hc : c i then f i ⟨hi, hc⟩ b >>= fun
      | .done b => pure b | .yield b => run n b (s i) (h i hi hc).1 else pure b)
    (n b i hi) (hn : μ i ≤ n) :
    run n b i hi = forIn' (loop i c s μ I ⟨hi, h⟩) b fun a ha => f a (loop_cond ha) := by
  induction n generalizing b i with
  | zero =>
    have : ¬c i := fun hc => by have := (h i hi hc).2; omega
    rw [zero, List.forIn'_congr (by rw [loop, dite_eq_right this]) rfl fun _ _ _ => rfl, List.forIn'_nil]
  | succ n ih =>
    rw [succ]
    split
    next hc =>
      rw [List.forIn'_congr (by rw [loop, dite_eq_left hc]) rfl fun _ _ _ => rfl, List.forIn'_cons]
      refine bind_congr fun | .done _ => rfl | .yield b => ih _ _ _ (by have := (h i hi hc).2; omega)
    next hc => rw [List.forIn'_congr (by rw [loop, dite_eq_right hc]) rfl fun _ _ _ => rfl, List.forIn'_nil]

theorem adding_ends (r : SRRange) : let I i := r.start ≤ i ∧ (i - r.start) % r.step = 0
    I r.start ∧ ∀ i, I i → i < r.stop → I (i + r.step) ∧ r.stop - (i + r.step) < r.stop - i :=
  ⟨by simp, fun i ⟨h, h'⟩ _ => by
    have := r.step_pos
    exact ⟨⟨by omega, by rwa [Nat.add_comm, Nat.add_sub_assoc h, Nat.add_mod_left]⟩, by omega⟩⟩

theorem multiplying_ends (r : MulRange) : let I i := r.start ≤ i ∧ ∃ k, i = r.start * r.mul ^ k
    I r.start ∧ ∀ i, I i → i < r.stop → I (i * r.mul) ∧ r.stop - i * r.mul < r.stop - i :=
  ⟨⟨by simp, 0, by simp⟩, fun i ⟨h, k, e⟩ _ => by
    have : i < i * r.mul := (Nat.lt_mul_iff_one_lt_right (h.trans_lt' r.start_pos)).2 r.mul_pos
    exact ⟨⟨by omega, k + 1, by rw [e, Nat.mul_assoc, Nat.pow_succ]⟩, by omega⟩⟩

theorem dividing_ends (r : DivRange) : let I i := i ≤ r.start ∧ ∃ k, i = r.start / r.divisor ^ k
    I r.start ∧ ∀ i, I i → r.stop < i → I (i / r.divisor) ∧ i / r.divisor < i :=
  ⟨⟨by simp, 0, by simp⟩, fun i ⟨h, k, e⟩ _ => by
    have : i / r.divisor < i := Nat.div_lt_self (by omega) r.divisor_pos
    exact ⟨⟨by omega, k + 1, by rw [e, Nat.div_div_eq_div_mul, Nat.pow_succ]⟩, this⟩⟩

theorem adding (r : SRRange) (init : β) (f : (i : Nat) → i ∈ r → β → m (ForInStep β)) :
    forIn' r init f = forIn' (loop r.start (· < r.stop) (· + r.step) (r.stop - ·)
      (fun i => r.start ≤ i ∧ (i - r.start) % r.step = 0) (adding_ends r)) init
      fun i h => f i ⟨(loop_cond h).1.1, (loop_cond h).2, (loop_cond h).1.2⟩ :=
  enough (adding_ends r).2 (fun i h => f i ⟨h.1.1, h.2, h.1.2⟩) (fun n b i h => SRRange.forIn'.loop r f n b i h.2 h.1)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) _ _ _ (adding_ends r).1 (Nat.le_refl _)

theorem multiplying (r : MulRange) (init : β) (f : (i : Nat) → i ∈ r → β → m (ForInStep β)) :
    forIn' r init f = forIn' (loop r.start (· < r.stop) (· * r.mul) (r.stop - ·)
      (fun i => r.start ≤ i ∧ ∃ k, i = r.start * r.mul ^ k) (multiplying_ends r)) init
      fun i h => f i ⟨(loop_cond h).1.1, (loop_cond h).2, (loop_cond h).1.2⟩ :=
  enough (multiplying_ends r).2 (fun i h => f i ⟨h.1.1, h.2, h.1.2⟩) (fun n b i h => MulRange.forIn'.loop r f n b i h.2 h.1)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) _ _ _ (multiplying_ends r).1 (by omega)

theorem dividing (r : DivRange) (init : β) (f : (i : Nat) → i ∈ r → β → m (ForInStep β)) :
    forIn' r init f = forIn' (loop r.start (r.stop < ·) (· / r.divisor) (·)
      (fun i => i ≤ r.start ∧ ∃ k, i = r.start / r.divisor ^ k) (dividing_ends r)) init
      fun i h => f i ⟨(loop_cond h).2, (loop_cond h).1⟩ :=
  enough (dividing_ends r).2 (fun i h => f i ⟨h.2, h.1⟩) (fun n b i h => DivRange.forIn'.loop r f n b i h.2 h.1)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) _ _ _ (dividing_ends r).1 (Nat.le_succ _)

end Agree.Ranges
