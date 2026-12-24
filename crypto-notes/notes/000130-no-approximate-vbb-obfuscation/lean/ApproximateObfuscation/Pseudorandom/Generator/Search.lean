import ApproximateObfuscation.Pseudorandom.Generator.Selection

/-!
# A search that keeps one state for each class

A state is built in stages. Each stage adds a random sample and one bit of our choice. For each of polynomially many classes,
the search keeps the state that the test of this class likes best. It then does nearly as well as any rule for choosing the bit
from the sample, even a rule that cannot be computed.
-/

noncomputable section

namespace ApproximateObfuscation.Generator

open Complexity Cryptography

/-- If for each bit `b` the values `φ b w` hardly exceed `v b`, then choosing the bit from `w` gains little. -/
theorem ex_choice_le {W : Type} (ω : Law W) {φ : Bool → W → ℝ} {v : Bool → ℝ} {γ : ℝ}
    (h : ∀ b, (ω.ex fun w => max (φ b w - v b) 0) ≤ γ) (rule : W → Bool) :
    (ω.ex fun w => φ (rule w) w) ≤ (ω.ex fun w => v (rule w)) + 2 * γ := by
  have each (b : Bool) (w : W) : φ b w ≤ v b + (max (φ false w - v false) 0 + max (φ true w - v true) 0) := by
    have := le_max_left (φ b w - v b) 0
    cases b <;> linarith [le_max_right (φ false w - v false) 0, le_max_right (φ true w - v true) 0]
  have mean := ω.ex_mono fun w => each (rule w) w
  rw [Law.ex_add, Law.ex_add] at mean
  linarith [h false, h true]

/-- **The search.** The law `kept j c` is that of the state that is kept for the class `c` after `j` stages. Extend it by
any rule, and let the bit determine the next class. The state that is kept for this class is nearly as good. -/
theorem exists_search {α : Type} {e : α → Tree} {S C W : α → Type} [∀ a, Coded (S a)] [∀ a, Coded (W a)] [∀ a, Coded (C a)]
    [∀ a, Fintype (C a)] [∀ a, Nonempty (C a)] {t M : α → ℕ} {start : ∀ a, S a} {ω : ∀ a, Law (W a)}
    (extend : ∀ a, Fin (t a) → S a → W a × Bool → S a) (T : ∀ a, Fin (t a) → C a → S a → Law F2) (ht : PTime e t)
    (hM : PTime e M) (pos : ∀ a, 0 < M a) (hstart : PTime e start) (hω : PSample e ω) (hS : Bounded e S) (hC : Listed e C)
    (hextend : PTime (ext e fun a => Fin (t a) × S a × W a × Bool) fun p => extend p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hT : PSample (ext e fun a => Fin (t a) × C a × S a) fun p => T p.1 p.2.1 p.2.2.1 p.2.2.2) :
    ∃ kept : ∀ a, ℕ → C a → Law (S a), (PSample (ext e fun a => ℕ × C a) fun p => kept p.1 p.2.1 p.2.2) ∧
      ∀ a (j : Fin (t a)) (c : C a) (rule : W a → Bool) (next : Bool → C a),
        ((kept a j c).ex fun s => (ω a).ex fun w => value (T a j (next (rule w))) (extend a j s (w, rule w))) ≤
          ((ω a).ex fun w => (kept a (j + 1) (next (rule w))).ex (value (T a j (next (rule w))))) + 12 / M a := by
  -- In one stage, each class selects among the extensions of all the states that were kept before.
  obtain ⟨select, hselect, unbeaten⟩ := exists_selection (e := ext (ext e fun a => Fin (t a) × (C a → S a)) fun p => C p.1)
    (ι := fun p => C p.1.1 × Bool) (M := fun p => M p.1.1) (fun p => T p.1.1 p.1.2.1 p.2)
    (fun p i => (ω p.1.1).map fun w => extend p.1.1 p.1.2.1 (p.1.2.2 i.1) (w, i.2))
    (by ptime) (fun _ => pos _) (by ptime) (by ptime) (by ptime)
  obtain ⟨stage, hstage, marginal⟩ : ∃ stage : ∀ a, Fin (t a) → (C a → S a) → Law (C a → S a),
      (PSample (ext e fun a => Fin (t a) × (C a → S a)) fun p => stage p.1 p.2.1 p.2.2) ∧
        ∀ a j old c (φ : S a → ℝ), ((stage a j old).ex fun new => φ (new c)) = (select ⟨⟨a, j, old⟩, c⟩).ex φ :=
    ⟨fun a j old => Law.pi fun c => select ⟨⟨a, j, old⟩, c⟩,
      PSample.pi (f := fun p c => select ⟨p, c⟩) (by ptime) hselect, fun _ _ _ _ _ => Law.ex_pi_apply ..⟩
  refine ⟨fun a j c => (randomSteps (stage a) (fun _ => start a) j).map fun table => table c, by ptime,
    fun a j c rule next => ?_⟩
  simp only [randomSteps_succ, Law.ex_map, Law.ex_bind, marginal]
  rw [(ω a).ex_comm, ← (randomSteps (stage a) (fun _ => start a) j).ex_const (12 / M a), ← Law.ex_add]
  refine Law.ex_mono _ fun old => ?_
  exact (ex_choice_le (ω a) (φ := fun b w => value (T a j (next b)) (extend a j (old c) (w, b)))
    (v := fun b => (select ⟨⟨a, j, old⟩, next b⟩).ex (value (T a j (next b)))) (γ := 6 / M a)
    (fun b => unbeaten ⟨⟨a, j, old⟩, next b⟩ (c, b)) rule).trans_eq (by ring)

end ApproximateObfuscation.Generator
