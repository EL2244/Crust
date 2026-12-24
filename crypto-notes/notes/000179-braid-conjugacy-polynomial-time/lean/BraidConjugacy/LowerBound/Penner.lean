import BraidConjugacy.Braids.Intervals

/-!
# Alternating braids stretch loops

In Penner's construction, each generator adds the weight of a curve to the weights of its two neighbours, and nothing
cancels. We see these weights by letting the loop around peg `i` act on the integers as a reflection. They are the
signed distances between consecutive mirrors, and a loop that translates by a long distance has to be long.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup hiding map_mul map_inv

/-- The word with the given indices, in which even generators are positive and odd ones negative. -/
def altWord (w : List ℕ) : Word := w.map fun i => (i, decide (i % 2 = 0))

/-- The alternating braid with the given indices. -/
def altBraid (w : List ℕ) : Braid := braid (altWord w)

/-- One crossing of an alternating braid. -/
def alt (i : ℕ) : Braid := if i % 2 = 0 then σ i else (σ i)⁻¹

variable {v w : List ℕ} {i k : ℕ} {a : ℕ → ℤ} {c y : F}

@[simp] theorem altBraid_nil : altBraid [] = 1 := by rfl

theorem altBraid_cons : altBraid (i :: w) = alt i * altBraid w := by
  simp only [altBraid, altWord, List.map_cons, braid_cons, alt, Bool.cond_decide]

theorem altBraid_append : altBraid (v ++ w) = altBraid v * altBraid w := by simp [altBraid, altWord]

namespace Penner

/-- The loop around peg `i` acts as the reflection `z ↦ a i - z`. -/
def reflect (a : ℕ → ℤ) : F →* Equiv.Perm ℤ :=
  lift fun i => ⟨(a i - ·), (a i - ·), fun _ => sub_sub_cancel _ _, fun _ => sub_sub_cancel _ _⟩

theorem reflect_of (z : ℤ) : reflect a (of i) z = a i - z := by rw [reflect, lift_apply_of]; rfl

theorem reflect_of_inv (z : ℤ) : (reflect a (of i))⁻¹ z = a i - z := by rw [reflect, lift_apply_of]; rfl

/-- Every loop acts as an isometry, and a short loop cannot move the origin far. -/
theorem reflect_bounds (small : ∀ i, (a i).natAbs ≤ 2) (x : F) :
    (reflect a x 0).natAbs ≤ 2 * x.norm ∧ ∀ z, (reflect a x z - reflect a x 0).natAbs = z.natAbs := by
  suffices ∀ w : Word, (reflect a (mk w) 0).natAbs ≤ 2 * w.length ∧
      ∀ z, (reflect a (mk w) z - reflect a (mk w) 0).natAbs = z.natAbs by
    have := this x.toWord
    rwa [mk_toWord] at this
  intro w
  induction w with
  | nil => simp [show (mk [] : F) = 1 from rfl]
  | cons l w ih =>
    have step (z : ℤ) : reflect a (mk (l :: w)) z = a l.1 - reflect a (mk w) z := by
      rw [show mk (l :: w) = mk [l] * mk w from rfl, map_mul, Equiv.Perm.mul_apply]
      obtain ⟨i, _ | _⟩ := l
      exacts [by rw [show mk [(i, false)] = (of i)⁻¹ from rfl, map_inv, reflect_of_inv], reflect_of _]
    simp only [step, List.length_cons]
    exact ⟨by have := small l.1; have := ih.1; omega, fun z => by have := ih.2 z; omega⟩

/-- The distance between two consecutive mirrors, with the signs `+, +, -, -, …`. -/
def weight (a : ℕ → ℤ) (i : ℕ) : ℤ := if i % 4 < 2 then a (i + 1) - a i else a i - a (i + 1)

/-- A crossing adds its weight to those of its two neighbours. -/
theorem exists_of_alt (a : ℕ → ℤ) (i : ℕ) : ∃ b, (∀ x, reflect a (alt i • x) = reflect b x) ∧
    ∀ j, weight b j = weight a j + if j = i + 1 ∨ j + 1 = i then weight a i else 0 := by
  obtain ⟨d, hd⟩ : ∃ d, d = if i % 2 = 0 then a i - a (i + 1) else a (i + 1) - a i := ⟨_, rfl⟩
  refine ⟨fun j => if j = i ∨ j = i + 1 then a j + d else a j, ?_, fun j => ?_⟩
  · refine DFunLike.congr_fun (ext_hom ((reflect a).comp (MulDistribMulAction.toMonoidHom F (alt i))) _ fun j =>
      Equiv.ext fun z => show reflect a (alt i • of j) z = _ from ?_)
    rw [reflect_of, alt]
    split <;> simp only [σ_smul_of, σ_inv_smul_of, apply_ite fun x => reflect a x z, map_mul, map_inv,
      Equiv.Perm.mul_apply, reflect_of, reflect_of_inv] <;> grind
  · simp only [weight]
    obtain rfl | rfl | rfl | far : j = i ∨ j = i + 1 ∨ j + 1 = i ∨ j + 1 < i ∨ i + 1 < j := by omega
    all_goals grind

/-- In a word no weight goes down, so each letter adds at least its initial weight to its neighbours. -/
theorem exists_of_altBraid (w : List ℕ) (ha : ∀ j, 0 ≤ weight a j) :
    ∃ b, (∀ x, reflect a (altBraid w • x) = reflect b x) ∧ (∀ j, weight a j ≤ weight b j) ∧
      ∀ i ∈ w, ∀ j, j = i + 1 ∨ j + 1 = i → weight a j + weight a i ≤ weight b j := by
  induction w generalizing a with
  | nil => exact ⟨a, by simp⟩
  | cons i w ih =>
    obtain ⟨a', acts, adds⟩ := exists_of_alt a i
    have up (j : ℕ) : weight a j ≤ weight a' j := by have := ha i; rw [adds]; split <;> omega
    obtain ⟨b, acts', up', adds'⟩ := ih fun j => (ha j).trans (up j)
    refine ⟨b, fun x => by rw [altBraid_cons, mul_smul, acts, acts'], fun j => (up j).trans (up' j),
      List.forall_mem_cons.2 ⟨fun j next => ?_,
        fun k hk j next => (add_le_add (up j) (up k)).trans (adds' k hk j next)⟩⟩
    simpa only [adds, ite_eq_left next] using up' j

end Penner

open Penner in
/-- **Each round of an alternating braid doubles the loop around the first two pegs**, and conjugation cannot undo
this. -/
theorem two_pow_le_norm (h₀ : 0 ∈ w) (h₁ : 1 ∈ w) (e : altBraid w ^ k • (of 0 * of 1 : F) = c * y * c⁻¹) :
    2 ^ k ≤ 2 * y.norm := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ j, a j = (min j 2 : ℕ) := ⟨_, fun _ => rfl⟩
  have rounds (k : ℕ) : ∃ b, (∀ x, reflect a (altBraid w ^ k • x) = reflect b x) ∧ (∀ j, 0 ≤ weight b j) ∧
      (2 ^ k : ℕ) ≤ weight b 0 ∧ (2 ^ k : ℕ) ≤ weight b 1 := by
    induction k with
    | zero => exact ⟨a, by simp, fun j => by simp only [weight, ha]; split <;> omega, by simp [weight, ha]⟩
    | succ k ih =>
      obtain ⟨b, acts, pos, large₀, large₁⟩ := ih
      obtain ⟨b', acts', up, adds⟩ := exists_of_altBraid w pos
      have := adds 0 h₀ 1 (.inl rfl)
      have := adds 1 h₁ 0 (.inr rfl)
      exact ⟨b', fun x => by rw [pow_succ, mul_smul, acts, acts'], fun j => (pos j).trans (up j), by omega⟩
  obtain ⟨b, acts, -, large, -⟩ := rounds k
  have bounds := reflect_bounds (a := a) fun j => by rw [ha]; omega
  -- The stirred loop translates by `weight b 0`, so its conjugate `y` moves the origin that far.
  have moved := congrArg (fun x => reflect a (x * c) 0) e
  simp only [inv_mul_cancel_right] at moved
  rw [map_mul, acts] at moved
  simp only [map_mul, Equiv.Perm.mul_apply, reflect_of] at moved
  have := (bounds y).1
  have := (bounds c).2 (reflect a y 0)
  have : weight b 0 = b 1 - b 0 := rfl
  generalize 2 ^ k = N at large ⊢
  omega

end BraidConjugacy
