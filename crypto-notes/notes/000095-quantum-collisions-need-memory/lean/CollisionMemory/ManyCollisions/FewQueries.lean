import CollisionMemory.Reaction.Finding
import CollisionMemory.Model.Outputs

/-!
# `k` collisions need more than `k / 2` queries

This is Step 1 in the proof of Theorem 7.2(b), and it does not use the space bound. A state of degree `T` does not react to
more than `T` collisions, so the others would have to be guessed. The paper gets `T > k`; half of that is enough.
-/

noncomputable section
namespace CollisionMemory.Reaction
open Finset Shared.Quantum Function
variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype E]

theorem reaction_add_le (π : List (X × X)) (g g' : (X → Y) → ℂ) :
    reaction π (fun f => g f + g' f) ≤ 2 * (reaction π g + reaction π g') := by
  induction π generalizing g g' with
  | nil =>
    simp only [reaction, ← Law.ex_add, ← Law.ex_const_mul]
    exact Law.ex_mono _ fun f => (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le
  | cons p π ih =>
    simp only [reaction, ← Law.ex_add, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun y => le_trans (le_of_eq (congrArg _ (funext fun f => ?_))) (ih _ _)
    simp only [secondDifference]
    ring

/-- A function that reads only the positions in `s` does not react if some pair has a position outside `s`. -/
theorem reaction_of_readsOnly {π : List (X × X)} {s : Finset X} {g : (X → Y) → ℂ}
    (reads : ReadsOnly (fun f : X → Y => f) s g) (unread : ∃ p ∈ π, p.1 ∉ s) : reaction π g = 0 := by
  have zero (π : List (X × X)) : reaction π (fun _ : X → Y => 0) = 0 := by
    induction π with
    | nil => simp [reaction, Law.ex_const]
    | cons p π ih =>
      have (y : Y) : secondDifference p y (fun _ => (0 : ℂ)) = fun _ => 0 := funext fun _ => by simp [secondDifference]
      simp only [reaction, this, ih, Law.ex_const]
  have both {f f' : X → Y} (h : ∀ x ∈ s, f x = f' x) (j : X) (y : Y) : ∀ x ∈ s, update f j y x = update f' j y x :=
    fun x mem => by by_cases eq : x = j <;> simp [eq, h x mem]
  induction π generalizing g with
  | nil => simp at unread
  | cons p π ih =>
    refine (Law.ex_congr _ fun y => ?_).trans (Law.ex_const _ 0)
    obtain ⟨q, mem, outside⟩ := unread
    rcases List.mem_cons.1 mem with rfl | mem
    · refine Eq.trans (congrArg _ (funext fun f => ?_)) (zero π)
      have same : ∀ x ∈ s, update f q.1 y x = f x := fun x mem => update_of_ne (fun eq : x = q.1 => outside (eq ▸ mem)) _ _
      rw [secondDifference, reads _ _ same, reads _ _ (both same q.2 y)]
      ring
    · refine ih (fun f f' same => ?_) ⟨q, mem, outside⟩
      rw [secondDifference, secondDifference, reads _ _ same, reads _ _ (both same p.1 y), reads _ _ (both same p.2 y),
        reads _ _ (both (both same p.1 y) p.2 y)]

theorem reaction_of_degreeIn {π : List (X × X)} (matching : IsMatching π) {d : ℕ} (long : d < π.length)
    {g : (X → Y) → ℂ} (degree : DegreeIn (fun f : X → Y => f) d g) : reaction π g = 0 := by
  have pigeonhole (π : List (X × X)) : IsMatching π → ∀ s : Finset X, (∀ p ∈ π, p.1 ∈ s) → π.length ≤ s.card := by
    induction π with
    | nil => simp
    | cons p π ih =>
      intro matching s within
      rw [List.forall_mem_cons] at within
      exact (ih matching.2.2.2 (s.erase p.1) fun q mem => mem_erase.2 ⟨(matching.2.1 q mem).1, within.2 q mem⟩).trans_lt
        (card_erase_lt_of_mem within.1)
  induction degree with
  | reads s small reads =>
    refine reaction_of_readsOnly reads ?_
    by_contra! within
    have := pigeonhole π matching s within
    omega
  | add _ _ ih ih' => exact le_antisymm ((reaction_add_le _ _ _).trans (by simp [ih, ih'])) (reaction_nonneg _ _)

/-- Planting a collision multiplies the density of the input by at most `N`. -/
theorem reaction_le_pow {π : List (X × X)} (matching : IsMatching π) (g : (X → Y) → ℂ) :
    reaction π g ≤ (16 * Fintype.card Y) ^ π.length * reaction [] g := by
  induction π generalizing g with
  | nil => simp
  | cons p π ih =>
    refine (Law.ex_mono _ fun y => ih matching.2.2.2 (secondDifference p y g)).trans ?_
    rw [Law.ex_const_mul, List.length_cons, pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Law.ex_mono _ fun y => Law.ex_mono _ (norm_secondDifference_sq_le p y g)).trans ?_)
      (by positivity)
    have plant := (ex_plant matching.1 fun f => ‖g f‖ ^ 2).trans_le
      (Law.ex_mono _ (ψ := fun f => Fintype.card Y * ‖g f‖ ^ 2) fun f =>
        mul_le_mul_of_nonneg_right (by split_ifs <;> simp) (sq_nonneg _))
    have one_le := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ Fintype.card Y by exact_mod_cast Fintype.card_pos)
      (reaction_nonneg [] g)
    simp only [Law.ex_const_mul, Law.ex_add, Law.ex_const, ex_resample _ fun f => ‖g f‖ ^ 2, reaction] at plant one_le ⊢
    linarith

/-- **With at most `k / 2` queries, `k` collisions are found with probability at most `(64 / √N) ^ k`.** -/
theorem success_le_of_few_queries {G : (X → Y) → Ket E} {T D k : ℕ} (state : QueryState T D G) (few : 2 * T ≤ k)
    (out : E → Finset (X × X)) :
    (unif (X → Y)).ex (fun f => outcomeProb (G f) fun e => AreCollisions k f (out e)) ≤ (64 / √(Fintype.card Y)) ^ k := by
  have one_le : 1 ≤ √(Fintype.card Y) := Real.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos)
  have square : (Fintype.card Y : ℝ) = √(Fintype.card Y) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  generalize √(Fintype.card Y : ℝ) = root at one_le square
  have pos : 0 < root := by linarith
  refine (success_le_of_forall (V := (4 * root) ^ k) (fun b _ => ?_) out).trans_eq ?_
  · have nonneg (e : E) : 0 ≤ (4 * root) ^ k * reaction [] fun f => G f e := mul_nonneg (by positivity) (reaction_nonneg _ _)
    refine ⟨_, nonneg, ?_, fun e π matching _ => ?_⟩
    · simp only [← mul_sum, reaction, ← Law.ex_sum]
      exact mul_le_of_le_one_right (by positivity) (Law.ex_le_const _ fun f => le_of_eq (state.isState f))
    · rcases lt_or_ge T π.length with long | short
      · exact (reaction_of_degreeIn matching long (state.degreeIn.apply e)).trans_le (nonneg e)
      · refine (reaction_le_pow matching _).trans (mul_le_mul_of_nonneg_right ?_ (reaction_nonneg _ _))
        rw [square, show 16 * root ^ 2 = (4 * root) ^ 2 by ring, ← pow_mul]
        exact pow_le_pow_right₀ (by linarith) (by omega)
  · rw [← mul_pow, ← div_pow, square]
    exact congrArg (· ^ k) (by field_simp; ring)

end CollisionMemory.Reaction
