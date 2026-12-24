import CollisionMemory.Reaction.Matchings

/-!
# Finding collisions means reacting to them

The state on an input with a planted collision is the second difference plus three states on ordinary random inputs.
Those three know nothing of the collision. Expanding in this way at each of `k` pairs gives the proofs of
Theorems 3.3(a) and 7.2(a).
-/

noncomputable section
namespace CollisionMemory.Reaction
open Finset Shared.Quantum Function
variable {X Y E : Type} [Fintype Y]

open Classical in
/-- The density of a uniform input conditioned on a collision at each pair of a matching. -/
def density : List (X × X) → (X → Y) → ℝ
  | [], _ => 1
  | p :: π, f => (if f p.1 = f p.2 then (Fintype.card Y : ℝ) else 0) * density π f

theorem density_nonneg (π : List (X × X)) (f : X → Y) : 0 ≤ density π f := by
  induction π with
  | nil => exact zero_le_one
  | cons p π ih => exact mul_nonneg (by split_ifs <;> simp) ih

theorem density_of_collisions {π : List (X × X)} {f : X → Y} (h : ∀ p ∈ π, f p.1 = f p.2) :
    density π f = Fintype.card Y ^ π.length := by
  induction π with
  | nil => simp [density]
  | cons p π ih =>
    rw [List.forall_mem_cons] at h
    rw [density, ite_eq_left h.1, ih h.2, List.length_cons, pow_succ']

variable [DecidableEq X]

theorem density_update {j : X} {π : List (X × X)} (h : Avoids j π) (f : X → Y) (y : Y) :
    density π (update f j y) = density π f := by
  induction π with
  | nil => rfl
  | cons p π ih =>
    rw [Avoids, List.forall_mem_cons] at h
    rw [density, density, ih h.2, update_of_ne h.1.1, update_of_ne h.1.2]

variable [Fintype X] [Nonempty Y] [Fintype E] {A : ℝ}

/-- The mean of `|g|²` when collisions are planted at the pairs of `π`. -/
def planted (π : List (X × X)) (g : (X → Y) → ℂ) : ℝ := (unif (X → Y)).ex fun f => density π f * ‖g f‖ ^ 2

/-- The expansion at one pair. The weight `A` in the Cauchy–Schwarz inequality is free. -/
theorem planted_cons_le (pos : 0 < A) {p : X × X} {π : List (X × X)} (matching : IsMatching (p :: π)) (g : (X → Y) → ℂ) :
    planted (p :: π) g ≤ (A + 3) * (((unif Y).ex fun y => planted π (secondDifference p y g)) / A + 3 * planted π g) := by
  obtain ⟨ne, first, second, -⟩ := matching
  have real (d a b c : ℝ) : (d + a + b + c) ^ 2 ≤ (A + 3) * (d ^ 2 / A + a ^ 2 + b ^ 2 + c ^ 2) := by
    obtain ⟨u, rfl⟩ : ∃ u, d = A * u := ⟨d / A, by field_simp⟩
    rw [show (A * u) ^ 2 / A = A * u ^ 2 by field_simp]
    have : 0 ≤ A * ((u - a) ^ 2 + (u - b) ^ 2 + (u - c) ^ 2) + (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 := by positivity
    linarith
  have four (x a b c : ℂ) : ‖x‖ ^ 2 ≤ (A + 3) * (‖x - a - b + c‖ ^ 2 / A + ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (real _ _ _ _)
    conv_lhs => rw [show x = x - a - b + c + a + b - c by ring]
    exact norm_sub_le_of_le (norm_add_le_of_le (norm_add_le _ _) le_rfl) le_rfl
  have resample (j : X) := ex_resample j fun f => density π f * ‖g f‖ ^ 2
  have plant := ex_plant ne fun f => density π f * ‖g f‖ ^ 2
  have left := resample p.1
  have right := resample p.2
  simp only [density_update first, density_update second] at plant left right
  simp only [planted, density, mul_assoc]
  rw [← plant]
  calc _ ≤ (unif Y).ex fun y => (unif (X → Y)).ex fun f => (A + 3) * (density π f * ‖secondDifference p y g f‖ ^ 2 / A +
          density π f * ‖g (update f p.1 y)‖ ^ 2 + density π f * ‖g (update f p.2 y)‖ ^ 2 + density π f * ‖g f‖ ^ 2) := by
        refine Law.ex_mono _ fun y => Law.ex_mono _ fun f => (mul_le_mul_of_nonneg_left
          (four _ (g (update f p.1 y)) (g (update f p.2 y)) (g f)) (density_nonneg π f)).trans_eq ?_
        rw [secondDifference]
        ring
    _ = _ := by
        simp only [Law.ex_const_mul, Law.ex_add, Law.ex_div_const, left, right, Law.ex_const]
        ring

/-- The expansion at all the pairs. The mean over `μ` holds the values of the pairs that have been expanded already. -/
theorem planted_le (pos : 0 < A) {π : List (X × X)} (matching : IsMatching π) {Ω : Type} (μ : Law Ω)
    (g : Ω → (X → Y) → ℂ) (V : ℕ → ℝ)
    (reacts : ∀ π', π'.Sublist π → IsMatching π' → (μ.ex fun ω => reaction π' (g ω)) ≤ V π'.length) :
    (μ.ex fun ω => planted π (g ω)) ≤
      (A + 3) ^ π.length * ∑ b ∈ range (π.length + 1), π.length.choose b * (V b / A ^ b * 3 ^ (π.length - b)) := by
  induction π generalizing Ω V with
  | nil => simpa [planted, density, reaction] using reacts [] (List.Sublist.refl _) trivial
  | cons p π ih =>
    have without := ih matching.2.2.2 μ g V fun π' sub => reacts π' (sub.cons p)
    have including := ih matching.2.2.2 (μ.prod (unif Y)) (fun ω => secondDifference p ω.2 (g ω.1)) (fun b => V (b + 1))
      fun π' sub h => (Law.ex_prod _ _ _).trans_le (reacts (p :: π') (List.cons_sublist_cons.2 sub)
        ⟨matching.1, fun q hq => matching.2.1 q (sub.subset hq), fun q hq => matching.2.2.1 q (sub.subset hq), h⟩)
    rw [Law.ex_prod] at including
    refine (Law.ex_mono _ fun ω => planted_cons_le pos matching (g ω)).trans ?_
    simp only [Law.ex_const_mul, Law.ex_add, Law.ex_div_const]
    refine (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right including pos.le)
      (mul_le_mul_of_nonneg_left without (by norm_num))) (by positivity)).trans_eq ?_
    rw [List.length_cons, sum_choose_succ_mul (fun b a => V b / A ^ b * 3 ^ a)]
    simp only [mul_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun b mem => ?_
    rw [Nat.sub_add_comm (mem_range_succ_iff.1 mem)]
    ring

/-- **An algorithm that outputs `k` disjoint collisions reacts to them.** -/
theorem success_le (pos : 0 < A) {G : (X → Y) → Ket E} {k : ℕ} {V : ℕ → ℝ} (reacts : ∀ b ≤ k, ReactsAtMost G b (V b))
    (out : E → Finset (X × X)) :
    Fintype.card Y ^ k * (unif (X → Y)).ex (fun f => outcomeProb (G f) fun e => AreCollisions k f (out e)) ≤
      (A + 3) ^ k * ∑ b ∈ range (k + 1), k.choose b * (V b / A ^ b * 3 ^ (k - b)) := by
  choose! share nonneg total le using reacts
  calc _ ≤ ∑ e, (A + 3) ^ k * ∑ b ∈ range (k + 1), k.choose b * (share b e / A ^ b * 3 ^ (k - b)) := by
        simp only [outcomeProb]
        rw [Law.ex_sum, mul_sum]
        refine sum_le_sum fun e _ => ?_
        by_cases possible : ∃ f : X → Y, AreCollisions k f (out e)
        · obtain ⟨-, -, position, inj, mem⟩ := possible
          have bound := planted_le pos (isMatching_map inj (List.nodup_finRange k)) (Law.pure ()) (fun _ f => G f e)
            (share · e) fun π sub h => le _ (by simpa using sub.length_le) e π h rfl
          simp only [List.length_map, List.length_finRange, Law.ex_pure] at bound
          rw [← Law.ex_const_mul]
          refine le_trans (Law.ex_mono _ fun f => ?_) bound
          split_ifs with found
          · rw [density_of_collisions (List.forall_mem_map.2 fun a _ => (found.1 _ (mem a)).2)]
            simp
          · rw [mul_zero]
            exact mul_nonneg (density_nonneg _ _) (sq_nonneg _)
        · simp only [not_exists.1 possible, ite_false, Law.ex_const, mul_zero]
          refine mul_nonneg (by positivity) (sum_nonneg fun b mem => ?_)
          have := nonneg b (mem_range_succ_iff.1 mem) e
          positivity
    _ ≤ _ := by
        rw [← mul_sum, sum_comm]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun b mem => ?_) (by positivity)
        rw [← mul_sum, ← sum_mul, ← sum_div]
        have := total b (mem_range_succ_iff.1 mem)
        gcongr

/-- The same with one bound for all the orders. -/
theorem success_le_of_forall {G : (X → Y) → Ket E} {k : ℕ} {V : ℝ} (reacts : ∀ b ≤ k, ReactsAtMost G b V)
    (out : E → Finset (X × X)) :
    (unif (X → Y)).ex (fun f => outcomeProb (G f) fun e => AreCollisions k f (out e)) ≤
      16 ^ k * V / Fintype.card Y ^ k := by
  have : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  refine (le_div_iff₀' (by positivity)).2 ((success_le one_pos reacts out).trans_eq ?_)
  rw [show (16 : ℝ) = (1 + 3) * (1 + 3) by norm_num, mul_pow, mul_assoc]
  refine congrArg (_ * ·) ?_
  rw [add_pow, sum_mul]
  exact sum_congr rfl fun b _ => by rw [one_pow]; ring

/-- **One collision is found with probability at most `(3 + A)² / N`,** if the reaction to it is at most `A²`. -/
theorem collision_le (pos : 0 < A) {G : (X → Y) → Ket E} (unit : ∀ f, IsState (G f)) (reacts : ReactsAtMost G 1 (A ^ 2))
    (out : E → X × X) :
    (unif (X → Y)).ex (fun f => outcomeProb (G f) fun e => IsCollision f (out e)) ≤ (3 + A) ^ 2 / Fintype.card Y := by
  have N_pos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have bound := success_le pos (G := G) (k := 1) (V := fun b => (A ^ 2) ^ b) (fun b le => by
    interval_cases b
    · simpa using reactsAtMost_trivial (fun f => le_of_eq (unit f)) 0
    · simpa using reacts) fun e => {out e}
  rw [pow_one, ← le_div_iff₀' N_pos] at bound
  refine le_trans (Law.ex_mono _ fun f => outcomeProb_mono _ fun e found => ?_) (bound.trans_eq ?_)
  · refine ⟨by simpa using found, fun x => if x.2 then (out e).2 else (out e).1, ?_, by simp⟩
    rintro ⟨a, s⟩ ⟨b, t⟩
    cases s <;> cases t <;> simp [Subsingleton.elim a b, found.1, found.1.symm]
  · refine congrArg (· / _) ?_
    simp only [sum_range_succ, range_zero, sum_empty, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero,
      Nat.sub_self]
    field_simp
    ring

end CollisionMemory.Reaction
