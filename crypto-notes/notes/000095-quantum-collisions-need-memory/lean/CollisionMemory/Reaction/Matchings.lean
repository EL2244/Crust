import CollisionMemory.Definitions
import Shared.Probability.Basic
import Shared.Quantum.Vectors

/-!
# The reaction to planted collisions (Definition 6.16)

A state reacts to a collision through a second difference, and to several disjoint collisions through a product of such
differences. The paper sums the reactions over all matchings. Each basis vector of the final state carries only one output,
so it is enough here to bound the reaction of each amplitude to a single matching, which may depend on the basis vector.
-/

noncomputable section
namespace CollisionMemory.Reaction
open Finset Shared.Quantum Function
variable {X Y E : Type}

/-- The position `j` is in none of the pairs. -/
def Avoids (j : X) (π : List (X × X)) : Prop := ∀ p ∈ π, p.1 ≠ j ∧ p.2 ≠ j

/-- A list of disjoint pairs of distinct positions. -/
def IsMatching : List (X × X) → Prop
  | [] => True
  | p :: π => p.1 ≠ p.2 ∧ Avoids p.1 π ∧ Avoids p.2 π ∧ IsMatching π

theorem isMatching_map {ι : Type} {position : ι × Bool → X} (inj : position.Injective) {l : List ι} (nodup : l.Nodup) :
    IsMatching (l.map fun a => (position (a, false), position (a, true))) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.nodup_cons] at nodup
    have avoids (side : Bool) : Avoids (position (a, side)) (l.map fun a => (position (a, false), position (a, true))) := by
      intro p hp
      obtain ⟨b, mem, rfl⟩ := List.mem_map.1 hp
      constructor <;> exact fun eq => nodup.1 ((Prod.mk.inj (inj eq)).1 ▸ mem)
    exact ⟨fun eq => by simpa using inj eq, avoids false, avoids true, ih nodup.2⟩

variable [DecidableEq X]

/-- The paper's `δ_{i,j,y}`. Of its four inputs, only the first has been given a collision. -/
def secondDifference {V : Type} [AddCommGroup V] (p : X × X) (y : Y) (g : (X → Y) → V) (f : X → Y) : V :=
  g (update (update f p.1 y) p.2 y) - g (update f p.1 y) - g (update f p.2 y) + g f

variable [Fintype X] [Fintype Y] [Nonempty Y] [Fintype E]

/-- The mean of `|δ_π g|²`, over a uniform input and independent uniform values for the pairs. -/
def reaction : List (X × X) → ((X → Y) → ℂ) → ℝ
  | [], g => (unif (X → Y)).ex fun f => ‖g f‖ ^ 2
  | p :: π, g => (unif Y).ex fun y => reaction π (secondDifference p y g)

theorem reaction_nonneg (π : List (X × X)) (g : (X → Y) → ℂ) : 0 ≤ reaction π g := by
  induction π generalizing g with
  | nil => exact Law.ex_nonneg _ _ fun _ => sq_nonneg _
  | cons p π ih => exact Law.ex_nonneg _ _ fun _ => ih _

/-- The amplitudes of `G` react to `k` collisions by at most `V` in total. -/
def ReactsAtMost (G : (X → Y) → Ket E) (k : ℕ) (V : ℝ) : Prop :=
  ∃ share : E → ℝ, (∀ e, 0 ≤ share e) ∧ ∑ e, share e ≤ V ∧
    ∀ e π, IsMatching π → π.length = k → reaction π (fun f => G f e) ≤ share e

theorem ReactsAtMost.mono {G : (X → Y) → Ket E} {k : ℕ} {V V' : ℝ} (h : ReactsAtMost G k V) (le : V ≤ V') :
    ReactsAtMost G k V' :=
  let ⟨share, nonneg, total, bound⟩ := h
  ⟨share, nonneg, total.trans le, bound⟩

/-- Writing a uniform value at one position leaves the input uniform. -/
theorem ex_resample (j : X) (φ : (X → Y) → ℝ) :
    (unif Y).ex (fun y => (unif (X → Y)).ex fun f => φ (update f j y)) = (unif (X → Y)).ex φ := by
  rw [Law.ex_comm, unif_fun]
  exact (Law.ex_pi_update (fun _ : X => unif Y) j φ).symm

open Classical in
/-- Writing it at two positions conditions the input on a collision. -/
theorem ex_plant {i j : X} (ne : i ≠ j) (φ : (X → Y) → ℝ) :
    (unif Y).ex (fun y => (unif (X → Y)).ex fun f => φ (update (update f i y) j y)) =
      (unif (X → Y)).ex fun f => (if f i = f j then (Fintype.card Y : ℝ) else 0) * φ f := by
  have first := ex_resample i fun f => φ (update f j (f i))
  simp only [update_self] at first
  rw [first, ← ex_resample j fun f => (if f i = f j then (Fintype.card Y : ℝ) else 0) * φ f, Law.ex_comm]
  refine Law.ex_congr _ fun f => ?_
  simp [ex_unif, update_of_ne ne]

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem norm_secondDifference_sq_le (p : X × X) (y : Y) (g : (X → Y) → ℂ) (f : X → Y) :
    ‖secondDifference p y g f‖ ^ 2 ≤ 4 * (‖g (update (update f p.1 y) p.2 y)‖ ^ 2 + ‖g (update f p.1 y)‖ ^ 2 +
      ‖g (update f p.2 y)‖ ^ 2 + ‖g f‖ ^ 2) := by
  have real (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    linarith [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg (a + b - c - d)]
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (norm_add_le_of_le (norm_sub_le_of_le (norm_sub_le _ _) le_rfl) le_rfl) 2).trans (real _ _ _ _)

/-- The trivial bound: there are `M²` pairs, and each multiplies the squared norm by at most 16. -/
theorem reactsAtMost_trivial {G : (X → Y) → Ket E} {C : ℝ} (bound : ∀ f, normSq (G f) ≤ C) (k : ℕ) :
    ReactsAtMost G k ((16 * Fintype.card X ^ 2) ^ k * C) := by
  induction k generalizing G C with
  | zero =>
    refine ⟨fun e => reaction [] fun f => G f e, fun _ => reaction_nonneg _ _, ?_, fun e π _ nil => ?_⟩
    · simp only [reaction, ← Law.ex_sum, pow_zero, one_mul]
      exact Law.ex_le_const _ bound
    · rw [List.length_eq_zero_iff.1 nil]
  | succ k ih =>
    have smaller (p : X × X) (y : Y) := ih (G := fun f e => secondDifference p y (fun f => G f e) f) (C := 16 * C) fun f => by
      refine (sum_le_sum fun e _ => norm_secondDifference_sq_le p y (fun f => G f e) f).trans ?_
      simp only [← mul_sum, sum_add_distrib]
      simp only [normSq] at bound
      linarith [bound (update (update f p.1 y) p.2 y), bound (update f p.1 y), bound (update f p.2 y), bound f]
    choose share nonneg total le using smaller
    have mean (e : E) (p : X × X) : 0 ≤ (unif Y).ex fun y => share p y e := Law.ex_nonneg _ _ fun _ => nonneg _ _ _
    refine ⟨fun e => ∑ p, (unif Y).ex fun y => share p y e, fun e => sum_nonneg fun p _ => mean e p, ?_, ?_⟩
    · rw [sum_comm]
      refine (sum_le_sum fun p _ => (Law.ex_sum _ _ _).ge.trans (Law.ex_le_const _ (total p))).trans_eq ?_
      simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
      ring
    · rintro e (_ | ⟨p, π⟩) matching length
      · simp at length
      · exact (Law.ex_mono _ fun y => le p y e π matching.2.2.2 (Nat.succ.inj length)).trans
          (single_le_sum (fun p _ => mean e p) (mem_univ p))

end CollisionMemory.Reaction
