import TweakableRounds.Patterns.OneRound

/-!
# Multiplying the rounds

The collisions of `d` below round `c` depend only on the layers before `c - 1`. Then the layers `r, r - 1, …, c` are revealed,
and each pays for the collision in its own round. Nothing is ever asked of layer `c - 1`.
-/

noncomputable section
namespace TweakableRounds
open Finset Setting

variable {τ : Setting} {layers : Law τ.Layers}

/-- The bound λ* on the probability of the condition in round `c`. -/
def Setting.linkBound (τ : Setting) (j e : τ.ι) : PatternType → ℝ
  | .collides => τ.pairBound j e
  | .falls false => τ.w ^ 2 * τ.δ
  | .falls true => 16 / 15 * (τ.w ^ 2 * τ.δ)
  | .bridges _ => (τ.w ^ 2 * τ.δ) ^ 2

theorem Setting.linkBound_nonneg (j e : τ.ι) : ∀ type, 0 ≤ τ.linkBound j e type
  | .collides => pairBound_nonneg j e
  | .falls false => τ.share_nonneg
  | .falls true => mul_nonneg (by norm_num) τ.share_nonneg
  | .bridges _ => sq_nonneg _

namespace Pattern

variable (P : Pattern τ) (S : τ.SBoxes) (f : ℕ → τ.X → τ.X)

/-- The bound of Lemma 8.4, which has one factor for each round. -/
def bound : ℝ := τ.linkBound P.j P.e P.type * ((∏ i ∈ Ioc P.c τ.r, τ.pairBound P.j (P.partner i)) * τ.ε ^ (P.c - 1))

theorem bound_nonneg : 0 ≤ P.bound :=
  mul_nonneg (linkBound_nonneg ..) (mul_nonneg (prod_nonneg fun _ _ => pairBound_nonneg ..) (pow_nonneg τ.ε_nonneg _))

/-- The layers and restart states `z` give the collisions below round `c` and above round `i`. -/
def SolvedAbove (i : ℕ) (z : τ.Layers × (τ.ι × ℕ → τ.State)) : Prop :=
  P.d ∈ τ.active z.1 S (P.c - 1) ∧ ∀ k ∈ Ioc i τ.r, τ.Collide (P.assignment z.1 f z.2) k P.j (P.partner k)

variable {P}

theorem solvedAbove_ignores {i : ℕ} (hi : P.c ≤ i) : τ.Ignores i (P.SolvedAbove S f i) := by
  refine fun T T' ω ω' hT hω ⟨below, above⟩ => ⟨?_, fun k hk => ?_⟩
  · rwa [active_congr (S := S) (fun k hk => hT k (by omega)) fun _ _ => rfl]
  · have lt := (mem_Ioc.1 hk).1
    have same (ℓ) : P.assignment T' f ω' ℓ k = P.assignment T f ω ℓ k :=
      assignment_congr (fun _ _ => hT _ (by omega)) fun _ _ => hω _ _ (by omega)
    simpa only [Collide, same] using above k hk

/-- The rounds other than `c`. -/
theorem pr_solvedAbove_le (admits : τ.Admits layers) {i : ℕ} (c_le : P.c ≤ i) (le_r : i ≤ τ.r) :
    (layers.prod τ.restarts).pr (P.SolvedAbove S f i) ≤ (∏ k ∈ Ioc i τ.r, τ.pairBound P.j (P.partner k)) * τ.ε ^ (P.c - 1) := by
  induction le_r using Nat.decreasingInduction with
  | self =>
    rw [Ioc_self, prod_empty, one_mul, Law.pr_prod']
    exact Law.ex_le_const _ fun _ => (Law.pr_mono _ fun _ h => h.1).trans (admits.pr_active_le S P.d (by omega))
  | of_succ i lt ih =>
    have split := (insert_Ioc_add_one_left_eq_Ioc lt).symm
    have collide := P.pr_collide_le (f := f) admits (i := i + 1) (mem_Icc.2 (by omega))
      (solvedAbove_ignores S f (Nat.le_succ_of_le c_le)) P.j (P.partner (i + 1))
    rw [split, prod_insert (by simp), mul_assoc]
    refine (Law.pr_mono _ fun z h => ?_).trans
      (collide.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (pairBound_nonneg ..)))
    rw [SolvedAbove, split, forall_mem_insert] at h
    exact ⟨⟨h.1, h.2.2⟩, h.2.1⟩

/-- Round `c`, given all the others. -/
theorem pr_link_le (admits : τ.Admits layers) (valid : P.Valid) :
    (τ.sboxes.ex fun S => (layers.prod τ.restarts).pr fun z => P.SolvedAbove S f P.c z ∧ P.Link z.1 S (P.assignment z.1 f z.2)) ≤
      τ.linkBound P.j P.e P.type * τ.sboxes.ex fun S => (layers.prod τ.restarts).pr (P.SolvedAbove S f P.c) := by
  have collide (S) := P.pr_collide_le (f := f) admits (mem_Icc.2 ⟨valid.one_le_c, valid.c_le⟩) (solvedAbove_ignores S f le_rfl)
  match type : P.type with
  | .collides =>
    rw [← Law.ex_const_mul]
    exact Law.ex_mono _ fun S => by simpa only [Link, type, linkBound] using collide S P.j P.e
  | .falls false =>
    obtain ⟨-, ne⟩ : P.e ∈ P.J₀ ∧ P.d ≠ P.e := by simpa only [Restriction, type] using valid.restriction
    rw [← Law.ex_const_mul]
    exact Law.ex_mono _ fun S => by simpa only [Link, type, linkBound, pairBound, ite_eq_right ne.symm] using collide S P.e P.d
  | .falls true =>
    have swap (E : τ.SBoxes → _ → Prop) : (τ.sboxes.ex fun S => (layers.prod τ.restarts).pr (E S)) =
        (layers.prod τ.restarts).ex fun z => τ.sboxes.pr (E · z) := Law.ex_comm _ _ _
    rw [swap, swap, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun z => ?_
    by_cases above : ∀ k ∈ Ioc P.c τ.r, τ.Collide (P.assignment z.1 f z.2) k P.j (P.partner k)
    · simpa only [SolvedAbove, eq_true above, and_true, Link, type, linkBound] using pr_hits_forwardEntries_le valid z.1 _
    · simp only [SolvedAbove, eq_false above, and_false, false_and, Law.pr_false, mul_zero, le_refl]
  | .bridges _ =>
    rw [← Law.ex_const_mul]
    exact Law.ex_mono _ fun S => pr_bridges_le valid type (solvedAbove_ignores S f le_rfl) S

end Pattern
end TweakableRounds
