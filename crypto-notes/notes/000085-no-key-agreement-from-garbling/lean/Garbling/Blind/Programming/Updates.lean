import Garbling.Blind.Potentials
import Garbling.Blind.Touching

/-!
# The potential when the views change independently (Lemma A.22)

In each part of a programming step, the board changes by a public coin, and then each view changes by a random rule of
its own. We show that such a change hardly raises the potential `Φ`, on two conditions: the continuation must seldom
gain a query, and a view must seldom come to hold any given query. The paper argues this once for the whole step. We
apply it to (P1), (P2) and (P3) in turn.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {ι α : Type} {d : ℕ} {B B' : Board σ} {a b a' b' : View σ} {X : Query → Prop} {ε η η' : ℝ}

theorem sum_both_le {f : Party → ℝ} (h : ∀ p, f p ≤ η) : ∑ p, f p ≤ 2 * η := by
  rw [Party.sum_eq .alice, two_mul]
  exact add_le_add (h _) (h _)

/-- Two different coordinates of a product are independent. -/
theorem ex_pi_two [Finite ι] (μ : ι → Law α) {i j : ι} (ne : j ≠ i) (φ : α → α → ℝ) :
    ((Law.pi μ).ex fun x => φ (x i) (x j)) = (μ i).ex fun a => (μ j).ex (φ a) := by
  rw [Law.ex_pi_update μ i, Law.ex_comm]
  simp only [Function.update_self, Function.update_of_ne ne, Law.ex_pi_apply]

namespace Board

theorem hit_nonneg : 0 ≤ B.hit a b X := Law.pr_nonneg _ _

theorem hit_mono (h : ∀ H, B'.future (Party.alice.pair a' b') H ⊆ B.future (Party.alice.pair a b) H) :
    B'.hit a' b' X ≤ B.hit a b X := Law.pr_mono _ fun H ⟨q, mem, hq⟩ => ⟨q, h H mem, hq⟩

/-- The continuation of an aborted view makes no queries. -/
theorem hit_dead (dead : ¬(a.alive ∧ b.alive)) : B.hit a b X = 0 := by
  have : ¬B.Compatible (Party.alice.pair a b) := fun h => dead ⟨h.alive .alice, h.alive .bob⟩
  simp [hit, future, this]

theorem ψ_nonneg (Y : Party × Fin d → View σ) : 0 ≤ B.ψ Y X :=
  le_min zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hit_nonneg)

/-- The continuations seldom meet a random set that is unlikely to contain any given query. This is inequality (4) of
the paper, summed over the `d²` pairs. -/
theorem Proper.ex_hits_le (h : B.Proper) (Y : Party × Fin d → View σ) {ν : Law ι} {X : ι → Query → Prop}
    (light : ∀ q, ν.pr (X · q) ≤ η) :
    (ν.ex fun r => ∑ i, ∑ j, B.hit (Y (.alice, i)) (Y (.bob, j)) (X r)) ≤ d ^ 2 * (σ.n * η) := by
  have nonneg : 0 ≤ η := (Law.pr_nonneg _ _).trans (light (.hash []))
  have one a b : (ν.ex fun r => B.hit a b (X r)) ≤ σ.n * η :=
    (Law.ex_comm _ _ _).le.trans <| Law.ex_le_const _ fun H =>
      (ν.pr_exists_mem_le_card_mul _ fun q _ => light q).trans <|
        mul_le_mul_of_nonneg_right (by exact_mod_cast h.card_future_le _ H) nonneg
  simp only [Law.ex_sum]
  exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => one _ _).trans (by simp [sq, mul_assoc])

theorem ψ_le_add (Y : Party × Fin d → View σ) (X X' : Query → Prop) :
    B.ψ Y X' ≤ B.ψ Y X + ∑ i, ∑ j, B.hit (Y (.alice, i)) (Y (.bob, j)) fun q => X' q ∧ ¬X q := by
  rw [ψ, ψ, ← min_add_add_right]
  refine min_le_min (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hit_nonneg)) ?_
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Law.pr_le_add _ fun H ⟨q, mem, new⟩ =>
    (_root_.em (X q)).imp (⟨q, mem, ·⟩) (⟨q, mem, new, ·⟩)

/-- `ψ` hardly grows if the random set in its second argument seldom gains any given query. -/
theorem Proper.ex_ψ_grown_le (h : B.Proper) (Y : Party × Fin d → View σ) (μ : Law α) (rule : α → Law α)
    (X X' : α → Query → Prop) (new : ∀ q, (μ.ex fun w => (rule w).pr fun w' => X' w' q ∧ ¬X w q) ≤ η) :
    ((μ.bind rule).ex fun w' => B.ψ Y (X' w')) ≤ (μ.ex fun w => B.ψ Y (X w)) + d ^ 2 * (σ.n * η) := by
  refine le_trans ?_ (add_le_add le_rfl
    (h.ex_hits_le Y (ν := μ.bind fun w => (rule w).map (w, ·)) (X := fun ww q => X' ww.2 q ∧ ¬X ww.1 q) new))
  rw [Law.ex_bind, Law.ex_bind, ← Law.ex_add]
  refine Law.ex_mono _ fun w => (Law.ex_mono _ fun w' => ψ_le_add Y (X w) _).trans ?_
  rw [Law.ex_add, Law.ex_const]; rfl

end Board

namespace State
variable {S : State σ}

theorem Φ_nonneg (S : State σ) : 0 ≤ S.Φ d ε :=
  Finset.sum_nonneg fun _ _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ Board.ψ_nonneg

theorem Ψ_nonneg (S : State σ) : 0 ≤ S.Ψ d ε := Finset.sum_nonneg fun _ _ => Law.ex_nonneg _ _ Board.ψ_nonneg

/-- When all weights are small, so is the potential. This is inequality (5) of the paper. -/
theorem Φ_le_of_light (proper : S.board.Proper) (nonneg : 0 ≤ η) (light : ∀ p, S.Light p η) :
    S.Φ d ε ≤ 2 * (d ^ 2 * (σ.n * η)) := by
  refine sum_both_le fun p => ?_
  rw [Law.ex_comm]
  refine Law.ex_le_const _ fun Y => (Law.ex_mono _ fun _ => min_le_right _ _).trans (proper.ex_hits_le Y fun q => ?_)
  by_cases deferred : q ∈ S.board.deferred
  · simpa [lightlyHeld, deferred]
  · exact (Law.pr_mono _ fun _ => And.left).trans (light p q deferred)

/-- The state with a new board, in which each view has changed by a random rule of its own. -/
def update (S : State σ) (B : Board σ) (rule : Party → View σ → Law (View σ)) : State σ :=
  ⟨B, fun p => (S.law p).bind (rule p)⟩

variable (coin : Law ι) (B : ι → Board σ) (rule : ι → Party → View σ → Law (View σ))

/-- `ψ` hardly grows if each continuation is hardly more likely to meet `X` than it was. The reason is that `min 1` is
concave. -/
theorem ex_ψ_update_le (nonneg : 0 ≤ η)
    (shrinks : ∀ a ∈ (S.law .alice).support, ∀ b ∈ (S.law .bob).support,
      (coin.ex fun r => (rule r .alice a).ex fun a' => (rule r .bob b).ex fun b' => (B r).hit a' b' X) ≤
        S.board.hit a b X + η) :
    (coin.ex fun r => ((S.update (B r) (rule r)).sample d).ex fun Y => (B r).ψ Y X) ≤
      ((S.sample d).ex fun Y => S.board.ψ Y X) + d ^ 2 * η := by
  rw [← (S.sample d).ex_const (d ^ 2 * η), ← Law.ex_add]
  simp only [sample, update, Law.pi_bind, Law.ex_bind]
  rw [Law.ex_comm]
  refine Law.ex_mono_support _ fun Y mem => ?_
  rw [Board.ψ, ← min_add_add_right]
  refine le_min (le_add_of_le_of_nonneg
    (Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => min_le_left _ _) (by positivity))
    ((Law.ex_mono _ fun _ => Law.ex_mono _ fun _ => min_le_right _ _).trans ?_)
  simp only [Law.ex_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_trans (le_of_eq ?_)
    (shrinks _ (Law.mem_support_pi.1 mem (.alice, i)) _ (Law.mem_support_pi.1 mem (.bob, j)))).trans ?_
  · exact Law.ex_congr _ fun r => ex_pi_two _ (i := (Party.alice, i)) (j := (.bob, j)) (by simp) ((B r).hit · · X)
  · simp [Finset.sum_add_distrib, sq, mul_assoc]

/-- **Lemma A.22,** for any change in which the announcements do not depend on the views. -/
theorem ex_Φ_update_le (nonneg : 0 ≤ η) (proper : ∀ r, (B r).Proper)
    (shrinks : ∀ a ∈ (S.law .alice).support, ∀ b ∈ (S.law .bob).support, ∀ X,
      (coin.ex fun r => (rule r .alice a).ex fun a' => (rule r .bob b).ex fun b' => (B r).hit a' b' X) ≤
        S.board.hit a b X + η)
    (new : ∀ r p q, ((S.law p).ex fun w => (rule r p w).pr fun w' =>
      (S.update (B r) (rule r)).lightlyHeld ε w' q ∧ ¬S.lightlyHeld ε w q) ≤ η') :
    (coin.ex fun r => (S.update (B r) (rule r)).Φ d ε) ≤ S.Φ d ε + 2 * (d ^ 2 * (η + σ.n * η')) := by
  have each p : (coin.ex fun r => ((S.law p).bind (rule r p)).ex fun w' =>
      ((S.update (B r) (rule r)).sample d).ex fun Y => (B r).ψ Y ((S.update (B r) (rule r)).lightlyHeld ε w')) ≤
        ((S.law p).ex fun w => (S.sample d).ex fun Y => S.board.ψ Y (S.lightlyHeld ε w)) + d ^ 2 * (η + σ.n * η') := by
    -- First go back to what the independent view held before the change,
    have held r (Y : Party × Fin d → View σ) := (proper r).ex_ψ_grown_le Y (S.law p) (rule r p) (S.lightlyHeld ε)
      ((S.update (B r) (rule r)).lightlyHeld ε) (new r p)
    refine (Law.ex_mono _ fun r => (Law.ex_comm _ _ _).le.trans (Law.ex_mono _ (held r))).trans ?_
    -- and then to the continuations before the change.
    have runs := (S.law p).ex_mono fun w =>
      ex_ψ_update_le (d := d) coin B rule nonneg fun a ha b hb => shrinks a ha b hb (S.lightlyHeld ε w)
    rw [Law.ex_comm, Law.ex_congr coin fun r => Law.ex_comm _ _ _] at runs
    simp only [Law.ex_add, Law.ex_const] at runs ⊢
    linarith
  simp only [Φ, Party.sum_eq .alice, Law.ex_add]
  exact (add_le_add (each _) (each _)).trans (by linarith)

end State

end Garbling.Blind
