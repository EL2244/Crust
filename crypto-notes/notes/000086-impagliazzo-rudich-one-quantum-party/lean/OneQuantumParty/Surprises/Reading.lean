import OneQuantumParty.Surprises.Reader
import OneQuantumParty.Surprises.Redrawing

/-!
# Surprises are safe to read (Section 3 and Lemma 10.8)

After Eve's queries without decoys, the ideal state differs from the true one only in that the values of Alice's table
at the queried points are drawn again. A point is queried with probability at most its weight divided by `p`. So the
change is small if the points of large weight have little influence on Alice.
-/

noncomputable section
namespace OneQuantumParty
open Finset Shared.Quantum Cryptography Surprises
variable {X Y B Q : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype Q]

namespace Surprises
variable {ξ : Picture X Y B Q} {T : ℕ} {p : ℝ} {A : QueryAlg X Y (Picture X Y B Q)}

/-- All that is written over Alice's table. -/
def overlay (ξ : Picture X Y B Q) (v : View X Y B) : PartialTable X Y := fun x => (ξ.record x).or (v.table x)

theorem overwrite_overlay (v : View X Y B) (G : X → Y) : overwrite G (overlay ξ v) = ξ.oracle v G := by
  funext x
  cases h : ξ.record x <;> simp [Picture.oracle, overwrite, overlay, h]

/-- **The two states.** The next ideal state is the present one with the queried values drawn again, in the argument of
Alice's state only. -/
theorem IsReader.ideal_eq (h : IsReader p T ξ A) (f : Picture X Y B Q → B → (X → Y) → Ket Q → ℝ) :
    (average ξ fun _ H => (A.run H).ex (f (A.run H))) =
      ξ.views.ex fun v => (unif (X → Y)).ex fun G => (unif (X → Y)).ex fun G' =>
        f (A.run (ξ.oracle v G)) v.memory (ξ.oracle v G) (ξ.alice (redraw A (overlay ξ v) G G')) := by
  refine (h.posterior fun ξ' v => (unif (X → Y)).ex fun G' => f ξ' v.memory (ξ'.oracle v G') (ξ'.alice G')).trans
    (Law.ex_congr _ fun v => ?_)
  have hidden (G G' : X → Y) : (A.run (ξ.oracle v G)).oracle v (redraw A (overlay ξ v) G G') = ξ.oracle v G := by
    funext x
    rw [Picture.oracle, overwrite, overwrite, h.record_run, redraw, overwrite_overlay]
    split_ifs <;> rfl
  simpa only [overwrite_overlay, hidden, h.alice_run] using
    (ex_redraw A (overlay ξ v) fun ξ' G' => f ξ' v.memory (ξ'.oracle v G') (ξ'.alice G')).symm

/-- **Their distance** is bounded by the total influence and the paper's Ψ. -/
theorem IsReader.distance_le (h : IsReader p T ξ A) (hp : 0 < p) {c : ℝ} (hc : 0 < c) :
    (ξ.views.ex fun v => (unif (X → Y)).ex fun G => (unif (X → Y)).ex fun G' =>
      normSq (ξ.alice G - ξ.alice (redraw A (overlay ξ v) G G'))) ≤
      2 * (c * ∑ x ∈ ξ.unread, influence ξ.alice x + ξ.exposure / p / (4 * c)) := by
  refine (Law.ex_mono _ fun v => ex_normSq_sub_redraw_le hc A _
    (fun _ _ asked => ξ.mem_unread.2 (h.unread_of_asked asked)) _).trans ?_
  rw [Law.ex_const_mul, Law.ex_add, Law.ex_const, Law.ex_div_const, Law.ex_sum, Picture.exposure, sum_div _ _ p]
  gcongr with x
  rw [Law.ex_mul_const, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (influence_nonneg _ _)
  simpa only [queryProb, overwrite_overlay, Law.pr_eq, average] using h.pr_asked_le hp x

end Surprises

/-- **Surprises are safe to read (Lemma 10.8).** Without falsifying anything, Eve can bring the weights down to `p`,
with an error that is small if Bob's unread points have little influence on Alice. -/
theorem read_surprises {ξ : Picture X Y B Q} {k n T : ℕ} {p q γ : ℝ} (valid : ξ.Valid k T) (hk : k ≤ n) (hn : 1 ≤ n)
    (hq : 0 < q) (hqp : q ≤ p) (hγ : 0 < γ) :
    ∃ eve next, ξ.Lightens next k T q View.queried p ∧
      ξ.Leads eve next T 0 (3 * γ * mass ξ.alice + n / (γ ^ 3 * p) * ξ.exposure) := by
  obtain ⟨A, h⟩ := exists_isReader p T ξ
  let next := ξ.views.bind fun v => law fun G => A.run (ξ.oracle v G)
  have reached {P : Picture X Y B Q → Prop} (all : ∀ H, P (A.run H)) (ξ') (hξ' : ξ' ∈ next.support) : P ξ' := by
    obtain ⟨v, -, G, rfl⟩ : ∃ v ∈ ξ.views.support, ∃ G, A.run (ξ.oracle v G) = ξ' := by simpa [next] using hξ'
    exact all _
  refine ⟨.pure A, next,
    { valid := reached (h.valid_run valid)
      light := reached h.light_run
      mass_eq := by simp [next, h.alice_run]
      cost_le := h.cost_le hq hqp },
    { queries := by simpa using fun H => And.intro (h.spent_run H).ge (h.valid_run valid H).spent
      sparse := fun H x => by simp [Law.pr, h.overwrite_run]
      close := fun f test => ?_ }⟩
  have hp : 0 < p := hq.trans_le hqp
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  have unchanged (v G) : overwrite (ξ.oracle v G) ξ.record = ξ.oracle v G := overwrite_overwrite _ _
  have uniform (v : View X Y B) := ex_redraw A (overlay ξ v) fun _ G => normSq (ξ.alice G)
  have compare := ξ.views.ex_mono fun v => (unif (X → Y)).ex_mono fun G => (unif (X → Y)).ex_mono fun G' =>
    (test (A.run (ξ.oracle v G)) v.memory (ξ.oracle v G)).le_add hγ (ξ.alice G) (ξ.alice (redraw A (overlay ξ v) G G'))
  simp only [Law.ex_add, Law.ex_const_mul, Law.ex_div_const, uniform, Law.ex_const, ← h.ideal_eq] at compare
  have total : ∑ x ∈ ξ.unread, influence ξ.alice x ≤ n * mass ξ.alice :=
    (valid.degree.mono subset_rfl hk).sum_influence_le
  have exposure : 0 ≤ n / (γ ^ 3 * p) * ξ.exposure :=
    mul_nonneg (by positivity) (sum_nonneg fun x _ => mul_nonneg (Law.pr_nonneg _ _) (influence_nonneg _ _))
  simp only [Law.ex_pure, h.overwrite_run]
  calc _ = ξ.ex fun b H => f (A.run H) b H := by simp only [Picture.ex, unchanged]
    _ ≤ (next.ex fun ξ' => ξ'.ex (f ξ')) + γ * (mass ξ.alice + mass ξ.alice) +
          2 * (γ ^ 2 / n * (n * mass ξ.alice) + ξ.exposure / p / (4 * (γ ^ 2 / n))) / (2 * γ) :=
        compare.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
          ((h.distance_le hp (c := γ ^ 2 / n) (by positivity)).trans (by gcongr)) (by positivity)))
    _ = (next.ex fun ξ' => ξ'.ex (f ξ')) + (3 * γ * mass ξ.alice + n / (γ ^ 3 * p) * ξ.exposure / 4) := by
        field_simp
        ring
    _ ≤ _ := by linarith

end OneQuantumParty
