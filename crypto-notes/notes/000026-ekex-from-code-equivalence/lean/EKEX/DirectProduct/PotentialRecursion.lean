import EKEX.DirectProduct.ViewCircuits
import Shared.Probability.Concentration.Binomial

/-! # Classical guesses: the recursion for the potential

Each position raises the potential by about τ ρ + k √ρ, where ρ bounds the mean lean of the guesses when one more run has a fixed
view. The lean, in turn, is bounded by the potential on a finer scale. -/

noncomputable section
namespace EKEX
open Finset Function

namespace Layout
variable {W : ℕ} (L : Layout W)

/-- The probability of being near the limit, with `c` fixed views. -/
def nearness (c : ℕ) : ℝ := (binomial (L.size - 2) (1 / 2)).pr (L.degree - 1 - c ≤ ·) / 2

theorem nearness_mono : Monotone L.nearness := fun _ _ _ =>
  div_le_div_of_nonneg_right (Law.pr_mono _ fun _ _ => by omega) zero_le_two

theorem pr_near {o j : Fin W} (half : L.half j = L.half o) (ne : j ≠ o) (c : ℕ) :
    (unif (Fin W → Bool)).pr (L.Near o j (L.degree - 1 - c)) = L.nearness c := by
  rw [nearness]
  generalize L.degree - 1 - c = k
  let rest : Finset (Fin W) := (({i | L.half i = L.half o} : Finset _).erase o).erase j
  have size : #rest = L.size - 2 := by
    rw [card_erase_of_mem (by simp [half, ne]), card_erase_of_mem (by simp), L.card_half]; rfl
  have tail (x : Bool) : ((unif (Fin W → Bool)).ex fun t => if k ≤ #{i ∈ rest | t i = x} then 1 else 0) =
      (binomial (L.size - 2) (1 / 2)).pr (k ≤ ·) := by
    rw [← size, ← show (unif Bool).pr (· = x) = 1 / 2 by simp [pr_unif_eq], ← Law.iid_map_count, ← unif_fun, Law.pr_eq]; rfl
  have given (t : Fin W → Bool) (x y) : L.Near o j k (update (update t j x) o y) ↔ y ≠ x ∧ k ≤ #{i ∈ rest | t i = x} := by
    rw [Near, update_self, update_of_ne ne, update_self]
    refine and_congr_right fun _ => iff_of_eq (congrArg (k ≤ #·) (Finset.ext fun i => ?_))
    by_cases a : i = o <;> by_cases b : i = j <;> simp [rest, a, b]
  rw [Law.pr_eq, ex_unif_update o, ex_unif_update j]
  simp only [given, ex_unif_bool, Law.ex_div_const, Law.ex_add]
  simp only [ne_eq, not_true, false_and, ite_false, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, true_and, tail, Law.ex_const]
  ring

end Layout

namespace Pattern
variable {P : Protocol} {R : RunModel P} (π : Pattern R) (guesses : P.Messages → Law (List P.String)) (M n : ℕ)

/-- With at most `c` fixed views, the potential of `i ≤ n` positions on the scale `e` is at most `Z i`. -/
def Bounded (c e : ℕ) (Z : ℕ → ℝ) : Prop :=
  ∀ F views, ∀ J ⊆ π.hidden, #F ≤ c → #J ≤ n → π.potential guesses M F views J e ≤ Z #J

/-- The same for the mean size of the lean. -/
def Leans (c e : ℕ) (ρ : ℕ → ℝ) : Prop :=
  ∀ F views o, ∀ J ⊆ π.hidden, #F ≤ c → #J ≤ n → (π.weighted guesses M F views 1 fun t l => |leaning J o e t l|) ≤ ρ #J

variable {π guesses M n} {c e : ℕ} {Z ρ : ℕ → ℝ} {F : Finset (Fin P.runs)} {views : Fin P.runs → R.View}

theorem weighted_le {φ : P.String → List P.String → ℝ} {b : ℝ} (nonneg : 0 ≤ b)
    (le : ∀ t m, ∀ l ∈ (guesses m).support, φ t l ≤ b) : π.weighted guesses M F views 1 φ ≤ b := by
  refine Law.ex_le_const _ fun t => ?_
  split_ifs
  · rw [Pi.one_apply, one_mul]
    exact (R.actual _ _ _).ex_le_const fun a => (π.messages _ _ _ _).ex_le_const fun m => Law.ex_le_const_support _ (le t m)
  · rwa [zero_mul]

theorem leans_one : π.Leans guesses M n c e fun _ => 1 :=
  fun _ _ _ _ _ _ _ => weighted_le zero_le_one fun _ _ _ _ => abs_lean_le_one _ _

theorem Bounded.leans (bounded : π.Bounded guesses M n c e Z) (h : ℕ) :
    π.Leans guesses M n c (e + h) fun i => min 1 (Z i / gain h) := by
  intro F views o J hidden fixed few
  refine le_min (leans_one F views o J hidden fixed few) ((le_div_iff₀ (gain_pos h)).mpr
    (le_trans ?_ (bounded F views J hidden fixed few)))
  rw [weighted, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun t => ?_
  rw [mul_assoc, ← Law.ex_mul_const]
  exact mul_le_mul_of_nonneg_left (Law.ex_mono _ fun l => abs_leaning_mul_gain_le ..) (by split_ifs <;> simp)

/-- **The recursion.** There are at most `q` guesses, and at most `s` hidden runs in a half-batch. The number `w` is the total
weight of the runs that may have to give up their bit. -/
theorem Leans.bounded {O : Observers} {T₀ τ σ U V q w a b : ℝ} {s slack : ℕ} (leans : π.Leans guesses M n (c + 1) e ρ)
    (h : R.Hides O T₀ τ σ U V slack) (A : O.AmplifiesCounts guesses n U V slack) (short : ∀ m, ∀ l ∈ (guesses m).support, l.length ≤ q)
    (small : q < 2 ^ 256) (halves : ∀ g, #{j ∈ π.hidden | R.half j = g} ≤ s) (scale : e ≤ 1500)
    (first : c < R.firstDegree) (spare : R.size + c < 2 * R.degree) (room : M + c < R.degree) (likely : 1 ≤ 2 ^ 20 * R.nearness c)
    (hw : w = s * (2 / (R.degree - M - c + 1 : ℝ))) (ha : (1 + w) * leak τ σ U V ≤ a)
    (hb : (1 + w * √(R.nearness c)) * (2.14 * (σ * U)) ≤ b) :
    π.Bounded guesses M n c e fun i => q / 2 ^ e / 0.7 + ∑ j ∈ range i, (a * ρ j + b * √(ρ j)) := by
  have fits (m l) (hl : l ∈ (guesses m).support) : l.length < 2 ^ 256 := by exact_mod_cast (short m l hl).trans_lt small
  intro F views J
  induction J using Finset.induction_on with
  | empty =>
    have nonneg : 0 ≤ q := by
      obtain ⟨B⟩ := P.batch.nonempty
      obtain ⟨l, hl⟩ := (guesses B.messages).support_nonempty
      exact (Nat.cast_nonneg _).trans (short _ l hl)
    simp only [card_empty, range_zero, sum_empty, add_zero]
    refine fun _ _ _ => weighted_le (by positivity) fun t m l hl => (height_le (score_nonneg ..)).trans ?_
    rw [score, card_empty, pow_zero, mul_one_div]
    gcongr
    exact (Nat.cast_le.mpr List.countP_le_length).trans (short m l hl)
  | insert o J new ih =>
    rw [insert_subset_iff, card_insert_of_notMem new]
    rintro ⟨hidden, inside⟩ fixed few
    have rare (j v) := leans (insert j F) (update views j v) o J inside ((card_insert_le ..).trans (by omega)) (by omega)
    have nonneg : 0 ≤ ρ #J := le_trans (Law.ex_nonneg _ _ fun t =>
      mul_nonneg (by split_ifs <;> simp) (Law.ex_nonneg _ _ fun _ => abs_nonneg _)) (rare o (views o))
    have cap : 0 < 2 / (R.degree - M - c + 1 : ℝ) := div_pos two_pos (by
      have : (M + c : ℝ) < R.degree := by exact_mod_cast room
      linarith)
    have own := h.prediction A fits π (ω := R.own π.hidden F o) (E := fun _ => True) (by omega) scale one_pos (by norm_num)
      (Complexity.IsProj.const _).hasCirc (R.samples_own h.efficient.runs _ _ _ _) (fun t _ =>
        ⟨mul_nonneg (R.share_mem ..).1 (R.share_mem ..).1, (mul_le_one₀ (R.share_mem ..).2 (R.share_mem ..).1
          (R.share_mem ..).2).trans_eq (ite_eq_left trivial).symm⟩) (rare o)
    rw [Law.pr_true, Real.sqrt_one] at own
    obtain ⟨hτ, hσ, hU, hV, -, -⟩ := h.range
    have leaks : 0 ≤ leak τ σ U V := by unfold leak; positivity
    have each : 0 ≤ 2 / (R.degree - M - c + 1 : ℝ) * (leak τ σ U V * ρ #J + 2.14 * (σ * U) * (√(R.nearness c) * √(ρ #J))) :=
      mul_nonneg cap.le (by positivity)
    have others := sum_le_card_nsmul (R.neighbours π.hidden F o)
      (fun j => -π.advantage guesses M F views j (R.other π.hidden F o j) (leaning J o e))
      (2 / (R.degree - M - c + 1 : ℝ) * (leak τ σ U V * ρ #J + 2.14 * (σ * U) * (√(R.nearness c) * √(ρ #J)))) fun j hj => by
        obtain ⟨-, -, -, half, ne⟩ := mem_filter.mp hj
        rw [← R.pr_near half ne c] at likely ⊢
        exact (neg_le_abs _).trans (h.prediction A fits π (by omega) scale cap likely (R.hasCirc_near h.efficient.runs _ _ _)
          (R.samples_other h.efficient.runs _ _ _ _ _) (fun t even => Layout.other_le even fixed room) (rare j))
    rw [sum_neg_distrib, nsmul_eq_mul] at others
    have count : #(R.neighbours π.hidden F o) ≤ s :=
      (card_le_card fun j => by simp +contextual [Layout.neighbours]).trans (halves (R.half o))
    have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) each
    have := mul_nonneg s.cast_nonneg each
    subst hw
    have := mul_le_mul_of_nonneg_right ha nonneg
    have := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg (ρ #J))
    have before := ih inside fixed (by omega)
    refine (potential_insert_le hidden new (by omega) (by omega) (by omega)).trans ?_
    simp only [sum_range_succ] at before ⊢
    obtain ⟨_, _⟩ := abs_le.mp own
    split_ifs <;> linarith

/-- A guess that is right everywhere makes the potential large. -/
theorem ex_value_le_potential (room : R.most ≤ R.degree) {J : Finset (Fin P.runs)} (hidden : J ⊆ π.hidden) {d : ℕ} (size : #J = e + d) :
    0.99 * d * ((unif P.String).ex fun a =>
      if R.Even π.hidden M a then π.value ∅ ∅ views (fun y => (guesses y.1).pr (y.2 ∈ ·)) a else 0) ≤
        π.potential guesses M ∅ views J e := by
  rw [← Law.ex_const_mul]
  refine Law.ex_mono _ fun t => ?_
  unfold value
  split_ifs with even balanced
  · rw [Pi.one_apply, one_mul, lists, Layout.actual_of_le fun g x => by simpa [Layout.load] using (balanced g x).trans room,
      ← Law.ex_const_mul]
    refine (π.messages _ _ _ _).ex_mono fun m => ?_
    dsimp only
    rw [Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun l => ?_
    split_ifs with right
    · refine (mul_one _).trans_le ((le_height_two_pow d).trans (height_mono (by positivity) ?_))
      rw [score, size, pow_add, mul_div_cancel_left₀ _ (by positivity)]
      exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr (List.countP_pos_iff.mpr
        ⟨_, right, decide_eq_true fun i hi => ite_eq_left (hidden hi)⟩))
    · exact (mul_zero _).trans_le (height_nonneg (score_nonneg ..))
  · simpa using Law.ex_nonneg _ _ fun l => height_nonneg (score_nonneg J e t l)
  · simp

end Pattern
end EKEX
