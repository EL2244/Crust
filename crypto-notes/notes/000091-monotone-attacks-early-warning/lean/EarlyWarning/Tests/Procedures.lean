import EarlyWarning.Definitions.Tests
import Shared.Probability.Computing.Binomial

/-!
# Repeated trials, and stopping early

Both tests repeat a trial and count its successes, so their warning probabilities are binomial tails. The splitting test
also stops when it runs out of calls. Chernoff's bound shows that this is rare, given an exponential moment of the calls of one
trial.
-/

noncomputable section
namespace EarlyWarning
open Real

/-! ## Binomial tails -/

namespace Tests

/-- `Pr[Bin(N, p) ≥ N₀]`. -/
def binomialTail (N : ℕ) (p : ℝ) (N₀ : ℕ) : ℝ := (binomial N p).pr (N₀ ≤ ·)

/-- The nearest probability. -/
abbrev clamp (p : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one p

theorem binomial_clamp (N : ℕ) (p : ℝ) : binomial N (clamp p) = binomial N p := by
  rw [binomial, binomial, randomSubset, randomSubset, coin_eq_clamp p, Set.coe_projIcc]

theorem binomialTail_eq (N : ℕ) (p : ℝ) (N₀ : ℕ) :
    binomialTail N p N₀ = 1 - ∑ i ∈ Finset.range N₀, N.choose i * ((clamp p : ℝ) ^ i * (1 - clamp p : ℝ) ^ (N - i)) := by
  simp only [← mass_binomial (clamp p).2.1 (clamp p).2.2]
  rw [← Law.pr_mem, ← Law.pr_not, binomialTail, binomial_clamp]
  exact Law.pr_congr _ fun i => by simp

theorem binomialTail_mono {p p' : ℝ} (h : p ≤ p') (N N₀ : ℕ) : binomialTail N p N₀ ≤ binomialTail N p' N₀ := by
  have fewer : (binomial N (clamp p')).pr (· < N₀) ≤ (binomial (Fintype.card (Fin N)) (clamp p)).pr (· < N₀) :=
    Law.pr_count_lt_le (fun _ => coin (clamp p')) (fun _ b => b = true) (clamp p).2.1 (clamp p).2.2
      (fun _ => by rw [pr_coin (clamp p').2.1 (clamp p').2.2]; exact Set.monotone_projIcc _ h) N₀
  simpa only [binomial_clamp, Fintype.card_fin, ← not_le, Law.pr_not, sub_le_sub_iff_left, binomialTail] using fewer

end Tests

namespace Procedure
open Tests

variable {Q R α β : Type} (box : Q → R)

@[simp] theorem bind_eq (p : Procedure Q R α) (f : α → Procedure Q R β) : p >>= f = p.bind f := rfl

@[simp] theorem pure_eq (a : α) : (pure a : Procedure Q R α) = ret a := rfl

/-! ## The largest number of calls -/

theorem CallsAtMost.mono {p : Procedure Q R α} {m n : ℕ} (h : p.CallsAtMost m) (le : m ≤ n) : p.CallsAtMost n := by
  induction p generalizing m n with
  | ret => simp [CallsAtMost]
  | sample μ next ih =>
    rw [CallsAtMost] at h ⊢
    exact fun b hb => ih b (h b hb) le
  | call query next ih =>
    match m, n, le, h with
    | m + 1, n + 1, le, h => exact fun r => ih r (h r) (Nat.le_of_succ_le_succ le)

theorem CallsAtMost.bind {p : Procedure Q R α} {f : α → Procedure Q R β} {m n : ℕ} (hp : p.CallsAtMost m)
    (hf : ∀ a, (f a).CallsAtMost n) : (p.bind f).CallsAtMost (n + m) := by
  induction p generalizing m with
  | ret a => exact (hf a).mono (Nat.le_add_right n m)
  | sample μ next ih =>
    rw [CallsAtMost] at hp
    rw [Procedure.bind, CallsAtMost]
    exact fun b hb => ih b (hp b hb)
  | call query next ih =>
    match m, hp with
    | m + 1, hp => exact fun r => ih r (hp r)

theorem CallsAtMost.map {p : Procedure Q R α} {n : ℕ} (h : p.CallsAtMost n) (f : α → β) :
    (p.bind fun a => ret (f a)).CallsAtMost n :=
  (h.bind (n := 0) fun _ => by simp [CallsAtMost]).mono (Nat.zero_add n).le

theorem CallsAtMost.atLeast {trial : Procedure Q R Bool} (h : trial.CallsAtMost 1) (N₀ N : ℕ) :
    (trial.atLeast N₀ N).CallsAtMost N := by
  refine CallsAtMost.map ?_ _
  induction N with
  | zero => trivial
  | succ N ih => exact h.bind fun _ => ih.map _

theorem callsAtMost_stopAfter (stopped : α) (p : Procedure Q R α) (n : ℕ) : (p.stopAfter stopped n).CallsAtMost n := by
  induction p generalizing n with
  | ret => simp [stopAfter, CallsAtMost]
  | sample μ next ih => simp [stopAfter, CallsAtMost, ih]
  | call query next ih => cases n <;> simp [stopAfter, CallsAtMost, ih]

/-! ## The distribution of the number of calls -/

/-- The result, together with the number of calls. -/
def counted : Procedure Q R α → Law (α × ℕ)
  | ret a => .pure (a, 0)
  | sample μ next => μ.bind fun b => (next b).counted
  | call query next => (next (box query)).counted.map fun r => (r.1, r.2 + 1)

theorem run_eq_counted (p : Procedure Q R α) : p.run box = (p.counted box).map Prod.fst := by
  induction p <;> simp [run, counted, *]

theorem run_bind (p : Procedure Q R α) (f : α → Procedure Q R β) :
    (p.bind f).run box = (p.run box).bind fun a => (f a).run box := by
  induction p <;> simp [Procedure.bind, run, *]

theorem counted_bind (p : Procedure Q R α) (f : α → Procedure Q R β) :
    (p.bind f).counted box = (p.counted box).bind fun r => ((f r.1).counted box).map fun r' => (r'.1, r.2 + r'.2) := by
  induction p <;> simp [Procedure.bind, counted, add_right_comm, *]

theorem run_stopAfter (stopped : α) (p : Procedure Q R α) (n : ℕ) :
    (p.stopAfter stopped n).run box = (p.counted box).map fun r => if n < r.2 then stopped else r.1 := by
  induction p generalizing n with
  | ret => simp [stopAfter, run, counted]
  | sample μ next ih => simp [stopAfter, run, counted, ih]
  | call query next ih => cases n <;> simp [stopAfter, run, counted, ih]

/-- Filtering a list with one call for each element. -/
theorem counted_filterM {f : α → Procedure Q R Bool} {p : α → Bool} (h : ∀ x, (f x).counted box = .pure (p x, 1)) (l : List α) :
    (l.filterM f).counted box = .pure (l.filter p, l.length) := by
  have (kept : List α) : (List.filterAuxM f l kept).counted box = .pure ((l.filter p).reverse ++ kept, l.length) := by
    induction l generalizing kept with
    | nil => rfl
    | cons x l ih => cases hx : p x <;> simp [List.filterAuxM, counted_bind, h, ih, hx, add_comm]
  simp [List.filterM, counted_bind, this, counted]

/-- The mean of `exp (θ W)`, where `W` is the number of calls. -/
def moment (θ : ℝ) (p : Procedure Q R α) : ℝ := (p.counted box).ex fun r => exp (θ * r.2)

theorem moment_ret (θ : ℝ) (a : α) : (ret a).moment box θ = 1 := by simp [moment, counted]

theorem moment_bind {θ c : ℝ} (p : Procedure Q R α) {f : α → Procedure Q R β} (h : ∀ a, (f a).moment box θ = c) :
    (p.bind f).moment box θ = p.moment box θ * c := by
  simp only [moment] at h
  simp only [moment, counted_bind, Law.ex_bind, Law.ex_map, Nat.cast_add, mul_add, exp_add, Law.ex_const_mul, h,
    Law.ex_mul_const]

theorem moment_map (θ : ℝ) (p : Procedure Q R α) (f : α → β) : (p.bind fun a => ret (f a)).moment box θ = p.moment box θ := by
  rw [moment_bind box p fun _ => moment_ret box θ _, mul_one]

/-! ## Independent trials -/

theorem moment_atLeast (θ : ℝ) (trial : Procedure Q R Bool) (N₀ N : ℕ) :
    (trial.atLeast N₀ N).moment box θ = trial.moment box θ ^ N := by
  refine (moment_map box θ _ _).trans ?_
  induction N with
  | zero => exact (moment_ret box θ 0).trans (pow_zero _).symm
  | succ N ih => exact (moment_bind box trial fun _ => (moment_map box θ _ _).trans ih).trans (pow_succ' _ _).symm

theorem run_count (trial : Procedure Q R Bool) (N : ℕ) : (trial.count N).run box = binomial N (warns trial box) := by
  induction N with
  | zero => exact (binomial_zero _).symm
  | succ N ih =>
    rw [binomial_succ, ← ih, show coin (warns trial box) = trial.run box from ((trial.run box).map_eq_coin id).symm]
    simp only [count, bind_eq, run_bind]
    exact Law.bind_congr _ fun b => by cases b <;> rfl

theorem warns_atLeast (trial : Procedure Q R Bool) (N₀ N : ℕ) :
    warns (trial.atLeast N₀ N) box = binomialTail N (warns trial box) N₀ := by
  rw [warns, atLeast, bind_eq, run_bind, run_count]
  exact Law.pr_congr (binomial N _) (E := fun i => decide (N₀ ≤ i) = true) fun _ => decide_eq_true_iff

/-! ## Stopping with a warning -/

theorem warns_le_warns_stopAfter (p : Test Q R) (n : ℕ) : warns p box ≤ warns (p.stopAfter true n) box := by
  rw [warns, warns, run_stopAfter, run_eq_counted, Law.pr_map, Law.pr_map]
  exact Law.pr_mono _ fun r h => by simp [h]

/-- Chernoff's bound on the probability of running out of calls. -/
theorem warns_stopAfter_le (p : Test Q R) (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    warns (p.stopAfter true n) box ≤ warns p box + p.moment box θ / exp (θ * n) := by
  rw [warns, warns, run_stopAfter, run_eq_counted, Law.pr_map, Law.pr_map]
  refine (Law.pr_le_add _ fun r h => ?_).trans (add_le_add le_rfl (Law.pr_ge_le _ (fun _ => (exp_pos _).le) (exp_pos _)))
  split_ifs at h with out
  exacts [.inr (by gcongr), .inl h]

end Procedure
end EarlyWarning
