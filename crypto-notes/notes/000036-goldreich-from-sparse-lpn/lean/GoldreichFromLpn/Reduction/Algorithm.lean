import GoldreichFromLpn.Reduction.Supply
import GoldreichFromLpn.Reduction.Trial

/-!
# The algorithm (Section 5.3)

It runs `2 ^ (t + 4)` trials for each output, finds their new samples in a common pool, and keeps the first `m` trials
that accept. Here its guesses are drawn exactly. The file `RunningTime` draws them from fair coins.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Finset Real

variable {K m n r s t : ℕ} {η θ : ℝ}

/-- The trials for `m` outputs. -/
abbrev Trials (t m : ℕ) : Type := Fin m × Fin (2 ^ (t + 4))

/-- The input samples: the own samples of all trials, and the pool of new samples. -/
abbrev Inputs (t s m : ℕ) : Type := Trials t m × Own t s ⊕ (Trials t m × New t s) × Fin (4 * (t * (s + 1)))

/-- The number of samples for each output is a constant. -/
theorem card_inputs : Fintype.card (Inputs t s m) = Fintype.card (Inputs t s 1) * m := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The outputs of the first `m` trials that accept. -/
def keepAccepted (results : Trials t m → Bool × Sample n K) : Samples n m K :=
  unzip fun i => (serve Prod.fst results (fun _ => true) i).2

theorem close_keepAccepted {trial : Law (Bool × Sample n K)} (often : 1 / 2 * (1 / 2 ^ t) ≤ trial.pr (·.1 = true)) :
    Close (exp (-m)) ((trial.iid (Trials t m)).map keepAccepted)
      ((((trial.cond (·.1 = true)).map Prod.snd).iid (Fin m)).map unzip) := by
  have enough := close_serve_accepted (ι := Fin m) (c := 2 ^ (t + 4)) trial Prod.fst <|
    le_trans (le_of_eq (by push_cast; field_simp; ring)) (mul_le_mul_of_nonneg_left often (Nat.cast_nonneg _))
  rw [Fintype.card_fin] at enough
  simp only [Law.iid, Law.pi_map]
  exact enough.map fun results => unzip fun i => (results i).2

namespace Tolerant
variable [NeZero s] [NeZero t] (F : Tolerant t s r)

/-- The position at which a trial wants its new sample `q` to begin, given its guess and its own samples. -/
def request (start : Str t × (Own t s → Sample n (s + 1))) (q : New t s) : Fin n :=
  (start.2 ((F.reuse start.1).source q.1)).1 q.2

/-- The results of all trials. -/
def runTrials (guesses : Trials t m → Str t) (input : Inputs t s m → Sample n (s + 1)) (τ : Trials t m) :
    Bool × Sample n (t * ((s + 1) * s)) :=
  F.outcome (guesses τ) <| Sum.elim (fun u => input (.inl (τ, u))) fun q =>
    serve (·.1 0) (fun i => input (.inr i))
      (fun q => F.request (guesses q.1, fun u => input (.inl (q.1, u))) q.2) (τ, q)

/-- **The reduction.** It knows the noise rate `η`, but not the key. -/
def algorithm (η : ℝ) (input : Inputs t s m → Sample n (s + 1)) : Law (Samples n m (t * ((s + 1) * s))) :=
  ((F.guess η).iid (Trials t m)).map fun guesses => keepAccepted (F.runTrials guesses input)

variable {L : Law (Sample n (s + 1))}

/-- Unless the pool runs out, the trials are independent. -/
theorem close_runTrials (uniform : ∀ j v, L.pr (·.1 j = v) = 1 / n) :
    Close (n * (2 * exp (-m / n)))
      ((L.iid (Inputs t s m)).bind fun input =>
        ((F.guess η).iid (Trials t m)).map fun guesses => F.runTrials guesses input)
      ((F.trial η L).iid (Trials t m)) := by
  have spread (q : New t s) (v : Fin n) : ((F.guess η).prod (L.iid (Own t s))).pr (F.request · q = v) = 1 / n :=
    (Law.ex_congr (F.guess η) fun c =>
      (Law.pr_pi_apply (fun _ => L) ((F.reuse c).source q.1) _).trans (uniform q.2 v)).trans (Law.ex_const ..)
  have served :=
    close_serve_trials (ι := Trials t m) (c := 4 * (t * (s + 1))) L (·.1 0) _ F.request (by simp) (uniform 0) spread
  have many : -(Fintype.card (Trials t m) / n / 3 : ℝ) ≤ -m / n := by
    rw [neg_div, neg_le_neg_iff, div_right_comm]
    refine div_le_div_of_nonneg_right ((le_div_iff₀ three_pos).2 ?_) (Nat.cast_nonneg n)
    have : m * 3 ≤ Fintype.card (Trials t m) := by
      simpa using Nat.mul_le_mul_left m
        (le_trans (by norm_num : 3 ≤ 2 ^ 4) (Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 t)))
    exact_mod_cast this
  convert (served.map fun w τ => F.outcome (w τ).1.1 (Sum.elim (w τ).1.2 (w τ).2)).mono
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.2 many) zero_le_two) (Nat.cast_nonneg n)) using 1
  · rw [Law.bind_map, Law.iid, Law.iid, Law.iid, Law.pi_prod, Law.pi_sumElim,
      Law.pi_uncurry fun _ : Trials t m × Own t s => L]
    simp only [Law.map_bind, Law.bind_bind, Law.prod_bind]
    exact (Law.bind_congr _ fun own => Law.bind_comm ..).trans (Law.bind_comm ..)
  · exact Law.pi_map (fun _ : Trials t m => ((F.guess η).prod (L.iid (Own t s))).bind fun start =>
      (Law.pi fun q => L.cond (·.1 0 = F.request start q)).map fun new => (start, new))
      fun _ w => F.outcome w.1.1 (Sum.elim w.1.2 w.2)

/-- The algorithm returns `m` independent outputs of accepting trials, up to a small error. -/
theorem close_algorithm [NeZero n] (tuned : F.Tuned η θ) (long : minLength t s ≤ n) (x : Str n) :
    Close (n * (2 * exp (-m / n)) + exp (-m)) (((lpnSample (s + 1) θ x).iid (Inputs t s m)).bind (F.algorithm η))
      (((F.output η (lpnSample (s + 1) θ x)).iid (Fin m)).map unzip) :=
  ((F.close_runTrials (pr_lpnSample_apply (terms_le long) x)).map keepAccepted).trans
    (close_keepAccepted (tuned.le_pr_accept long x))

end Tolerant
end GoldreichFromLpn
