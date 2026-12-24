import GoldreichFromLpn.Predicate.Balanced
import GoldreichFromLpn.Reduction.Guess
import GoldreichFromLpn.Reduction.Tuples

/-!
# Producing one output (Section 5.2)

A trial guesses the readings `c`, combines samples by the reuse map that suits `c`, and accepts if the readings come out
as guessed. Its output is then the tuple of the positions that did not cancel, with the label `g c`.
-/

noncomputable section
namespace GoldreichFromLpn.Tolerant
open Complexity Cryptography Finset Function

variable {n r s t : ℕ} (F : Tolerant t s r) {η θ : ℝ}

/-- The predicate `g ∘ π`. -/
def predicate : Str (t * ((s + 1) * s)) → F2 := compose F.g (parity ((s + 1) * s))

variable [NeZero s]

/-- **Step 4.** Whether the trial accepts, and its output, for the guess `c` and the samples `w`. -/
def outcome (c : Str t) (w : Drawn t s → Sample n (s + 1)) : Bool × Sample n (t * ((s + 1) * s)) :=
  (decide (Injective (positions fun i => (w i).1) ∧ ((F.reuse c).read fun i => (w i).2) = c),
    fun j => positions (fun i => (w i).1) ((F.reuse c).arrange j), F.g c)

/-- A trial that is tuned to the noise rate `η`, on samples from `L`. -/
def trial (η : ℝ) (L : Law (Sample n (s + 1))) : Law (Bool × Sample n (t * ((s + 1) * s))) :=
  (F.guess η).bind fun c => ((F.reuse c).draw L Prod.fst).map (F.outcome c)

/-- The output of a trial, conditioned on acceptance. -/
def output (η : ℝ) (L : Law (Sample n (s + 1))) : Law (Sample n (t * ((s + 1) * s))) :=
  ((F.trial η L).cond (·.1 = true)).map Prod.snd

variable [NeZero n]

/-- **Equation (5.4).** Given the guess `c`, the trial accepts with the tuple `a` with a probability proportional to
`Q_θ(c, π(x_a))`. -/
theorem pr_outcome (long : minLength t s ≤ n) (x : Str n) (c : Str t) (E : Sample n _ → Prop) [DecidablePred E] :
    ((((F.reuse c).draw (lpnSample (s + 1) θ x) Prod.fst).map (F.outcome c)).pr fun o => o.1 = true ∧ E o.2) =
      noRepeat n t s * (distinct _ n).ex fun a =>
        if E (a, F.g c) then (F.noisy θ c).mass (parities fun j => x (a j)) else 0 := by
  rw [(F.reuse c).draw_lpnSample (terms_le long), ← (F.reuse c).ex_drawTuples long, Law.pr_map, Law.pr_bind]
  refine Law.ex_congr_support _ fun I mem => ?_
  -- The readings are the true parities plus the errors.
  have readings (e : Drawn t s → F2) : ((F.reuse c).read fun i => ∑ j, x (I i j) + e i) = c ↔
      c + (F.reuse c).read e = parities fun j => x (positions I ((F.reuse c).arrange j)) := by
    rw [← (F.reuse c).read_parity x ((F.reuse c).heads_of_mem_support (terms_le long) mem), ← Pi.add_def,
      ReuseMap.read_add]
    have swap (a b w : Str t) (h : a + w = b) : b + w = a := h ▸ add_add_cancel_right a w
    exact ⟨swap _ _ _, swap _ _ _⟩
  simp only [Law.pr_map, outcome, decide_eq_true_eq, readings, noisy, ReuseMap.noisy, Law.mass_map]
  split_ifs <;> simp [*]

theorem pr_trial (long : minLength t s ≤ n) (x : Str n) (E : Sample n _ → Prop) [DecidablePred E] :
    ((F.trial η (lpnSample (s + 1) θ x)).pr fun o => o.1 = true ∧ E o.2) = noRepeat n t s * (distinct _ n).ex fun a =>
      (F.guess η).ex fun c => if E (a, F.g c) then (F.noisy θ c).mass (parities fun j => x (a j)) else 0 := by
  rw [trial, Law.pr_bind, Law.ex_congr _ fun c => F.pr_outcome long x c E, Law.ex_const_mul, Law.ex_comm]

/-- The guess is tuned to the noise rate `θ` if it becomes uniform when the errors are added. -/
def Tuned (η θ : ℝ) : Prop := (F.guess η).bind (F.noisy θ) = unif (Str t)

theorem tuned_self (nonneg : 0 ≤ η) (small : η ≤ 1 / noiseLimit t s) : F.Tuned η η := (F.guess_spec nonneg small).2

theorem tuned_half : F.Tuned η (1 / 2) :=
  (Law.bind_congr _ fun c => (F.reuse c).noisy_half).trans (Law.bind_const ..)

variable {F}

theorem Tuned.ex_mass (h : F.Tuned η θ) (z : Str t) : ((F.guess η).ex fun c => (F.noisy θ c).mass z) = 1 / 2 ^ t := by
  rw [← Law.mass_bind, h, mass_unif]
  simp

/-- The chance of acceptance does not depend on the key. -/
theorem Tuned.pr_accept (h : F.Tuned η θ) (long : minLength t s ≤ n) (x : Str n) :
    (F.trial η (lpnSample (s + 1) θ x)).pr (·.1 = true) = noRepeat n t s * (1 / 2 ^ t) := by
  simpa only [and_true, ite_true, h.ex_mass, Law.ex_const] using F.pr_trial (η := η) (θ := θ) long x fun _ => True

/-- **Lemma 5.2, first part.** A trial accepts with probability at least `2 ^ (-t - 1)`. -/
theorem Tuned.le_pr_accept (h : F.Tuned η θ) (long : minLength t s ≤ n) (x : Str n) :
    1 / 2 * (1 / 2 ^ t) ≤ (F.trial η (lpnSample (s + 1) θ x)).pr (·.1 = true) :=
  (mul_le_mul_of_nonneg_right (half_le_noRepeat long) (by positivity)).trans (h.pr_accept long x).ge

/-- The accepted tuple `a` is exactly uniform. Given `a`, the guess `c` has the probability
`2 ^ t μ(c) Q_θ(c, π(x_a))`. -/
theorem Tuned.pr_output (h : F.Tuned η θ) (long : minLength t s ≤ n) (x : Str n) (E : Sample n _ → Prop)
    [DecidablePred E] :
    (F.output η (lpnSample (s + 1) θ x)).pr E = (distinct _ n).ex fun a =>
      2 ^ t * (F.guess η).ex fun c => if E (a, F.g c) then (F.noisy θ c).mass (parities fun j => x (a j)) else 0 := by
  have pos : 0 < noRepeat n t s := one_half_pos.trans_le (half_le_noRepeat long)
  rw [output, Law.pr_map, Law.pr_cond (lt_of_lt_of_le (by positivity) (h.le_pr_accept long x)), F.pr_trial long x E,
    h.pr_accept long, Law.ex_const_mul]
  field_simp

variable (F)

/-- **Lemma 5.2 for sparse LPN.** The label is wrong only if more than `r` samples were. -/
theorem close_output (long : minLength t s ≤ n) (nonneg : 0 ≤ η) (small : η ≤ 1 / noiseLimit t s) (x : Str n) :
    Close (2 ^ t * (Fintype.card (Drawn t s) * η) ^ (r + 1)) (F.output η (lpnSample (s + 1) η x))
      (goldreichSample F.predicate x) := by
  classical
  have tuned := F.tuned_self nonneg small
  have wrong (c z : Str t) (ne : F.g z ≠ F.g c) := (Law.mass_le_pr (F.noisy η c) (E := (F.g · ≠ F.g c)) ne).trans
    ((F.tolerates c).pr_noisy_le nonneg (le_one_of_noiseLimit small))
  have κ0 : 0 ≤ (Fintype.card (Drawn t s) * η) ^ (r + 1) := by positivity
  generalize (Fintype.card (Drawn t s) * η) ^ (r + 1) = κ at *
  refine close_of_pr_le fun E => ?_
  rw [tuned.pr_output long, goldreichSample, Law.pr_map, Law.pr_eq,
    ← (distinct (Fin (t * ((s + 1) * s))) n).ex_const (2 ^ t * κ), ← Law.ex_add]
  refine Law.ex_mono _ fun a => ?_
  rw [show (F.predicate fun j => x (a j)) = F.g (parities fun j => x (a j)) from rfl]
  generalize (parities fun j => x (a j)) = z
  calc _ ≤ 2 ^ t * (F.guess η).ex fun c => (F.noisy η c).mass z * (if E (a, F.g z) then 1 else 0) + κ := by
        refine mul_le_mul_of_nonneg_left (Law.ex_mono _ fun c => ?_) (by positivity)
        have := (F.noisy η c).mass_nonneg z
        rcases eq_or_ne (F.g z) (F.g c) with same | ne
        · rw [same]
          split_ifs <;> linarith
        · split_ifs <;> linarith [wrong c z ne]
    _ = _ := by
        rw [Law.ex_add, Law.ex_mul_const, tuned.ex_mass, Law.ex_const]
        field_simp

/-- **Lemma 5.2 for uniform samples.** The guess is unrelated to the tuple, and its value under `g` is almost a fair
coin. -/
theorem close_output_half (long : minLength t s ≤ n) (nonneg : 0 ≤ η) (small : η ≤ 1 / noiseLimit t s) (x : Str n) :
    Close ((Fintype.card (Drawn t s) * η) ^ (r + 1))
      (F.output η (lpnSample (s + 1) (1 / 2) x)) (uniformSample n _) := by
  classical
  have unrelated : F.output η (lpnSample (s + 1) (1 / 2) x) = (distinct _ n).prod ((F.guess η).map F.g) := by
    refine Law.ext_pr fun o => ?_
    rw [F.tuned_half.pr_output long, Law.pr_prod]
    refine Law.ex_congr _ fun a => ?_
    rw [Law.pr_map, Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_congr _ fun c => ?_
    rw [noisy, ReuseMap.noisy_half, mass_unif]
    simp
  have fair : Close ((Fintype.card (Drawn t s) * η) ^ (r + 1))
      (((F.guess η).bind (F.noisy η)).map F.g) ((F.guess η).map F.g) :=
    Close.bind (F.guess η) (f := fun c => (F.noisy η c).map F.g) fun c => by
      simpa using (close_map_map (F.noisy η c) F.g fun _ => F.g c).mono
        ((F.tolerates c).pr_noisy_le nonneg (le_one_of_noiseLimit small))
  rw [F.tuned_self nonneg small, unif_map, balanced_iff.1 F.balanced] at fair
  rw [unrelated]
  exact ((Close.refl _).prod fair.symm).mono (zero_add _).le

end GoldreichFromLpn.Tolerant
