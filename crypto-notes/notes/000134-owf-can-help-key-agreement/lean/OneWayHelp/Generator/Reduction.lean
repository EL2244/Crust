import OneWayHelp.Generator.Hybrids
import OneWayHelp.Generator.Inversion
import OneWayHelp.Generator.Statement
import Shared.Cryptography.OneWay.Construction

/-!
# The generator and its inverter, at one length

The generator is the library's, which follows Haitner, Reingold and Vadhan, and Mazor and Pass. It gains one bit, and we
iterate it. The reduction needs four small pieces of advice: a step of the iteration, a column, a round of training and
a place in the column. Since it can recognize a preimage, it simply tries them all.
-/

noncomputable section
namespace OneWayHelp.Generator
open Complexity Cryptography Hill Finset

/-! ## The generator -/

section Types
variable (n : ℕ)

/-- The copies of the one-way function. -/
abbrev Copy : Type := Fin (columns n + (3 * n + 1)) × Fin (copies n)
/-- The places of a column. -/
abbrev Place : Type := Fin (3 * n + 1) × Fin (copies n)
/-- The part of the seed that stays the same from step to step. -/
abbrev Public : Type := Hash (3 * n + 1) (copies n) (yield n) × (Copy n → Rows n n)
/-- The part that is renewed: an input for each copy. -/
abbrev Secret : Type := Copy n → Str n
/-- The hashes of the columns have one bit more than the secret part. A layout says which bit goes where. -/
abbrev Layout : Type := Option (Copy n × Fin n) ≃ Fin (columns n) × Fin (yield n)

end Types

variable {n N : ℕ} (φ : Layout n) (f : Str n → Str n) (D : Str N → Bool)

/-- The hashes of the columns, as a new secret and an output bit. -/
def split (z : Fin (columns n) → Str (yield n)) : Secret n × F2 :=
  (fun b j => z (φ (some (b, j))).1 (φ (some (b, j))).2, z (φ none).1 (φ none).2)

theorem law_split : law (split φ) = unif _ := by
  refine law_bijective (Function.bijective_iff_has_inverse.2
    ⟨fun s c a => (φ.symm (c, a)).elim s.2 fun x => s.1 x.1 x.2, fun z => funext₂ fun c a => ?_,
      fun s => by simp [split]⟩)
  have read (o) : Option.elim o (split φ z).2 (fun x => (split φ z).1 x.1 x.2) = z (φ o).1 (φ o).2 := by cases o <;> rfl
  simp only [read, Equiv.apply_symm_apply]

/-- One step of the generator. -/
def next (p : Public n) (s : Secret n) : Secret n × F2 := split φ (generator f (p.1, fun b => (p.2 b, s b))).2

/-- How much more often `D` accepts the first `N` output bits than uniform ones. -/
def bias : ℝ :=
  ((unif (Public n × Secret n)).pr fun s => (D fun j => output (next φ f s.1) j s.2) = true) -
    (unif (Str N)).pr (D · = true)

/-! ## The inverter -/

set_option synthInstance.maxSize 512

/-- The column `c` of step `i`, with the test that `D` gives for it. -/
def column (i : ℕ) (c : Fin (columns n)) :=
  hashedColumn (columnView (Hill.stream f))
    (columnTest (r := copies n) (Hill.stream f) (fun u q => stepTest (next φ f) D i u (q.1, split φ q.2)) c)
    finProdFinEquiv n

/-- Train a forecaster for `k` rounds, and decode with its guesses for the place `p`. -/
def attempt {Ω : Type} [Finite Ω] [Nonempty Ω] {t : ℕ}
    (C : Column (Place n) (Rows n n × Str n) (Rows n n × Str (3 * n + 1)) Ω t) (M ν : ℕ) [NeZero M] (k : ℕ)
    (p : Place n) (y : Str n) : Law (Str n) :=
  (C.train M k).bind fun ls => law fun c => decode (ν := ν) p.1 (fun v => guess (C.forecast M ls p v)) c y

/-- The first candidate whose image is `y`. -/
def firstPreimage (y : Str n) (candidates : List (Str n × Str n)) : Str n :=
  ((candidates.find? fun c => c.2 = y).map fun c => c.1).getD y

/-- Run several inverters, and keep an answer that is right. -/
def tryAll {A : Type} [Finite A] [Coded A] (R : A → Str n → Law (Str n)) (y : Str n) : Law (Str n) :=
  (Law.pi fun a => R a y).map fun x => firstPreimage y ((allOf A).map fun a => (x a, f (x a)))

/-- **The inverter.** Its accuracy is `1 / M`, and its decoder guesses `ν + 1` bits. -/
def inverter (M ν : ℕ) [NeZero M] (y : Str n) : Law (Str n) :=
  tryAll f (fun a : Fin N × Fin (columns n) × Fin (M ^ 2) × Place n =>
    attempt (column φ f D a.1 a.2.1) M ν a.2.2.1 a.2.2.2) y

/-! ## Its success -/

theorem inversionRate_le_tryAll {A : Type} [Finite A] [Coded A] (R : A → Str n → Law (Str n)) (a : A) :
    inversionRate f (R a) ≤ inversionRate f (tryAll f R) := by
  refine Law.ex_mono _ fun v => (Law.pr_pi_apply (fun a => R a (f v)) a _).ge.trans ?_
  rw [tryAll, Law.pr_map]
  refine Law.pr_mono _ fun x right => ?_
  obtain ⟨c, found⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun c : Str n × Str n => c.2 = f v)).2
    ⟨_, List.mem_map_of_mem (f := fun a => (x a, f (x a))) (mem_allOf a), decide_eq_true right⟩)
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
  rw [firstPreimage, found]
  simpa using List.find?_some found

theorem exists_div_card_le {ι : Type} [Fintype ι] {x : ℝ} {g : ι → ℝ} (pos : 0 < x) (h : x ≤ ∑ i, g i) :
    ∃ i, x / Fintype.card ι ≤ g i := by
  refine (exists_le_of_le_expect (nonempty_of_sum_ne_zero (pos.trans_le h).ne') ?_).imp fun _ => And.right
  grw [Fintype.expect_eq_sum_div_card, h]

/-- By the two hybrid arguments, the test for some column notices fresh bits. -/
theorem exists_column {γ : ℝ} (pos : 0 < γ) (h : γ ≤ bias φ f D) (M : ℕ) [NeZero M] :
    ∃ (i : Fin N) (c : Fin (columns n)), ∀ z,
      γ / N / columns n - 1 / 2 ^ n - (column φ f D i c).scarcity M z ≤ (column φ f D i c).advantage M z := by
  obtain ⟨i, step⟩ := exists_div_card_le pos (h.trans (sum_gap_stepTest (next φ f) D).ge)
  rw [Fintype.card_fin] at step
  have same : gap (stepTest (next φ f) D i) (fun s : Public n × Secret n => (s.1, next φ f s.1 s.2)) =
      gap (fun u q => stepTest (next φ f) D i u (q.1, split φ q.2)) (generator f) := by
    refine Law.ex_congr _ fun u => Eq.trans ?_ (ex_unif_equiv (Ω' := Public n × Secret n)
      ⟨fun s => (s.1.1, fun b => (s.1.2 b, s.2 b)), fun s => ((s.1, fun b => (s.2 b).1), fun b => (s.2 b).2),
        fun _ => rfl, fun _ => rfl⟩ _)
    exact Law.ex_congr _ fun s => (ex_unif_comp (law_split φ) _).symm
  obtain ⟨c, hashed⟩ := exists_div_card_le (div_pos pos (Nat.cast_pos.2 i.pos))
    ((step.trans same.le).trans (sum_gap_columnTest (Hill.stream f) _).ge)
  rw [Fintype.card_fin] at hashed
  exact ⟨i, c, fun z => (sub_le_sub_right (sub_le_sub_right hashed _) _).trans (hashedColumn_notices _ _ _ n M z)⟩

/-- At least `n + 1` positions of each copy are fresh, and predictors score on these only by inverting `f`. -/
theorem sum_correlation_le {μ : ℕ} (P : Place n → Rows n n × Str (3 * n + 1) → F2) (large : 4 * μ ≤ n)
    (fine : n ≤ 2 ^ μ) :
    ∑ p, correlation f p.1 (P p) ≤ copies n * (2 * n) + height n * (6 / 2 ^ μ) + 4 * (2 ^ μ) ^ 7 *
      ∑ p, (unif _).ex fun c => (unif (Str n)).pr fun x => f (decode (ν := 3 * μ) p.1 (P p) c (f x)) = f x := by
  have stale : ∑ p : Place n, ((unif (Str n)).pr fun x => ¬Fresh f (4 * μ) p.1 x) ≤ copies n * (2 * n) := by
    rw [Fintype.sum_prod_type_right]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Law.pr_not, sum_sub_distrib]
    have : (n + 1 : ℝ) ≤ ∑ i : Fin (3 * n + 1), (unif (Str n)).pr (Fresh f (4 * μ) i) := by
      rw [← Law.ex_card_filter]
      exact Law.const_le_ex _ fun x => by exact_mod_cast lt_card_fresh f large x
    push_cast
    linarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (copies n))]
  have each (p : Place n) : correlation f p.1 (P p) ≤
      ((unif (Str n)).pr fun x => ¬Fresh f (4 * μ) p.1 x) + 6 / 2 ^ μ + 4 * (2 ^ μ) ^ 7 *
        (unif _).ex fun c => (unif (Str n)).pr fun x => f (decode (ν := 3 * μ) p.1 (P p) c (f x)) = f x := by
    refine (correlation_le (k := 4 * μ) (ν := 3 * μ) f p.1 (P p) (δ := 1 / 2 ^ μ) (by positivity) ?_).trans_eq ?_
    · refine le_of_le_of_eq (b := 2 ^ μ) (by exact_mod_cast fine) ?_
      rw [pow_mul']
      field_simp
    · rw [pow_mul' (2 : ℝ) 3, pow_mul' (2 : ℝ) 4]
      field_simp
      ring
  refine (sum_le_sum fun p _ => each p).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    show Fintype.card (Place n) = height n by simp [height]]
  linarith

/-- The margin `6 n (n + 1)` makes a shortage of fresh bits exponentially rare. -/
theorem exp_margin_le (n : ℕ) : Real.exp (-(2 * (6 * n * (n + 1) : ℝ) ^ 2 / height n)) ≤ 1 / 2 ^ n := by
  have : n * height n ≤ 2 * (6 * n * (n + 1)) ^ 2 := by
    have square : n ≤ n * n := Nat.le_mul_self n
    unfold height copies
    nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 4)]
  exact exp_neg_le_one_div_two_pow
    ((le_div_iff₀ (Nat.cast_pos.2 (by unfold height copies; positivity))).2 (by exact_mod_cast this))

/-- **The inverter succeeds** noticeably often, if `D` has a noticeable bias. -/
theorem le_inversionRate {q μ : ℕ} (hq : 0 < q) (biased : 1 / q ≤ bias φ f D) (large : 4 * μ ≤ n)
    (fine : 12 * (height n + 1) * (q * N * columns n) ≤ 2 ^ μ) :
    1 / (2 ^ μ) ^ 9 ≤ inversionRate f (inverter φ f D (2 ^ μ) (3 * μ)) := by
  obtain ⟨i, c, notices⟩ := exists_column φ f D (by positivity) biased (2 ^ μ)
  obtain ⟨k, hk, accurate⟩ := (column φ f D i c).exists_accurate (u := 6 * n * (n + 1)) (by positivity) notices
  have tall : 12 * (height n + 1) ≤ 2 ^ μ :=
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos hq i.pos) c.pos)).trans fine
  have tall' : (12 * (height n + 1) : ℝ) ≤ 2 ^ μ := by exact_mod_cast tall
  have pos : (0 : ℝ) < 2 ^ μ := by positivity
  -- The forecaster is accurate with probability `2^-μ`.
  have often : (1 / 2 ^ μ : ℝ) ≤ (1 / q / N / columns n - 1 / 2 ^ n) / (height n + 1) -
      Real.exp (-(2 * (6 * n * (n + 1) : ℝ) ^ 2 / height n)) - 3 / (2 ^ μ : ℕ) := by
    have tiny : (1 / 2 ^ n : ℝ) ≤ 1 / 2 ^ μ := one_div_le_one_div_of_le pos (pow_le_pow_right₀ one_le_two (by omega))
    have shared : (1 / 2 ^ n / (height n + 1) : ℝ) ≤ 1 / 2 ^ n := div_le_self (by positivity) (by simp)
    have main : (12 * (1 / 2 ^ μ) : ℝ) ≤ 1 / q / N / columns n / (height n + 1) := by
      have := i.pos
      have := c.pos
      have fine : (12 * (height n + 1) * (q * N * columns n) : ℝ) ≤ 2 ^ μ := by exact_mod_cast fine
      rw [mul_one_div, div_div, div_div, div_div, div_le_div_iff₀ pos (by positivity)]
      linarith
    push_cast
    rw [sub_div, div_eq_mul_one_div 3]
    linarith [exp_margin_le n, one_div_pos.2 pos]
  -- An accurate forecaster inverts at some place.
  have inverts : (1 / 2 ^ μ : ℝ) ≤
      8 * (2 ^ μ) ^ 7 * ∑ p, inversionRate f (attempt (column φ f D i c) (2 ^ μ) (3 * μ) k p) := by
    let P (ls) (p : Place n) (v) : F2 := guess ((column φ f D i c).forecast (2 ^ μ) ls p v)
    have swap (p : Place n) : inversionRate f (attempt (column φ f D i c) (2 ^ μ) (3 * μ) k p) =
        ((column φ f D i c).train (2 ^ μ) k).ex fun ls => (unif _).ex fun a => (unif (Str n)).pr fun x =>
          f (decode (ν := 3 * μ) p.1 (P ls p) a (f x)) = f x := by
      simp only [inversionRate, attempt, Law.pr_bind, pr_law]
      exact (Law.ex_comm ..).trans (Law.ex_congr _ fun ls => Law.ex_comm ..)
    rw [sum_congr rfl fun p _ => swap p, ← Law.ex_sum, ← Law.ex_const_mul]
    refine (often.trans accurate).trans (Law.pr_le_ex _ (fun ls => mul_nonneg (by positivity)
      (sum_nonneg fun p _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)) fun ls good => ?_)
    have short : n ≤ height n :=
      (by omega : n ≤ 3 * n + 1).trans (Nat.le_mul_of_pos_right _ (by unfold copies; positivity))
    have good : (height n : ℝ) - (yield n + 2 * n : ℕ) - 6 * n * (n + 1) < ∑ p, correlation f p.1 (P ls p) := good
    have margin : (height n : ℝ) - (yield n + 2 * n : ℕ) - 6 * n * (n + 1) = copies n * (2 * n) + 1 := by
      unfold height yield copies
      push_cast
      ring
    have slack : (height n * (6 / 2 ^ μ) : ℝ) ≤ 1 / 2 := by rw [← mul_div_assoc, div_le_iff₀ pos]; linarith
    linarith [sum_correlation_le f (P ls) large (by omega)]
  obtain ⟨p, best⟩ := exists_div_card_le (by positivity) ((div_le_iff₀' (by positivity)).2 inverts)
  have tried := inversionRate_le_tryAll f (fun a : Fin N × Fin (columns n) × Fin ((2 ^ μ) ^ 2) × Place n =>
    attempt (column φ f D a.1 a.2.1) (2 ^ μ) (3 * μ) a.2.2.1 a.2.2.2) (i, c, ⟨k, hk⟩, p)
  refine le_trans ?_ (best.trans tried)
  have places : (0 : ℝ) < height n := Nat.cast_pos.2 (by unfold height copies; positivity)
  rw [show Fintype.card (Place n) = height n by simp [height], div_div, div_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  linarith [mul_le_mul_of_nonneg_left (show (8 * height n : ℝ) ≤ 2 ^ μ by linarith) (pow_pos pos 8).le]

end OneWayHelp.Generator
