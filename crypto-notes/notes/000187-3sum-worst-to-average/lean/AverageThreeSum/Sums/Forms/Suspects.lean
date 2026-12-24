import AverageThreeSum.Sums.Forms.Enumerate
import AverageThreeSum.Sums.Forms.Influence
import Shared.Probability.Concentration.Hoeffding

/-!
# From the influences to the triple (Lemma 6.9, last step)

With about `Y²` experiments we can tell which entries have an influence of `1 / Y`. There are at most `4 Y²` such
*suspects*. We try each as the first entry of the triple, and find the other two by sorting.

The paper looks up the first eight entries with a given value. We take only the first, which is wrong with probability
at most `n / |Γ|`.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Finset
open scoped BigOperators Classical

variable {Γ : Type} [AddCommGroup Γ] {n t Y a : ℕ}

/-! ## The procedure -/

/-- Judging by `t` experiments, the influence of `u` is at least `3 / (4 Y)`. -/
def Suspect (Y : ℕ) (results : Fin t → Fin n → Prop) (u : Fin n) : Prop := t * (3 + 4 * Y) ≤ 8 * Y * #{i | results i u}

/-- The triple with these three positions, if they are in increasing order. -/
def asTriple (u v w : Fin n) : Option (Triple n) :=
  if ordered : u < v ∧ v < w then some ⟨fun i => if i = 0 then u else if i = 1 then v else w, ordered⟩ else none

/-- Given the first two positions of a triple, look up an entry that makes up the target. -/
def completeTriple (input : WithTarget Γ n) (u v : Fin n) : Option (Triple n) :=
  (first fun w => input.1 w = input.2 - input.1 u - input.1 v).bind (asTriple u v)

/-- Complete every pair of positions that begins with one of the first `4 Y²` suspects. -/
def completeSuspects (Y : ℕ) (input : WithTarget Γ n) (suspect : Fin n → Prop) (i : Fin (4 * Y ^ 2) × Fin n) :
    Option (Triple n) :=
  (enumerate suspect i.1).bind fun u => completeTriple input u i.2

/-- The lookup finds the right entry, unless its value also occurs earlier. -/
theorem completeTriple_eq {h : Fin n → Γ} {I : Triple n} (earliest : ∀ w < I.val 2, h w ≠ h (I.val 2)) :
    completeTriple (h, tripleSum Γ n h I) (I.val 0) (I.val 1) = some I := by
  have rest : tripleSum Γ n h I - h (I.val 0) - h (I.val 1) = h (I.val 2) := by rw [tripleSum_eq]; abel
  have found : (first fun w => h w = h (I.val 2)) = some (I.val 2) := first_eq_some.2 ⟨rfl, earliest⟩
  simp only [completeTriple, rest, found, Option.bind_some]
  exact (dite_eq_left I.2).trans (congrArg some (Subtype.ext (funext fun i => by fin_cases i <;> rfl)))

variable [Finite Γ] (D : WithTarget Γ n → Law Bool)

/-- The paper's procedure `A_i`, with `Y` in the place of `2 ^ i`. The factor `a` governs the error of its estimates. -/
def trySuspects (Y a : ℕ) (input : WithTarget Γ n) : Law (Set (Triple n)) :=
  ((experiment D input).iid (Fin (16 * Y ^ 2 * a))).map fun results =>
    entries (completeSuspects Y input (Suspect Y results))

/-! ## Its chance of success -/

/-- At every position, the frequency of agreement in the experiments is close to its probability. -/
def Accurate (Y : ℕ) (input : WithTarget Γ n) (results : Fin t → Fin n → Prop) : Prop :=
  ∀ u, |(#{i | results i u} : ℝ) / t - (experiment D input).pr (· u)| < 1 / (8 * Y)

/-- Hoeffding's inequality and the union bound. -/
theorem pr_not_accurate (pos : 0 < Y) (input : WithTarget Γ n) :
    (((experiment D input).iid (Fin (16 * Y ^ 2 * a))).pr fun results => ¬ Accurate D Y input results) ≤
      n * (2 * Real.exp (-(a / 2))) := by
  have somewhere := Law.pr_exists_le_card_mul_const _ fun u : Fin n =>
    Law.hoeffding_frequency (Fin (16 * Y ^ 2 * a)) (experiment D input) (· u) (ε := 1 / (8 * Y)) (by positivity)
  have exponent : (2 * (16 * Y ^ 2 * a : ℕ) * (1 / (8 * Y)) ^ 2 : ℝ) = a / 2 := by
    have : (0 : ℝ) < Y := Nat.cast_pos.2 pos
    push_cast
    field_simp
    ring
  simpa only [Fintype.card_fin, exponent, Accurate, not_forall, not_lt] using somewhere

section
variable {D} {input : WithTarget Γ n} {results : Fin t → Fin n → Prop} (accurate : Accurate D Y input results)
  (some : 0 < t) (pos : 0 < Y)
include accurate some pos

/-- An influence of `1 / Y` makes an entry a suspect, and a suspect has an influence of `1 / (2 Y)`. -/
theorem Accurate.suspect (u : Fin n) :
    (1 ≤ Y * influence D input u → Suspect Y results u) ∧ (Suspect Y results u → 1 ≤ 2 * Y * influence D input u) := by
  have test : Suspect Y results u ↔ (3 + 4 * Y : ℝ) ≤ 8 * Y * (#{i | results i u} / t) := by
    rw [← mul_div_assoc, le_div_iff₀' (Nat.cast_pos.2 some), Suspect]
    norm_cast
  obtain ⟨above, below⟩ := abs_sub_lt_iff.1 (accurate u)
  rw [lt_div_iff₀ (by positivity)] at above below
  rw [test, influence]
  constructor <;> intro _ <;> linarith

/-- So by Bessel's inequality there are few suspects. -/
theorem Accurate.few_suspects : #{u | Suspect Y results u} ≤ 4 * Y ^ 2 := by
  refine Nat.cast_le (α := ℝ).1 ?_
  calc _ = ∑ u, if Suspect Y results u then (1 : ℝ) else 0 := natCast_card_filter ..
    _ ≤ ∑ u, (2 * Y * influence D input u) ^ 2 := by
        refine sum_le_sum fun u _ => ?_
        split_ifs with suspect
        exacts [one_le_pow₀ ((accurate.suspect some pos u).2 suspect), sq_nonneg _]
    _ = (4 * Y ^ 2 : ℕ) * ∑ u, influence D input u ^ 2 := by simp only [mul_pow, ← mul_sum]; norm_num
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) (sum_influence_sq_le D input)

end

variable (some : 0 < a) (enough : n * Real.exp (-(a / 2)) ≤ 1 / 4)
include some enough

/-- A triple whose first entry is influential is found with probability at least 1/2, if the lookup works. -/
theorem trySuspects_finds (pos : 0 < Y) {h : Fin n → Γ} {I : Triple n}
    (influential : 1 ≤ Y * influence D (h, tripleSum Γ n h I) (I.val 0)) (earliest : ∀ w < I.val 2, h w ≠ h (I.val 2)) :
    1 ≤ 2 * (trySuspects D Y a (h, tripleSum Γ n h I)).pr (I ∈ ·) := by
  have missed : (trySuspects D Y a (h, tripleSum Γ n h I)).pr (I ∉ ·) ≤ n * (2 * Real.exp (-(a / 2))) := by
    refine le_trans (Law.pr_mono (Law.pi _) fun results => mt fun accurate => ?_) (pr_not_accurate D pos _)
    obtain ⟨s, early, found⟩ := exists_enumerate _ ((accurate.suspect (by positivity) pos _).1 influential)
    refine ⟨(⟨s, early.trans_le (accurate.few_suspects (by positivity) pos)⟩, I.val 1), ?_⟩
    rw [completeSuspects, found, Option.bind_some, completeTriple_eq earliest]
  rw [Law.pr_not] at missed
  linarith

/-- In a uniform list, the lookup rarely fails. -/
theorem influential_le_listsTarget (pos : 0 < Y) (I : Triple n) :
    ((unif (Fin n → Γ)).pr fun h => 1 ≤ Y * influence D (h, tripleSum Γ n h I) (I.val 0)) ≤
      2 * listsTarget Subtype.val (trySuspects D Y a) I + n / Nat.card Γ := by
  have found : ((unif (Fin n → Γ)).pr fun h =>
      1 ≤ Y * influence D (h, tripleSum Γ n h I) (I.val 0) ∧ ∀ w < I.val 2, h w ≠ h (I.val 2)) ≤
      2 * listsTarget Subtype.val (trySuspects D Y a) I := by
    rw [listsTarget, ← Law.ex_const_mul]
    exact Law.pr_le_ex _ (fun _ => mul_nonneg zero_le_two (Law.pr_nonneg ..))
      fun h ⟨influential, earliest⟩ => trySuspects_finds D some enough pos influential earliest
  have repeated (w : Fin n) : ((unif (Fin n → Γ)).pr fun h => w < I.val 2 ∧ h w = h (I.val 2)) ≤ 1 / Nat.card Γ :=
    (isPart_update (K := fun _ => Γ) w).pr_le fun h =>
      (Law.pr_mono _ fun _ ⟨lt, same⟩ => by simpa [lt.ne'] using same).trans_eq (mass_unif' (h (I.val 2)))
  have rare : ((unif (Fin n → Γ)).pr fun h => ∃ w < I.val 2, h w = h (I.val 2)) ≤ n / Nat.card Γ :=
    (Law.pr_exists_le_card_mul_const _ repeated).trans_eq (by rw [Fintype.card_fin, mul_one_div])
  refine (Law.pr_le_add _ fun h influential => ?_).trans (add_le_add found rare)
  exact or_iff_not_imp_right.2 fun none => ⟨influential, fun w lt same => none ⟨w, lt, same⟩⟩

/-- **Lemma 6.9, for decision with a target.** If the advantage is about `b ^ (-k)`, then for some `i < k` the procedure
that makes about `b ^ (2 i)` experiments finds the triple with probability about `b ^ (i - k)`. -/
theorem exists_trySuspects [Written Γ] [Nonempty (Triple n)] {b k : ℕ} (pos : 0 < b)
    (advantage : 8 ≤ b ^ k * (decisionWithTarget (tripleSum Γ n)).success D) (large : 2 * k * b ^ k * n ≤ Nat.card Γ) :
    ∃ i < k, 1 ≤ (4 * k * b ^ (k - i) : ℕ) * 𝔼 I, listsTarget Subtype.val (trySuspects D (b ^ (i + 1)) a) I := by
  obtain ⟨i, lt, often⟩ := exists_threshold (unif (Triple n × (Fin n → Γ))) (b := b) (k := k)
    (fun p => influence_le_one D (p.2, tripleSum Γ n p.2 p.1) (p.1.val 0))
    (by rw [ex_unif_pair, ← expect_eq_ex, expect_influence]; linarith)
  rw [pr_unif_prod] at often
  have found := (unif (Triple n)).ex_mono (influential_le_listsTarget D some enough (pow_pos pos (i + 1)))
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, Nat.cast_pow] at found
  have rare : (2 * k * b ^ (k - i) * (n / Nat.card Γ) : ℝ) ≤ 1 := by
    have fewer := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (2 * k) (Nat.pow_le_pow_right pos (k.sub_le i)))
    rw [← mul_div_assoc, div_le_one (Nat.cast_pos.2 Nat.card_pos)]
    exact_mod_cast fewer.trans large
  refine ⟨i, lt, ?_⟩
  rw [expect_eq_ex]
  push_cast
  linarith [mul_le_mul_of_nonneg_left found (show (0 : ℝ) ≤ k * b ^ (k - i) by positivity)]

end AverageThreeSum
