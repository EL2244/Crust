import ArbitraryGates.Sums.Amplification
import ArbitraryGates.Sums.Compaction

/-! # Replacing calls by approximations (Section 4.3 and Lemma 8.7)

If every call of a program is replaced by an approximation, the errors add up. We need them to multiply. So we write the
called function as a sum of *grades*: a cheap approximation, followed by corrections that are smaller and smaller, each
twice as expensive as the one before. The program becomes a sum over all ways of giving each call a grade. We keep
the terms in which the expensive grades are rare. The other terms are tiny, and by compaction each grade costs about as
much as the calls themselves.

There are O(log P) grades for P calls. The paper also bounds their number in terms of an exact circuit for the called
function, which we do not need. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {α β ι κ : Type} [Strings α] [Strings β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : α → β → ℝ} {steps : (α × β) × (ι → O.In × O.Out) → ℝ} {E M c r s t : ℕ}

/-! ## Step 1: the grades -/

/-- The grades are the differences between successive approximations, from zero to the function itself. The last grade
need not be cheap, because no call will get it. -/
theorem Approximable.exists_grades (h : Approximable F s E) (function : IsPartialFunction F) (pos : 0 < s)
    (accurate : 8 ≤ E) (last : ℕ) : ∃ D : Fin (last + 1) → α → β → ℝ, (∀ x y, F x y = ∑ i, D i x y) ∧
      (∀ i, NormLE (D i) (2 * (1 / 2 ^ ((2 ^ i.val - 1) * E)))) ∧
      ∀ i, i.val < last → IsSignedSum (fun p : α × β => D i p.1 p.2) (2 ^ i.val * (50000 * s)) := by
  choose amplified cheap close using fun i => h.amplify function pos accurate (Nat.two_pow_pos i)
  let T (i : ℕ) := if i ≤ last then if i = 0 then 0 else amplified i else F
  replace close (i : ℕ) : Within ((2 ^ i - 1) * E) (T i) F := by
    unfold T
    split_ifs with _ zero
    exacts [fun x S => by simpa [zero] using function.normLE x S, (close i).mono (by cost), .refl F]
  replace cheap (i : ℕ) (le : i ≤ last) : IsSignedSum (fun p : α × β => T i p.1 p.2) (2000 * (2 ^ i * s)) := by
    simp only [T, ite_eq_left le]
    split_ifs
    exacts [IsSignedSum.zero.mono (Nat.zero_le _), (cheap i).mono (by cost)]
  refine ⟨fun i x y => T (i + 1) x y - T i x y, fun x y => ?_, fun i => ?_,
    fun i lt => ((cheap (i + 1) lt).difference (cheap i lt.le)).mono (by cost [Nat.pow_succ 2 i])⟩
  · rw [Fin.sum_univ_eq_sum_range fun i => T (i + 1) x y - T i x y, sum_range_sub (T · x y)]
    simp [T]
  · have next := (close (i + 1)).mono (E' := (2 ^ i.val - 1) * E) (Nat.mul_le_mul_right _ (by omega))
    exact ((next.sub (close i)).congr fun x y => by ring).mono (two_mul _).ge

/-! ## Step 2: truncation -/

/-- No grade is given to more calls than its quota allows. -/
def KeepsQuotas (quota : κ → ℕ) (grade : ι → κ) : Prop := ∀ i, size (fun l => grade l = i) ≤ quota i

/-- Among `2 ^ r` calls, the quota of a grade is inversely proportional to its cost. -/
def quota (r : ℕ) (i : Fin (r + 3)) : ℕ := 2 ^ (r + 1) / 2 ^ i.val

/-- The program, with the grades `D` in place of its calls, summed over the gradings that keep the quotas. -/
def truncated (steps : (α × β) × (ι → O.In × O.Out) → ℝ) (D : Fin (r + 3) → O.In → O.Out → ℝ) (x : α) (y : β) : ℝ :=
  ∑ grade, 𝟙[KeepsQuotas (quota r) grade] * withCalls steps (fun l => D (grade l)) x y

/-- If a quota is broken, the calls of that grade alone make the term small. -/
theorem sum_broken_quotas (calls : Fintype.card ι ≤ 2 ^ r) :
    ∑ grade : ι → Fin (r + 3), 𝟙[¬KeepsQuotas (quota r) grade] *
      ∏ l, (2 * (1 / 2 ^ ((2 ^ (grade l).val - 1) * (E + 1))) : ℝ) ≤ 2 ^ (2 * 2 ^ r) * (1 / 2 ^ (2 ^ r * E)) := by
  have heavy (grade : ι → Fin (r + 3)) (broken : ¬KeepsQuotas (quota r) grade) :
      2 ^ r ≤ ∑ l, (2 ^ (grade l).val - 1) := by
    obtain ⟨i, many⟩ := not_forall.1 broken
    rw [not_le, quota, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)] at many
    have few : size (fun l => grade l = i) ≤ 2 ^ r := (card_le_univ _).trans calls
    calc 2 ^ r ≤ size (fun l => grade l = i) * (2 ^ i.val - 1) := by rw [Nat.mul_sub]; omega
      _ ≤ _ := (sum_const_nat fun l hl => by simp_all).ge.trans (sum_le_sum_of_subset (subset_univ _))
  have each (grade : ι → Fin (r + 3)) : 𝟙[¬KeepsQuotas (quota r) grade] *
      ∏ l, (2 * (1 / 2 ^ ((2 ^ (grade l).val - 1) * (E + 1))) : ℝ) ≤
      (∏ l, 2 * (1 / 2) ^ (grade l).val) * (1 / 2 ^ (2 ^ r * E)) := by
    simp only [prod_mul_distrib, ← one_div_pow, prod_pow_eq_pow_sum, prod_const, ← sum_mul, mul_assoc, ← pow_add]
    by_cases kept : KeepsQuotas (quota r) grade
    · rw [ind_neg (not_not.2 kept), zero_mul]
      positivity
    rw [ind_pos kept, one_mul, Nat.mul_succ, Nat.add_comm (_ * E)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add
      (sum_le_sum fun l _ => Nat.le_sub_one_of_lt Nat.lt_two_pow_self) (Nat.mul_le_mul_right E (heavy grade kept))))
      (by positivity)
  have series : ∑ i : Fin (r + 3), (2 * (1 / 2) ^ i.val : ℝ) ≤ 2 ^ 2 := by
    rw [← mul_sum, Fin.sum_univ_eq_sum_range fun i => (1 / 2 : ℝ) ^ i]
    linarith [sum_geometric_two_le (r + 3)]
  refine (sum_le_sum fun grade _ => each grade).trans ?_
  rw [← sum_mul, ← Fintype.prod_sum fun (_ : ι) (i : Fin (r + 3)) => (2 * (1 / 2) ^ i.val : ℝ), prod_const, pow_mul _ 2]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) series _).trans
    (pow_le_pow_right₀ (by norm_num) calls)) (by positivity)

omit [Strings α] [Strings β] in
/-- A program is linear in each call, so the error of the truncation is the sum of the terms that break a quota. -/
theorem within_truncated {D : Fin (r + 3) → O.In → O.Out → ℝ} {E' : ℕ} (total : ∀ x y, O.kernel x y = ∑ i, D i x y)
    (small : ∀ i, NormLE (D i) (2 * (1 / 2 ^ ((2 ^ i.val - 1) * (E + 1)))))
    (norm : ∀ K (a : ι → ℝ), (∀ l, NormLE (K l) (a l)) → NormLE (withCalls steps K) (2 ^ M * ∏ l, a l))
    (calls : Fintype.card ι ≤ 2 ^ r) (enough : E' + (M + 2 * 2 ^ r) ≤ 2 ^ r * E) :
    Within E' (truncated steps D) (withCalls steps fun _ => O.kernel) := by
  have linear (x y) : withCalls steps (fun _ => O.kernel) x y =
      ∑ grade : ι → Fin (r + 3), withCalls steps (fun l => D (grade l)) x y := by
    simp only [withCalls, total, Fintype.prod_sum, mul_sum]
    exact sum_comm
  have dropped := NormLE.sum (I := univ) fun (grade : ι → Fin (r + 3)) _ => (norm _ _ fun l => small (grade l)).smul
    (w := fun _ _ => -𝟙[¬KeepsQuotas (quota r) grade]) (fun _ _ => by rw [abs_neg, abs_ind]) (ind_nonneg _)
  refine (dropped.congr fun x y => ?_).mono ?_
  · rw [linear, truncated, ← sum_sub_distrib]
    exact sum_congr rfl fun grade _ => by by_cases kept : KeepsQuotas (quota r) grade <;> simp [kept]
  simp only [mul_left_comm _ ((2 : ℝ) ^ M), ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_broken_quotas calls) (by positivity)).trans ?_
  rw [← mul_assoc, ← pow_add, ← two_pow_mul_half_pow (M + 2 * 2 ^ r) E']
  exact mul_le_mul_of_nonneg_left (half_pow_le enough) (by positivity)

/-! ## Step 3: the size -/

/-- A signed sum can run through all gradings, by writing each grade as a list of flags of which exactly one is set. -/
theorem isSignedSum_sum_gradings {H : α × (ι → κ → Bool) → ℝ} (h : IsSignedSum H s) :
    IsSignedSum (fun x => ∑ grade : ι → κ, H (x, fun l i => grade l = i))
      (s + Fintype.card ι * (23 * Fintype.card κ + 3) + 2) := by
  have single : HasCirc (fun J : κ → Bool => size J = 1) _ :=
    Circ.of_iff (Circ.and (hasCirc_size_le 1) (Circ.not (hasCirc_size_le 0))) fun J => by omega
  have valid : HasCirc (fun p : α × (ι → κ → Bool) => ∀ l, size (p.2 l) = 1) _ :=
    Circ.all fun l => single.comp (Circ.entry (Circ.snd Circ.id) l)
  have flags (J : κ → Bool) : size J = 1 ↔ ∃ i, (fun i' => decide (i = i')) = J := by
    rw [size, card_eq_one]
    refine exists_congr fun i => Finset.ext_iff.trans ((forall_congr' fun i' => ?_).trans funext_iff.symm)
    cases h : J i' <;> simp [h, eq_comm (a := i)]
  refine (((IsSignedSum.test valid).mul h).sum.congr fun x => ?_).mono (by lengths; linarith)
  refine Fintype.sum_of_injective (fun grade l i => decide (grade l = i))
    (fun grade _ same => funext fun l => Eq.symm (by simpa using congrFun (congrFun same l) (grade l))) _ _
    (fun J other => ?_) fun grade => ?_
  · rw [ind_neg fun all => other ?_, zero_mul]
    choose grade right using fun l => (flags _).1 (all l)
    exact ⟨grade, funext right⟩
  · rw [ind_pos fun l => (flags _).2 ⟨_, rfl⟩, one_mul]

omit [DecidableEq ι] in
/-- The factors of one grade need only as many copies as its quota `t` allows. -/
theorem isSignedSum_one_grade {D : α → ℝ} (cheap : 0 < t → IsSignedSum D s) (short : len α < s) (copies : t * s ≤ c)
    (items : Fintype.card ι * (len α + 1) < c) :
    IsSignedSum (fun x : ι → Bool × α => 𝟙[size (fun l => (x l).1) ≤ t] * ∏ l, if (x l).1 then D (x l).2 else 1)
      (2 ^ 68 * c) := by
  have calls : Fintype.card ι ≤ c := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans items.le
  have test := IsSignedSum.test ((hasCirc_size_le t).comp
    (by gates : HasCirc (fun (x : ι → Bool × α) l => (x l).1) 0))
  obtain rfl | pos := t.eq_zero_or_pos
  · refine (test.congr fun x => (ind_mul_congr fun none => prod_eq_one fun l _ => ?_).trans (mul_one _)).mono (by omega)
    exact ite_eq_right (filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 none)) (mem_univ l))
  obtain ⟨Φ, compact, value⟩ := exists_sparse_product ι (t := t) (cheap pos)
  refine ((test.mul compact).congr fun x => ind_mul_congr fun few => (value x few).symm).mono ?_
  have : t * (s + len α + 1) ≤ 2 * c := by linarith [Nat.mul_le_mul_left t (Nat.succ_le_of_lt short)]
  rw [Nat.mul_assoc sparsity, sparsity]
  omega

/-- The terms that keep the quotas add up to a signed sum, in which each grade costs O(c). -/
theorem isSignedSum_kept [Nonempty κ] {D : κ → α → ℝ} {quota s : κ → ℕ}
    (cheap : ∀ i, 0 < quota i → IsSignedSum (D i) (s i)) (short : ∀ i, len α < s i) (copies : ∀ i, quota i * s i ≤ c)
    (items : Fintype.card ι * (len α + 1) < c) :
    IsSignedSum (fun q : ι → α => ∑ grade, 𝟙[KeepsQuotas quota grade] * ∏ l, D (grade l) (q l))
      (2 ^ 69 * (Fintype.card κ * c)) := by
  have calls : Fintype.card ι ≤ c := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans items.le
  have grades := IsSignedSum.prod univ fun i _ => (isSignedSum_one_grade (cheap i) (short i) (copies i) items).comp
    (by gates : HasCirc (fun (p : (ι → α) × (ι → κ → Bool)) l => (p.2 l i, p.1 l)) 0)
  refine ((isSignedSum_sum_gradings grades).congr fun q => sum_congr rfl fun grade _ => ?_).mono (by cost)
  rw [prod_mul_distrib, prod_ind, prod_comm]
  simp [KeepsQuotas]

/-- With our quotas, each grade costs about as much as `2 ^ r` copies of the first. -/
theorem isSignedSum_truncated {D : Fin (r + 3) → O.In → O.Out → ℝ} (cheap : IsSignedSum steps s)
    (grades : ∀ i, i.val < r + 2 → IsSignedSum (fun p : O.In × O.Out => D i p.1 p.2) (2 ^ i.val * c))
    (calls : Fintype.card ι ≤ 2 ^ r) (short : len (O.In × O.Out) + 1 < c) :
    IsSignedSum (fun p : α × β => truncated steps D p.1 p.2) (s + (2 ^ 70 * (r + 3) + 3) * (2 ^ r * c)) := by
  have items := Nat.mul_lt_mul_of_le_of_lt calls short (Nat.two_pow_pos r)
  have used (i) (pos : 0 < quota r i) : i.val < r + 2 :=
    Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right one_lt_two).1 (Nat.div_pos_iff.1 pos).2)
  have copies (i) : quota r i * (2 ^ i.val * c) ≤ 2 * (2 ^ r * c) := by
    rw [quota, pow_succ 2 r]
    linarith [Nat.mul_le_mul_right c (Nat.div_mul_le_self (2 ^ r * 2) (2 ^ i.val))]
  have kept := isSignedSum_kept (ι := ι) (fun i pos => grades i (used i pos))
    (fun i => lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left c (Nat.two_pow_pos i))) copies (by omega)
  refine ((cheap.mul (kept.comp (Circ.snd Circ.id))).sum.congr fun p => ?_).mono ?_
  · simp only [truncated, withCalls, mul_sum, mul_left_comm]
    exact sum_comm
  · lengths at items ⊢
    linarith [Nat.zero_le (Fintype.card ι * (len O.In + len O.Out))]

/-! ## The lemma -/

/-- **Lemma 8.7.** Let a signed sum do the work of a call at the same price, with the accuracy `E`. Then a program that
costs as much as `2 ^ r` calls has an approximation with `2 ^ r` times this accuracy, and O(r) times its cost. -/
theorem Program.error_reduction (program : Program O F (2 ^ r * O.price)) (function : IsPartialFunction O.kernel)
    (approximable : Approximable O.kernel O.price E) (accurate : 100 ≤ E) (guesses : O.price ≤ O.guessPrice * E) :
    Approximable F (2 ^ 100 * (r + 1) * (2 ^ r * O.price)) (2 ^ r * E) := by
  obtain ⟨ι, _, _, steps, s, M, cheap, rfl, norm, stepCost, callCost, guessCost⟩ := program
  have short := O.short
  have pos : 0 < O.price := by omega
  have calls : Fintype.card ι ≤ 2 ^ r := Nat.le_of_mul_le_mul_left (callCost.trans_eq (mul_comm _ _)) pos
  have guessed : M ≤ 2 ^ r * E := Nat.le_of_mul_le_mul_left
    (by linarith [Nat.mul_le_mul_right M guesses, Nat.mul_le_mul_right E guessCost]) pos
  -- More than twice the accuracy leaves room for the norm of the other steps.
  have better : Approximable O.kernel (6000 * O.price) (2 * E + 2 + 1) :=
    (approximable.amplify (θ := 3) function pos (by omega) (by omega)).mono (by omega) (by omega)
  obtain ⟨D, total, small, grades⟩ := better.exists_grades function (by omega) (by omega) (r + 2)
  refine ⟨truncated steps D, (isSignedSum_truncated cheap grades calls (by lengths; omega)).mono ?_,
    within_truncated total small norm calls (by linarith)⟩
  cost [show s ≤ 2 ^ r * O.price by omega, show r + 3 ≤ 3 * (r + 1) by omega]

end ArbitraryGates
