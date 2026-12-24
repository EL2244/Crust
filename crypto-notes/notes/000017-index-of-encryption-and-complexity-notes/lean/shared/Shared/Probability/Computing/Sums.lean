import Shared.Probability.Basic
import Shared.Probability.Computing.Digits

/-!
# Computing the tails of a sum of many independent samples

A Chernoff bound on a tail is too large by a factor of ten or so. Where that matters, the kernel can compute the law of
the sum, even for a million terms. We keep a table of lower bounds on its masses, and convolve and round down by repeated
doubling. The table bounds the probability of every event from below, and so, through the complement, from above.

Start from `PackedLaw.uniform`, build with `map`, `add` and `sumIid`, and finish with `Below.pr_lt_le` or
`Below.pr_ge_le` and `decide +kernel`. The file ends with an example. For `n` terms the bounds are too large by
about `n / 2 ^ 66`.
-/

open Finset

namespace Law

/-- The law of the sum of two independent samples. -/
noncomputable def addIndep (μ ν : Law ℕ) : Law ℕ := (μ.prod ν).map fun x => x.1 + x.2

/-- The law of the sum of `n` independent samples. -/
noncomputable def sumIid (μ : Law ℕ) (n : ℕ) : Law ℕ := (μ.iid (Fin n)).map fun x => ∑ i, x i

theorem iid_map_sum {α : Type*} (μ : Law α) (X : α → ℕ) (n : ℕ) :
    ((μ.iid (Fin n)).map fun x => ∑ i, X (x i)) = (μ.map X).sumIid n := by
  simp only [sumIid, iid, pi_map, map_map]

@[simp] theorem sumIid_zero (μ : Law ℕ) : μ.sumIid 0 = Law.pure 0 := by simp [sumIid]

theorem sumIid_succ (μ : Law ℕ) (n : ℕ) : μ.sumIid (n + 1) = μ.addIndep (μ.sumIid n) := by
  ext φ
  rw [sumIid, iid, pi_finCons]
  simp [addIndep, sumIid, ex_prod, Fin.sum_univ_succ]

theorem sumIid_add (μ : Law ℕ) (m n : ℕ) : μ.sumIid (m + n) = (μ.sumIid m).addIndep (μ.sumIid n) := by
  induction m with
  | zero => ext φ; simp [addIndep, ex_prod]
  | succ m ih =>
    rw [add_right_comm, sumIid_succ, sumIid_succ, ih]
    ext φ
    simp [addIndep, ex_prod, add_assoc]

end Law

/-- Lower bounds on the masses of a law on `ℕ`, in units of `2⁻⁷²`. The bound at `offset + i` is digit `i` of `digits`
in base `2 ^ 145`, which leaves room for a product of two entries. -/
structure PackedLaw where
  offset : ℕ
  digits : ℕ

namespace PackedLaw

variable {α ι : Type*} {s t : PackedLaw} {μ ν : Law ℕ}

/-- The entries of the table are at most the masses of `μ`. -/
def Below (t : PackedLaw) (μ : Law ℕ) : Prop := ∀ i, (digit 145 t.digits i : ℝ) ≤ 2 ^ 72 * μ.mass (t.offset + i)

theorem sum_le_mul_pr {ρ : Law α} {S : Finset ι} {g : ι → α} (inj : g.Injective) {c : ι → ℕ} {u : ℝ} (nonneg : 0 ≤ u)
    (le : ∀ i, c i ≤ u * ρ.mass (g i)) {E : α → Prop} (mem : ∀ i ∈ S, E (g i)) : (∑ i ∈ S, c i : ℕ) ≤ u * ρ.pr E := by
  classical
  calc ((∑ i ∈ S, c i : ℕ) : ℝ) ≤ ∑ i ∈ S, u * ρ.mass (g i) := by rw [Nat.cast_sum]; exact sum_le_sum fun i _ => le i
    _ = u * ρ.pr (· ∈ S.image g) := by rw [Law.pr_mem, sum_image fun _ _ _ _ e => inj e, mul_sum]
    _ ≤ u * ρ.pr E := mul_le_mul_of_nonneg_left (ρ.pr_mono (by simpa using mem)) nonneg

/-- Lower bounds on the masses of distinct outcomes, each added in the place of its value of `X`, give lower bounds on
the law of `X`. There are no carries, because a probability is at most one. -/
theorem digit_sum_le {ρ : Law α} (S : Finset ι) {g : ι → α} (inj : g.Injective) {c place : ι → ℕ} {b : ℕ} (room : b < 145)
    (le : ∀ i, (c i : ℝ) ≤ 2 ^ b * ρ.mass (g i)) {X : α → ℕ} {offset : ℕ} (value : ∀ i, X (g i) = offset + place i) (k : ℕ) :
    (digit 145 (∑ i ∈ S, c i * (2 ^ 145) ^ place i) k : ℝ) ≤ 2 ^ b * (ρ.map X).mass (offset + k) := by
  have bound (k : ℕ) : ((∑ i ∈ S with place i = k, c i : ℕ) : ℝ) ≤ 2 ^ b * (ρ.map X).mass (offset + k) := by
    rw [Law.mass_map]
    exact sum_le_mul_pr inj (by positivity) le fun i hi => by rw [value, (mem_filter.mp hi).2]
  rw [digit_sum]
  · exact bound k
  · intro k
    have := (bound k).trans (mul_le_of_le_one_right (by positivity) (Law.mass_le_one _ _))
    exact lt_of_le_of_lt (by exact_mod_cast this) (Nat.pow_lt_pow_right one_lt_two room)

/-! ## Building tables -/

/-- The table of `X ω` for a uniform `ω`. -/
def uniform {Ω : Type*} [Fintype Ω] (X : Ω → ℕ) : PackedLaw := ⟨0, ∑ ω, 2 ^ 72 / Fintype.card Ω * (2 ^ 145) ^ X ω⟩

theorem below_uniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℕ) : (uniform X).Below (law X) :=
  digit_sum_le (ρ := unif Ω) univ Function.injective_id (by norm_num)
    (fun ω => by rw [mass_unif, mul_one_div]; exact Nat.cast_div_le.trans (by rw [Nat.cast_pow, Nat.cast_ofNat]))
    fun ω => (zero_add _).symm

/-- The largest `k` in `[lo, lo + 2 ^ b)` that passes a monotone test. It only serves to trim zeros, so nothing needs to be
proved about it. -/
def bisect (test : ℕ → Bool) : (b lo : ℕ) → ℕ
  | 0, lo => lo
  | b + 1, lo => bif test (lo + 2 ^ b) then bisect test b (lo + 2 ^ b) else bisect test b lo

/-- The number of digits of `x`. -/
def length (x : ℕ) : ℕ := bisect (fun k => Nat.ble 1 (x >>> (145 * k))) 20 0 + 1

/-- The table of a function of a sample. -/
def map (t : PackedLaw) (f : ℕ → ℕ) : PackedLaw :=
  ⟨0, ∑ i ∈ range (length t.digits), digit 145 t.digits i * (2 ^ 145) ^ f (t.offset + i)⟩

theorem Below.map (h : t.Below μ) (f : ℕ → ℕ) : (t.map f).Below (μ.map f) := by
  rw [PackedLaw.map]
  generalize range (length t.digits) = S
  exact digit_sum_le S (add_right_injective t.offset) (c := digit 145 t.digits) (place := fun i => f (t.offset + i)) (b := 72)
    (by norm_num) h (X := f) (offset := 0) fun _ => (zero_add _).symm

/-- The table without its first `k` entries. -/
def drop (t : PackedLaw) (k : ℕ) : PackedLaw := ⟨t.offset + k, t.digits >>> (145 * k)⟩

theorem Below.drop (h : t.Below μ) (k : ℕ) : (t.drop k).Below μ := fun i => by
  simpa only [PackedLaw.drop, digit_shiftRight, add_assoc] using h (k + i)

/-- The table without the zeros at its start. -/
def trim (t : PackedLaw) : PackedLaw :=
  t.drop (bisect (fun k => Nat.beq (t.digits >>> (145 * k) <<< (145 * k)) t.digits) 20 0)

/-- The table of the sum of two independent samples: one multiplication, and rounding. -/
def add (s t : PackedLaw) : PackedLaw :=
  trim ⟨s.offset + t.offset, roundDigits 72 73 (length s.digits + length t.digits) (s.digits * t.digits)⟩

theorem Below.add (hs : s.Below μ) (ht : t.Below ν) : (s.add t).Below (μ.addIndep ν) := by
  refine Below.drop (fun k => ?_) _
  have expand : s.digits * t.digits = ∑ i ∈ range s.digits ×ˢ range t.digits,
      digit 145 s.digits i.1 * digit 145 t.digits i.2 * (2 ^ 145) ^ (i.1 + i.2) := by
    conv_lhs => rw [← sum_digit_mul_pow (w := 145) (by norm_num) (le_refl s.digits),
      ← sum_digit_mul_pow (w := 145) (by norm_num) (le_refl t.digits)]
    rw [sum_mul_sum, sum_product]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [pow_add (2 ^ 145), mul_mul_mul_comm]
  have product : (digit 145 (s.digits * t.digits) k : ℝ) ≤ 2 ^ 144 * (μ.addIndep ν).mass (s.offset + t.offset + k) := by
    rw [expand]
    refine digit_sum_le _ (g := fun i : ℕ × ℕ => (s.offset + i.1, t.offset + i.2)) (fun i j e => ?_) (by norm_num)
      (fun i => ?_) (fun i => add_add_add_comm _ _ _ _) k
    · simpa [Prod.ext_iff] using e
    · rw [Law.mass_prod, Nat.cast_mul]
      exact (mul_le_mul (hs i.1) (ht i.2) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (hs i.1))).trans_eq (by ring)
  have rounded : (digit 145 (roundDigits 72 73 (length s.digits + length t.digits) (s.digits * t.digits)) k : ℝ) * 2 ^ 72 ≤
      digit 145 (s.digits * t.digits) k := by
    exact_mod_cast digit_roundDigits_le (b := 72) (c := 73) (by norm_num) _ _ k
  dsimp only
  linarith

/-- The table of the sum of `n < 2 ^ b` independent samples, by doubling once for each binary digit of `n`. -/
def sumByDoubling (t : PackedLaw) : (b n : ℕ) → PackedLaw
  | 0, _ => uniform fun _ : Unit => 0
  | b + 1, n =>
    let half := t.sumByDoubling b (n / 2)
    if n % 2 = 0 then half.add half else t.add (half.add half)

theorem Below.sumByDoubling (h : t.Below μ) : ∀ b n, n < 2 ^ b → (t.sumByDoubling b n).Below (μ.sumIid n)
  | 0, n, lt => by
    obtain rfl : n = 0 := by omega
    simpa [PackedLaw.sumByDoubling] using below_uniform fun _ : Unit => 0
  | b + 1, n, lt => by
    have half := h.sumByDoubling b (n / 2) (by omega)
    rw [PackedLaw.sumByDoubling]
    split_ifs
    · simpa only [← Law.sumIid_add, show n / 2 + n / 2 = n by omega] using half.add half
    · simpa only [← Law.sumIid_add, ← Law.sumIid_succ, show n / 2 + n / 2 + 1 = n by omega] using h.add (half.add half)

/-- The table of the sum of `n` independent samples. -/
def sumIid (t : PackedLaw) (n : ℕ) : PackedLaw := t.sumByDoubling (n.log2 + 1) n

theorem Below.sumIid (h : t.Below μ) (n : ℕ) : (t.sumIid n).Below (μ.sumIid n) := h.sumByDoubling _ _ Nat.lt_log2_self

/-! ## Reading off tails -/

/-- The sum of all entries. -/
def total (t : PackedLaw) : ℕ := t.digits % (2 ^ 145 - 1)

/-- The sum of the entries at `k` and above. -/
def totalFrom (t : PackedLaw) (k : ℕ) : ℕ := (t.drop (k - t.offset)).total

/-- An upper bound on the probability of a value below `k`. -/
def lowerTail (t : PackedLaw) (k : ℕ) : ℚ := 1 - t.totalFrom k / 2 ^ 72

/-- An upper bound on the probability of a value of at least `k`. -/
def upperTail (t : PackedLaw) (k : ℕ) : ℚ := 1 - (t.total - t.totalFrom k) / 2 ^ 72

theorem Below.sum_le (h : t.Below μ) {n : ℕ} {E : ℕ → Prop} (mem : ∀ i < n, E (t.offset + i)) :
    ((∑ i ∈ range n, digit 145 t.digits i : ℕ) : ℝ) ≤ 2 ^ 72 * μ.pr E :=
  sum_le_mul_pr (add_right_injective t.offset) (by positivity) h fun i hi => mem i (mem_range.mp hi)

theorem Below.total_eq (h : t.Below μ) {n : ℕ} (long : t.digits ≤ n) : t.total = ∑ i ∈ range n, digit 145 t.digits i := by
  have := h.sum_le (n := n) (E := fun _ => True) fun _ _ => trivial
  rw [Law.pr_true, mul_one] at this
  exact mod_eq_sum_digit (by norm_num) long (lt_of_le_of_lt (b := 2 ^ 72) (by exact_mod_cast this) (by norm_num))

theorem Below.pr_lt_le (h : t.Below μ) (k : ℕ) {ε : ℚ} (computed : t.lowerTail k ≤ ε) : μ.pr (· < k) ≤ ε := by
  have rest := h.drop (k - t.offset)
  have := rest.sum_le (n := (t.drop (k - t.offset)).digits) (E := fun x => ¬x < k) fun i _ => by
    simp only [PackedLaw.drop]; omega
  rw [← rest.total_eq le_rfl, Law.pr_not] at this
  refine le_trans ?_ (Rat.cast_le.mpr computed)
  push_cast [lowerTail, totalFrom]
  linarith

theorem Below.pr_ge_le (h : t.Below μ) (k : ℕ) {ε : ℚ} (computed : t.upperTail k ≤ ε) : μ.pr (k ≤ ·) ≤ ε := by
  have split : t.total = ∑ i ∈ range (k - t.offset), digit 145 t.digits i + t.totalFrom k := by
    rw [h.total_eq (Nat.le_add_left _ (k - t.offset)), totalFrom,
      (h.drop _).total_eq (n := t.digits) (Nat.shiftRight_le _ _), sum_range_add]
    simp only [PackedLaw.drop, digit_shiftRight]
  have := h.sum_le (n := k - t.offset) (E := fun x => ¬k ≤ x) fun i _ => by omega
  rw [Law.pr_not] at this
  refine le_trans ?_ (Rat.cast_le.mpr computed)
  rw [upperTail, split]
  generalize ∑ i ∈ range (k - t.offset), digit 145 t.digits i = low at this
  push_cast
  linarith

/-- The sum of a thousand dice with faces `0, …, 5` reaches `2700` with probability below `0.00011`. -/
example : ((unif (Fin 6)).iid (Fin 1000)).pr (fun x => 2700 ≤ ∑ i, (x i : ℕ)) ≤ (11 / 100000 : ℚ) := by
  rw [← Law.pr_map _ (fun x : Fin 1000 → Fin 6 => ∑ i, (x i : ℕ)) (2700 ≤ ·), Law.iid_map_sum]
  exact ((below_uniform fun x : Fin 6 => x).sumIid 1000).pr_ge_le 2700 (by decide +kernel)

end PackedLaw
