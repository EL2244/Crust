import SumOfPermutations.Simulator.Polynomials

/-!
# Systems of equations that coins can solve

Consider the system `s i = (rule i)(s)`. Suppose that the number `ℓ` of unknowns in a random monomial of each right side
has `E 2^ℓ ≤ 5/3`. Then the right sides form a contraction of the cube `[-1, 1]^ι`, so there is exactly one solution.
Substituting a random monomial for an unknown keeps the mean value at that solution, and shrinks `E 2^ℓ` by the factor
`5/6`.
-/

noncomputable section
namespace SumOfPermutations
variable {ι : Type} {s s' : ι → ℝ} {p p' : Poly ι} {a b : ℚ} {c x y : ℝ}

namespace Monomial

def value (s : ι → ℝ) (m : Monomial ι) : ℝ := (if m.1 then 1 else -1) * (m.2.map s).prod

/-- Two to the number of unknowns. -/
def load (m : Monomial ι) : ℝ := 2 ^ m.2.length

theorem one_le_load (m : Monomial ι) : 1 ≤ load m := one_le_pow₀ one_le_two

theorem value_mul (m m' : Monomial ι) : value s (m.mul m') = value s m * value s m' := by
  obtain ⟨_ | _, l⟩ := m <;> obtain ⟨_ | _, l'⟩ := m' <;> simp [value, mul]

theorem load_mul (m m' : Monomial ι) : load (m.mul m') = load m * load m' := by simp [load, mul, pow_add]

theorem value_cons (sign : Bool) (i : ι) (l : List ι) : value s (sign, i :: l) = s i * value s (sign, l) := by
  simp only [value, List.map_cons, List.prod_cons]; ring

theorem load_cons (sign : Bool) (i : ι) (l : List ι) : load (sign, i :: l) = 2 * load (sign, l) := pow_succ' _ _

theorem abs_value_le (hs : ∀ i, |s i| ≤ 1) : ∀ m : Monomial ι, |value s m| ≤ 1
  | (sign, l) => by
    induction l with
    | nil => cases sign <;> simp [value]
    | cons i l ih => rw [value_cons, abs_mul]; exact mul_le_one₀ (hs i) (abs_nonneg _) ih

theorem abs_value_sub_le (hs : ∀ i, |s i| ≤ 1) (hs' : ∀ i, |s' i| ≤ 1) (near : ∀ i, |s i - s' i| ≤ c) :
    ∀ m : Monomial ι, |value s m - value s' m| ≤ (load m - 1) * c
  | (sign, l) => by
    induction l with
    | nil => simp [value, load]
    | cons i l ih =>
      have hc := (abs_nonneg _).trans (near i)
      have first := mul_le_mul (near i) (abs_value_le hs (sign, l)) (abs_nonneg _) hc
      have rest := mul_le_mul (hs' i) ih (abs_nonneg _) zero_le_one
      rw [← abs_mul, abs_le] at first rest
      have := mul_le_mul_of_nonneg_right (one_le_load (sign, l)) hc
      rw [value_cons, value_cons, load_cons, abs_le]
      constructor <;> linarith [first.1, first.2, rest.1, rest.2]

end Monomial

namespace Poly

/-! ## Values -/

def value (s : ι → ℝ) (p : Poly ι) : ℝ := p.ex (Monomial.value s)

@[simp] theorem value_one : value s one = 1 := by simp [value, one, Monomial.value]
@[simp] theorem value_var (i : ι) : value s (var i) = s i := by simp [value, var, Monomial.value]

@[simp] theorem value_bind {α : Type} (μ : Law α) (f : α → Poly ι) : value s (μ.bind f) = μ.ex fun a => value s (f a) := rfl

@[simp] theorem value_neg : value s (neg p) = -value s p :=
  (p.ex_congr fun ⟨sign, l⟩ => by cases sign <;> simp [Monomial.value]).trans (p.ex_neg _)

@[simp] theorem value_mul : value s (p.mul p') = value s p * value s p' := by
  simp only [value, mul, Law.ex_bind, Law.ex_map, Monomial.value_mul, Law.ex_const_mul, Law.ex_mul_const]

theorem ex_mix (h0 : 0 ≤ c) (h1 : c ≤ 1) (f : Monomial ι → ℝ) : (mix c p p').ex f = c * p.ex f + (1 - c) * p'.ex f := by
  simp [mix, ex_coin h0 h1]

theorem ex_blend (ha : 0 < a) (hb : 0 < b) (f : Monomial ι → ℝ) :
    (blend a p b p').ex f = (a * p.ex f + b * p'.ex f) / (a + b) := by
  have ha : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : (0 : ℝ) < b := by exact_mod_cast hb
  rw [blend]
  push_cast
  rw [ex_mix (by positivity) ((div_le_one (by positivity)).2 (by linarith))]
  field_simp
  ring

theorem value_blend (ha : 0 < a) (hb : 0 < b) : value s (blend a p b p') = (a * value s p + b * value s p') / (a + b) :=
  ex_blend ha hb _

@[simp] theorem value_zero : value s zero = 0 := by simp [zero, value_blend]

theorem value_scale (h0 : 0 ≤ c) (h1 : c ≤ 1) : value s (scale c p) = c * value s p :=
  (ex_mix h0 h1 _).trans (by rw [← value, ← value, value_zero, mul_zero, add_zero])

/-! ## Loads -/

/-- The number `ℓ` of unknowns in a random monomial has `E 2^ℓ ≤ x`. -/
structure Load (p : Poly ι) (x : ℝ) : Prop where
  le : p.ex Monomial.load ≤ x

namespace Load

theorem one_le (h : Load p x) : 1 ≤ x := (p.const_le_ex Monomial.one_le_load).trans h.le
theorem mono (h : Load p x) (le : x ≤ y) : Load p y := ⟨h.le.trans le⟩

protected theorem one : Load (one : Poly ι) 1 := ⟨by simp [one, Monomial.load]⟩
protected theorem var {i : ι} : Load (var i) 2 := ⟨by simp [var, Monomial.load]⟩
protected theorem neg (h : Load p x) : Load (neg p) x := ⟨h.le⟩

protected theorem bind {α : Type} {μ : Law α} {f : α → Poly ι} (h : ∀ a, Load (f a) x) : Load (μ.bind f) x :=
  ⟨μ.ex_le_const fun a => (h a).le⟩

protected theorem mul (h : Load p x) (h' : Load p' y) : Load (p.mul p') (x * y) := by
  constructor
  simp only [mul, Law.ex_bind, Law.ex_map, Monomial.load_mul, Law.ex_const_mul, Law.ex_mul_const]
  exact mul_le_mul h.le h'.le (zero_le_one.trans (p'.const_le_ex Monomial.one_le_load)) (zero_le_one.trans h.one_le)

protected theorem blend (a : ℚ) (h : Load p x) (b : ℚ) (h' : Load p' y) (pos : 0 < a ∧ 0 < b := by norm_num) :
    Load (blend a p b p') ((a * x + b * y) / (a + b)) := by
  have ha : (0 : ℝ) < a := by exact_mod_cast pos.1
  have hb : (0 : ℝ) < b := by exact_mod_cast pos.2
  exact ⟨(ex_blend pos.1 pos.2 _).trans_le (by gcongr; exacts [h.le, h'.le])⟩

protected theorem zero : Load (zero : Poly ι) 1 := (Load.blend 1 .one 1 (.neg .one)).mono (by norm_num)

protected theorem scale (h : Load p x) (h0 : 0 ≤ c) (h1 : c ≤ 1) : Load (scale c p) (c * x + (1 - c) * 1) :=
  ⟨(ex_mix h0 h1 _).trans_le
    (add_le_add (mul_le_mul_of_nonneg_left h.le h0) (mul_le_mul_of_nonneg_left Load.zero.le (sub_nonneg.2 h1)))⟩

theorem unless_zero {test : Bool} (h : Load p x) : Load (if test then zero else p) x := by
  cases test
  exacts [h, Load.zero.mono h.one_le]

end Load

/-! ## The solution -/

/-- `s` solves the system, within the cube. -/
structure Solves (rule : ι → Poly ι) (s : ι → ℝ) : Prop where
  abs_le : ∀ i, |s i| ≤ 1
  eq : ∀ i, value s (rule i) = s i

variable {rule : ι → Poly ι}

/-- The right sides are a contraction. -/
theorem Load.abs_value_sub_le (h : Load p (5 / 3)) (hs : ∀ i, |s i| ≤ 1) (hs' : ∀ i, |s' i| ≤ 1) (hc : 0 ≤ c)
    (near : ∀ i, |s i - s' i| ≤ c) : |value s p - value s' p| ≤ 2 / 3 * c := by
  refine (p.abs_ex_sub_le (Monomial.abs_value_sub_le hs hs' near)).trans ?_
  rw [Law.ex_mul_const, Law.ex_sub, Law.ex_const]
  exact mul_le_mul_of_nonneg_right (by linarith [h.le]) hc

/-- By Banach's fixed point theorem, the system has exactly one solution. -/
theorem existsUnique_solves [Fintype ι] (light : ∀ i, Load (rule i) (5 / 3)) : ∃! s, Solves rule s := by
  let cube := Metric.closedBall (0 : ι → ℝ) 1
  have mem {s : ι → ℝ} : s ∈ cube ↔ ∀ i, |s i| ≤ 1 := mem_closedBall_zero_iff.trans (pi_norm_le_iff_of_nonneg zero_le_one)
  have : IsClosed cube := Metric.isClosed_closedBall
  let step (s : cube) : cube :=
    ⟨fun i => value s.1 (rule i), mem.2 fun i => (rule i).abs_ex_le_const (Monomial.abs_value_le (mem.1 s.2))⟩
  have contracts : ContractingWith (2 / 3) step := ⟨by norm_num, .of_dist_le_mul fun s s' =>
    (dist_pi_le_iff (by positivity)).2 fun i =>
      (light i).abs_value_sub_le (mem.1 s.2) (mem.1 s'.2) dist_nonneg (dist_le_pi_dist s.1 s'.1)⟩
  obtain ⟨s, fixed, -⟩ := contracts.exists_fixedPoint ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (edist_ne_top _ _)
  exact ⟨s, ⟨mem.1 s.2, congrFun (congrArg Subtype.val fixed)⟩, fun s' hs' =>
    congrArg Subtype.val (contracts.fixedPoint_unique' (x := ⟨s', mem.2 hs'.abs_le⟩) (Subtype.ext (funext hs'.eq)) fixed)⟩

/-! ## Substitution -/

theorem Solves.value_expand (hs : Solves rule s) : ∀ m : Monomial ι, value s (m.expand rule) = m.value s
  | (_, []) => rfl
  | (sign, i :: l) => by
    rw [Monomial.value_cons, ← hs.eq]
    simp only [value, Monomial.expand, Law.ex_map, Monomial.value_mul, Law.ex_mul_const]

theorem load_expand (light : ∀ i, Load (rule i) (5 / 3)) :
    ∀ m : Monomial ι, m.2 ≠ [] → (m.expand rule).ex Monomial.load ≤ 5 / 6 * m.load
  | (sign, i :: l), _ => by
    simp only [Monomial.expand, Law.ex_map, Monomial.load_mul, Law.ex_mul_const, Monomial.load_cons]
    linarith [mul_le_mul_of_nonneg_right (light i).le (zero_le_one.trans (Monomial.one_le_load (sign, l)))]

end Poly
end SumOfPermutations
