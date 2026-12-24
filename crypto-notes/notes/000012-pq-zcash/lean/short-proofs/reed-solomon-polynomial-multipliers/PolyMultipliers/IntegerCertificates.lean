import PolyMultipliers.UniformProbability
/-! Integer certificates: what a parameter row claims, and a checker that the kernel can run. -/
open Finset
namespace PolyMultLevels

/-- A fraction `a / b`. -/
abbrev Fr := ℕ × ℕ
noncomputable def Fr.val (x : Fr) : ℝ := x.1 / x.2

/-- `x ≤ 2^(-a/b)` for the exponent `t = (a, b)`. -/
def Below (x : ℝ) (t : Fr) : Prop := x ^ t.2 * 2 ^ t.1 ≤ 1

/-- A round of a row: the error `ε` of the theorem must satisfy `(ε + add) mul ≤ 2^(-target)`.
`mul` collects grinding, rejection, unions and slack; `add` a merged coin or a list term. -/
structure Round where
  add : Fr
  mul : Fr
  target : Fr
def Round.Holds (ρ : Round) (ε : ℝ) : Prop := Below ((ε + ρ.add.val) * ρ.mul.val) ρ.target

/-- How the points are drawn: strata `(size, number of such strata)`; `t` strata of size `n` with the
integer count; `t` of `n` and `t'` of `n'` distinct points; or `t` points out of `n`. -/
inductive Points
  | strata (l : List (ℕ × ℕ))
  | integer (n t : ℕ)
  | two (n t n' t' : ℕ)
  | independent (n t : ℕ)
  | distinct (n t : ℕ)

/-- The bound on `q(Θ)` of `points_strata`, `points_strata_integer` (the checker rejects `Θ < t`),
`points_strata_distinct`, `points_independent`, `points_distinct`. -/
noncomputable def Points.q (Θ : ℕ) : Points → ℝ
  | strata l => ((Θ : ℝ) / (l.map (·.2)).sum) ^ (l.map (·.2)).sum / (l.map fun p => p.1 ^ p.2).prod
  | integer n t => (Θ / t : ℕ) ^ t * (((Θ / t : ℕ) + 1) / (Θ / t : ℕ)) ^ (Θ % t) / n ^ t
  | two n t n' t' => ((range (n + 1)).sup fun x => x.choose t * (Θ - x).choose t' : ℕ) /
      (n.choose t * n'.choose t')
  | independent n t => ((Θ : ℝ) / n) ^ t
  | distinct n t => (Θ.choose t : ℝ) / n.choose t

/-- The number of domain points from which the queries are drawn. -/
def Points.size : Points → ℕ
  | strata l => (l.map fun p => p.1 * p.2).sum
  | integer n t => n * t
  | two n _ n' _ => n + n'
  | independent n _ | distinct n _ => n

/-- The distribution of the challenge. With `given η c`, the bound `𝗉(ν) ≤ c η^(sν)` is an input of the row,
which the checker does not derive. -/
inductive Law
  | uniform | powers | tensor | unscaled | given (η c : Fr)
  deriving DecidableEq

/-- Which clause is in use: the basic clause alone (`a`), the clause for one group (`coprime`), or that clause on `k + 3r` points (`large`). -/
inductive Clause
  | a | coprime | large
  deriving DecidableEq

/-- The end of the inner protocol: the direct test; a second polynomial over `|B₀| = b₀`
with `k₂ = k + d`, `|F°| = f` and `extra` more roots; reading modulo `σ`; or a cleared degree and
an error that are inputs of the row. -/
inductive Inner
  | direct | poly (b₀ β c μ H d extra f : ℕ) | modulo | given (wt : ℕ) (ε : Fr)
  deriving DecidableEq

def Inner.Fits (b k : ℕ) : Inner → Prop
  | poly b₀ β c μ H d _ f => b₀ ^ β = b ∧ f ≤ b₀ ^ c ∧ μ * H = k ∧ (c - 1) * μ ≤ d
  | _ => True

/-- A parameter row: `dom` points in a field of size `b ≤ Q = |K|`, `n ≥ dom` columns counted in `ε₁`
(unqueried points included). `half` selects which threshold is used; an early coin of error `ε₂` adds
`ℓ ε₂` to the first round. -/
structure Shape where
  (n dom b Q k e r As s m w : ℕ)
  law : Law
  clause : Clause
  (offsets half : Bool)
  inner : Inner
  pts : Points
  (first second last : Round)
  (ℓ ℓ' j : ℕ)
  ε₂ : Fr

namespace Shape
variable (x : Shape)
/-- `𝗉(ν) ≤ c η^(sν)` for each law of the challenge, with seeds in all of `K`. -/
def η : Fr := match x.law with
  | .uniform => (1, x.Q) | .powers | .unscaled => (x.w, x.Q) | .tensor => (2, x.Q) | .given η _ => η
def c : Fr := match x.law with
  | .given _ c => c | _ => (1, 1)

/-- The cleared degree of the last equation, and the error of the round of `ζ`. -/
def wt : ℕ := match x.inner with
  | .direct => x.k + x.r - 1 | .poly _ _ _ _ _ d _ _ => x.k + d + x.r - 1
  | .modulo => 2 * x.k + x.r - 2 | .given wt _ => wt
def zeta : Fr := match x.inner with
  | .poly _ β _ _ H _ extra f => (H + β * x.r - 1 + extra, f) | .given _ ε => ε | _ => (0, 1)

/-- The numeric hypotheses of the theorems used. -/
def Fits : Prop :=
  (1 ≤ x.k ∧ 1 ≤ x.e ∧ x.r ≤ 2 * x.e - 2 ∧ x.k + x.e + x.r ≤ x.As) ∧ 1 ≤ x.s ∧ 1 ≤ x.m ∧ 1 ≤ x.w ∧
  x.As ≤ x.dom ∧ x.dom ≤ x.n ∧ x.dom ≤ x.b ∧ x.b ≤ x.Q ∧ x.pts.size ≤ x.dom ∧
  (x.k + x.r ≤ x.wt + 1 ∧ x.inner.Fits x.b x.k) ∧
  (x.e ≤ x.r → x.law = .uniform ∧ ¬ x.offsets) ∧ (x.law = .unscaled → x.e = 1) ∧
  (x.clause = .a → x.m = 1 ∧ x.r < x.e ∧ x.inner = .direct) ∧
  (x.clause = .coprime → x.law ≠ .powers ∧ x.law ≠ .tensor) ∧
  (x.clause = .large → x.k + 3 * x.r ≤ x.As) ∧ (x.half → x.inner = .direct ∧ x.dom = x.n)

def Θ : ℕ := if x.half then max (x.k + x.r) ((x.As + x.k) / 2) - 1 else max (x.As - 1) x.wt

/-- The hypothesis of `list_size` (packing) or of `list_size_through`, for a binomial function `C`. -/
def ListOK (C : ℕ → ℕ → ℕ) : Prop :=
  C x.n (x.k + 2 * x.r) < (x.ℓ + 1) * C x.As (x.k + 2 * x.r) ∨ x.j ≤ x.k + 2 * x.r - 1 ∧
    (x.n - x.j : ℤ) * (x.As - (x.k + 2 * x.r - 1 : ℕ)) <
      (x.ℓ' + 1) * ((x.As - x.j) ^ 2 - (x.n - x.j) * ((x.k + 2 * x.r - 1 : ℕ) - x.j)) ∧
    C x.n x.j * x.ℓ' < (x.ℓ + 1) * C x.As x.j

/-- The row fits the theorems, and its three errors are below their targets, each on its own. -/
def Holds : Prop :=
  x.Fits ∧
  (x.first.add = (x.ℓ * x.ε₂.1, x.ε₂.2) ∧ (x.ε₂.1 = 0 ∨ x.ListOK Nat.choose)) ∧
  x.first.Holds (epsLong x.n x.As x.k x.e x.r fun ν => x.c.val * x.η.val ^ (x.s * ν)) ∧
  x.second.Holds x.zeta.val ∧ x.last.Holds (x.pts.q x.Θ)
end Shape

/-- A short form used in the rows. -/
def p2 (a t : ℕ) : ℕ := a * 2 ^ t

/-! ### The checker -/
noncomputable section
def force {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun m _ => f m.succ) n
lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl
def lin (a l : ℕ) : ℕ := Nat.rec 1 (fun i acc => Nat.mul (Nat.add a i) acc) l
lemma lin_eq (a l : ℕ) : lin a l = a.ascFactorial l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Nat.ascFactorial_succ, ← ih]; rfl
def asc (f : ℕ) : ℕ → ℕ → ℕ := Nat.rec lin (fun _ ih a l => Bool.rec (force (Nat.div l 2) fun h =>
  force (Nat.add a h) fun b => force (Nat.sub l h) fun m => Nat.mul (ih a h) (ih b m)) (lin a l)
  (Nat.ble l 24)) f
lemma asc_eq (f : ℕ) : ∀ a l, asc f a l = a.ascFactorial l := by
  induction f with
  | zero => exact lin_eq
  | succ f ih =>
    intro a l
    show Bool.rec (motive := fun _ => ℕ) (force (l / 2) fun h => force (a + h) fun b => force (l - h) fun m =>
      asc f a h * asc f b m) (lin a l) (Nat.ble l 24) = _
    simp only [force_eq, ih, lin_eq, Nat.ascFactorial_mul_ascFactorial,
      Nat.add_sub_cancel' (Nat.div_le_self _ _)]
    cases l.ble 24 <;> rfl
def ch (n k : ℕ) : ℕ := if k ≤ n then force (min k (n - k)) fun j => force (n - j + 1) fun a =>
  asc 20 a j / asc 20 1 j else 0
lemma ch_eq (n k : ℕ) : ch n k = n.choose k := by
  unfold ch
  split_ifs with h
  · rw [force_eq, force_eq, asc_eq, asc_eq, Nat.one_ascFactorial,
      ← Nat.choose_eq_asc_factorial_div_factorial, Nat.sub_add_cancel (by omega)]
    rcases min_choice k (n - k) with e | e <;> rw [e]
    exact Nat.choose_symm h
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 h)]

def iter (f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, l, s => f^[l] s
  | d + 1, l, s => bif l.ble 1 then f^[l] s else match iter f d (l / 2) s with
    | (a, b, c) => force a fun a => force b fun b => force c fun c => iter f d (l - l / 2) (a, b, c)
lemma iter_eq (f) : ∀ d l s, iter f d l s = f^[l] s
  | 0, _, _ => rfl
  | d + 1, l, s => by
    simp only [iter, force_eq, iter_eq f d, Prod.mk.eta, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.div_le_self _ _), Bool.cond_self]
def step (n Q : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (s.1 + 3, s.2.1 * (n - s.1) / (s.1 + 1) * (n - (s.1 + 1)) / (s.1 + 2) * (n - (s.1 + 2)) / (s.1 + 3),
    (s.2.2 + s.2.1) * Q)
lemma step_iter (n Q a j : ℕ) : (step n Q)^[j] (a, n.choose a, 0) =
    (a + 3 * j, n.choose (a + 3 * j), ∑ ω ∈ range j, n.choose (a + 3 * ω) * Q ^ (j - ω)) := by
  have h : ∀ a, n.choose a * (n - a) / (a + 1) = n.choose (a + 1) := fun a => by
    rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ a.succ_pos]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, step, h, h, h, sum_range_succ, add_mul, sum_mul,
      Nat.add_sub_cancel_left, pow_one]
    refine Prod.ext rfl (Prod.ext rfl (congrArg (· + _) (sum_congr rfl fun ω hω => ?_)))
    rw [mul_assoc, ← pow_succ, Nat.sub_add_comm (mem_range.1 hω).le]

def Round.check (ρ : Round) (ε : Fr) : Bool :=
  force (ε.2 * ρ.add.2 * ρ.mul.2) fun d => d != 0 &&
    ((((ε.1 * ρ.add.2 + ρ.add.1 * ε.2) * ρ.mul.1 * 2 ^ 600 + d - 1) / d) ^ ρ.target.2 *
      2 ^ ρ.target.1).ble ((2 ^ 600) ^ ρ.target.2)
lemma Round.sound {ρ : Round} {ε : Fr} (h : ρ.check ε) {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ ε.val) :
    ρ.Holds y := by
  simp only [check, force_eq, Bool.and_eq_true, bne_iff_ne, Nat.ble_eq] at h
  obtain ⟨hd, h⟩ := h
  generalize 600 = v at h
  set m := (ε.1 * ρ.add.2 + ρ.add.1 * ε.2) * ρ.mul.1 with hm
  set d := ε.2 * ρ.add.2 * ρ.mul.2 with hd'
  have h1 : m * 2 ^ v ≤ (m * 2 ^ v + d - 1) / d * d := by
    have := Nat.lt_div_mul_add (a := m * 2 ^ v + d - 1) (Nat.pos_of_ne_zero hd)
    omega
  generalize (m * 2 ^ v + d - 1) / d = u at h h1
  have h2 : (y + ρ.add.val) * ρ.mul.val ≤ u / 2 ^ v := by
    have a : (ε.2 : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul (left_ne_zero_of_mul hd)
    have b : (ρ.add.2 : ℝ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul (left_ne_zero_of_mul hd)
    refine (mul_le_mul_of_nonneg_right (add_le_add_left hy _) (by unfold Fr.val; positivity)).trans ?_
    rw [Fr.val, Fr.val, Fr.val, div_add_div _ _ a b, div_mul_div_comm, mul_comm (ε.2 : ℝ) ρ.add.1,
      div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hd) (by positivity)]
    exact_mod_cast h1
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold Fr.val; positivity) h2 _)
    (by positivity)).trans ?_
  rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
  exact_mod_cast h

def Points.fr (Θ : ℕ) : Points → Fr
  | strata l => (Θ ^ (l.map (·.2)).sum,
      (l.map (·.2)).sum ^ (l.map (·.2)).sum * (l.map fun p => p.1 ^ p.2).prod)
  | integer n t => ((Θ / t) ^ t * (Θ / t + 1) ^ (Θ % t), (Θ / t) ^ (Θ % t) * n ^ t)
  | two n t n' t' => ((range (n + 1)).sup fun x => ch x t * ch (Θ - x) t', ch n t * ch n' t')
  | independent n t => (Θ ^ t, n ^ t)
  | distinct n t => (ch Θ t, ch n t)
lemma Points.q_eq (Θ : ℕ) (p : Points) : p.q Θ = (p.fr Θ).val := by
  cases p <;> simp only [q, fr, Fr.val, ch_eq, div_pow, ← mul_div_assoc, div_div, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one]

namespace Shape
variable (x : Shape)
/-- an upper bound for `ε₁`: exact for `r < e`; the sum drops its denominators -/
def e1 : Fr := force (ch (x.As - (x.r + 1)) (x.k + x.e - 1)) fun d =>
  (x.c.1 * (ch x.n (x.k + x.e - 1 + (x.r + 1)) * x.η.1 ^ (x.s * (x.r + 1)) + d *
    (iter (step x.n (x.η.2 ^ x.s)) 20 (x.r + 1 - x.e) (x.k + 1, ch x.n (x.k + 1), 0)).2.2),
    x.c.2 * (d * x.η.2 ^ (x.s * (x.r + 1))))
instance (C : ℕ → ℕ → ℕ) : Decidable (x.ListOK C) := by unfold ListOK; infer_instance
instance (b k : ℕ) (i : Inner) : Decidable (i.Fits b k) := by
  cases i <;> unfold Inner.Fits <;> infer_instance
instance : Decidable x.Fits := by unfold Fits; infer_instance
def check : Bool :=
  decide (x.first.add = (x.ℓ * x.ε₂.1, x.ε₂.2) ∧ (x.ε₂.1 = 0 ∨ x.ListOK ch)) &&
  decide x.Fits && decide ((x.r < x.e ∨ x.η.1 = 1) ∧ 0 < x.η.2) &&
  x.first.check x.e1 && x.second.check x.zeta && x.last.check (x.pts.fr x.Θ)

theorem sound (h : x.check) : x.Holds := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, funext₂ ch_eq ▸ h0, Round.sound h4 (by unfold epsLong bin Fr.val; positivity) ?_,
    Round.sound h5 (by unfold Fr.val; positivity) le_rfl,
    Round.sound h6 (by rw [Points.q_eq]; unfold Fr.val; positivity) (Points.q_eq _ _).le⟩
  replace h1 := h1.1
  have hd : (0 : ℝ) < (x.As - (x.r + 1)).choose (x.k + x.e - 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hb : (0 : ℝ) < x.η.2 := by exact_mod_cast h3
  simp only [epsLong, e1, force_eq, iter_eq, ch_eq, step_iter, Fr.val, bin]
  push_cast
  rw [mul_div_mul_comm, add_div, mul_add (_ / _ : ℝ), mul_div_mul_left _ _ hd.ne', sum_div, mul_sum]
  refine add_le_add (le_of_eq (by rw [div_pow]; ring)) (sum_le_sum fun ω hω => ?_)
  have hω := mem_range.1 hω
  rw [h2.resolve_left (by omega), mul_left_comm, show x.k + ω + (2 * ω + 1) = x.k + 1 + 3 * ω by omega,
    show x.s * (x.r + 1) = x.s * (x.e + ω) + x.s * (x.r + 1 - x.e - ω) by
      rw [← mul_add]; congr 1; omega, pow_add, ← pow_mul, mul_div_mul_right _ _ (by positivity),
    Nat.cast_one, one_div, inv_pow, ← div_eq_mul_inv]
  gcongr
  exact div_le_self (by positivity) (by exact_mod_cast Nat.choose_pos (by omega))

theorem sound_all {l : List Shape} (h : l.all check) : ∀ x ∈ l, x.Holds :=
  fun x hx => x.sound (List.all_eq_true.1 h x hx)
end Shape

/-- `ε₁` in rational arithmetic -/
def eps1Q (n As k e r : ℕ) (p : ℕ → ℚ) : ℚ :=
  ch n (k + e - 1 + (r + 1)) / ch (As - (r + 1)) (k + e - 1) * p (r + 1) +
    ∑ ω ∈ range (r + 1 - e), ch n (k + ω + (2 * ω + 1)) / ch (As - (2 * ω + 1)) (k + ω) * p (e + ω)
lemma eps1_cast (n As k e r : ℕ) (p : ℕ → ℚ) : epsLong n As k e r (fun ν => p ν) = eps1Q n As k e r p := by
  simp only [epsLong, eps1Q, bin, ch_eq]
  push_cast
  rfl

lemma running : let Q : ℝ := 2 ^ 64; let η : ℝ := 210 / Q + (1 - 210 / Q) / Q
    epsLong 230685 729 414 106 105 (fun ν => (211 / Q) ^ ν) ≤ 1 / 2 ^ 141 ∧
    epsLong 230685 645 414 116 115 (fun ν => (211 / Q) ^ ν) ≤ 1 / 2 ^ 133 ∧
    epsLong 230685 607 414 97 96 (fun ν => 211 / Q ^ ν) ≤ 1 / 2 ^ 129 ∧
    epsLong 230685 607 414 97 96 (fun ν => 1 / Q ^ ν) ≤ 1 / 2 ^ 137 ∧
    epsLong 230685 569 414 63 91 (fun ν => 1 / Q ^ ν + 210 / Q ^ 93) ≤ 1 / 2 ^ 129 ∧
    epsLong 230685 592 414 71 107 (fun ν => η ^ ν) ≤ 1 / 2 ^ 134 := by
  have h : let Q : ℚ := 2 ^ 64; let η : ℚ := 210 / Q + (1 - 210 / Q) / Q
      eps1Q 230685 729 414 106 105 (fun ν => (211 / Q) ^ ν) ≤ 1 / 2 ^ 141 ∧
      eps1Q 230685 645 414 116 115 (fun ν => (211 / Q) ^ ν) ≤ 1 / 2 ^ 133 ∧
      eps1Q 230685 607 414 97 96 (fun ν => 211 / Q ^ ν) ≤ 1 / 2 ^ 129 ∧
      eps1Q 230685 607 414 97 96 (fun ν => 1 / Q ^ ν) ≤ 1 / 2 ^ 137 ∧
      eps1Q 230685 569 414 63 91 (fun ν => 1 / Q ^ ν + 210 / Q ^ 93) ≤ 1 / 2 ^ 129 ∧
      eps1Q 230685 592 414 71 107 (fun ν => η ^ ν) ≤ 1 / 2 ^ 134 := by decide +kernel
  simp only [← Rat.cast_le (K := ℝ), ← eps1_cast] at h
  push_cast at h
  exact h
end
end PolyMultLevels
