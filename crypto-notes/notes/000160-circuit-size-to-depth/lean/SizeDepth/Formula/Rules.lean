import SizeDepth.Formula.Expr

/-! Values and costs of formulas that are built from smaller ones. -/

namespace SizeDepth

open Complexity Finset

variable {A B : Type*} [CommRing A] [CommRing B]

@[simp] theorem ofBit_false : (ofBit false : A) = 0 := rfl
@[simp] theorem ofBit_true : (ofBit true : A) = 1 := rfl

theorem ofBit_decide (P : Prop) [Decidable P] : (ofBit (decide P) : A) = if P then 1 else 0 := by simp [ofBit]

@[simp] theorem map_ofBit (φ : A →+* B) (b : Bool) : φ (ofBit b) = ofBit b := by cases b <;> simp

@[simp] theorem ofBit_eq_one {b : Bool} : (ofBit b : F2) = 1 ↔ b = true := by cases b <;> decide

@[simp] theorem ofBit_decide_eq_one : ∀ c : F2, ofBit (decide (c = 1)) = c := by decide

namespace Expr

variable {ν ν' ι κ : Type} (a b : Expr ν ι) {s c n : ℕ}

@[simp] theorem add_eq : add a b = a + b := rfl
@[simp] theorem mul_eq : mul a b = a * b := rfl

/-! ## Substitution -/

section
variable (f : ι → Expr ν κ)

@[simp] theorem subst_const (v : Bool) : (const v).subst f = const v := rfl
@[simp] theorem subst_zero : subst f 0 = 0 := rfl
@[simp] theorem subst_one : subst f 1 = 1 := rfl
@[simp] theorem subst_var (i : ι) : (var i).subst f = f i := rfl
@[simp] theorem subst_guess (m : ν) (j : ℕ) : (guess m j).subst f = guess m j := rfl
@[simp] theorem subst_add : (a + b).subst f = a.subst f + b.subst f := rfl
@[simp] theorem subst_mul : (a * b).subst f = a.subst f * b.subst f := rfl
@[simp] theorem subst_sum (m : ν) (k : ℕ) : (sum m k a).subst f = sum m k (a.subst f) := rfl

@[simp] theorem subst_ite (P : Prop) [Decidable P] : (if P then a else b).subst f = if P then a.subst f else b.subst f :=
  apply_ite ..

@[simp] theorem subst_subst {μ : Type} (g : κ → Expr ν μ) : (a.subst f).subst g = a.subst fun i => (f i).subst g := by
  induction a <;> simp [*]

@[simp] theorem subst_sumRange (g : ℕ → Expr ν ι) : (sumRange n g).subst f = sumRange n fun i => (g i).subst f := by
  have (g : ℕ → Expr ν ι) (k i) : (tree (· + ·) g k i).subst f = tree (· + ·) (fun i => (g i).subst f) k i := by
    induction k generalizing i <;> simp [tree, *]
  simp [sumRange, this]

@[simp] theorem subst_prodRange (g : ℕ → Expr ν ι) : (prodRange n g).subst f = prodRange n fun i => (g i).subst f := by
  have (g : ℕ → Expr ν ι) (k i) : (tree (· * ·) g k i).subst f = tree (· * ·) (fun i => (g i).subst f) k i := by
    induction k generalizing i <;> simp [tree, *]
  simp [prodRange, this]

theorem sumRange_ne_var {g : ℕ → Expr ν ι} {i : ι} (h : ∀ j, g j ≠ var i) : sumRange n g ≠ var i := by
  rw [sumRange]
  cases Nat.clog 2 n <;> rw [tree]
  · split; exacts [h _, nofun]
  · exact nofun

end

/-! ## Values -/

section
variable [DecidableEq ν] (x : ι → A) (γ : ν → List Bool)

@[simp] theorem eval_const (v : Bool) : (const v).eval x γ = ofBit v := rfl
@[simp] theorem eval_zero : eval 0 x γ = 0 := rfl
@[simp] theorem eval_one : eval 1 x γ = 1 := rfl
@[simp] theorem eval_var (i : ι) : (var i).eval x γ = x i := rfl
@[simp] theorem eval_guess (m : ν) (j : ℕ) : (guess m j).eval x γ = ofBit ((γ m).getD j false) := rfl
@[simp] theorem eval_add : (a + b).eval x γ = a.eval x γ + b.eval x γ := rfl
@[simp] theorem eval_mul : (a * b).eval x γ = a.eval x γ * b.eval x γ := rfl
theorem eval_sum (m : ν) (k : ℕ) :
    (sum m k a).eval x γ = ∑ y : Fin k → Bool, a.eval x (Function.update γ m (List.ofFn y)) := rfl

@[simp] theorem eval_ite (P : Prop) [Decidable P] : (if P then a else b).eval x γ = if P then a.eval x γ else b.eval x γ := by
  split <;> rfl

@[to_additive]
theorem prod_tree {M : Type*} [CommMonoid M] {op : Expr ν ι → Expr ν ι → Expr ν ι} (φ : Expr ν ι → M)
    (h : ∀ a b, φ (op a b) = φ a * φ b) (f : ℕ → Expr ν ι) (k i : ℕ) :
    φ (tree op f k i) = ∏ j ∈ range (2 ^ k), φ (f (i * 2 ^ k + j)) := by
  induction k generalizing i with
  | zero => simp [tree]
  | succ k ih =>
    rw [tree, h, ih, ih, Nat.pow_succ, Nat.mul_two, prod_range_add]
    congr 1 <;> exact prod_congr rfl fun j _ => congrArg (fun i => φ (f i)) (by grind)

theorem filter_lt_range_two_pow_clog : (range (2 ^ Nat.clog 2 n)).filter (· < n) = range n := by
  have := Nat.le_pow_clog Nat.one_lt_two n
  ext i
  simp only [mem_filter, mem_range]
  omega

@[simp] theorem eval_sumRange (f : ℕ → Expr ν ι) : (sumRange n f).eval x γ = ∑ i ∈ range n, (f i).eval x γ := by
  rw [sumRange, sum_tree (eval · x γ) fun _ _ => rfl, ← filter_lt_range_two_pow_clog (n := n), sum_filter]
  simp

@[simp] theorem eval_prodRange (f : ℕ → Expr ν ι) : (prodRange n f).eval x γ = ∏ i ∈ range n, (f i).eval x γ := by
  rw [prodRange, prod_tree (eval · x γ) fun _ _ => rfl, ← filter_lt_range_two_pow_clog (n := n), prod_filter]
  simp

/-- Evaluation commutes with ring homomorphisms. -/
theorem map_eval (φ : A →+* B) : φ (a.eval x γ) = a.eval (fun i => φ (x i)) γ := by
  induction a generalizing γ <;> simp [eval_sum, *]

/-- Substituting formulas whose values do not depend on the summation variables. -/
theorem eval_subst {f : ι → Expr ν κ} {y : κ → A} (h : ∀ i γ, (f i).eval y γ = x i) :
    (a.subst f).eval y γ = a.eval x γ := by
  induction a generalizing γ <;> simp [eval_sum, *]

/-- Substituting into an ordinary formula, which has no summation variables of its own. -/
theorem eval_subst_rename (a : Expr Empty κ) (f : κ → Expr ν ι) :
    ((a.rename Empty.elim).subst f).eval x γ = a.eval (fun i => (f i).eval x γ) Empty.elim := by
  induction a with
  | guess m _ | sum m _ _ => exact m.elim
  | _ => simp only [rename]; simp [*]

/-- Substituting under a large sum formulas that do not depend on its summation variable. -/
theorem eval_subst_sum (a : Expr Unit κ) (m : ν) (k : ℕ) {f : κ → Expr ν ι} {X : κ → A}
    (h : ∀ i y, (f i).eval x (Function.update γ m y) = X i) (γ' : Unit → List Bool) :
    (((sum () k a).rename fun _ => m).subst f).eval x γ = (sum () k a).eval X γ' := by
  have (y : _) : ((a.rename fun _ => m).subst f).eval x (Function.update γ m y) = a.eval X (Function.update γ' () y) := by
    induction a generalizing y <;> simp only [rename] <;> simp [eval_sum, *]
  exact sum_congr rfl fun y _ => this _

end

/-! ## Costs -/

@[simp] theorem cost_const (v : Bool) : (const v : Expr ν ι).cost s = 0 := rfl
@[simp] theorem cost_zero : (0 : Expr ν ι).cost s = 0 := rfl
@[simp] theorem cost_one : (1 : Expr ν ι).cost s = 0 := rfl
@[simp] theorem cost_var (i : ι) : (var i : Expr ν ι).cost s = 0 := rfl
@[simp] theorem cost_guess (m : ν) (j : ℕ) : (guess m j : Expr ν ι).cost s = 0 := rfl
@[simp] theorem cost_add : (a + b).cost s = s + max (a.cost s) (b.cost s) := rfl
@[simp] theorem cost_mul : (a * b).cost s = s + max (a.cost s) (b.cost s) := rfl
@[simp] theorem cost_sum (m : ν) (k : ℕ) : (sum m k a).cost s = s + k + a.cost s := rfl

@[simp] theorem cost_rename (ρ : ν → ν') : (a.rename ρ).cost s = a.cost s := by
  induction a <;> simp only [rename] <;> simp [*]

variable {a b} in
theorem cost_add_le (ha : a.cost s ≤ c) (hb : b.cost s ≤ c) : (a + b).cost s ≤ s + c := Nat.add_le_add_left (max_le ha hb) s

variable {a b} in
theorem cost_mul_le (ha : a.cost s ≤ c) (hb : b.cost s ≤ c) : (a * b).cost s ≤ s + c := Nat.add_le_add_left (max_le ha hb) s

variable {a b} in
theorem cost_ite_le {P : Prop} [Decidable P] (ha : a.cost s ≤ c) (hb : b.cost s ≤ c) : (if P then a else b).cost s ≤ c := by
  split <;> assumption

theorem cost_subst_le {f : ι → Expr ν κ} (h : ∀ i, (f i).cost s ≤ c) : (a.subst f).cost s ≤ a.cost s + c := by
  induction a with
  | var i => simpa using h i
  | const | guess => simp
  | _ => simp only [add_eq, mul_eq, subst_add, subst_mul, subst_sum, cost_add, cost_mul, cost_sum]; omega

theorem cost_tree_le {op : Expr ν ι → Expr ν ι → Expr ν ι} {f : ℕ → Expr ν ι}
    (hop : ∀ a b, (op a b).cost s = s + max (a.cost s) (b.cost s)) (h : ∀ i, (f i).cost s ≤ c) (k i : ℕ) :
    (tree op f k i).cost s ≤ s * k + c := by
  induction k generalizing i with
  | zero => simpa [tree] using h i
  | succ k ih =>
    have := max_le (ih (2 * i)) (ih (2 * i + 1))
    rw [tree, hop, Nat.mul_succ]
    omega

/-- A sum of at most `2 ^ k` terms adds `k` levels. -/
theorem cost_sumRange_le {f : ℕ → Expr ν ι} {k : ℕ} (hn : n ≤ 2 ^ k) (h : ∀ i < n, (f i).cost s ≤ c) :
    (sumRange n f).cost s ≤ s * k + c :=
  (cost_tree_le (c := c) (fun _ _ => rfl) (fun i => by split <;> simp [*]) _ _).trans <| by
    gcongr; exact Nat.clog_le_of_le_pow hn

/-- A product of at most `2 ^ k` factors adds `k` levels. -/
theorem cost_prodRange_le {f : ℕ → Expr ν ι} {k : ℕ} (hn : n ≤ 2 ^ k) (h : ∀ i < n, (f i).cost s ≤ c) :
    (prodRange n f).cost s ≤ s * k + c :=
  (cost_tree_le (c := c) (fun _ _ => rfl) (fun i => by split <;> simp [*]) _ _).trans <| by
    gcongr; exact Nat.clog_le_of_le_pow hn

end Expr

end SizeDepth
