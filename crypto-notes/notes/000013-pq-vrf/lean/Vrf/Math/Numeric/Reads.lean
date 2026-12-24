import Vrf.Math.Numeric.Expr
/-! # Inequalities between closed real terms, by evaluation in the kernel

Instance search reads a real term as an expression: numerals, `π`, casts of closed terms, `+ - * / ⁻¹ ^ |·| max min √ exp log logb`, `if`,
`∑` and `∏` over `range`, and `tail`. A further definition is read by an instance that unfolds it. Then `le p (by decide +kernel)` proves
`u ≤ v` by enclosures on the scale `3^p`, and `all_le` and `all_lt` prove inequalities at each `i < n`. -/
namespace Vrf.Numeric
open Real Finset Ex

/-- The expression `e` has the value `u`. -/
class Reads (u : ℝ) (e : outParam Ex) : Prop where
  eq : e.val 0 = u
namespace Reads
variable {u v : ℝ} {a b : Ex}
theorem via (e : u = v) [h : Reads v a] : Reads u a := e ▸ h
instance ofNat (n : ℕ) [n.AtLeastTwo] : Reads ofNat(n) (int (.ofNat n)) := ⟨Int.cast_natCast n⟩
instance pi : Reads π pi := ⟨rfl⟩
instance zero : Reads 0 (int 0) := ⟨Int.cast_zero⟩
instance one : Reads 1 (int 1) := ⟨Int.cast_one⟩
instance natCast (n : ℕ) : Reads n (int (.ofNat n)) := ⟨Int.cast_natCast n⟩
instance choose (n k : ℕ) : Reads (n.choose k) (int (.ofNat (n.descFactorial k / k.factorial))) :=
  via (congrArg _ (Nat.choose_eq_descFactorial_div_factorial n k))
instance intCast (z : ℤ) : Reads z (int z) := ⟨rfl⟩
instance ratCast (q : ℚ) : Reads q (frac q.num q.den) := ⟨(Rat.cast_def q).symm⟩
instance decimal (m : ℕ) (s : Bool) (e : ℕ) : Reads (OfScientific.ofScientific m s e)
    (frac (OfScientific.ofScientific m s e : ℚ).num (OfScientific.ofScientific m s e : ℚ).den) :=
  ⟨(Rat.cast_def _).symm.trans (Rat.cast_ofScientific m s e)⟩
instance sum (n : ℕ) {f : ℕ → Ex} {g : ℕ → ℝ} [h : ∀ i, Reads (g i) (f i)] : Reads (∑ i ∈ range n, g i) (sum n f) :=
  ⟨sum_congr rfl fun i _ => (h i).eq⟩
instance prod (n : ℕ) {f : ℕ → Ex} {g : ℕ → ℝ} [h : ∀ i, Reads (g i) (f i)] : Reads (∏ i ∈ range n, g i) (prod n f) :=
  ⟨prod_congr rfl fun i _ => (h i).eq⟩
variable [ha : Reads u a]
instance abs : Reads |u| (abs a) := ⟨ha.eq ▸ rfl⟩
instance zpow (n : ℤ) : Reads (u ^ n) (zpow a n) := ⟨ha.eq ▸ rfl⟩
instance neg : Reads (-u) (neg a) := ⟨ha.eq ▸ rfl⟩
instance inv : Reads u⁻¹ (div (int 1) a) := ⟨ha.eq ▸ by simp [Ex.val]⟩
instance exp : Reads (rexp u) (exp a) := ⟨ha.eq ▸ rfl⟩
instance log : Reads (Real.log u) (log a) := ⟨ha.eq ▸ rfl⟩
instance sqrt : Reads √u (sqrt a) := ⟨ha.eq ▸ rfl⟩
instance pow (n : ℕ) : Reads (u ^ n) (pow a n) := ⟨ha.eq ▸ rfl⟩
variable [hb : Reads v b]
instance add : Reads (u + v) (add a b) := ⟨ha.eq ▸ hb.eq ▸ rfl⟩
instance sub : Reads (u - v) (sub a b) := ⟨ha.eq ▸ hb.eq ▸ rfl⟩
instance mul : Reads (u * v) (mul a b) := ⟨ha.eq ▸ hb.eq ▸ rfl⟩
instance div : Reads (u / v) (div a b) := ⟨ha.eq ▸ hb.eq ▸ rfl⟩
instance rpow : Reads (u ^ v) (rpow a b) := ⟨ha.eq ▸ hb.eq ▸ rfl⟩
instance max : Reads (Max.max u v) (Ex.max a b) := ⟨ha.eq ▸ hb.eq ▸ rfl⟩
instance min : Reads (Min.min u v) (Ex.min a b) := ⟨ha.eq ▸ hb.eq ▸ rfl⟩
instance logb : Reads (logb u v) (Ex.div (.log b) (.log a)) := ⟨ha.eq ▸ hb.eq ▸ rfl⟩
instance tail : Reads (tail u v) (Ex.tail a b) := ⟨ha.eq ▸ hb.eq ▸ rfl⟩
instance ite (c : Prop) [Decidable c] : Reads (if c then u else v) (Ex.ite (decide c) a b) :=
  ⟨by by_cases h : c <;> simp [Ex.val, h, ha.eq, hb.eq]⟩
end Reads

theorem le (p : ℕ) {u v : ℝ} {a b : Ex} [ha : Reads u a] [hb : Reads v b] (h : test p false a b ⟨0, 0⟩ = true) : u ≤ v :=
  closed p false a b ha.eq hb.eq h
theorem lt (p : ℕ) {u v : ℝ} {a b : Ex} [ha : Reads u a] [hb : Reads v b] (h : test p true a b ⟨0, 0⟩ = true) : u < v :=
  closed p true a b ha.eq hb.eq h
variable (p : ℕ) {n : ℕ} {u v : ℕ → ℝ} {a b : ℕ → Ex} [ha : ∀ i, Reads (u i) (a i)] [hb : ∀ i, Reads (v i) (b i)]
theorem all_le (h : all (fun i => test p false (a i) (b i) ⟨0, 0⟩) n = true) : ∀ i < n, u i ≤ v i :=
  onRange p n false a b (fun i => (ha i).eq) (fun i => (hb i).eq) h
theorem all_lt (h : all (fun i => test p true (a i) (b i) ⟨0, 0⟩) n = true) : ∀ i < n, u i < v i :=
  onRange p n true a b (fun i => (ha i).eq) (fun i => (hb i).eq) h
theorem natFloor_of {a : ℝ} {n : ℕ} (h : n ≤ a ∧ a < n + 1) : ⌊a⌋₊ = n := (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans h.1)).2 h
end Vrf.Numeric
