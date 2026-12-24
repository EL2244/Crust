import Shared.Complexity.PolyTime.Binary.ZMod

/-! # Real numbers that can be computed in polynomial time

`BTime e q` is the library's way to say that the number `q a`, written in binary, can be computed in polynomial time from the data
`e a`. A real number is computed through rational approximations. Sums and products of such numbers can again be computed. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity

/-- The numerator of `y`, rounded down to `j` binary digits. -/
def roundDown (j : ℕ) (y : ℚ) : ℕ := ⌊2 ^ j * y⌋₊

theorem roundDown_spec {y : ℚ} (nonneg : 0 ≤ y) (j : ℕ) :
    (y : ℝ) - 1 / 2 ^ j ≤ roundDown j y / 2 ^ j ∧ roundDown j y / 2 ^ j ≤ (y : ℝ) := by
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀' (by positivity), div_le_iff₀' (by positivity), roundDown]
  exact ⟨mod_cast (Nat.lt_floor_add_one (2 ^ j * y)).le, mod_cast Nat.floor_le (a := 2 ^ j * y) (by positivity)⟩

universe u v
variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {x y : α → ℝ}

@[ptime] theorem btime_roundDown {j : α → ℕ} {q : α → ℚ} (hj : PTime e j) (hq : BTime e q) :
    BTime e fun a => roundDown (j a) (q a) := by
  simp only [roundDown, ← Int.floor_toNat]
  polytime

/-- From `e a` and `j`, a rational number within `2⁻ʲ` of `x a` can be computed in polynomial time. -/
def PReal (e : α → Tree) (x : α → ℝ) : Prop :=
  ∃ q : (Σ _ : α, ℕ) → ℚ, BTime (ext e fun _ => ℕ) q ∧ ∀ a, |q a - x a.1| ≤ 1 / 2 ^ a.2

namespace PReal

protected theorem congr (h : PReal e x) (eq : ∀ a, y a = x a) : PReal e y := (funext eq : y = x) ▸ h

theorem pull (h : PReal e x) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PReal e' fun a => x (φ a) :=
  let ⟨q, hq, close⟩ := h
  ⟨fun a => q ⟨φ a.1, a.2⟩, hq.pull _ (hφ.ext_map fun _ => ℕ), fun a => close ⟨φ a.1, a.2⟩⟩

/-- The precision may be any positive rational number that has been computed. -/
theorem exists_approx (h : PReal e x) {ε : α → ℚ} (hε : BTime e ε) (pos : ∀ a, 0 < ε a) :
    ∃ q : α → ℚ, BTime e q ∧ ∀ a, |q a - x a| ≤ ε a := by
  obtain ⟨q, hq, close⟩ := h
  obtain ⟨j, hj, digits⟩ := hε.ratDen.exists_length
  refine ⟨fun a => q ⟨a, j a⟩, hq.pull _ (PTime.ptree_ext (ι := fun _ => ℕ) hj), fun a => (close ⟨a, j a⟩).trans ?_⟩
  have numerator : (1 : ℝ) ≤ (ε a).num := by exact_mod_cast Rat.num_pos.2 (pos a)
  rw [Rat.cast_def]
  exact div_le_div₀ (by linarith) numerator (by exact_mod_cast (ε a).den_pos) (by exact_mod_cast (digits a).le)

theorem exists_bound (h : PReal e x) : ∃ b : α → ℚ, BTime e b ∧ ∀ a, 0 ≤ b a ∧ |x a| ≤ b a := by
  obtain ⟨q, hq, close⟩ := h.exists_approx (.const 1) fun _ => one_pos
  refine ⟨fun a => |q a| + 1, by polytime, fun a => ⟨by positivity, ?_⟩⟩
  have near := close a
  push_cast at near ⊢
  linarith [abs_sub_abs_le_abs_sub (x a) (q a), abs_sub_comm (x a) (q a)]

/-- A probability can be approximated by a probability whose denominator is a power of two. -/
theorem exists_dyadic (h : PReal e x) (nonneg : ∀ a, 0 ≤ x a) (le_one : ∀ a, x a ≤ 1) :
    ∃ m : (Σ _ : α, ℕ) → ℕ, BTime (ext e fun _ => ℕ) m ∧
      ∀ a, (m a / 2 ^ (a.2 + 1) : ℝ) ≤ 1 ∧ |m a / 2 ^ (a.2 + 1) - x a.1| ≤ 1 / 2 ^ a.2 := by
  obtain ⟨q, hq, close⟩ := (h.pull _ (ptree_ext (e := e) (ι := fun _ => ℕ))).exists_approx (ε := fun a => 1 / 2 ^ (a.2 + 1))
    (by polytime) fun _ => by positivity
  refine ⟨fun a => roundDown (a.2 + 1) (max 0 (min 1 (q a))), by polytime, fun a => ?_⟩
  have rounding := roundDown_spec (le_max_left 0 (min 1 (q a))) (a.2 + 1)
  have clamped := Set.abs_projIcc_sub_projIcc zero_le_one (c := (q a : ℝ)) (d := x a.1)
  rw [Set.projIcc_of_mem _ ⟨nonneg a.1, le_one a.1⟩, Set.coe_projIcc] at clamped
  have near := abs_le.1 (clamped.trans (close a))
  have halves : (1 : ℝ) / 2 ^ a.2 = 1 / 2 ^ (a.2 + 1) + 1 / 2 ^ (a.2 + 1) := by rw [pow_succ, ← div_div, add_halves]
  push_cast at rounding near
  exact ⟨rounding.2.trans (max_le zero_le_one (min_le_left ..)), abs_le.2 ⟨by linarith, by linarith⟩⟩

@[ptime] theorem ratCast {q : α → ℚ} (hq : BTime e q) : PReal e fun a => (q a : ℝ) :=
  ⟨fun a => q a.1, hq.weaken, fun _ => by rw [sub_self, abs_zero]; positivity⟩

@[ptime] protected theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (hx : PReal e x) (hy : PReal e y) :
    PReal e fun a => if c a then x a else y a := by
  obtain ⟨q, hq, closeX⟩ := hx
  obtain ⟨r, hr, closeY⟩ := hy
  refine ⟨fun a => if c a.1 then q a else r a, by polytime, fun a => ?_⟩
  dsimp only
  split_ifs
  exacts [closeX a, closeY a]

@[ptime] protected theorem add (hx : PReal e x) (hy : PReal e y) : PReal e fun a => x a + y a := by
  have half : BTime (ext e fun _ => ℕ) fun a => (1 / 2 ^ a.2 / 2 : ℚ) := by polytime
  obtain ⟨q, hq, closeX⟩ := (hx.pull _ ptree_ext).exists_approx half fun _ => by positivity
  obtain ⟨r, hr, closeY⟩ := (hy.pull _ ptree_ext).exists_approx half fun _ => by positivity
  refine ⟨fun a => q a + r a, hq.addRat hr, fun a => ?_⟩
  push_cast at closeX closeY ⊢
  rw [add_sub_add_comm]
  linarith [abs_add_le (q a - x a.1) (r a - y a.1), closeX a, closeY a]

theorem abs_mul_sub_mul_le {q r x y δ : ℝ} (hq : |q - x| ≤ δ) (hr : |r - y| ≤ δ) : |q * r - x * y| ≤ δ * (|x| + |y| + δ) := by
  have nonneg := (abs_nonneg _).trans hq
  calc |q * r - x * y| = |(r - y) * x + (q - x) * y + (q - x) * (r - y)| := by congr 1; ring
    _ ≤ |r - y| * |x| + |q - x| * |y| + |q - x| * |r - y| := by
      simpa only [abs_mul] using abs_add_three ((r - y) * x) ((q - x) * y) ((q - x) * (r - y))
    _ ≤ δ * |x| + δ * |y| + δ * δ := by gcongr
    _ = δ * (|x| + |y| + δ) := by ring

@[ptime] protected theorem mul (hx : PReal e x) (hy : PReal e y) : PReal e fun a => x a * y a := by
  obtain ⟨b, hb, boundX⟩ := hx.exists_bound
  obtain ⟨c, hc, boundY⟩ := hy.exists_bound
  have hδ : BTime (ext e fun _ => ℕ) fun a => (1 / 2 ^ a.2 / (b a.1 + c a.1 + 1) : ℚ) := by polytime
  have pos (a : Σ _ : α, ℕ) : (0 : ℚ) < 1 / 2 ^ a.2 / (b a.1 + c a.1 + 1) :=
    div_pos (by positivity) (by linarith [(boundX a.1).1, (boundY a.1).1])
  obtain ⟨q, hq, closeX⟩ := (hx.pull _ ptree_ext).exists_approx hδ pos
  obtain ⟨r, hr, closeY⟩ := (hy.pull _ ptree_ext).exists_approx hδ pos
  refine ⟨fun a => q a * r a, hq.mulRat hr, fun a => ?_⟩
  push_cast at closeX closeY ⊢
  have ⟨sizeX, sizeY⟩ := And.intro (boundX a.1).2 (boundY a.1).2
  have large : (1 : ℝ) ≤ b a.1 + c a.1 + 1 := by linarith [abs_nonneg (x a.1), abs_nonneg (y a.1)]
  have small : (1 / 2 ^ a.2 / (b a.1 + c a.1 + 1) : ℝ) ≤ 1 :=
    (div_le_self (by positivity) large).trans (div_le_self zero_le_one (one_le_pow₀ one_le_two))
  calc _ ≤ _ := abs_mul_sub_mul_le (closeX a) (closeY a)
    _ ≤ (1 / 2 ^ a.2 / (b a.1 + c a.1 + 1) * (b a.1 + c a.1 + 1) : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) ((abs_nonneg _).trans (closeX a))
    _ = 1 / 2 ^ a.2 := div_mul_cancel₀ _ (by linarith)

@[ptime] protected theorem sum {ι : α → Type} [∀ a, Coded (ι a)] {s : ∀ a, Finset (ι a)} {f : ∀ a, ι a → ℝ} (hs : PTime e s)
    (hf : PReal (ext e ι) fun x => f x.1 x.2) : PReal e fun a => ∑ i ∈ s a, f a i := by
  obtain ⟨q, hq, close⟩ := (hf.pull _ ((ptree_ext (e := e) (ι := fun _ => ℕ)).ext_map ι)).exists_approx
    (ε := fun x => 1 / 2 ^ x.1.2 / ((s x.1.1).card + 1)) (by polytime) fun _ => div_pos (by positivity) (Nat.cast_add_one_pos _)
  refine ⟨fun a => ∑ i ∈ s a.1, q ⟨a, i⟩, .sumRat hs.weaken hq, fun a => ?_⟩
  push_cast at close ⊢
  rw [← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_card_nsmul _ _ (1 / 2 ^ a.2 / ((s a.1).card + 1) : ℝ) fun i _ => close ⟨a, i⟩)).trans ?_
  rw [nsmul_eq_mul, mul_div_left_comm]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (Nat.cast_add_one_pos _)).2 (lt_add_one _).le)

end PReal
end EquivalenceEncryption
