import ConcreteGap.Cut.Certificate.Slots
import ConcreteGap.Cut.Rule.Weighting

/-!
# Numbers as weightings

The slots of a number put weights on the places `0, 1, 2, …`. We say what the arithmetic does to the weighted sum of a
function. In a product the places add up, which is why one multiplication computes a convolution.
-/

noncomputable section
namespace ConcreteGap.Certificate
open Finset
open scoped ENNReal

/-- The places of `x`, weighted by its digits. -/
def digits (w x : ℕ) : Weighting ℕ := .of fun i => slot w x i

/-- Each slot of `x` uses at most `b` of its `w` bits. -/
def Light (w b x : ℕ) : Prop := ∀ i, slot w x i < 2 ^ b

/-- The slots of `y` add up to at most `2 ^ t`. -/
def Modest (w t y : ℕ) : Prop := ∀ n, ∑ i ∈ range n, slot w y i ≤ 2 ^ t

variable {w b t x y n : ℕ} {ι α β : Type}

@[simp] theorem digits_zero (w : ℕ) (f : ℕ → ℝ≥0∞) : (digits w 0).sum f = 0 := by simp [digits]

theorem digits_le {f g : ℕ → ℝ≥0∞} (k : ℕ) (le : ∀ i, slot w y i * f i ≤ slot w x (k + i) * g (k + i)) :
    (digits w y).sum f ≤ (digits w x).sum g :=
  (ENNReal.tsum_le_tsum le).trans
    (ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective k) fun i => slot w x i * g i)

theorem tsum_shift (k : ℕ) (c : ℕ → ℕ) (f : ℕ → ℝ≥0∞) :
    ∑' j, (if k ≤ j then c (j - k) else 0 : ℕ) * f j = ∑' i, c i * f (i + k) := by
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := k), sum_eq_zero fun j mem => by simp [mem_range.1 mem]]
  simp

theorem digits_shiftLeft (w x k : ℕ) (f : ℕ → ℝ≥0∞) :
    (digits w (x <<< (w * k))).sum f = (digits w x).sum fun i => f (i + k) := by
  simp only [digits, Weighting.sum_of, slot_shiftLeft]
  exact tsum_shift k (slot w x) f

theorem digits_single (small : x < 2 ^ w) (k : ℕ) (f : ℕ → ℝ≥0∞) : (digits w (x <<< (w * k))).sum f = x * f k := by
  simp only [digits, Weighting.sum_of, slot_single small]
  rw [tsum_eq_single k fun i ne => by simp [ne.symm], ite_eq_left rfl]

theorem digits_linear {s : Finset ι} {c z : ι → ℕ} (slots : ∀ i, slot w x i = ∑ a ∈ s, c a * slot w (z a) i)
    (f : ℕ → ℝ≥0∞) : (digits w x).sum f = ∑ a ∈ s, c a * (digits w (z a)).sum f := by
  simp only [digits, Weighting.sum_of, slots, Nat.cast_sum, Nat.cast_mul, ← ENNReal.tsum_mul_left, mul_comm _ (f _),
    mul_left_comm _ (f _)]
  exact (Weighting.of f).sum_finset s _

namespace Light

theorem zero : Light w b 0 := fun i => by simp

theorem mono (light : Light w b x) (le : b ≤ t) : Light w t x := fun i => (light i).trans_le (Nat.pow_le_pow_right two_pos le)

theorem of_lt (small : x < 2 ^ b) : Light w b x := fun _ => ((Nat.mod_le _ _).trans (Nat.shiftRight_le _ _)).trans_lt small

theorem shiftLeft (light : Light w b x) (k : ℕ) : Light w b (x <<< (w * k)) := fun i => by
  rw [slot_shiftLeft]
  split
  exacts [light _, Nat.two_pow_pos b]

theorem shiftRight (light : Light w b x) (k : ℕ) : Light w b (x >>> (w * k)) := fun i => slot_shiftRight .. ▸ light (k + i)

theorem and (light : Light w b x) (m : ℕ) : Light w b (x &&& m) := fun i =>
  slot_and w x m i ▸ Nat.and_le_left.trans_lt (light i)

/-- The sum of two light numbers does not overflow, so their weights add up. -/
theorem add (hx : Light w b x) (hy : Light w b y) (room : b + 1 ≤ w) :
    Light w (b + 1) (x + y) ∧ ∀ f, (digits w (x + y)).sum f = (digits w x).sum f + (digits w y).sum f := by
  have bound (i : ℕ) : slot w x i + slot w y i < 2 ^ (b + 1) := by have := hx i; have := hy i; omega
  have slots := slot_add fun i => (bound i).trans_le (Nat.pow_le_pow_right two_pos room)
  exact ⟨fun i => slots i ▸ bound i, fun f => by simp [digits, slots, add_mul, ENNReal.tsum_add]⟩

/-- A combination with small coefficients does not overflow. -/
theorem linear {s : Finset ι} {c z : ι → ℕ} (light : ∀ a, Light w b (z a)) (small : ∑ a ∈ s, c a ≤ 2 ^ t) (room : b + t ≤ w) :
    Light w (b + t) (∑ a ∈ s, c a * z a) ∧ ∀ i, slot w (∑ a ∈ s, c a * z a) i = ∑ a ∈ s, c a * slot w (z a) i := by
  have bound (i : ℕ) : ∑ a ∈ s, c a * slot w (z a) i < 2 ^ (b + t) := calc
    _ ≤ ∑ a ∈ s, c a * (2 ^ b - 1) := sum_le_sum fun a _ => Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (light a i))
    _ ≤ 2 ^ t * (2 ^ b - 1) := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ small
    _ < 2 ^ t * 2 ^ b := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.two_pow_pos b) one_pos) (Nat.two_pow_pos t)
    _ = _ := by ring
  have slots := slot_linear fun i => (bound i).trans_le (Nat.pow_le_pow_right two_pos room)
  exact ⟨fun i => slots i ▸ bound i, slots⟩

/-- **In a product, the places add up.** -/
theorem mul (light : Light w b x) (modest : Modest w t y) (room : b + t < w) :
    Light w (b + t) (x * y) ∧
      ∀ f, (digits w (x * y)).sum f = (digits w x).sum fun i => (digits w y).sum fun j => f (i + j) := by
  have short : y < 2 ^ (w * y) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left y (by omega)))
  have expand : x * y = ∑ j ∈ range y, slot w y j * x <<< (w * j) := by
    conv_lhs => rw [← Nat.mod_eq_of_lt short, ← sum_slots, mul_sum]
    exact sum_congr rfl fun j _ => by rw [Nat.shiftLeft_eq]; ring
  obtain ⟨product, slots⟩ := linear (fun j => light.shiftLeft j) (modest y) room.le
  rw [← expand] at product slots
  refine ⟨product, fun f => ?_⟩
  rw [digits_linear slots, Weighting.sum_comm]
  simp only [digits_shiftLeft]
  exact (tsum_eq_sum fun j beyond => by simp [slot_eq_zero short (not_lt.1 (mem_range.not.1 beyond))]).symm

end Light

/-! ## Numbers that stand for a weighting -/

/-- `x` is a lower bound for the weights `E` of some objects, if the object `a` is kept in a slot `i` with `place a i`. -/
def Below (w x : ℕ) (place : α → ℕ → Prop) (E : (α → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  ∀ f g, (∀ a i, place a i → f i ≤ g a) → (digits w x).sum f ≤ E g

variable {place : α → ℕ → Prop} {E : (α → ℝ≥0∞) → ℝ≥0∞}

theorem Below.zero : Below w 0 place E := fun f g _ => by simp

/-- The product of two lower bounds is a lower bound for the pairs, each kept in the sum of its two places. -/
theorem Below.mul {place' : β → ℕ → Prop} {E' : (β → ℝ≥0∞) → ℝ≥0∞} (hx : Below w x place E) (hy : Below w y place' E')
    (light : Light w b x) (modest : Modest w t y) (room : b + t < w) (f : ℕ → ℝ≥0∞) (g : α → β → ℝ≥0∞)
    (le : ∀ a i, place a i → ∀ a' j, place' a' j → f (i + j) ≤ g a a') :
    (digits w (x * y)).sum f ≤ E fun a => E' (g a) :=
  ((light.mul modest room).2 f).trans_le (hx _ _ fun a i here => hy _ _ (le a i here))

theorem digits_shiftRight_le (w x k : ℕ) (f : ℕ → ℝ≥0∞) :
    (digits w (x >>> (w * k))).sum f ≤ (digits w x).sum fun i => if k ≤ i then f (i - k) else 0 :=
  digits_le k fun i => by simp [slot_shiftRight]

theorem digits_split_le (w n x u : ℕ) (f : ℕ → ℝ≥0∞) : (digits w (nth 0 (split (w * n) x) u)).sum f ≤
    (digits w x).sum fun i => if n * u ≤ i ∧ i < n * u + n then f (i - n * u) else 0 := by
  obtain piece | none := nth_split (w * n) x u
  · refine digits_le (n * u) fun i => ?_
    rw [piece, slot_slot]
    split <;> simp [*]
  · simp [none]

theorem Light.split (light : Light w b x) (n u : ℕ) :
    Light w b (nth 0 (split (w * n) x) u) ∧ nth 0 (split (w * n) x) u < 2 ^ (w * n) := by
  obtain piece | none := nth_split (w * n) x u
  · rw [piece]
    refine ⟨fun i => ?_, slot_lt ..⟩
    rw [slot_slot]
    split
    exacts [light _, Nat.two_pow_pos b]
  · rw [none]
    exact ⟨.zero, Nat.two_pow_pos _⟩

/-- Numbers of at most `n` slots, side by side. -/
theorem Light.join {count : ℕ} {z : ℕ → ℕ} (light : ∀ k, Light w b (z k)) (short : ∀ k, z k < 2 ^ (w * n)) (pos : 0 < n)
    (some : 0 < count) : Light w b (join (w * n) count z) ∧
      ∀ f, (digits w (join (w * n) count z)).sum f ≤ ∑' k, (digits w (z k)).sum fun i => f (n * k + i) := by
  have slots (i : ℕ) : slot w (Certificate.join (w * n) count z) i ≤ slot w (z (i / n)) (i % n) := by
    have nested := slot_slot w n (Certificate.join (w * n) count z) (i / n) (i % n)
    rw [ite_eq_left (Nat.mod_lt _ pos), Nat.div_add_mod, slot_join some fun k _ => short k] at nested
    rw [← nested]
    split <;> simp
  refine ⟨fun i => (slots i).trans_lt (light _ _), fun f => ?_⟩
  have injective : Function.Injective fun i => (i / n, i % n) := fun i j same =>
    Nat.ext_div_mod (Prod.mk.inj same).1 (Prod.mk.inj same).2
  refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) ((ENNReal.tsum_comp_le_tsum_of_injective injective
    fun p => slot w (z p.1) p.2 * f (n * p.1 + p.2)).trans_eq ENNReal.tsum_prod')
  simp only [Nat.div_add_mod]
  exact mul_le_mul' (Nat.cast_le.2 (slots i)) le_rfl

end ConcreteGap.Certificate
