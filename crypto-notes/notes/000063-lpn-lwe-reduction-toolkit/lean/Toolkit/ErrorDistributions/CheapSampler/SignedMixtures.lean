import Toolkit.Background
/-!
# Mixtures with negative weights

A linear combination of distributions can be imitated by drawing a term with probability proportional to the absolute value
of its weight, and remembering the sign. Over independent draws, the signs multiply.
-/
namespace Toolkit.CheapSampler
noncomputable section
open Classical Law Finset
variable {α T : Type} {m : ℕ}

/-- `-1` or `1`. -/
def signOf (negative : Bool) : ℝ := if negative then -1 else 1

@[simp] theorem signOf_true : signOf true = -1 := rfl

@[simp] theorem signOf_false : signOf false = 1 := rfl

@[simp] theorem abs_signOf (b : Bool) : |signOf b| = 1 := by cases b <;> simp

/-- Whether the product of the signs in `s` is negative. -/
def negativeProduct (s : Finset (Fin m)) (negative : Fin m → Bool) : Bool := decide (∏ i ∈ s, signOf (negative i) = -1)

theorem signOf_negativeProduct (s : Finset (Fin m)) (negative : Fin m → Bool) :
    signOf (negativeProduct s negative) = ∏ i ∈ s, signOf (negative i) := by
  have unit : |∏ i ∈ s, signOf (negative i)| = 1 := by simp [abs_prod]
  rcases (abs_eq zero_le_one).1 unit with h | h <;> norm_num [negativeProduct, h]

theorem negativeProduct_steps {B : Operations} {X : Type} [Layout X] {negative : X → Fin m → Bool}
    (stored : ∀ i, Computes B (fun x => negative x i) 0) :
    Computes B (fun x => negativeProduct univ (negative x)) (7 * m + 1) := by
  refine (Computes.parity stored (p := fun s x => negativeProduct s (negative x)) (z := false) (w := true)
    (by norm_num [negativeProduct]) (fun i s new x => ?_) univ).le (by simp)
  rw [negativeProduct, prod_insert new, ← signOf_negativeProduct]
  cases negative x i <;> cases negativeProduct s (negative x) <;> norm_num

variable [Fintype T] [Nonempty T] (weight : T → ℝ)

/-- Draw a term with probability proportional to the absolute value of its weight, and say whether that is negative. -/
def bySize : Law (Bool × T) :=
  if pos : 0 < ∑ t, |weight t| then
    (ofMass (fun t => |weight t| / ∑ t, |weight t|) (fun _ => by positivity) (by rw [← sum_div, div_self pos.ne'])).map
      fun t => (decide (weight t < 0), t)
  else (unif T).map fun t => (decide (weight t < 0), t)

theorem ex_bySize (F : Bool × T → ℝ) :
    (∑ t, |weight t|) * (bySize weight).ex F = ∑ t, |weight t| * F (decide (weight t < 0), t) := by
  rcases (sum_nonneg (s := univ) fun t _ => abs_nonneg (weight t)).eq_or_lt with zero | pos
  · have each := (sum_eq_zero_iff_of_nonneg fun t _ => abs_nonneg (weight t)).1 zero.symm
    rw [← zero, zero_mul]
    exact (sum_eq_zero fun t ht => by rw [each t ht, zero_mul]).symm
  · rw [bySize, dite_eq_left pos, ex_map, ex_ofMass, mul_sum]
    exact sum_congr rfl fun t _ => by rw [← mul_assoc, mul_div_cancel₀ _ pos.ne']

/-- With the sign, such a draw gives the linear combination, scaled down by the sum of the absolute weights. -/
theorem ex_bySize_signed (F : T → ℝ) :
    ((∑ t, |weight t|) * (bySize weight).ex fun t => signOf t.1 * F t.2) = ∑ t, weight t * F t := by
  rw [ex_bySize]
  refine sum_congr rfl fun t _ => ?_
  by_cases negative : weight t < 0
  · simp [negative, abs_of_neg negative]
  · simp [negative, abs_of_nonneg (not_lt.1 negative)]

/-- A term is drawn with one biased coin for each possible term. -/
theorem bySize_steps {B : Operations} [Layout T] {c : ℕ} (coins : ∀ p, Draws B (coin p) c) :
    Draws B (bySize weight) (Fintype.card T * (c + 3 * cells T + 8)) := by
  refine (draw_table coins (univ.image fun t => (decide (weight t < 0), t)) _ fun x drawn => ?_).le
    (Nat.mul_le_mul card_image_le (by cost))
  unfold bySize at drawn
  split at drawn <;> exact mem_image.2 ((mem_support_map.1 drawn).imp fun t h => ⟨mem_univ t, h.2⟩)

/-- Expanding the product `ψ ^ m`, if `ψ` is the combination of the distributions `term t` with the weights `weight t`. -/
theorem ex_iid_combination [Fintype α] {ψ : Law α} {term : T → Law α}
    (combination : ∀ x, ψ.mass x = ∑ t, weight t * (term t).mass x) (F : (Fin m → α) → ℝ) :
    (ψ.iid (Fin m)).ex F = (∑ t, |weight t|) ^ m * ((bySize weight).iid (Fin m)).ex fun τ =>
      signOf (negativeProduct univ fun i => (τ i).1) * (pi fun i => term (τ i).2).ex F := by
  simp only [← ex_bySize_signed weight] at combination
  generalize ∑ t, |weight t| = ℓ at combination ⊢
  simp only [ex_eq_sum_mass _ F, mass_pi, combination, signOf_negativeProduct, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, ← ex_pi_prod fun _ => bySize weight, mul_sum, ex_sum, mul_assoc, ← ex_mul_const]

end
end Toolkit.CheapSampler
