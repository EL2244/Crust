import Superlinear.Oracles.Kernels

/-! # Kernels (Definition 8.4)

A kernel `F x y` is the *weight* of the output `y` on the input `x`. It is like the probability that a randomized
algorithm turns `x` into `y`, except that it may be negative or huge. A partial function is the kernel that is 1 at its
value and 0 elsewhere.

These notions come from note 000139's project.

* `IsSignedSum F s`: `F` is a signed sum of size `s` (Definition 8.1).
* `NormLE F c`: on each input, the absolute values of the weights add up to at most `c`.
* `tensor Λ F`: copies of `F` side by side, one for each element of `Λ`.
* `moves π X Y`: the partial function that moves the word at `i` to `π i`, and rejects unless `π` is a permutation.
* `𝟙[P]` is 1 if `P` holds and 0 otherwise, and `Strings α` says that `α` is a type of bit strings of a fixed length.
* The tactic `gates` counts the gates in an expression. -/

noncomputable section
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {α β ι : Type} {F G H : α → β → ℝ} {a b c : ℝ} {E E' s s' : ℕ}

/-! ## More rules for the norm -/

namespace Superlinear.Recursion.NormLE

theorem nonneg (h : NormLE F c) (x : α) : 0 ≤ c := by simpa using h x ∅

theorem of_le (h : NormLE F b) (le : ∀ x y, |G x y| ≤ a * |F x y|) (nonneg : 0 ≤ a) : NormLE G (a * b) := fun x S =>
  (sum_le_sum fun y _ => le x y).trans (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (h x S) nonneg)

theorem sub (hF : NormLE F a) (hG : NormLE G b) : NormLE (fun x y => F x y - G x y) (a + b) := fun x S =>
  (sum_le_sum fun _ _ => abs_sub _ _).trans (sum_add_distrib.trans_le (add_le_add (hF x S) (hG x S)))

theorem sum {I : Finset ι} {K : ι → α → β → ℝ} {c : ι → ℝ} (h : ∀ i ∈ I, NormLE (K i) (c i)) :
    NormLE (fun x y => ∑ i ∈ I, K i x y) (∑ i ∈ I, c i) := fun x S =>
  (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans (sum_comm.trans_le (sum_le_sum fun i hi => h i hi x S))

/-- Norms multiply when different kernels run side by side. -/
theorem side_by_side [Fintype ι] [Finite β] {K : ι → α → β → ℝ} {c : ι → ℝ} (h : ∀ i, NormLE (K i) (c i)) :
    NormLE (fun (x : ι → α) (y : ι → β) => ∏ i, K i (x i) (y i)) (∏ i, c i) := by
  classical
  have := Fintype.ofFinite β
  refine of_sum fun x => ?_
  simp only [abs_prod]
  rw [← Fintype.prod_sum fun i y => |K i (x i) y|]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) fun i _ => h i _ _

end Superlinear.Recursion.NormLE

namespace ArbitraryGates

export Superlinear.Recursion (NormLE NormLE.of_sum NormLE.of_unique NormLE.mono NormLE.congr NormLE.add NormLE.sum
  NormLE.side_by_side tensor moves normLE_moves tensor_moves half_pow_le half_pow_le_one two_pow_mul_half_pow
  exists_reciprocal)

theorem normLE_function (f : α → β) : NormLE (fun x y => 𝟙[y = f x]) 1 := .of_unique fun _ _ _ h h' => h.trans h'.symm

theorem isSignedSum_tensor [Bits α] [Bits β] (Λ : Type) [Fintype Λ] (h : IsSignedSum (fun p : α × β => F p.1 p.2) s) :
    IsSignedSum (fun p : (Λ → α) × (Λ → β) => tensor Λ F p.1 p.2) (Fintype.card Λ * (s + 2)) :=
  .prod univ fun l _ => h.comp (g := fun p : (Λ → α) × (Λ → β) => (p.1 l, p.2 l)) (t := 0) (by gates)

theorem sum_mul_ind_eq [Fintype ι] (a : ι) (f : ι → ℝ) : ∑ i, f i * 𝟙[i = a] = f a :=
  (sum_congr rfl fun _ _ => mul_comm _ _).trans (sum_ind_eq a f)

theorem abs_ind_mul_le {P : Prop} (h : |a| ≤ b) : |𝟙[P] * a| ≤ b := by
  rw [abs_mul, abs_ind]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ind_le_one _)).trans h

theorem half_pow_le_sq (h : 1 / 2 ^ E ≤ a) : 1 / 2 ^ (2 * E) ≤ a ^ 2 := by
  rw [pow_mul', ← one_div_pow]
  exact pow_le_pow_left₀ (by positivity) h 2

/-! ## Approximations -/

/-- The kernel `F` is within `1 / 2 ^ E` of `G`. We call `E` the *accuracy*. -/
def Within (E : ℕ) (F G : α → β → ℝ) : Prop := NormLE (fun x y => F x y - G x y) (1 / 2 ^ E)

/-- Some signed sum of size `s` is within `1 / 2 ^ E` of `F`. -/
def Approximable [Bits α] [Bits β] (F : α → β → ℝ) (s E : ℕ) : Prop :=
  ∃ F' : α → β → ℝ, IsSignedSum (fun p : α × β => F' p.1 p.2) s ∧ Within E F' F

theorem Within.refl (F : α → β → ℝ) : Within E F F := fun _ _ => by simp

theorem Within.mono (h : Within E F G) (le : E' ≤ E) : Within E' F G := NormLE.mono h (half_pow_le le)

theorem Within.trans (h : Within (E + 1) F G) (h' : Within (E + 1) G H) : Within E F H :=
  ((NormLE.add h h').congr fun x y => by ring).mono (by linarith [two_pow_mul_half_pow 1 E])

theorem Approximable.mono [Bits α] [Bits β] (h : Approximable F s E) (size : s ≤ s') (accuracy : E' ≤ E) :
    Approximable F s' E' := h.imp fun _ h => ⟨h.1.mono size, h.2.mono accuracy⟩

instance (priority := 50) finite_strings (α : Type) [Strings α] : Finite α :=
  Finite.of_injective _ (Faithful.inj (α := α))

end ArbitraryGates
