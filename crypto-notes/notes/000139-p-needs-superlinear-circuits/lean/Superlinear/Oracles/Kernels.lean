import Superlinear.SignedSums

/-! # Signed kernels (Section 17.1)

A kernel is a real function `F x y` of an input `x` and an output `y`. It behaves like a randomized algorithm whose
probabilities may be negative. A partial function is the kernel that is 1 at its value and 0 elsewhere, so it rejects an
input by giving all outputs the weight 0. The norm of a kernel is its largest absolute row sum. It says by how much the
kernel can magnify an error.

This file has the rules for norms, the kernel `moves` that permutes words, and division by a constant. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {α α' β β' γ ι ω : Type} {a b c : ℝ}

/-- The norm of `F` is at most `c`: for each input, the absolute weights of the outputs add up to at most `c`. -/
def NormLE (F : α → β → ℝ) (c : ℝ) : Prop := ∀ x (S : Finset β), ∑ y ∈ S, |F x y| ≤ c

/-- The tensor power of Section 17.4: independent copies of a kernel, one for each element of `Λ`. -/
def tensor (Λ : Type) [Fintype Λ] (F : α → β → ℝ) (x : Λ → α) (y : Λ → β) : ℝ := ∏ l, F (x l) (y l)

/-! ## Rules for the norm -/

namespace NormLE
variable {F G : α → β → ℝ}

theorem of_sum [Fintype β] (h : ∀ x, ∑ y, |F x y| ≤ c) : NormLE F c := fun x _ =>
  (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans (h x)

/-- No single weight exceeds the norm. -/
theorem abs_le (h : NormLE F c) (x : α) (y : β) : |F x y| ≤ c := by simpa using h x {y}

theorem mono (h : NormLE F a) (le : a ≤ b) : NormLE F b := fun x S => (h x S).trans le

theorem congr (h : NormLE F c) (eq : ∀ x y, G x y = F x y) : NormLE G c := fun x S => by
  simpa only [eq] using h x S

/-- The input may be replaced by any function, and the output by an injective one. -/
theorem comp (h : NormLE F c) (f : α' → α) {g : β' → β} (hg : Function.Injective g) :
    NormLE (fun x y => F (f x) (g y)) c := fun x S => by
  simpa using h (f x) (S.map ⟨g, hg⟩)

theorem pre (h : NormLE F c) (f : α' → α) : NormLE (fun x => F (f x)) c := fun x => h (f x)

/-- A partial function has norm at most 1. -/
theorem of_unique {R : α → β → Prop} (h : ∀ x y y', R x y → R x y' → y = y') : NormLE (fun x y => 𝟙[R x y]) 1 := by
  classical
  intro x S
  have few : (S.filter (R x)).card ≤ 1 :=
    card_le_one.2 fun y hy y' hy' => h x y y' (mem_filter.1 hy).2 (mem_filter.1 hy').2
  simp only [abs_ind]
  simpa [ind_eq_ite] using few

theorem add (hF : NormLE F a) (hG : NormLE G b) : NormLE (fun x y => F x y + G x y) (a + b) := fun x S =>
  (sum_le_sum fun _ _ => abs_add_le _ _).trans (sum_add_distrib.trans_le (add_le_add (hF x S) (hG x S)))

/-- Multiplying the weights by numbers of absolute value at most `a`. -/
theorem smul {w : α → β → ℝ} (hF : NormLE F b) (hw : ∀ x y, |w x y| ≤ a) (a0 : 0 ≤ a) :
    NormLE (fun x y => w x y * F x y) (a * b) := fun x S =>
  calc ∑ y ∈ S, |w x y * F x y| ≤ ∑ y ∈ S, a * |F x y| :=
        sum_le_sum fun y _ => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hw x y) (abs_nonneg _))
    _ ≤ a * b := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hF x S) a0

/-- Norms multiply under composition. -/
theorem bind [Fintype β] {H : α → β → γ → ℝ} (hF : NormLE F a) (hH : ∀ x, NormLE (H x) b) (b0 : 0 ≤ b) :
    NormLE (fun x z => ∑ y, F x y * H x y z) (a * b) := fun x S =>
  calc ∑ z ∈ S, |∑ y, F x y * H x y z| ≤ ∑ z ∈ S, ∑ y, |F x y * H x y z| :=
        sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ y, |F x y| * ∑ z ∈ S, |H x y z| := by rw [sum_comm]; simp only [abs_mul, mul_sum]
    _ ≤ ∑ y, |F x y| * b := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hH x y S) (abs_nonneg _)
    _ ≤ a * b := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hF x univ) b0

/-- If `F` is within `ε` of `G` and `H` is within `δ` of `K`, then `F` followed by `H` is close to `G` followed by
`K`. Each error is magnified by the norm of the other step. -/
theorem bind_sub [Fintype β] {H K : α → β → γ → ℝ} {ε δ : ℝ} (first : NormLE (fun x y => F x y - G x y) ε)
    (second : ∀ x, NormLE (fun y z => H x y z - K x y z) δ) (hG : NormLE G a) (hK : ∀ x, NormLE (K x) b)
    (δ0 : 0 ≤ δ) (b0 : 0 ≤ b) :
    NormLE (fun x z => ∑ y, F x y * H x y z - ∑ y, G x y * K x y z) (ε * (δ + b) + a * δ) :=
  ((first.bind (fun x => (second x).add (hK x)) (add_nonneg δ0 b0)).add (hG.bind second δ0)).congr fun x z => by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring

/-- Averaging over coins does not increase the norm. -/
theorem average {F : α → γ → β → ℝ} (μ : Law γ) (h : ∀ x, NormLE (F x) c) :
    NormLE (fun x y => μ.ex fun r => F x r y) c := fun x S =>
  (sum_le_sum fun _ _ => μ.abs_ex_le _).trans ((μ.ex_sum _ _).symm.trans_le (μ.ex_le_const fun r => h x r S))

/-- Norms multiply when kernels run side by side. -/
theorem prod [Fintype ι] [Fintype β] {K : ι → α → β → ℝ} (h : ∀ i, NormLE (K i) c) :
    NormLE (fun (x : ι → α) (y : ι → β) => ∏ i, K i (x i) (y i)) (c ^ Fintype.card ι) := by
  classical
  refine of_sum fun x => ?_
  simp only [abs_prod]
  rw [← Fintype.prod_sum fun i y => |K i (x i) y|, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) fun i _ => h i _ _

/-- The same for two kernels with one input. -/
theorem pair [Fintype β] [Fintype γ] {H : α → γ → ℝ} (hF : NormLE F a) (hH : NormLE H b) :
    NormLE (fun x (y : β × γ) => F x y.1 * H x y.2) (a * b) := of_sum fun x => by
  simp only [Fintype.sum_prod_type, abs_mul, ← mul_sum, ← sum_mul]
  exact mul_le_mul (hF x _) (hH x _) (sum_nonneg fun _ _ => abs_nonneg _) (by simpa using hF x ∅)

end NormLE

/-! ## Permuting -/

/-- The paper's partial function Permute, with the input `(π, X)` and the output `Y`. It moves the word at the position
`i` to the position `π i`, and rejects unless `π` is a permutation. -/
def moves (π : ι → ι) (X Y : ι → ω) : ℝ := 𝟙[Function.Bijective π ∧ ∀ i, Y (π i) = X i]

open Classical in
/-- The position from which a word arrives. If `π` is not a permutation, nothing moves. -/
def origin (π : ι → ι) : ι ≃ ι :=
  if h : Function.Bijective π then (Equiv.ofBijective π h).symm else Equiv.refl ι

variable {π : ι → ι}

theorem origin_apply (h : Function.Bijective π) (i : ι) : origin π (π i) = i := by
  rw [origin, dite_eq_left h]; exact (Equiv.ofBijective π h).symm_apply_apply i

theorem apply_origin (h : Function.Bijective π) (p : ι) : π (origin π p) = p := by
  rw [origin, dite_eq_left h]; exact (Equiv.ofBijective π h).apply_symm_apply p

/-- `moves` tests that `π` is a permutation, and then has one output. -/
theorem moves_eq (π : ι → ι) (X Y : ι → ω) :
    moves π X Y = 𝟙[Function.Bijective π] * 𝟙[Y = fun p => X (origin π p)] := by
  rw [moves, ind_and]
  refine ind_mul_congr fun h => ind_congr ⟨fun eq => funext fun p => ?_, fun eq i => ?_⟩
  · rw [← eq, apply_origin h]
  · simp only [eq, origin_apply h]

/-- Permuting, followed by a further step `f`. -/
theorem sum_moves_mul [Fintype (ι → ω)] (π : ι → ι) (X : ι → ω) (f : (ι → ω) → ℝ) :
    ∑ Y, moves π X Y * f Y = 𝟙[Function.Bijective π] * f fun p => X (origin π p) := by
  simp only [moves_eq, mul_assoc, ← mul_sum, sum_ind_eq]

theorem normLE_moves (π : α → ι → ι) (X : α → ι → ω) : NormLE (fun x => moves (π x) (X x)) 1 :=
  NormLE.of_unique fun x Y Y' h h' => funext fun p => by
    obtain ⟨i, rfl⟩ := h.1.2 p
    rw [h.2, h'.2]

/-- Renaming the positions. -/
theorem moves_conj (e : γ ≃ ι) {σ : γ → γ} (h : ∀ i, π (e i) = e (σ i)) (X Y : ι → ω) :
    moves π X Y = moves σ (fun i => X (e i)) fun i => Y (e i) := by
  refine ind_congr (and_congr ?_ (e.surjective.forall.trans (by simp only [h])))
  rw [← e.bijective_comp, ← e.comp_bijective σ, show π ∘ e = e ∘ σ from funext h]

/-- Permuting each of many arrays is one permutation of all their positions. -/
theorem tensor_moves [Fintype γ] (π : γ → ι → ι) (X Y : γ → ι → ω) :
    ∏ u, moves (π u) (X u) (Y u) =
      moves (fun i : γ × ι => (i.1, π i.1 i.2)) (fun i => X i.1 i.2) fun i => Y i.1 i.2 := by
  simp only [moves, prod_ind, forall_and, Prod.forall]
  refine ind_congr (and_congr_left' ⟨fun h => ?_, fun h u => ⟨fun i j same => ?_, fun p => ?_⟩⟩)
  · exact (Equiv.prodCongrRight fun u => .ofBijective _ (h u)).bijective
  · exact congrArg Prod.snd (h.1 (a₁ := (u, i)) (a₂ := (u, j)) (Prod.ext rfl same))
  · obtain ⟨⟨v, i⟩, same⟩ := h.2 (u, p)
    obtain rfl : v = u := congrArg Prod.fst same
    exact ⟨i, congrArg Prod.snd same⟩

/-! ## Small numbers

An error of `1 / 2 ^ E` is called `E` bits of accuracy. -/

theorem half_pow_le {E E' : ℕ} (le : E ≤ E') : (1 : ℝ) / 2 ^ E' ≤ 1 / 2 ^ E :=
  one_div_pow_le_one_div_pow_of_le one_le_two le

/-- A factor of `2 ^ k` uses up `k` bits of accuracy. -/
theorem two_pow_mul_half_pow (k E : ℕ) : (2 : ℝ) ^ k * (1 / 2 ^ (E + k)) = 1 / 2 ^ E := by field

theorem half_pow_le_one (E : ℕ) : (1 : ℝ) / 2 ^ E ≤ 1 := (half_pow_le E.zero_le).trans (by simp)

/-- A signed sum can divide by a constant `t` between `1 / 2 ^ k` and `2 ^ k`. It multiplies by a dyadic number `a` that
is the reciprocal of `t` to `E` bits of accuracy. -/
theorem exists_reciprocal {t : ℝ} (k E : ℕ) (low : 1 / 2 ^ k ≤ t) (high : t ≤ 2 ^ k) :
    ∃ a : ℝ, |a| ≤ 2 ^ k ∧ |a * t - 1| ≤ 1 / 2 ^ E ∧
      ∀ (α : Type) [Bits α], IsSignedSum (fun _ : α => a) (7 * (k + E + k)) := by
  have pos : 0 < t := lt_of_lt_of_le (by positivity) low
  have unit : (0 : ℝ) < 2 ^ (k + E) := by positivity
  -- Round `1 / t` down to a fraction `n / 2 ^ (k + E)`.
  have below := (le_div_iff₀ pos).1 (Nat.floor_le (div_pos unit pos).le)
  have above := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one (2 ^ (k + E) / t))
  generalize ⌊2 ^ (k + E) / t⌋₊ = n at below above
  have small : (n : ℝ) ≤ 2 ^ (k + E) * 2 ^ k :=
    (div_le_iff₀ (by positivity)).1 (by rw [div_eq_mul_one_div]; exact le_trans (by gcongr) below)
  have digits : n ≤ 2 ^ (k + E + k) := by rw [← pow_add] at small; exact_mod_cast small
  refine ⟨n / 2 ^ (k + E), ?_, ?_, fun α _ => .const digits (by omega)⟩
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ unit]
    linarith
  · calc |n / 2 ^ (k + E) * t - 1| = |n * t - 2 ^ (k + E)| / 2 ^ (k + E) := by
          rw [div_mul_eq_mul_div, div_sub_one unit.ne', abs_div, abs_of_pos unit]
      _ ≤ 2 ^ k / 2 ^ (k + E) := by gcongr; exact _root_.abs_le.2 ⟨by linarith, by linarith⟩
      _ = 1 / 2 ^ E := by field

end Superlinear.Recursion
