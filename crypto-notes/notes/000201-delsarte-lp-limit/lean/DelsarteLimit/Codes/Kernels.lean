import Mathlib

/-! # Kernels that need no cancellation (for Theorem 13.1, Step 4)

A *kernel* is a function of two arguments. If a kernel `K(u, v)` is an inner product of vectors `a(u)` and `b(v)`, then
by the Cauchy–Schwarz inequality its sum over a rectangle `X × Y` is bounded by sums over `X × X` and `Y × Y`, in which
we may take absolute values. This is all that the paper needs of the singular value decomposition. -/

open Finset ComplexConjugate

namespace DelsarteLimit

variable {α : Type*} {N : ℕ}

/-- The kernel `G ⊗ ⋯ ⊗ G` on words. -/
def tensor {R : Type*} [CommMonoid R] (G : α → α → R) (u v : Fin N → α) : R := ∏ l, G (u l) (v l)

/-- `K(u, v)` is the pairing of vectors `a(u)` and `b(v)` from two families, and `G` bounds the inner products within
each family. The coordinates `k` of the vectors have weights `w(k)`. -/
def Majorizes (G : α → α → ℝ) (K : α → α → ℂ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (a b : κ → α → ℂ), (∀ k, 0 ≤ w k) ∧
    (∀ u v, K u v = ∑ k, w k * a k u * b k v) ∧
    (∀ u v, ‖∑ k, w k * a k u * conj (a k v)‖ ≤ G u v) ∧ ∀ u v, ‖∑ k, w k * b k u * conj (b k v)‖ ≤ G u v

/-- A sum of pairings over a rectangle is the pairing of two sums. -/
theorem sum_sum_pairing {κ : Type} [Fintype κ] (w : κ → ℝ) (X Y : Finset α) (f g : α → ℂ) (a b : κ → α → ℂ) :
    ∑ u ∈ X, ∑ v ∈ Y, f u * g v * ∑ k, w k * a k u * b k v =
      ∑ k, w k * ((∑ u ∈ X, f u * a k u) * ∑ v ∈ Y, g v * b k v) := by
  simp only [sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun v _ => by ring

/-- Whatever the phases, the squared length of a sum of vectors is at most the sum of the sizes of their inner
products. -/
theorem sum_norm_sq_le_of_gram {κ : Type} [Fintype κ] {w : κ → ℝ} {G : α → α → ℝ} (X : Finset α) {f : α → ℂ}
    {a : κ → α → ℂ} (hf : ∀ u, ‖f u‖ ≤ 1) (ha : ∀ u v, ‖∑ k, w k * a k u * conj (a k v)‖ ≤ G u v) :
    ∑ k, w k * ‖∑ u ∈ X, f u * a k u‖ ^ 2 ≤ ∑ u ∈ X, ∑ v ∈ X, G u v := by
  have expand : ((∑ k, w k * ‖∑ u ∈ X, f u * a k u‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ X, ∑ v ∈ X, f u * conj (f v) * ∑ k, w k * a k u * conj (a k v) := by
    rw [sum_sum_pairing w X X f (fun v => conj (f v)) a fun k v => conj (a k v), Complex.ofReal_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [← map_mul, ← map_sum]
    rw [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, expand]
  refine norm_sum_le_of_le _ fun u _ => norm_sum_le_of_le _ fun v _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hf u) (norm_nonneg _) (hf v))).trans (ha u v)

namespace Majorizes

variable {G : α → α → ℝ} {K : α → α → ℂ}

theorem nonneg (h : Majorizes G K) (u v : α) : 0 ≤ G u v := by
  obtain ⟨_, _, _, _, _, -, -, ha, -⟩ := h
  exact (norm_nonneg _).trans (ha u v)

/-- From letters to words, by taking tensor products of the vectors. -/
protected theorem tensor (h : Majorizes G K) (N : ℕ) : Majorizes (tensor (N := N) G) (tensor K) := by
  obtain ⟨κ, _, w, a, b, hw, hK, ha, hb⟩ := h
  have gram {a : κ → α → ℂ} (ha : ∀ u v, ‖∑ k, w k * a k u * conj (a k v)‖ ≤ G u v) (u v : Fin N → α) :
      ‖∑ k : Fin N → κ, (∏ l, w (k l) : ℝ) * (∏ l, a (k l) (u l)) * conj (∏ l, a (k l) (v l))‖ ≤ tensor G u v := by
    simp only [Complex.ofReal_prod, map_prod, ← prod_mul_distrib]
    rw [← Fintype.prod_sum fun l k => w k * a k (u l) * conj (a k (v l)), norm_prod]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => ha _ _
  refine ⟨Fin N → κ, inferInstance, fun k => ∏ l, w (k l), fun k u => ∏ l, a (k l) (u l),
    fun k u => ∏ l, b (k l) (u l), fun k => prod_nonneg fun _ _ => hw _, fun u v => ?_, gram ha, gram hb⟩
  simp only [tensor, hK, Complex.ofReal_prod, ← prod_mul_distrib]
  exact Fintype.prod_sum fun l k => w k * a k (u l) * b k (v l)

/-- The Cauchy–Schwarz inequality. The bound has no phases, and all its terms are nonnegative. -/
theorem norm_sum_le (h : Majorizes G K) (X Y : Finset α) {f g : α → ℂ} (hf : ∀ u, ‖f u‖ ≤ 1) (hg : ∀ v, ‖g v‖ ≤ 1) :
    2 * ‖∑ u ∈ X, ∑ v ∈ Y, f u * g v * K u v‖ ≤ ∑ u ∈ X, ∑ v ∈ X, G u v + ∑ u ∈ Y, ∑ v ∈ Y, G u v := by
  obtain ⟨κ, _, w, a, b, hw, hK, ha, hb⟩ := h
  simp only [hK]
  rw [sum_sum_pairing]
  refine le_trans ?_ (add_le_add (sum_norm_sq_le_of_gram X hf ha) (sum_norm_sq_le_of_gram Y hg hb))
  refine (mul_le_mul_of_nonneg_left (_root_.norm_sum_le _ _) zero_le_two).trans ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (hw k)]
  linarith [mul_nonneg (hw k) (sq_nonneg (‖∑ u ∈ X, f u * a k u‖ - ‖∑ v ∈ Y, g v * b k v‖))]

theorem comp {β : Type*} (h : Majorizes G K) (e : β → α) :
    Majorizes (fun x y => G (e x) (e y)) fun x y => K (e x) (e y) := by
  obtain ⟨κ, inst, w, a, b, hw, hK, ha, hb⟩ := h
  exact ⟨κ, inst, w, fun k x => a k (e x), fun k x => b k (e x), hw,
    fun _ _ => hK _ _, fun _ _ => ha _ _, fun _ _ => hb _ _⟩

theorem scale {μ : α → ℝ} (h : Majorizes G K) (hμ : ∀ u, 0 ≤ μ u) :
    Majorizes (fun u v => μ u * μ v * G u v) fun u v => (μ u * μ v : ℝ) * K u v := by
  obtain ⟨κ, inst, w, a, b, hw, hK, ha, hb⟩ := h
  have pull (a b : κ → ℂ) (u v : α) :
      ∑ k, w k * (μ u * a k) * (μ v * b k) = (μ u * μ v : ℝ) * ∑ k, w k * a k * b k := by
    rw [mul_sum, Complex.ofReal_mul]
    exact sum_congr rfl fun k _ => by ring
  have gram {a : κ → α → ℂ} (ha : ∀ u v, ‖∑ k, w k * a k u * conj (a k v)‖ ≤ G u v) (u v : α) :
      ‖∑ k, w k * (μ u * a k u) * conj (μ v * a k v)‖ ≤ μ u * μ v * G u v := by
    simp only [map_mul, Complex.conj_ofReal]
    rw [pull, norm_mul, Complex.norm_of_nonneg (mul_nonneg (hμ u) (hμ v))]
    exact mul_le_mul_of_nonneg_left (ha u v) (mul_nonneg (hμ u) (hμ v))
  exact ⟨κ, inst, w, fun k u => μ u * a k u, fun k u => μ u * b k u, hw,
    fun u v => by rw [pull, ← hK], gram ha, gram hb⟩

end Majorizes

end DelsarteLimit
