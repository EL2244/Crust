import Shared.Quantum.Permutation.Oracles

/-! # The marginals of an eigenvector of the transpositions at one input

This file holds the counting behind Kim's estimate, in place of the hook length formula. Let `μ` list the marginals of a
real vector of exact degree `t` that is an eigenvector, with the eigenvalue `c`, of the sum of the transpositions `(x y)`
over all `y`. (Up to the term `y = x`, this is a Jucys–Murphy element.) There are two cases.

* Some marginal of size `t` at a database with the input `x` is not zero. Then `c ≤ t − 1`, and such marginals carry nearly
  all the weight.
* They all vanish. Then `c = N − t`, and the marginals of size `t + 1` hardly depend on the answer at `x`. -/

noncomputable section
namespace Shared.Quantum.Kim
open Finset IdealOracle
variable {X : Type} [DecidableEq X] {x y w : X} {I J : Finset (X × X)} {t : ℕ}

def inputs (I : Finset (X × X)) : Finset X := I.image Prod.fst

def outputs (I : Finset (X × X)) : Finset X := I.image Prod.snd

theorem mem_inputs : x ∈ inputs I ↔ ∃ w, (x, w) ∈ I := defined_forward.symm

theorem inputs_insert : inputs (insert (x, w) J) = insert x (inputs J) := image_insert _ _ _

theorem outputs_insert : outputs (insert (x, w) J) = insert w (outputs J) := image_insert _ _ _

theorem exists_eq_insert (hI : (permutation X).IsDatabase I) (hx : x ∈ inputs I) :
    ∃ w J, I = insert (x, w) J ∧ (permutation X).IsDatabase J ∧ x ∉ inputs J ∧ w ∉ outputs J := by
  obtain ⟨w, hw⟩ := mem_inputs.1 hx
  have same (e) (he : e ∈ I.erase (x, w)) := isDatabase_permutation.1 hI e (mem_of_mem_erase he) (x, w) hw
  refine ⟨w, I.erase (x, w), (insert_erase hw).symm, hI.mono (erase_subset _ _), fun h => ?_, fun h => ?_⟩
  all_goals obtain ⟨e, he, h⟩ := mem_image.1 h
  exacts [(mem_erase.1 he).1 (Prod.ext h ((same e he).1 h)), (mem_erase.1 he).1 (Prod.ext ((same e he).2 h) h)]

/-! ## Exchanging two inputs -/

def swapInputs (x y : X) (I : Finset (X × X)) : Finset (X × X) := relabelEntries (Equiv.swap x y) 1 I

theorem mem_swapInputs {a : X} : (a, w) ∈ swapInputs x y I ↔ (Equiv.swap x y a, w) ∈ I := mem_map_equiv

theorem swapInputs_swapInputs : swapInputs x y (swapInputs x y I) = I := by ext ⟨a, w⟩; simp [mem_swapInputs]

theorem swapInputs_self : swapInputs x x I = I := by ext ⟨a, w⟩; simp [mem_swapInputs]

theorem swapInputs_insert {a : X} : swapInputs x y (insert (a, w) I) = insert (Equiv.swap x y a, w) (swapInputs x y I) :=
  map_insert _ _ _

theorem swapInputs_of_notMem (hx : x ∉ inputs I) (hy : y ∉ inputs I) : swapInputs x y I = I := by
  ext ⟨a, w⟩
  rw [mem_inputs] at hx hy
  rw [mem_swapInputs, Equiv.swap_apply_def]
  grind

theorem card_swapInputs : #(swapInputs x y I) = #I := card_map _

theorem mem_inputs_swapInputs {a : X} : a ∈ inputs (swapInputs x y I) ↔ Equiv.swap x y a ∈ inputs I := by
  simp only [mem_inputs, mem_swapInputs]

theorem isDatabase_swapInputs : (permutation X).IsDatabase (swapInputs x y I) ↔ (permutation X).IsDatabase I := by
  have (I : Finset (X × X)) : (permutation X).IsDatabase I → (permutation X).IsDatabase (swapInputs x y I) :=
    fun ⟨φ, h⟩ => ⟨φ * Equiv.swap x y, fun e he => h (Equiv.swap x y e.1, e.2) (mem_swapInputs.1 he)⟩
  exact ⟨fun h => by simpa only [swapInputs_swapInputs] using this _ h, this I⟩

/-- Double counting along the involution that applies `(x y)` to a database. -/
theorem sum_sum_swapInputs {S S' : Finset (Finset (X × X))} {T T' : Finset (X × X) → Finset X}
    (h : ∀ I y, swapInputs x y I ∈ S' ∧ y ∈ T' (swapInputs x y I) ↔ I ∈ S ∧ y ∈ T I) (f g : Finset (X × X) → ℝ) :
    ∑ I ∈ S, f I * ∑ y ∈ T I, g (swapInputs x y I) = ∑ I ∈ S', g I * ∑ y ∈ T' I, f (swapInputs x y I) := by
  simp only [mul_sum, sum_sigma']
  refine sum_nbij' (fun p => ⟨swapInputs x p.2 p.1, p.2⟩) (fun p => ⟨swapInputs x p.2 p.1, p.2⟩)
    (fun p hp => mem_sigma.2 ((h _ _).2 (mem_sigma.1 hp))) (fun p hp => mem_sigma.2 ((h _ _).1 ?_)) ?_ ?_ ?_
  · simpa only [swapInputs_swapInputs] using mem_sigma.1 hp
  all_goals simp [swapInputs_swapInputs, mul_comm]

/-! ## The databases of one size -/

variable [Fintype X]

open Classical in
def withInput (x : X) (t : ℕ) : Finset (Finset (X × X)) := {I | (permutation X).IsDatabase I ∧ #I = t ∧ x ∈ inputs I}

open Classical in
def withoutInput (x : X) (t : ℕ) : Finset (Finset (X × X)) := {I | (permutation X).IsDatabase I ∧ #I = t ∧ x ∉ inputs I}

theorem mem_withInput : I ∈ withInput x t ↔ (permutation X).IsDatabase I ∧ #I = t ∧ x ∈ inputs I := by
  simp only [withInput, mem_filter, mem_univ, true_and]

theorem mem_withoutInput : I ∈ withoutInput x t ↔ (permutation X).IsDatabase I ∧ #I = t ∧ x ∉ inputs I := by
  simp only [withoutInput, mem_filter, mem_univ, true_and]

theorem isDatabase_insert (hJ : (permutation X).IsDatabase J) (hx : x ∉ inputs J) (hw : w ∉ outputs J) :
    (permutation X).IsDatabase (insert (x, w) J) :=
  (mem_answers (O := permutation X) (z := (false, x))).1 (by rwa [answers_forward hJ hx, mem_compl])

theorem forget_insert (hJ : (permutation X).IsDatabase J) (hx : x ∉ inputs J) (hw : w ∉ outputs J) :
    (permutation X).forget (false, x) (insert (x, w) J) = J :=
  IsDatabase.forget_insert (O := permutation X) (z := (false, x)) (a := w) (isDatabase_insert hJ hx hw) (mt defined_forward.1 hx)

theorem sum_withInput {M : Type} [AddCommMonoid M] (g : Finset (X × X) → M) :
    ∑ I ∈ withInput x (t + 1), g I = ∑ J ∈ withoutInput x t, ∑ w ∈ (outputs J)ᶜ, g (insert (x, w) J) := by
  have card {J : Finset (X × X)} (w) (hx : x ∉ inputs J) : #(insert (x, w) J) = #J + 1 :=
    card_insert_of_notMem fun h => hx (mem_inputs.2 ⟨w, h⟩)
  rw [sum_sigma', eq_comm]
  refine sum_bij (fun p _ => insert (x, p.2) p.1) ?_ ?_ (fun I hI => ?_) fun _ _ => rfl
  · simp only [mem_sigma, mem_withInput, mem_withoutInput, mem_compl]
    rintro ⟨J, w⟩ ⟨⟨hJ, rfl, hx⟩, hw⟩
    exact ⟨isDatabase_insert hJ hx hw, card w hx, by simp [inputs_insert]⟩
  · simp only [mem_sigma, mem_withoutInput, mem_compl]
    rintro ⟨J, w⟩ ⟨⟨hJ, -, hx⟩, hw⟩ ⟨J', w'⟩ ⟨⟨hJ', -, hx'⟩, hw'⟩ e
    obtain rfl : J = J' := (forget_insert hJ hx hw).symm.trans ((congrArg _ e).trans (forget_insert hJ' hx' hw'))
    rw [show w = w' from insert_entry_injective (O := permutation X) (z := (false, x)) (mt defined_forward.1 hx) e]
  · obtain ⟨hI, size, hx⟩ := mem_withInput.1 hI
    obtain ⟨w, J, rfl, hJ, hx, hw⟩ := exists_eq_insert hI hx
    rw [card w hx] at size
    exact ⟨⟨J, w⟩, mem_sigma.2 ⟨mem_withoutInput.2 ⟨hJ, Nat.succ_injective size, hx⟩, mem_compl.2 hw⟩, rfl⟩

theorem cast_card_compl_outputs (hJ : J ∈ withoutInput x t) : (#(outputs J)ᶜ : ℝ) = Fintype.card X - t := by
  obtain ⟨database, size, -⟩ := mem_withoutInput.1 hJ
  rw [card_compl, Nat.cast_sub (card_le_univ _), outputs, database.card_image_snd, size]

/-! ## The transpositions within a database -/

/-- The bilinear form of the sum of the `t` transpositions that exchange `x` with an input of the database. -/
def swapForm (x : X) (t : ℕ) (f g : Finset (X × X) → ℝ) : ℝ := ∑ I ∈ withInput x t, f I * ∑ y ∈ inputs I, g (swapInputs x y I)

theorem swapForm_comm (f g : Finset (X × X) → ℝ) : swapForm x t f g = swapForm x t g f :=
  sum_sum_swapInputs (fun I y => by
    simp only [mem_withInput, isDatabase_swapInputs, card_swapInputs, mem_inputs_swapInputs, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    tauto) f g

theorem swapForm_le (f : Finset (X × X) → ℝ) : swapForm x t f f ≤ t * ∑ I ∈ withInput x t, f I ^ 2 := by
  have diagonal : swapForm x t (fun I => f I ^ 2) (fun _ => 1) = t * ∑ I ∈ withInput x t, f I ^ 2 := by
    rw [swapForm, mul_sum]
    refine sum_congr rfl fun I hI => ?_
    obtain ⟨hI, size, -⟩ := mem_withInput.1 hI
    rw [sum_const, inputs, hI.card_image_fst, size, nsmul_eq_mul, mul_one, mul_comm]
  have mean : 2 * swapForm x t f f ≤ swapForm x t (fun I => f I ^ 2) (fun _ => 1) + swapForm x t (fun _ => 1) fun I => f I ^ 2 := by
    simp only [swapForm, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun I _ => sum_le_sum fun y _ => by nlinarith [sq_nonneg (f I - f (swapInputs x y I))]
  rw [swapForm_comm (fun _ => 1), diagonal] at mean
  linarith

/-! ## The two cases -/

/-- What is used of the marginals of an eigenvector with no part of degree below `t`. -/
structure EigenMarginals (x : X) (t : ℕ) (c : ℝ) (μ : Finset (X × X) → ℝ) : Prop where
  sum_answers : ∀ z J, ∑ a ∈ (permutation X).answers z J, μ (insert ((permutation X).entry z a) J) = μ J
  eigen : ∀ I, ∑ y, μ (swapInputs x y I) = c * μ I
  small : ∀ I, #I < t → μ I = 0

namespace EigenMarginals
variable {c : ℝ} {μ : Finset (X × X) → ℝ} (h : EigenMarginals x t c μ)
include h

/-- The other transpositions move the entry at `x` to each free input, which amounts to forgetting it. -/
theorem sum_inputs (hI : (permutation X).IsDatabase I) (hx : x ∈ inputs I) :
    ∑ y ∈ inputs I, μ (swapInputs x y I) = (c + 1) * μ I - μ ((permutation X).forget (false, x) I) := by
  have total := (sum_add_sum_compl (inputs I) _).trans (h.eigen I)
  obtain ⟨w, J, rfl, hJ, hx, hw⟩ := exists_eq_insert hI hx
  have free : ∑ y ∈ (inputs J)ᶜ, μ (insert (y, w) J) = μ J := by
    rw [← h.sum_answers (true, w) J, answers_inverse hJ hw]; rfl
  have moved : ∑ y ∈ (inputs (insert (x, w) J))ᶜ, μ (swapInputs x y (insert (x, w) J)) =
      ∑ y ∈ (inputs J)ᶜ.erase x, μ (insert (y, w) J) :=
    sum_congr (by rw [inputs_insert, compl_insert]) fun y hy => by
      rw [swapInputs_insert, Equiv.swap_apply_left, swapInputs_of_notMem hx (mem_compl.1 (mem_of_mem_erase hy))]
  rw [← add_sum_erase _ _ (mem_compl.2 hx)] at free
  rw [forget_insert hJ hx hw]
  linarith

theorem sum_inputs_of_mem (hI : I ∈ withInput x t) : ∑ y ∈ inputs I, μ (swapInputs x y I) = (c + 1) * μ I := by
  obtain ⟨hI, size, hx⟩ := mem_withInput.1 hI
  have := hI.card_forget (defined_forward.2 hx)
  rw [h.sum_inputs hI hx, h.small ((permutation X).forget (false, x) I) (by omega), sub_zero]

/-- If there is weight on the databases with the input `x`, then `c ≤ t − 1`. -/
theorem eigenvalue_le : (c + 1) * ∑ I ∈ withInput x t, μ I ^ 2 ≤ t * ∑ I ∈ withInput x t, μ I ^ 2 := by
  refine le_trans (le_of_eq ?_) (swapForm_le μ)
  rw [swapForm, mul_sum]
  exact sum_congr rfl fun I hI => by rw [h.sum_inputs_of_mem hI]; ring

/-- The eigenvalue determines how the weight is divided. -/
theorem weight_eq : ∑ I ∈ withInput x t, μ I ^ 2 = (Fintype.card X - t - c) * ∑ J ∈ withoutInput x t, μ J ^ 2 := by
  have count := sum_sum_swapInputs (x := x) (S := withInput x t) (S' := withoutInput x t) (T := fun I => (inputs I)ᶜ) (T' := inputs)
    (fun I y => by
      simp only [mem_withInput, mem_withoutInput, mem_compl, isDatabase_swapInputs, card_swapInputs, mem_inputs_swapInputs,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      tauto) μ μ
  have total (I) := (sum_add_sum_compl (inputs I) _).trans (h.eigen I)
  have left (I) (hI : I ∈ withInput x t) : μ I * ∑ y ∈ (inputs I)ᶜ, μ (swapInputs x y I) = -1 * μ I ^ 2 := by
    linear_combination μ I * total I - μ I * h.sum_inputs_of_mem hI
  have right (J) (hJ : J ∈ withoutInput x t) :
      μ J * ∑ y ∈ inputs J, μ (swapInputs x y J) = (c - (Fintype.card X - t)) * μ J ^ 2 := by
    obtain ⟨hJ, size, hx⟩ := mem_withoutInput.1 hJ
    have fixed : ∑ y ∈ (inputs J)ᶜ, μ (swapInputs x y J) = (Fintype.card X - t) * μ J := by
      rw [sum_congr rfl fun y hy => congrArg μ (swapInputs_of_notMem hx (mem_compl.1 hy)), sum_const, nsmul_eq_mul, card_compl,
        Nat.cast_sub (card_le_univ _), inputs, hJ.card_image_fst, size]
    linear_combination μ J * total J - μ J * fixed
  rw [sum_congr rfl left, sum_congr rfl right, ← mul_sum, ← mul_sum] at count
  linear_combination -count

/-- Exchanging `x` with another input `y`, and then forgetting the entry at `x`, replaces the answer at `y`. -/
theorem sum_replace (hJ : J ∈ withoutInput x t) (hy : y ∈ inputs J) :
    ∑ w ∈ (outputs J)ᶜ, μ ((permutation X).forget (false, x) (swapInputs x y (insert (x, w) J))) = -μ J := by
  obtain ⟨hJ, size, hx⟩ := mem_withoutInput.1 hJ
  obtain ⟨b, K, rfl, hK, hyK, hb⟩ := exists_eq_insert hJ hy
  rw [inputs_insert, mem_insert, not_or] at hx
  rw [card_insert_of_notMem fun h => hyK (mem_inputs.2 ⟨b, h⟩)] at size
  have zero : ∑ w ∈ (outputs K)ᶜ, μ (insert (y, w) K) = 0 := by
    rw [← h.small K (by omega), ← h.sum_answers (false, y) K, answers_forward hK hyK]; rfl
  rw [← add_sum_erase _ _ (mem_compl.2 hb)] at zero
  rw [← eq_neg_of_add_eq_zero_right zero, outputs_insert, compl_insert]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨hwb, hw⟩ := mem_erase.1 hw
  rw [swapInputs_insert, swapInputs_insert, Equiv.swap_apply_left, Equiv.swap_apply_right, swapInputs_of_notMem hx.2 hyK,
    Finset.insert_comm, forget_insert (isDatabase_insert hK hyK (mem_compl.1 hw)) (by simp [inputs_insert, hx])
      (by simp [outputs_insert, hb, hwb.symm])]

/-- In the second case, the marginals of size `t + 1` weigh hardly more than if they were spread evenly over the answers. -/
theorem next_weight_le (hc : c = Fintype.card X - t) :
    (c - t) * c * (c * ∑ I ∈ withInput x (t + 1), μ I ^ 2 - ∑ J ∈ withoutInput x t, μ J ^ 2) ≤
      t * ∑ J ∈ withoutInput x t, μ J ^ 2 := by
  let m (I : Finset (X × X)) : ℝ := μ ((permutation X).forget (false, x) I)
  have m_insert {J w} (hJ : J ∈ withoutInput x t) (hw : w ∈ (outputs J)ᶜ) : m (insert (x, w) J) = μ J :=
    congrArg μ (forget_insert (mem_withoutInput.1 hJ).1 (mem_withoutInput.1 hJ).2.2 (mem_compl.1 hw))
  have mμ : ∑ I ∈ withInput x (t + 1), m I * μ I = ∑ J ∈ withoutInput x t, μ J ^ 2 := by
    refine (sum_withInput _).trans (sum_congr rfl fun J hJ => ?_)
    have : ∑ w ∈ (outputs J)ᶜ, μ (insert (x, w) J) = μ J := by
      rw [← h.sum_answers (false, x) J, answers_forward (mem_withoutInput.1 hJ).1 (mem_withoutInput.1 hJ).2.2]; rfl
    rw [sum_congr rfl fun w hw => congrArg (· * μ (insert (x, w) J)) (m_insert hJ hw), ← mul_sum, this, sq]
  have mm : ∑ I ∈ withInput x (t + 1), m I * m I = c * ∑ J ∈ withoutInput x t, μ J ^ 2 := by
    rw [sum_withInput, mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    rw [sum_congr rfl fun w hw => congrArg (fun a => a * a) (m_insert hJ hw), sum_const, nsmul_eq_mul,
      cast_card_compl_outputs hJ, hc, sq]
  have form (g) : swapForm x (t + 1) g μ =
      (c + 1) * ∑ I ∈ withInput x (t + 1), g I * μ I - ∑ I ∈ withInput x (t + 1), m I * g I := by
    rw [swapForm, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun I hI => by rw [h.sum_inputs (mem_withInput.1 hI).1 (mem_withInput.1 hI).2.2]; simp only [m]; ring
  have form_mm : swapForm x (t + 1) m m = (c - t) * ∑ J ∈ withoutInput x t, μ J ^ 2 := by
    rw [swapForm, sum_withInput, mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    obtain ⟨database, size, hx⟩ := mem_withoutInput.1 hJ
    have (w) (hw : w ∈ (outputs J)ᶜ) : m (insert (x, w) J) * ∑ y ∈ inputs (insert (x, w) J), m (swapInputs x y (insert (x, w) J)) =
        μ J * (μ J + ∑ y ∈ inputs J, m (swapInputs x y (insert (x, w) J))) := by
      rw [inputs_insert, sum_insert hx, swapInputs_self, m_insert hJ hw]
    rw [sum_congr rfl this, ← mul_sum, sum_add_distrib, sum_comm, sum_congr rfl fun y hy => h.sum_replace hJ hy, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, cast_card_compl_outputs hJ, inputs, database.card_image_fst, size, hc]
    ring
  have bound := swapForm_le (x := x) (t := t + 1) fun I => c * μ I - m I
  have expand : swapForm x (t + 1) (fun I => c * μ I - m I) (fun I => c * μ I - m I) =
      c ^ 2 * swapForm x (t + 1) μ μ - c * swapForm x (t + 1) μ m - c * swapForm x (t + 1) m μ + swapForm x (t + 1) m m := by
    simp only [swapForm, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have square : ∑ I ∈ withInput x (t + 1), (c * μ I - m I) ^ 2 = c ^ 2 * ∑ I ∈ withInput x (t + 1), μ I ^ 2 -
      2 * c * ∑ I ∈ withInput x (t + 1), m I * μ I + ∑ I ∈ withInput x (t + 1), m I * m I := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [expand, square, swapForm_comm μ m, form, form, form_mm, mμ, mm] at bound
  simp only [← sq, Nat.cast_add, Nat.cast_one] at bound
  linarith

end EigenMarginals

end Shared.Quantum.Kim
