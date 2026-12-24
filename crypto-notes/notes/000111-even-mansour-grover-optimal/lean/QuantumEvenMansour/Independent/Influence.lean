import Shared.Probability.Concentration.CountingEvents
import QuantumEvenMansour.Independent.OneRound
import QuantumEvenMansour.Independent.Degree
import QuantumEvenMansour.Majority.Laplacian
import QuantumEvenMansour.Majority.Swaps

/-! # With independent keys, each Laplacian contributes a factor O(t / N) -/

noncomputable section
namespace QuantumEvenMansour.Independent
open Equiv Finset Majority
open Fintype (card)
open Shared.Quantum (DegreeIn)
open scoped BigOperators
variable {X : Type} [DecidableEq X] {ℓ : ℕ} {U : Finset X} {e : Table X × Bool → Perm X → ℝ}

/-- What the Laplacians in the rounds `A` do to a factor `f` that depends on round `c` alone. -/
def roundPart (U : Finset X) (A : Finset (Fin ℓ)) (c : Fin ℓ) (f : Perm X → ℝ) (inp out : Perm X) : ℝ :=
  if c ∈ A then roundLaplacian U f inp out else f (out * inp⁻¹)

theorem roundPart_relabel {σ : Perm X} (hσ : σ ∈ permsOfFinset U) (A : Finset (Fin ℓ)) (c : Fin ℓ) (f : Perm X → ℝ)
    (inp out : Perm X) : roundPart U A c f (inp * σ) (out * σ) = roundPart U A c f inp out := by
  have := expect_permsOfFinset_mul hσ (inv_mem_permsOfFinset hσ) fun α => f (out * α * inp⁻¹)
  simp only [mul_assoc] at this
  simp only [roundPart, roundLaplacian, mul_inv_rev, mul_assoc, mul_inv_cancel_left, this]

variable [AddCommGroup X]

/-- The Laplacians act on a product factor by factor. -/
theorem laplacians_sum_prod {ι : Type} [Fintype ι] (k : ℕ → X) (A : Finset (Fin ℓ)) (g : ι → ℝ)
    (f : ι → Fin ℓ → Perm X → ℝ) :
    laplacians U A (fun H => ∑ I, g I * ∏ c, f I c (rounds k H c)) =
      fun H => ∑ I, g I * ∏ c, roundPart U A c (f I c) (inputs (k ·) H c) (H c.succ) := by
  induction A using Finset.induction_on with
  | empty => simp only [laplacians_empty, roundPart, notMem_empty, ite_false, rounds, inputs, mul_inv_rev, mul_assoc]
  | insert c A new ih =>
    funext H
    rw [laplacians_insert new, ih, laplacian, expect_sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun I _ => ?_
    have others (σ) (hσ : σ ∈ permsOfFinset U) :
        ∏ c', roundPart U A c' (f I c') (inputs (k ·) (twist c σ H) c') (twist c σ H c'.succ) =
          f I c (H c.succ * σ * (inputs (k ·) H c)⁻¹) *
            ∏ c' ∈ univ.erase c, roundPart U A c' (f I c') (inputs (k ·) H c') (H c'.succ) := by
      rw [← mul_prod_erase univ _ (mem_univ c)]
      refine congrArg₂ _ (by simp [roundPart, new, inputs, twist]) (prod_congr rfl fun c' hc' => ?_)
      have same : (c : ℕ) < c' + 1 ↔ (c : ℕ) < c' := by have := Fin.val_ne_of_ne (ne_of_mem_erase hc'); omega
      simp only [inputs, twist, Fin.val_succ, Fin.val_castSucc, same]
      split_ifs
      · rw [← mul_assoc, roundPart_relabel hσ]
      · rfl
    rw [← mul_expect, expect_congr rfl others, ← expect_mul, ← mul_sub,
      ← mul_prod_erase univ _ (mem_univ c), ← mul_prod_erase univ _ (mem_univ c), ← sub_mul]
    refine congrArg _ (congrArg₂ _ ?_ (prod_congr rfl fun c' hc' => ?_))
    · rw [roundPart, roundPart, ite_eq_right new, ite_eq_left (mem_insert_self c A), roundLaplacian]
    · simp only [roundPart, mem_insert, ne_of_mem_erase hc', false_or]

variable [Fintype X] {Key : Type} [Fintype Key] [Nonempty Key] {k : Key → ℕ → X}

/-- **Lemma 9.2**, for a function that is given by its coefficients `g`. -/
theorem expect_influence_le (frame : IsFrame e) (independent : (law fun K (c : Fin ℓ) => k K (c + 1)) = unif _)
    (g : (Fin (ℓ + 1) → Table X × Bool) → ℝ) {x : Point (Fin (ℓ + 1)) X} {A : Finset (Fin (ℓ + 1))} (other : x.1 ∉ A) :
    𝔼 K : Key, influence (k K) (fun P => ∑ I, g I * ∏ c, e (I c) (P c)) x A U ≤
      ∑ I, #U / card X * (∏ c ∈ A, (#U / card X * #(I c).1 : ℝ)) * g I ^ 2 := by
  let T (c : Fin (ℓ + 1)) (I : Table X × Bool) (inp out : Perm X) : ℝ :=
    (if c = x.1 then hits U x.2 inp out else 1) * roundPart U A c (e I) inp out
  let w (c : Fin (ℓ + 1)) (I : Table X × Bool) : ℝ :=
    (if c = x.1 then (#U / card X : ℝ) else 1) * if c ∈ A then (#U / card X * #I.1 : ℝ) else 1
  have bound (c) : RoundBound (T c) (w c) := by
    by_cases queried : c = x.1
    · simpa only [T, w, roundPart, queried, other, ite_true, ite_false, mul_one] using frame.roundBound_queried U x.2
    by_cases seen : c ∈ A
    · simpa only [T, w, roundPart, queried, seen, ite_true, ite_false, one_mul] using frame.roundBound_laplacian U
    · simpa only [T, w, roundPart, queried, seen, ite_false, one_mul] using frame.roundBound_plain
  have product (K : Key) : influence (k K) (fun P => ∑ I, g I * ∏ c, e (I c) (P c)) x A U =
      𝔼 H : Layers (ℓ + 1) X, (∑ I, g I * ∏ c, T c (I c) (inputs (k K ·) H c) (Fin.tail H c)) ^ 2 := by
    refine expect_congr rfl fun H _ => ?_
    have label_eq : (if x.2.1 then H x.1.succ else inputs (k K ·) H x.1).symm x.2.2 = label (k K) x H := by
      rw [label, sub_eq_add_neg]
      cases x.2.1 <;> rfl
    rw [laplacians_sum_prod (k K) A g fun I c => e (I c)]
    simp only [T, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, Fin.tail, exists_passes_iff]
    simp only [hits, label_eq]
    by_cases on : label (k K) x H ∈ U
    · simp only [ite_eq_left on, one_mul]
    · simp only [ite_eq_right on, zero_mul, mul_zero, sum_const_zero, zero_pow two_ne_zero]
  simp only [product]
  rw [expect_inputs (k := fun K (c : Fin (ℓ + 1)) => k K c) independent
    fun inp out => (∑ I, g I * ∏ c, T c (I c) (inp c) (out c)) ^ 2]
  refine expect_le univ_nonempty fun σ _ => (sweep T w (fun c I => ?_) bound σ g).trans_eq (sum_congr rfl fun I _ => ?_)
  · exact mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  · simp only [w]
    rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ _), prod_ite_mem, univ_inter]

/-- A function of degree at most `t` has seen the paths in `s` rounds with weight at most (|U|/N)·(|U| t / N)ˢ times its mean square. -/
theorem sum_influence_le (independent : (law fun K (c : Fin ℓ) => k K (c + 1)) = unif _) {t : ℕ}
    {f : (Fin (ℓ + 1) → Perm X) → ℝ} (degree : DegreeIn answer t f) (x : Point (Fin (ℓ + 1)) X) (s : ℕ) :
    ∑ A ∈ (univ.erase x.1).powersetCard s, 𝔼 K : Key, influence (k K) f x A U ≤
      #U / card X * (#U / card X * t) ^ s * 𝔼 P : Fin (ℓ + 1) → Perm X, f P ^ 2 := by
  obtain ⟨e, frame⟩ := exists_frame X
  have expansion := funext ((frame.tight.pi (Fin (ℓ + 1))).expansion f)
  have parseval := (frame.tight.pi (Fin (ℓ + 1))).parseval f
  have vanishes := fun I => frame.coefficient_eq_zero degree (I := I)
  generalize coefficient _ f = g at expansion parseval vanishes
  rw [← parseval, ← expansion]
  refine (sum_le_sum fun A hA => expect_influence_le frame independent g
    fun h => notMem_erase _ _ ((mem_powersetCard.1 hA).1 h)).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun I _ => ?_
  obtain large | small := lt_or_ge t (∑ c, #(I c).1)
  · simp [vanishes I large]
  rw [← sum_mul, ← mul_sum]
  gcongr
  -- An elementary symmetric polynomial is at most the corresponding power of the sum.
  refine ((le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 s.factorial_pos)).trans
    (factorial_mul_sum_powersetCard_prod_le _ (fun c => by positivity) s)).trans ?_
  rw [← mul_sum]
  gcongr
  exact_mod_cast (sum_le_sum_of_subset (subset_univ _)).trans small

end QuantumEvenMansour.Independent
