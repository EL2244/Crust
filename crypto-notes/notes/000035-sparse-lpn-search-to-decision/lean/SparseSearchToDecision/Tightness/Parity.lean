import SparseSearchToDecision.Resilience
import SparseSearchToDecision.Vote

/-!
# Every balanced predicate hides a noisy parity

Let `I` be a smallest set of inputs whose sum is correlated with the predicate. When the other inputs are random, the
label is a noisy parity of the inputs in `I`. In a family of tuples, this is the case as long as the entries outside `I`
hold positions that occur nowhere else. Remark 9.5 uses this for two tuples.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Finset Function

variable {ι : Type} {n k t : ℕ} {P : Predicate k} {I : Finset (Fin k)} {θ η : ℝ}

/-- When the inputs outside `I` are random, the label is the sum of the inputs in `I`, plus a noise bit of bias `θ`. -/
def ActsAsParity (P : Predicate k) (I : Finset (Fin k)) (θ : ℝ) : Prop :=
  ∀ fixed : Str k, ((unif (Str k)).ex fun z => meanSign (P (I.piecewise fixed z))) = θ * Cube.chi I fixed

theorem noisyXor_actsAsParity (nonneg : 0 ≤ η) (le_one : η ≤ 1) :
    ActsAsParity (noisyXor η : Predicate k) univ (1 - 2 * η) := fun fixed => by
  simp only [piecewise_univ, Law.ex_const, meanSign, noisyXor, Law.ex_map, ex_bernoulliBit nonneg le_one, bitSign_add,
    bitSign_zero, bitSign_one, Cube.chi_eq_bitSign_sum]
  ring

/-- A smallest set with a nonzero Fourier coefficient acts as a parity. -/
theorem exists_actsAsParity (balanced : nullLabel P = unif F2) (correlated : ¬CorrelationImmune t P) :
    ∃ I θ, ActsAsParity P I θ ∧ θ ≠ 0 ∧ #I ≤ t ∧ ¬CorrelationImmune #I P := by
  classical
  let coefficient := Cube.coeff fun z => (P z).pr (· = 1)
  obtain ⟨I₀, nonempty, small, nonzero⟩ : ∃ I : Finset (Fin k), I.Nonempty ∧ #I ≤ t ∧ coefficient I ≠ 0 := by
    simpa [CorrelationImmune] using correlated
  obtain ⟨I, hI, least⟩ := exists_min_image {I : Finset (Fin k) | I.Nonempty ∧ coefficient I ≠ 0} card
    ⟨I₀, mem_filter.2 ⟨mem_univ _, nonempty, nonzero⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hI least
  have signs (J : Finset (Fin k)) :
      Cube.coeff (fun z => meanSign (P z)) J = if J.Nonempty then -2 * coefficient J else 0 := by
    obtain rfl | nonempty := J.eq_empty_or_nonempty
    · simpa [nullLabel, meanSign_bind] using congrArg meanSign balanced
    · simp only [meanSign_eq, Cube.coeff_sub, Cube.coeff_const, Cube.coeff_const_mul]
      rw [ite_eq_right nonempty.ne_empty, ite_eq_left nonempty, zero_sub, neg_mul]
  refine ⟨I, -2 * coefficient I, fun fixed => ?_, mul_ne_zero (by norm_num) hI.2,
    (least I₀ ⟨nonempty, nonzero⟩).trans small, fun immune => hI.2 (immune I hI.1 le_rfl)⟩
  have smaller {J : Finset (Fin k)} (proper : J ⊂ I) : Cube.coeff (fun z => meanSign (P z)) J = 0 := by
    rw [signs, ite_eq_right_iff]
    exact fun nonempty =>
      mul_eq_zero_of_right _ (by_contra fun h => (card_lt_card proper).not_ge (least J ⟨nonempty, h⟩))
  rw [ex_fix_inputs fun z => meanSign (P z), Fintype.sum_eq_single I, ite_eq_left Subset.rfl, signs, ite_eq_left hI.1]
  exact fun J other => mul_eq_zero_of_left (ite_eq_right_iff.2 fun sub => smaller (ssubset_of_subset_of_ne sub other)) _

/-- If the entries outside `I` hold positions of their own, then each label agrees with the parity of its entries in `I`
with bias `θ`, independently of the others. -/
theorem ActsAsParity.ex_prod (parity : ActsAsParity P I θ) {A : ι → Tuple n k} (distinct : ∀ i, Injective (A i))
    (own : ∀ i j, j ≠ i → ∀ e ∉ I, ∀ e', A i e ≠ A j e') (Γ : Finset ι) :
    ((unif (Str n)).ex fun x => ∏ i ∈ Γ, (meanSign (P (x ∘ A i)) * Cube.chi I (x ∘ A i))) = θ ^ #Γ := by
  classical
  rw [unif_fun]
  induction Γ using Finset.induction_on with
  | empty => simp
  | insert i Γ new ih =>
    -- Draw the key afresh at the positions that the tuple `i` has to itself.
    rw [card_insert_of_notMem new, pow_succ', ← ih, ← Law.ex_const_mul]
    refine (ex_resample _ (Iᶜ.image (A i)) _).trans (Law.ex_congr _ fun x => ?_)
    have itself (fresh : Str n) : (Iᶜ.image (A i)).piecewise fresh x ∘ A i = I.piecewise (x ∘ A i) (fresh ∘ A i) :=
      funext fun e => by by_cases he : e ∈ I <;> simp [piecewise, (distinct i).eq_iff, he]
    have others (fresh : Str n) {j : ι} (hj : j ∈ Γ) : (Iᶜ.image (A i)).piecewise fresh x ∘ A j = x ∘ A j :=
      funext fun e' => piecewise_eq_of_notMem _ _ _ fun mem => by
        obtain ⟨e, outside, same⟩ := mem_image.1 mem
        exact own i j (ne_of_mem_of_not_mem hj new) e (mem_compl.1 outside) e' same
    have same_parity (z : Str k) : Cube.chi I (I.piecewise (x ∘ A i) z) = Cube.chi I (x ∘ A i) :=
      Cube.chi_congr fun e he => piecewise_eq_of_mem _ _ _ he
    have bias : (((unif F2).iid (Fin n)).ex fun fresh => meanSign (P (I.piecewise (x ∘ A i) (fresh ∘ A i)))) =
        θ * Cube.chi I (x ∘ A i) := by
      rw [← parity, unif_fun]
      exact congrArg (·.ex fun z => meanSign (P (I.piecewise (x ∘ A i) z)))
        (Law.pi_map_comp (fun _ : Fin n => unif F2) (distinct i))
    calc _ = ((unif F2).iid (Fin n)).ex fun fresh => meanSign (P (I.piecewise (x ∘ A i) (fresh ∘ A i))) *
            Cube.chi I (x ∘ A i) * ∏ j ∈ Γ, (meanSign (P (x ∘ A j)) * Cube.chi I (x ∘ A j)) := by
          refine Law.ex_congr _ fun fresh => ?_
          rw [prod_insert new, itself, same_parity]
          exact congrArg _ (prod_congr rfl fun j hj => by rw [others fresh hj])
      _ = _ := by rw [Law.ex_mul_const, Law.ex_mul_const, bias, mul_assoc θ, Cube.chi_mul_self, mul_one]

end SparseSearchToDecision
