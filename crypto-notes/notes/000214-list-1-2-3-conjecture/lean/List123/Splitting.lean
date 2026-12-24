import List123.PermanentAsCoefficient
import List123.Statements
import List123.Refined

/-!
# The splitting theorem

Theorem 1.3 is the refined splitting theorem with every row and every column taken once.
-/

open Finset MvPolynomial

namespace List123

variable {K ι σ : Type*} [Field K] [Fintype ι]

theorem HasMonomialDividing.of_monomial_mul {p : MvPolynomial σ K} {s : σ →₀ ℕ} {c : σ → ℕ}
    (h : HasMonomialDividing (monomial s 1 * p) c) : HasMonomialDividing p fun i => c i - s i := by
  obtain ⟨d, hd, hdc⟩ := h
  exact ⟨d - s, fun h => hd (by simp [coeff_monomial_mul', h]), fun i => Nat.sub_le_sub_right (hdc i) (s i)⟩

/-- Theorem 4.1 with all `b j` and `c i` equal to `1`. The product of the forms outside some nonsingular submatrix has a
squarefree monomial in the variables outside it. -/
theorem exists_split_of_hall [CharZero K] [DecidableEq ι] [Fintype σ] (A : Matrix ι σ K)
    (hall : ∀ J : Finset ι, #J ≤ #(occurring A J)) :
    ∃ (k : ℕ) (J : Fin k ↪ ι) (I : Fin k ↪ σ), (A.submatrix J I).det ≠ 0 ∧
      HasMonomialDividing (∏ j ∈ (univ.map J)ᶜ, rowForm A j) fun i => 1 - picked I i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, .ofIsEmpty, .ofIsEmpty, by simp, 0, by simp, by simp⟩
  obtain ⟨k, J, I, -, hdet, hmon⟩ :=
    exists_refined_split A (fun _ => 1) (fun _ => 1) (fun _ => le_rfl) (by simpa using hall) (Classical.arbitrary ι)
  rw [prod_X_eq_monomial_picked] at hmon
  refine ⟨k, J, I, hdet, hmon.of_monomial_mul.of_dvd ?_⟩
  rw [← Fintype.prod_ite_mem (univ.map J)ᶜ]
  refine prod_dvd_prod_of_dvd _ _ fun j _ => ?_
  simp only [mem_compl]
  split_ifs <;> simp

/-- Two disjoint lists without repetitions, of the right total length, are a reordering. -/
theorem exists_reordering {k l : ℕ} (f : Fin k ↪ ι) (g : Fin l ↪ ι) (hfg : ∀ r s, f r ≠ g s)
    (hcard : k + l = Fintype.card ι) : ∃ e : Fin k ⊕ Fin l ≃ ι, e ∘ Sum.inl = f ∧ e ∘ Sum.inr = g :=
  ⟨.ofBijective (Sum.elim f g)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨f.injective.sumElim g.injective hfg, by simpa⟩), rfl, rfl⟩

/-- A nonzero generalized diagonal gives Hall's condition. -/
theorem HasNonzeroDiagonal.card_le_card_occurring {A : Matrix ι ι K} (h : HasNonzeroDiagonal A) (J : Finset ι) :
    #J ≤ #(occurring A J) :=
  have ⟨π, hπ⟩ := h
  card_le_card_of_injOn π (fun j hj => mem_occurring.2 ⟨j, hj, hπ j⟩) π.injective.injOn

/-- **Theorem 1.3 (Splitting theorem).** -/
theorem HasNonzeroDiagonal.splits [CharZero K] {A : Matrix ι ι K} (h : HasNonzeroDiagonal A) : Splits A := by
  classical
  obtain ⟨k, J, I, hdet, hmon⟩ := exists_split_of_hall A h.card_le_card_occurring
  -- List the other rows as `J'`. The monomial in their product is a nonzero permanent, on columns `I'` outside `I`.
  obtain ⟨l, J', hJ'⟩ : ∃ (l : ℕ) (J' : Fin l ↪ ι), univ.map J' = (univ.map J)ᶜ :=
    ⟨_, Function.Embedding.exists_of_card_eq_finset (Fintype.card_fin _)⟩
  rw [← hJ', prod_map] at hmon
  obtain ⟨I', hper, hI'⟩ := hmon.exists_permanent_ne_zero (A := A.submatrix J' id) fun _ => Nat.sub_le _ _
  have hcard : k + l = Fintype.card ι := by simpa [← hJ'] using card_add_card_compl (univ.map J)
  have hJJ' (r s) : J r ≠ J' s := fun e =>
    mem_compl.1 (hJ' ▸ mem_map_of_mem J' (mem_univ s)) (e ▸ mem_map_of_mem J (mem_univ r))
  have hII' (r s) : I r ≠ I' s := fun e => by
    have := picked_pos.2 ⟨r, e⟩
    have := hI' s
    omega
  obtain ⟨rows, hr, hr'⟩ := exists_reordering J J' hJJ' hcard
  obtain ⟨cols, hc, hc'⟩ := exists_reordering I I' hII' hcard
  exact ⟨k, l, rows, cols, by rwa [hr, hc], by rwa [hr', hc']⟩

theorem splitting_theorem : SplittingTheorem := fun _ _ _ _ _ _ h => h.splits

end List123
