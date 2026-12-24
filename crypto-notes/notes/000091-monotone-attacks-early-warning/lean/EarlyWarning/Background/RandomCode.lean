import EarlyWarning.Definitions.Decoding
import EarlyWarning.Background.RandomLists
import Shared.Probability.RandomLinear

/-!
# Error vectors and the random code

The paper passes from its matrix to a uniform one by Lemma 5.3. All that it needs is that few columns are very probably
independent, and this is proved here directly: a nonzero vector has the syndrome zero with probability at most `q ^ (-r)`.
-/

noncomputable section
namespace EarlyWarning
open Matrix

theorem q_eq : q = 65521 := q_def
theorem k_eq : k = 32768 := k_def
theorem card_field : Fintype.card 𝔽 = q := ZMod.card q
theorem card_position : Fintype.card Position = 65536 := by rw [Fintype.card_sum, Fintype.card_fin, k_eq]
theorem card_row : Fintype.card Row = 32792 := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, k_eq]

/-! ## Error vectors -/

@[simp] theorem errorVector_nil : errorVector [] = 0 := rfl

@[simp] theorem errorVector_cons (a : Error) (x : List Error) : errorVector (a :: x) = Pi.single a.1 a.2 + errorVector x := by
  simp [errorVector]

theorem errorVector_eq_zero {x : List Error} {i : Position} (h : ∀ a ∈ x, a.1 ≠ i) : errorVector x i = 0 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.forall_mem_cons] at h
    rw [errorVector_cons, Pi.add_apply, ih h.2, Pi.single_eq_of_ne h.1.symm, add_zero]

theorem hammingNorm_errorVector_le (x : List Error) : hammingNorm (errorVector x) ≤ x.length := by
  refine (Finset.card_le_card (t := (x.map Prod.fst).toFinset) fun i hi => ?_).trans ((List.toFinset_card_le _).trans (by simp))
  by_contra h
  exact (Finset.mem_filter.1 hi).2 (errorVector_eq_zero fun a ha e => h (List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, e⟩)))

@[simp] theorem χ_zero : χ 0 = .pure 0 := by simp [χ]

theorem χ_succ (v : ℕ) : χ (v + 1) = (unif Error).bind fun a => (χ v).map (Pi.single a.1 a.2 + ·) := by
  simp [χ, randomList_succ]

theorem hammingNorm_le_of_mem_support {v : ℕ} {e : ErrorVector} (h : e ∈ (χ v).support) : hammingNorm e ≤ v := by
  obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 h
  exact mem_support_randomList.1 hx ▸ hammingNorm_errorVector_le x

/-- Permuting the positions and scaling the entries does not change the distribution. -/
theorem χ_map_monomial (σ : Equiv.Perm Position) {c : Position → 𝔽} (hc : ∀ i, c i ≠ 0) (v : ℕ) :
    ((χ v).map fun e i => c i * e (σ i)) = χ v := by
  induction v with
  | zero => rw [χ_zero]; exact congrArg Law.pure (funext fun i => mul_zero (c i))
  | succ v ih =>
    have move : (law fun a : Error => (σ.symm a.1, c (σ.symm a.1) * a.2)) = unif Error := by
      refine law_bijective (Finite.injective_iff_bijective.1 fun a b h => ?_)
      have same : a.1 = b.1 := σ.symm.injective (congrArg Prod.fst h)
      exact Prod.ext same (mul_left_cancel₀ (hc (σ.symm b.1)) (by simpa only [same] using congrArg Prod.snd h))
    rw [χ_succ]
    conv_rhs => rw [← move, ← ih]
    simp only [Law.bind_map, law_bind, Law.map_map]
    refine Law.bind_congr _ fun a => Law.map_congr _ fun e => funext fun i => ?_
    by_cases h : σ i = a.1
    · simp [← h, mul_add]
    · simp [h, Equiv.eq_symm_apply]

/-- The positions of the nonzero entries. -/
def supp (e : ErrorVector) : Finset Position := {i | e i ≠ 0}

@[simp] theorem mem_supp {e : ErrorVector} {i : Position} : i ∈ supp e ↔ e i ≠ 0 := by simp [supp]

theorem card_supp (e : ErrorVector) : (supp e).card = hammingNorm e := by rw [supp, hammingNorm]

attribute [irreducible] supp

/-! ## Syndromes -/

/-- For `e = (s, s')`, the syndrome is `X s + (s', 0)`. -/
theorem parityCheck_mulVec (X : Matrix Row (Fin k) 𝔽) (e : ErrorVector) :
    parityCheck X *ᵥ e = X *ᵥ (e ∘ .inl) + Sum.elim (e ∘ .inr) 0 := by
  rw [parityCheck, fromCols_mulVec, fromRows_mulVec, one_mulVec, zero_mulVec]

theorem pr_syndrome_eq_zero_le {e : ErrorVector} (he : e ≠ 0) : (randomCode.pr fun H => H *ᵥ e = 0) ≤ 1 / q ^ Fintype.card Row := by
  simp only [randomCode, pr_law, parityCheck_mulVec]
  by_cases hs : e ∘ Sum.inl = 0
  · rw [Law.pr_eq_zero]
    · positivity
    refine fun X h => he (funext fun | .inl i => congrFun hs i | .inr i => ?_)
    simpa [hs] using congrFun h (.inl i)
  · simp only [add_eq_zero_iff_eq_neg]
    rw [pr_eq_of_unif (law_mulVec hs), Fintype.card_fun, card_field, Nat.cast_pow]

/-- Columns are independent if no nonzero vector on them has the syndrome zero. -/
theorem linearIndepOn_col_iff {m ι F : Type} [Fintype ι] [Field F] {H : Matrix m ι F} {S : Set ι} :
    LinearIndepOn F H.col S ↔ ∀ e : ι → F, (∀ i ∉ S, e i = 0) → H *ᵥ e = 0 → e = 0 :=
  linearIndepOn_iff.trans (Finsupp.equivFunOnFinite.forall_congr fun e => by
    simp [Finsupp.mem_supported', Finsupp.linearCombination_apply, Finsupp.sum_fintype, mulVec_eq_sum, col_def,
      Finsupp.ext_iff, funext_iff])

/-- A syndrome has at most one preimage on independent columns. -/
theorem eq_of_independent {H : ParityCheck} {S : Finset Position} (h : LinearIndepOn 𝔽 H.col S) {e e' : ErrorVector}
    (outside : ∀ i ∉ S, e i = e' i) (syndrome : H *ᵥ e = H *ᵥ e') : e = e' :=
  sub_eq_zero.1 (linearIndepOn_col_iff.1 h (e - e') (fun i hi => sub_eq_zero.2 (outside i hi)) (by rw [mulVec_sub, syndrome, sub_self]))

/-- A dependence comes with its `q - 1` multiples, so Markov's inequality gains this factor on the union bound. -/
theorem pr_dependent_le (S : Finset Position) :
    (randomCode.pr fun H => ¬LinearIndepOn 𝔽 H.col S) ≤ (q : ℝ) ^ S.card / q ^ Fintype.card Row / (q - 1) := by
  classical
  obtain ⟨E, mem⟩ : ∃ E : Finset ErrorVector, ∀ e, e ∈ E ↔ e ≠ 0 ∧ ∀ i ∉ S, e i = 0 :=
    ⟨(Set.toFinite {e : ErrorVector | e ≠ 0 ∧ ∀ i ∉ S, e i = 0}).toFinset, fun _ => Set.Finite.mem_toFinset _⟩
  have few : E.card ≤ q ^ S.card := by
    refine (Finset.card_le_card_of_injOn (t := Finset.univ) (fun e (i : S) => e i) (fun _ _ => Finset.mem_univ _)
      fun e he e' he' h => funext fun i => ?_).trans (by simp)
    by_cases hi : i ∈ S
    · exact congrFun h ⟨i, hi⟩
    · rw [((mem e).1 he).2 i hi, ((mem e').1 he').2 i hi]
  have multiples (H : ParityCheck) (h : ¬LinearIndepOn 𝔽 H.col S) : (q - 1 : ℝ) ≤ (E.filter fun e => H *ᵥ e = 0).card := by
    simp only [linearIndepOn_col_iff, not_forall] at h
    obtain ⟨e, outside, zero, ne⟩ := h
    have : (Finset.univ.erase (0 : 𝔽)).card ≤ (E.filter fun e => H *ᵥ e = 0).card :=
      Finset.card_le_card_of_injOn (· • e) (fun c hc => Finset.mem_filter.2
        ⟨(mem _).2 ⟨smul_ne_zero (Finset.ne_of_mem_erase hc) ne, fun i hi => by simp [outside i hi]⟩,
          by rw [mulVec_smul, zero, smul_zero]⟩) (smul_left_injective 𝔽 ne).injOn
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_field, tsub_le_iff_right] at this
    exact sub_le_iff_le_add.2 (by exact_mod_cast this)
  have pos : (0 : ℝ) < q - 1 := by norm_num [q_eq]
  refine (Law.pr_mono _ multiples).trans ((Law.pr_ge_le _ (fun _ => Nat.cast_nonneg _) pos).trans
    (div_le_div_of_nonneg_right ?_ pos.le))
  rw [Law.ex_card_filter randomCode E fun e H => H *ᵥ e = 0]
  refine (Finset.sum_le_sum fun e he => pr_syndrome_eq_zero_le ((mem e).1 he).1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast few) (pow_nonneg (Nat.cast_nonneg _) _)

end EarlyWarning
