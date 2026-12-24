import DegreeFalls.Regularity.Counting
import DegreeFalls.Regularity.Minors
import DegreeFalls.Statements
import DegreeFalls.Transfer.Sublist

/-!
# One example is enough (Theorem 2.1)

A minor of the Macaulay matrix is nonzero at the example, and guarantees regularity wherever it is nonzero. Over `𝔽₂`
this seems to prove nothing. But a random binary list is cut out by the conjugates of one random vector over a huge
field, and leaving out `s` conjugates lowers the degree enough for the Schwartz–Zippel lemma. So the list almost always
lies in the span of a slightly longer one at which the minor is nonzero (Lemma 5.2, `Transfer/RandomVector.lean`).
Finally, part of a regular list is regular.
-/

namespace DegreeFalls
noncomputable section
open Finset Λ

variable {V G ι ν : Type} [AddCommMonoid G] [DecidableEq G] {w : V → G} {e : G} {T : Set G}

/-- Forms that are regular in their own degree are linearly independent. -/
theorem Regular.linearIndependent {k : Type} [Field k] [CharP k 2] [Fintype ι] {f : ι → Λ k V}
    (h : Graded w (fun _ => e) ⊥ f) (reg : Regular w (fun _ => e) T ⊥ f univ) (mem : e ∈ T) :
    LinearIndependent k f := by
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  obtain ⟨U, -, hU⟩ := reg (fun i => c i • monomial ∅)
    (fun i _ => Submodule.smul_mem _ _ (monomial_mem_supported (by simpa [degree] using mem))) (by simpa using hc)
  -- A trivial syzygy has no constant terms.
  let constant : Λ k V →ₐ[k] k := lift (fun _ => 0) fun _ => mul_zero 0
  have zero (j) : constant (f j) = 0 := mul_self_eq_zero.1 (by rw [← map_mul, h.mul_self, map_zero])
  simpa [zero] using congrArg constant (Ideal.mem_bot.1 (hU i (mem_univ i)))

variable [PartialOrder G] [CanonicallyOrderedAdd G] [Fintype V] [Fintype ν] {b : ν → Λ 𝔽₂ V} {M s : ℕ}

/-- The transfer, for forms that are combinations of given terms `b j` of one degree. -/
theorem pr_not_regular_le_columns (hb : ∀ j, b j ∈ forms 𝔽₂ w e) (he : e ≠ 0) (hT : IsLowerSet T)
    (columns : Finset (Finset V)) (hcolumns : ∀ t, e ≤ degree w t → degree w t ∈ T → t ∈ columns)
    {f₀ : Fin (M + s) → ν → 𝔽₂} (independent : LinearIndependent 𝔽₂ f₀)
    (reg : Regular w (fun _ => e) T ⊥ (fun i => ∑ j, f₀ i j • b j) univ) :
    (unif (Fin M → ν → 𝔽₂)).pr (fun f => ¬ Regular w (fun _ => e) T ⊥ (fun i => ∑ j, f i j • b j) univ)
      ≤ (#columns + 2) / 2 ^ s := by
  let K := AlgebraicClosure 𝔽₂
  let form (g : Fin (M + s) → ν → K) (i : Fin (M + s)) : Λ K V := ∑ j, g i j • extend K (b j)
  have graded (g) : Graded w (fun _ => e) ⊥ (form g) :=
    ⟨.bot _, fun _ => sum_mem fun j _ => Submodule.smul_mem _ _ (extend_mem_supported (hb j)), fun _ => he⟩
  -- The example is regular over the large field, so some minor `P` is nonzero at it.
  have reg : Regular w (fun _ => e) T ⊥ (form fun i => ofBinary K (f₀ i)) univ := by
    simpa only [form, ofBinary, map_sum, extend_smul] using (regular_extend_bot_iff (K := K)).2 reg
  obtain ⟨P, deg, nonzero, hP⟩ := reg.exists_minor (v := Function.uncurry) (e := 1) graded hT
    (fun i _ => .sum fun j _ => .smul (HasDegreeLEIn.coord (i, j)) _) columns
    fun t _ mem ⟨_, _, le⟩ => hcolumns t le mem
  -- The example is cut out by the conjugates of one vector, so Lemma 5.2 applies.
  obtain ⟨c, card⟩ : ∃ c, M + s + c = Fintype.card ν := Nat.le.dest (by simpa using independent.fintype_card_le_finrank)
  obtain ⟨β, hβ⟩ := exists_independent K c
  have likely := (isCutOut_ofBinary independent (by simpa using card) hβ).pr_not_liesIn_le card deg nonzero
  rw [mul_one] at likely
  -- Discard the spare forms.
  refine (Law.pr_mono _ fun f => mt fun ⟨g, hg, lies⟩ => ?_).trans likely
  have := (hP g hg).comp (graded g) hT (Prod.snd : Unit × _ → _) (S' := univ) (by simp) fun _ _ _ _ => Prod.ext rfl
  rw [← outside_univ] at this ⊢
  exact (lies.regular (b := fun _ : Unit => b) (fun _ => hb) he hT isLowerSet_univ this).comp
    ⟨isHomogeneous_outside w _, fun _ => sum_mem fun j _ => Submodule.smul_mem _ _ (hb j), fun _ => he⟩ hT (Prod.mk ())
    (by simp) (by simp)

/-- The transfer, in terms of the number `ρ` of all monomials with degree in `T`. Those with at most one variable are
not columns of the minor. -/
theorem pr_not_regular_le (hb : ∀ j, b j ∈ forms 𝔽₂ w e) (hT : IsLowerSet T) (mem : e ∈ T)
    (low : ∀ t : Finset V, #t ≤ 1 → degree w t ∈ T ∧ ¬ e ≤ degree w t)
    (monomials : Finset (Finset V)) (all : ∀ t, degree w t ∈ T → t ∈ monomials) {f₀ : Fin (M + s) → ν → 𝔽₂}
    (reg : Regular w (fun _ => e) T ⊥ (fun i => ∑ j, f₀ i j • b j) univ) :
    (unif (Fin M → ν → 𝔽₂)).pr (fun f => ¬ Regular w (fun _ => e) T ⊥ (fun i => ∑ j, f i j • b j) univ)
      ≤ #monomials / 2 ^ s := by
  classical
  have constant := low ∅ (by simp)
  have he : e ≠ 0 := fun zero => constant.2 zero.le
  obtain rfl | pos := s.eq_zero_or_pos
  · exact (Law.pr_le_one _ _).trans (by simpa using ⟨∅, all ∅ constant.1⟩)
  have form (i) : ∑ j, f₀ i j • b j ∈ forms 𝔽₂ w e := sum_mem fun j _ => Submodule.smul_mem _ _ (hb j)
  have independent := reg.linearIndependent ⟨.bot _, form, fun _ => he⟩ mem
  obtain ⟨v⟩ : Nonempty V := not_isEmpty_iff.1 fun _ => independent.ne_zero ⟨M, by omega⟩ <| Λ.ext fun t => by
    rw [map_zero, eq_empty_of_isEmpty t]
    exact mem_supported.1 (form _) ∅ he.symm
  have sub : {∅, {v}} ⊆ monomials := by simp [insert_subset_iff, all _ constant.1, all _ (low {v} (by simp)).1]
  rw [← card_sdiff_add_card_eq_card sub, card_pair (singleton_ne_empty v).symm, Nat.cast_add, Nat.cast_ofNat]
  refine pr_not_regular_le_columns hb he hT _ (fun t le mem => mem_sdiff.2 ⟨all t mem, fun ht => ?_⟩)
    (.of_comp (Fintype.linearCombination 𝔽₂ b) independent) reg
  exact (low t (by rcases mem_insert.1 ht with h | h <;> simp_all)).2 le

/-- **Theorem 2.1** for quadratic forms. -/
theorem Quadratics.pr_not_regularUpTo_le {n D : ℕ} (hD : 2 ≤ D) {f₀ : Quadratics (M + s) n} (reg : f₀.RegularUpTo D) :
    (unif (Quadratics M n)).pr (fun f => ¬ f.RegularUpTo D) ≤ monomialsUpTo n D / 2 ^ s := by
  simp only [Quadratics.regularUpTo_iff] at reg ⊢
  have := pr_not_regular_le (w := fun _ => 1) (e := 2) (b := fun t : {t : Finset (Fin n) // #t = 2} => monomial t.1)
    (fun t => monomial_mem_supported (by simpa using t.2)) (isLowerSet_Iic D) hD
    (fun t ht => by simp only [degree_one, Set.mem_Iic]; omega) {t | #t ≤ D} (by simp) reg
  rwa [card_filter_card_le, Fintype.card_fin] at this

/-- **Theorem 2.1** for bilinear forms. -/
theorem Bilinears.pr_not_regularUpTo_le {m n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {f₀ : Bilinears (M + s) m n}
    (reg : f₀.RegularUpTo a b) :
    (unif (Bilinears M m n)).pr (fun f => ¬ f.RegularUpTo a b) ≤ monomialsUpTo m a * monomialsUpTo n b / 2 ^ s := by
  have form {M} (f : Bilinears M m n) : f.form = fun i => ∑ p, f i p • monomial {Sum.inl p.1, Sum.inr p.2} :=
    funext fun i => by simp only [Bilinears.form, monomial_pair Sum.inl_ne_inr]
  simp only [Bilinears.regularUpTo_iff, form] at reg ⊢
  have low (t : Finset (Fin m ⊕ Fin n)) (ht : #t ≤ 1) :
      degree bidegree t ∈ Set.Iic (a, b) ∧ ¬ (1, 1) ≤ degree bidegree t := by
    have := card_toLeft_add_card_toRight (u := t)
    simp only [degree_bidegree, Set.mem_Iic, Prod.mk_le_mk]
    omega
  have := pr_not_regular_le (b := fun p : Fin m × Fin n => monomial {Sum.inl p.1, Sum.inr p.2}) (low := low)
    (fun _ => monomial_mem_supported (by simp [degree, bidegree])) (isLowerSet_Iic (a, b)) ⟨ha, hb⟩
    {t | #t.toLeft ≤ a ∧ #t.toRight ≤ b} (by simp) reg
  rwa [card_filter_bidegree, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at this

/-- **Theorem 2.1.** -/
theorem one_example_is_enough : OneExampleIsEnough :=
  ⟨fun _ _ _ _ hD ⟨_, reg⟩ => Quadratics.pr_not_regularUpTo_le hD reg,
    fun _ _ _ _ _ _ ha hb ⟨_, reg⟩ => Bilinears.pr_not_regularUpTo_le ha hb reg⟩

end
end DegreeFalls
