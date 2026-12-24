import LayoutProtocol.UniformProbability
/-! The multipliers m_θ(σ). -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
section
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}

theorem theta_mult (y : Layout F B J μ k₀) (hμ : 1 ≤ μ) :
    Mult (fun θ : Theta F K => y.m θ.1) (finrank F B * finrank B K * μ) (finrank B K) (finrank F B * finrank B K) := by
  have int : ∀ θ : K, IsIntegral F θ := fun θ => .of_finite F θ
  have fr : finrank F B * finrank B K = finrank F K := finrank_mul_finrank F B K
  have b0 : 0 < finrank F B := finrank_pos
  have g0 : 0 < finrank B K := finrank_pos
  have deg : ∀ θ : Theta F K, (y.m θ.1).natDegree = finrank F B * finrank B K * μ := fun θ => by
    rw [Layout.m, Layout.lift, natDegree_map, natDegree_comp, θ.2, y.deg, fr]
  have cop : ∀ θ θ' : K, minpoly F θ ≠ minpoly F θ' → IsCoprime (y.m θ) (y.m θ') := fun θ θ' h =>
    ((minpoly.irreducible (int θ)).coprime_iff_not_dvd.2 fun d => h (eq_of_monic_of_associated
      (minpoly.monic (int θ)) (minpoly.monic (int θ')) ((minpoly.irreducible (int θ)).associated_of_dvd
      (minpoly.irreducible (int θ')) d))).map ((mapRingHom (algebraMap F B)).comp (compRingHom y.σ))
  refine ⟨fun θ => ((minpoly.monic (int θ)).comp y.monic (by rw [y.deg]; omega)).map _, deg,
    fun θ p hp hd => ?_, fun θ θ' => ?_, fun θ => ?_⟩
  · have : Fact (Irreducible p) := ⟨hp⟩
    have f1 : Module.Finite B (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.ne_zero).finite
    have f2 : Module.Finite F (AdjoinRoot p) := Module.Finite.trans B _
    have z := AdjoinRoot.mk_eq_zero.2 hd
    rw [← AdjoinRoot.aeval_eq, Layout.m, Layout.lift, aeval_map_algebraMap, aeval_comp] at z
    have e := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (int θ.1)) z (minpoly.monic (int θ.1))
    have d := minpoly.degree_dvd (IsIntegral.of_finite F (aeval (AdjoinRoot.root p) y.σ))
    rw [← e, θ.2, ← fr, ← finrank_mul_finrank F B (AdjoinRoot p), (AdjoinRoot.powerBasis hp.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim] at d
    exact Nat.dvd_of_mul_dvd_mul_left b0 d
  · by_cases h : minpoly F θ.1 = minpoly F θ'.1
    · exact .inl (by simp only [Layout.m, h])
    · exact .inr (cop _ _ h)
  · refine (card_le_card_of_injOn (t := ((minpoly F θ.1).aroots K).toFinset) Subtype.val (fun θ' h => ?_)
      Subtype.val_injective.injOn).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_))
    · have h : y.m θ'.1 = y.m θ.1 := by simpa using h
      have e : minpoly F θ'.1 = minpoly F θ.1 := by
        by_contra e
        have := cop _ _ e
        rw [h, isCoprime_self] at this
        have := natDegree_eq_zero_of_isUnit this
        rw [deg] at this
        exact (by positivity : 0 < finrank F B * finrank B K * μ).ne' this
      simp only [mem_coe, Multiset.mem_toFinset, mem_aroots]
      exact ⟨minpoly.ne_zero (int _), e ▸ minpoly.aeval F _⟩
    · rw [natDegree_map, θ.2, fr]

theorem theta_card {a : ℕ} (h : finrank F K = 2 ^ (a + 1)) :
    Fintype.card K ≤ Fintype.card (Theta F K) + Fintype.card F ^ 2 ^ a := by
  have N1 : 1 < Fintype.card F ^ 2 ^ a := Nat.one_lt_pow (by positivity) Fintype.one_lt_card
  rw [Fintype.card_subtype, ← card_univ,
    ← card_filter_add_card_filter_not (s := univ) fun θ : K => (minpoly F θ).natDegree = finrank F K]
  refine Nat.add_le_add_left ((card_le_card (t := (X ^ Fintype.card F ^ 2 ^ a - X : K[X]).roots.toFinset)
    fun θ hθ => ?_).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (FiniteField.X_pow_card_sub_X_natDegree_eq K N1).le))) _
  have int : IsIntegral F θ := .of_finite F θ
  have d := minpoly.degree_dvd int
  rw [h, Nat.dvd_prime_pow Nat.prime_two] at d
  obtain ⟨i, hi, e⟩ := d
  have hi' : i ≤ a := by
    by_contra hc
    exact (mem_filter.1 hθ).2 (by rw [e, h, show i = a + 1 by omega])
  have : Fintype (IntermediateField.adjoin F {θ}) := Fintype.ofFinite _
  have := FiniteField.pow_card_pow (2 ^ (a - i)) (IntermediateField.AdjoinSimple.gen F θ)
  rw [Module.card_eq_pow_finrank (K := F), IntermediateField.adjoin.finrank int, e, ← pow_mul, ← pow_add,
    Nat.add_sub_cancel' hi'] at this
  have := congrArg (algebraMap _ K) this
  rw [map_pow, IntermediateField.AdjoinSimple.algebraMap_gen] at this
  simp [FiniteField.X_pow_card_sub_X_ne_zero K N1, this]
end
end ClaimLayer.LayerProofs
