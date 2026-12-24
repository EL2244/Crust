import Witness.BrokenTests
/-! `Finds` and `NamesStaggered` fail without the gap of the final claim. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest.Witness
open PolyMultLevels (Pr IsGenerator)
variable {B K W : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] {Dom : Finset B}

/-- `main_theorem_example` without the gap of the final modulus is false. -/
theorem main_needs_gap (hB : Fintype.card B = 2 ^ 32) (hn : #Dom = 230685) :
    ¬ Pr (fun o : gens B K × (W → K) => ¬ ∀ v : K, ∃ φs, ∀ (M : B[X]) [Finite (AdjoinRoot M)], ∀ ψ' v',
      Pr (fun γ : K × AdjoinRoot M →ₗ[B] Fin 2 → B =>
        ¬ Finds 414 (fun (_ : Dom) (_ : W) => 0) o.1.1 o.2 v ψ' v' 729 70 4 φs γ) ≤ 1 / 2 ^ 128) ≤ 1 / 2 ^ 128 := by
  intro h
  obtain ⟨ξ, hξ⟩ := Field.exists_primitive_element_of_finite_top B K
  have : Nonempty (gens B K) := ⟨⟨ξ, mem_filter.2 ⟨mem_univ _, hξ⟩⟩⟩
  obtain ⟨o, ho⟩ := exists_not h (by norm_num)
  obtain ⟨φs, b⟩ := not_not.1 ho 0
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset Dom)) (n := 729) (by simp [hn])
  have := quotient_finite (monic_X (R := B))
  have k := Pr_kills (LinearMap.range (LinearMap.inr B K (AdjoinRoot (X : B[X])))) 2
  rw [LinearMap.finrank_range_of_inj LinearMap.inr_injective, (AdjoinRoot.powerBasis X_ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, natDegree_X, hB] at k
  have := (k.ge.trans (PolyMultLevels.Pr_mono fun γ z f => ?_)).trans (b X 0 1)
  · norm_num at this
  obtain ⟨D, P, -, fr, -, -, n, -, dP, e⟩ := f 0 S (fun _ => degree_zero.trans_lt (WithBot.bot_lt_coe _)) hS fun x _ a => by
    refine Eq.trans ?_ (congrFun (z _ ?_) a).symm
    · simp
    · rw [LinearMap.range_inr, LinearMap.mem_ker]; simp
  have P0 : ∀ i, P i = 0 := fun i => eq_zero_of_degree_lt_of_eval_index_eq_zero _ Subtype.val_injective.injOn
    ((dP i).trans_le (by exact_mod_cast le_trans (by norm_num) n)) fun x hx => by
      obtain ⟨-, a, c⟩ := mem_filter.1 hx
      exact (div_eq_zero_iff.1 (c i).symm).resolve_right a
  have u := fr.2 D dvd_rfl fun i => by simp [P0]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, mul_one] at e
  exact not_isUnit_X (isUnit_of_dvd_unit (AdjoinRoot.mk_eq_zero.1 e.symm) u)

/-- A false final claim of order `m` forces `εγ₂ ≥ Q^(-m)`: the late projection alone guards it. -/
theorem staggered_needs_gap {ι : Type} [Fintype ι] {x : ι → B} {𝒜 : Finset K} [Nonempty 𝒜]
    (h𝒜 : ∀ ξ ∈ 𝒜, IsGenerator B ξ) (he : 2 ≤ finrank B K) {d As r r₀ c' e' : ℕ} {S : Finset ι} (hS : Tr x S)
    (hA : #S = As) (hd : d + 1 + r ≤ As)
    {R' : Type} [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R']
    (h2 : Gap B R' 2) (hc : Gap B R' c') (hdim : finrank B R' ≤ e') {v₀ : R'} (hv : v₀ ≠ 0) {a b c : ℝ}
    (h1 : a < 1) (hb : b < 1) (h : NamesStaggered d x (fun _ (_ : W) => 0) 𝒜 As r r₀ c' e' a b c) :
    1 / (Fintype.card B : ℝ) ^ (1 * ord B v₀) ≤ c := by
  obtain ⟨o, ho⟩ := exists_not h h1
  obtain ⟨γ₀, hγ⟩ := exists_not (not_not.1 ho 0) hb
  obtain ⟨φs, f, k⟩ := not_not.1 hγ 0
  have g := (gap_field (h𝒜 _ o.1.2)).mono he
  have p := false_claim (d := d) (s := 1) (U := fun (_ : ι) (_ : W) => (0 : B)) (f := 0)
    (ψ := fun i => (AEval.of B K o.1.1 (o.2 i), (0 : R'))) (g.prod h2) hS (by simp) (by simp) (0, v₀)
  have q : ord B ((0, v₀) : AEval B K o.1.1 × R') ≤ ord B v₀ :=
    ord_map_le (B := B) (LinearMap.inr B[X] (AEval B K o.1.1) R') v₀
  have Q1 : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos
  refine le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ Q1 (Nat.mul_le_mul_left _ q)))
    (p.trans ((PolyMultLevels.Pr_mono fun γ ⟨g₂, hg⟩ w => ?_).trans (k R' hc hdim (fun _ => 0) v₀)))
  have r0 : PolyMultLevels.rep B o.1.1 (0 : K) = 0 := by
    have sp : (PolyMultLevels.rep B o.1.1 (0 : K)).degree < finrank B K ∧ aeval o.1.1 (PolyMultLevels.rep B o.1.1 (0 : K)) = 0 :=
      Classical.epsilon_spec (p := fun q : B[X] => q.degree < finrank B K ∧ aeval o.1.1 q = 0)
        ⟨0, by simpa using WithBot.bot_lt_coe _, map_zero _⟩
    by_contra n
    exact absurd (gen_root (h𝒜 _ o.1.2) n sp.2) (not_le.2 ((natDegree_lt_iff_degree_lt n).2 sp.1))
  obtain ⟨φ, m, ⟨-, n⟩, z, -⟩ := w g₂ S hS hA fun p hp => ⟨by simp [Agrees1, r0], by simpa using hg p hp⟩
  have hc : #{p ∈ S | Fits x (fun _ (_ : W) => (0 : B)) φ p} + #{p ∈ S | ¬ Fits x (fun _ (_ : W) => (0 : B)) φ p} = #S :=
    card_filter_add_card_filter_not _
  obtain ⟨-, n2⟩ := (PinProtocolCounts.nrm_le (κ := d) (π := φ)).1 (le_refl (nrm d φ))
  have P0 : ∀ i, φ.2 i = 0 := fun i => eq_zero_of_degree_lt_of_eval_index_eq_zero
    {p ∈ S | Fits x (fun _ (_ : W) => (0 : B)) φ p} (hS.mono (filter_subset _ _))
    (degree_le_natDegree.trans_lt (by have := n2 i; exact_mod_cast (by omega))) fun p hp => by
      simpa using ((mem_filter.1 hp).2 i).symm
  have u := (f φ m).1.1.eq_one_of_isUnit ((f φ m).1.2 φ.1 dvd_rfl fun i => by simp [P0])
  simp [defect_apply, hv, u] at z
end ProjQuotientTest.Witness
