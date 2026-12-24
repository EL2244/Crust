import PolyMultipliers.TableProtocols
import LayoutProtocol.ClaimLayerKnowledge
import RowLevels.GeneralDefs
/-! Naming in general form, and the claim layer. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace RandModGeneral.GeneralFormProofs
open ClaimLayer
open PolyMultLevels (Split Table Realises S1 Proto)
variable {B₀ B K W L G V I O Ξ Ω : Type} [Field B₀] [Field B] [Field K] [Algebra B₀ B] [Algebra B₀ K]
  [Algebra B K] [IsScalarTower B₀ B K] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V] [Fintype I]
  [Fintype Ξ] [Fintype Ω] {s dd μ H As r j₀ β c k δ : ℕ}

theorem long_sample_names {Θ : Type} [Fintype Θ] (x : First B K W L G V s dd) (hc : finrank B K = c) (h2 : 2 ≤ c)
    (Dom : Finset B) (U : B → W → B) {m : Θ → B[X]} {γ ε' : ℝ} (hm : Family m δ c γ) (hγ : 0 ≤ γ)
    (hA : k + δ + r + 2 * c ≤ As) (hj : j₀ ≤ As) (hε : 0 < ε') :
    Off (epsLong (Fintype.card B) #Dom (k + δ) As r ε' (colN (Fintype.card K) dd s (k + δ + δ + 2 * r)))
    fun o : Coin1 K V s => ∀ y : Rg o.1, ∃ φs : Option (Vec B W),
      (∀ φ ∈ φs, Named (AdjoinRoot.root _) (x.ψ o) y k (2 * c - 1) φ) ∧
      ∀ a : Θ → W → B[X], (∀ θ i, (a θ i).natDegree ≤ δ) →
      Off (eps2 (Fintype.card B) #Dom (k + δ) As r ε' + if φs.isSome then epsM (Fintype.card B) #Dom j₀ else
          epsP (Fintype.card K) (k + δ) δ As r c γ)
        fun t : Θ × (Rg o.1 →ₗ[B] B) =>
          Pins (AdjoinRoot.root _) (x.ψ o) y Dom U (k + δ) As j₀ φs (m t.1) (a t.1) t.2 := by
  have hq : (Fintype.card K : ℝ) = Fintype.card B ^ c := by
    rw [← hc]; exact_mod_cast Module.card_eq_pow_finrank (K := B) (V := K)
  have hm' : Mult m δ c ⌊γ * Fintype.card Θ⌋₊ := ⟨hm.monic, hm.deg, hm.fac,
    fun θ θ' => or_iff_not_imp_left.2 (hm.cop θ θ'), fun θ => Nat.le_floor (by
      have h := hm.mass θ
      have : Nonempty Θ := ⟨θ⟩
      rw [Pr, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at h
      convert h)⟩
  refine (ClaimLayer.LayerProofs.test_theorem (fun o : Coin1 K V s => AdjoinRoot.root (Mod o.1)) x.ψ Dom U hm' h2 hA hj hε
    (by unfold colN; positivity) fun N h0 hN => ClaimLayer.LayerProofs.dot_root_le x N h0 fun i => (hN i).trans (by omega)).mono
    le_rfl fun o ho y => ?_
  obtain ⟨φs, h1, h3⟩ := ho y
  refine ⟨φs, h1, fun a ha => (h3 a ha).mono (add_le_add le_rfl ?_) fun _ h => h⟩
  split_ifs
  · exact le_rfl
  · rw [epsP, hq, Nat.cast_mul, mul_div_right_comm]
    gcongr
    exact div_le_of_le_mul₀ (by positivity) hγ (Nat.floor_le (by positivity))

lemma family (σ : Split B₀ B I μ) : Family (fun θ : Theta B₀ K => aeval σ.sg (minpoly B₀ θ.1))
    (finrank B₀ B * finrank B K * μ) (finrank B K) ((finrank B₀ B * finrank B K : ℕ) / Fintype.card (Theta B₀ K)) := by
  have : Module.Finite B₀ K := Module.Finite.of_finite
  have : Module.Finite B₀ B := Module.Finite.of_finite
  have int : ∀ θ : K, IsIntegral B₀ θ := fun θ => .of_finite B₀ θ
  have fr : finrank B₀ B * finrank B K = finrank B₀ K := finrank_mul_finrank B₀ B K
  have b0 : 0 < finrank B₀ B := finrank_pos
  refine ⟨fun θ => ?_, fun θ => by rw [PolyMultLevels.natDegree_aeval, θ.2, σ.deg, fr], fun θ p hp hd => ?_,
    fun θ θ' h => ?_, fun θ => Pr_le_of_card ?_⟩
  · rw [PolyMultLevels.aeval_eq_comp]
    exact ((minpoly.monic (int θ)).map _).comp σ.monic σ.sg_pos.ne'
  · have : Fact (Irreducible p) := ⟨hp⟩
    have f1 : Module.Finite B (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.ne_zero).finite
    have f2 : Module.Finite B₀ (AdjoinRoot p) := Module.Finite.trans B _
    have z := AdjoinRoot.mk_eq_zero.2 hd
    rw [← AdjoinRoot.aeval_eq, PolyMultLevels.aeval_eq_comp, aeval_comp, aeval_map_algebraMap] at z
    have e := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (int θ.1)) z (minpoly.monic (int θ.1))
    have d := minpoly.degree_dvd (IsIntegral.of_finite B₀ (aeval (AdjoinRoot.root p) σ.sg))
    rw [← e, θ.2, ← fr, ← finrank_mul_finrank B₀ B (AdjoinRoot p), (AdjoinRoot.powerBasis hp.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim] at d
    exact Nat.dvd_of_mul_dvd_mul_left b0 d
  · exact ((minpoly.irreducible (int θ)).coprime_iff_not_dvd.2 fun d => h (congrArg _ (eq_of_monic_of_associated
      (minpoly.monic (int θ)) (minpoly.monic (int θ')) ((minpoly.irreducible (int θ)).associated_of_dvd
      (minpoly.irreducible (int θ')) d)))).map (aeval σ.sg : B₀[X] →ₐ[B₀] B[X]).toRingHom
  · refine (card_le_card_of_injOn (t := ((minpoly B₀ θ.1).aroots K).toFinset) Subtype.val (fun θ' h => ?_)
      Subtype.val_injective.injOn).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_))
    · have e : minpoly B₀ θ'.1 = minpoly B₀ θ.1 := PolyMultLevels.aeval_inj σ.sg_pos (by simpa using h)
      simp only [mem_coe, Multiset.mem_toFinset, mem_aroots]
      exact ⟨minpoly.ne_zero (int _), e ▸ minpoly.aeval B₀ _⟩
    · rw [natDegree_map, θ.2, fr]

lemma true_fold (σ : Split B₀ B I μ) {D D' : B[X]} {N : B₀[X]} (hN : N.Monic) (e : D * D' = aeval σ.sg N)
    (P : W → B[X]) (ω : W × I → K) {h : K[X]} (hh : h.degree < H)
    (E : N.map (algebraMap B₀ K) * h = PolyMultLevels.fold ω fun j => σ.cmp (D' * P j.1) j.2) :
    h = PolyMultLevels.fold ω fun j => (arr σ H (fun i => P i / D) j : B₀[X]) := by
  have h0 := e ▸ σ.aeval_ne hN.ne_zero
  have e1 : ∀ j : W × I, σ.cmp (D' * P j.1) j.2 = N * σ.cmp (P j.1 / D) j.2 + σ.cmp (D' * (P j.1 % D)) j.2 := fun j => by
    obtain ⟨l, hl⟩ := σ.cmp_eq j.2
    rw [hl, hl, hl, ← σ.lamOf_semi, ← σ.lamOf_add, ← e]
    exact congrArg _ (by linear_combination (-D') * EuclideanDomain.div_add_mod (P j.1) D)
  have d1 : (PolyMultLevels.fold ω fun j => σ.cmp (D' * (P j.1 % D)) j.2).degree < N.natDegree := PolyMultLevels.fold_deg _ fun j =>
    σ.cmp_deg (deg_mul_lt (n := D.natDegree) le_rfl (by
      rw [← degree_eq_natDegree (left_ne_zero_of_mul h0)]; exact degree_mod_lt _ (left_ne_zero_of_mul h0)) (by
      rw [← natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), e, PolyMultLevels.natDegree_aeval, σ.deg,
        mul_comm])) _
  have e2 : h = PolyMultLevels.fold ω fun j => σ.cmp (P j.1 / D) j.2 := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left (hN.map (algebraMap B₀ K)).ne_zero)
    refine eq_zero_of_dvd_of_degree_lt (dvd_mul_right _ _) ?_
    rw [degree_map, degree_eq_natDegree hN.ne_zero]
    convert d1 using 2
    simp only [mul_sub, E, e1, PolyMultLevels.fold, Polynomial.map_add, Polynomial.map_mul, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [← (modByMonic_eq_self_iff (p := h) (monic_X_pow H)).2 (by simpa using hh), e2, ← modByMonicHom_apply]
  simp only [PolyMultLevels.fold, map_sum, C_mul', map_smul, modByMonicHom_apply, arr, map_modByMonic _ (monic_X_pow H),
    Polynomial.map_pow, map_X]

lemma late (x : First B K W L G V s dd) (σ : Split B₀ B I μ) (hβ : finrank B₀ B = β) (hc : finrank B K = c)
    (h2 : 2 ≤ c) (hk : k = μ * H) (hδ : δ = β * c * μ) (hA : k + δ + r + 2 * c ≤ As) (hj : j₀ ≤ As)
    {ε' : ℝ} (hε : 0 < ε') (Dom : Finset B) (U : B → W → B) (Ξ : Type) [Fintype Ξ] :
    Off (epsLong (Fintype.card B) #Dom (k + δ) As r ε' (colN (Fintype.card K) dd s (k + δ + δ + 2 * r))) fun o : Coin1 K V s => ∀ y : Rg o.1, ∃ φs : Option (Vec B W),
      (∀ φ ∈ φs, Named (AdjoinRoot.root _) (x.ψ o) y k (2 * c - 1) φ) ∧
      ∀ (ω : Ξ → W × I → K) (h : Ξ → K[X]) (Φ : Ξ → Theta B₀ K → B[X] → K) (a : Ξ → Theta B₀ K → W → B[X]),
      (∀ ξ, (h ξ).degree < H) → (∀ ξ ζ, Realises σ ζ.1 (ω ξ) δ (Φ ξ ζ) (a ξ ζ)) →
      Off (eps2 (Fintype.card B) #Dom (k + δ) As r ε' + if φs.isSome then epsM (Fintype.card B) #Dom j₀ +
          (H + β * (2 * c - 1) : ℕ) / Fintype.card (Theta B₀ K) else
          epsP (Fintype.card K) (k + δ) δ As r c ((β * c : ℕ) / Fintype.card (Theta B₀ K)))
      fun t : Ξ × Theta B₀ K × (Rg o.1 →ₗ[B] B) => ∀ z : B[X], z.degree < (k + δ : ℕ) →
        Φ t.1 t.2.1 z = (h t.1).eval t.2.1.1 → As ≤ #{b ∈ Dom | Agrees (AdjoinRoot.root _) (x.ψ o) y
          (aeval σ.sg (minpoly B₀ t.2.1.1)) (a t.1 t.2.1) t.2.2 z b (U b)} →
        ∃ φ ∈ φs, #{b ∈ Dom | Agrees (AdjoinRoot.root _) (x.ψ o) y (aeval σ.sg (minpoly B₀ t.2.1.1))
          (a t.1 t.2.1) t.2.2 z b (U b) ∧ ¬ Fitted φ b (U b)} < j₀ ∧
          h t.1 = PolyMultLevels.fold (ω t.1) fun j => (arr σ H (fun i => φ.2 i / φ.1) j : B₀[X]) := by
  have : Module.Finite B₀ B := Module.Finite.of_finite
  have b0 : 0 < β := hβ ▸ finrank_pos
  have fam := family (K := K) σ
  rw [hβ, hc, ← hδ] at fam
  refine (long_sample_names x hc h2 Dom U fam (by positivity) hA hj hε).mono le_rfl fun o ho y => ?_
  obtain ⟨φs, h1, h3⟩ := ho y
  refine ⟨φs, h1, fun ω h Φ a hh hR => off_iff.2 (Pr_prod_le' (by
    unfold eps2 epsM epsP bb; positivity) fun ξ => off_iff.1 ?_)⟩
  obtain ⟨B1, b1, g1⟩ := h3 (a ξ) fun θ => (hR ξ θ).deg
  rcases φs with _ | φ
  · refine ⟨B1, b1, fun t ht z hz _ hA' => ?_⟩
    obtain ⟨φ, hφ, -⟩ := g1 t ht z hz hA'
    simp at hφ
  have hφ := h1 φ rfl
  obtain ⟨N, D', hN, hd, e⟩ := PolyMultLevels.conorm (B₀ := B₀) σ.sg hφ.monic.ne_zero
  have h0 := e ▸ σ.aeval_ne hN.ne_zero
  set A0 := N.map (algebraMap B₀ K) * h ξ - PolyMultLevels.fold (ω ξ) fun j => σ.cmp (D' * φ.2 j.1) j.2 with hA0
  have dA : A0.natDegree ≤ H + β * (2 * c - 1) := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hφ.degD
    have n1 := congrArg natDegree e
    rw [natDegree_mul hφ.monic.ne_zero (right_ne_zero_of_mul h0), PolyMultLevels.natDegree_aeval, σ.deg] at n1
    rw [hβ] at hd
    have n2 := Nat.mul_le_mul_right μ hd
    have n3 := Nat.le_mul_of_pos_left u (Nat.mul_pos σ.pos b0)
    have n4 := σ.pos
    refine PolyMultLevels.natDegree_le_pred (n := H + β * (2 * c - 1) + 1) (deg_sub_lt (deg_mul_lt
      ((natDegree_map _).trans_le hd) (hh ξ) (by rw [hu, mul_add]; omega)) (PolyMultLevels.fold_deg _ fun j => σ.cmp_deg
        (ClaimLayer.LayerProofs.nat_lt (natDegree_mul_le.trans_lt ?_)) _))
    have := hφ.degP j.1
    rw [hu, hk] at *
    nlinarith
  have b2 : Pr (fun t : Theta B₀ K × (Rg o.1 →ₗ[B] B) => A0 ≠ 0 ∧ A0.eval t.1.1 = 0) ≤
      (H + β * (2 * c - 1) : ℕ) / Fintype.card (Theta B₀ K) := by
    by_cases hv : A0 = 0
    · rw [Pr_false fun _ h => h.1 hv]; positivity
    exact ClaimLayer.LayerProofs.Pr_fib (Equiv.prodComm _ _) (by positivity) fun b => (Pr_mono fun a h => h.2).trans
      (ClaimLayer.LayerProofs.Pr_root Subtype.val_injective hv dA)
  refine ⟨_, (Pr_or_le _ _).trans ((add_le_add b1 b2).trans_eq (by simp [add_assoc])),
    fun t ht z hz c4 hA' => ?_⟩
  rw [not_or] at ht
  obtain ⟨φ', hφ', star, few⟩ := g1 t ht.1 z hz hA'
  obtain rfl : φ = φ' := Option.some.inj hφ'
  refine ⟨φ, rfl, few, true_fold σ hN e _ _ (hh ξ) (sub_eq_zero.1 (by_contra fun hn => ht.2 ⟨hn, ?_⟩))⟩
  have R := hR ξ t.1
  have e2 : aeval σ.sg N * z = D' * (φ.1 * z) := by rw [← e]; ring
  rw [star, zOf, mul_add, mul_sum] at e2
  simp only [mul_left_comm D'] at e2
  have e1 := congrArg (Φ ξ t.1) e2
  rw [R.semi, R.add, R.semi, minpoly.aeval, zero_mul, add_zero, c4] at e1
  rw [hA0, eval_sub, eval_mul, eval_map_algebraMap, e1, ← R.apply_asm, sub_eq_zero]
  exact congrArg _ (sum_congr rfl fun i _ => congrArg _ (σ.asm_cmp _).symm)
end RandModGeneral.GeneralFormProofs
