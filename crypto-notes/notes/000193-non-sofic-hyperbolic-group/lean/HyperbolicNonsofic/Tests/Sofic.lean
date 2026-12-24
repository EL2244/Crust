import HyperbolicNonsofic.Statements

/-!
# Tests of the definition of soficity

Theorem 1.1 denies that a group is sofic, so the danger is a definition that asks too much. This one holds for the two
classical families of sofic groups, follows from the weaker form that some authors use, and is equivalent to the
definition by ultraproducts. The main theorems use none of this.
-/

namespace HyperbolicNonsofic

open Finset Equiv

/-- The permutations in the definition may act on any finite nonempty set. -/
theorem sofic_of_finite_sets {Γ : Type} [Group Γ]
    (approximate : ∀ (F : Finset Γ) (ε : ℝ), 0 < ε →
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Nonempty W) (σ : Γ → Perm W),
        (∀ g ∈ F, ∀ h ∈ F, #{w | σ g (σ h w) ≠ σ (g * h) w} ≤ ε * Fintype.card W) ∧
        (∀ g ∈ F, g ≠ 1 → #{w | σ g w = w} ≤ ε * Fintype.card W)) : Sofic Γ := by
  intro F ε hε
  obtain ⟨W, _, _, _, σ, products, free⟩ := approximate F ε hε
  let e := Fintype.equivFin W
  refine ⟨Fintype.card W, fun g => e.permCongr (σ g), Fintype.card_pos,
    fun g hg h hh => le_of_eq_of_le ?_ (products g hg h hh), fun g hg ne => le_of_eq_of_le ?_ (free g hg ne)⟩
  · exact congrArg _ (card_equiv e.symm (by simp))
  · exact congrArg _ (card_equiv e.symm fun _ => by rw [mem_filter, mem_filter]; simp [eq_symm_apply])

/-- Each nontrivial element of `F` survives in a finite quotient, and the group acts on the product of these. -/
theorem residually_finite_groups_are_sofic : ResiduallyFiniteGroupsAreSofic := by
  classical
  refine fun Γ _ _ => sofic_of_finite_sets fun F ε hε => ?_
  choose N hN using fun g : F.erase 1 => Group.exists_finiteIndexNormalSubgroup_notMem g.1 (ne_of_mem_erase g.2)
  let Q := ∀ g, Γ ⧸ (N g).toSubgroup
  obtain ⟨f, survives⟩ : ∃ f : Γ →* Q, ∀ g ∈ F, g ≠ 1 → f g ≠ 1 := ⟨MonoidHom.pi fun _ => QuotientGroup.mk' _,
    fun g hg ne e => hN ⟨g, mem_erase.2 ⟨ne, hg⟩⟩ ((QuotientGroup.eq_one_iff g).1 (congrFun e _))⟩
  have := Fintype.ofFinite Q
  have nonneg : 0 ≤ ε * Fintype.card Q := by positivity
  exact ⟨Q, inferInstance, inferInstance, ⟨1⟩, fun g => Equiv.mulLeft (f g),
    fun g _ h _ => by simpa [mul_assoc] using nonneg, fun g hg ne => by simpa [survives g hg ne] using nonneg⟩

open MeasureTheory Pointwise in
/-- Følner's condition holds if any finitely many elements lie in a finite subgroup. -/
theorem foelner_of_locallyFinite {Γ : Type} [Group Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
    (finite : ∀ F : Finset Γ, Finite (Subgroup.closure (F : Set Γ))) : (maxFoelner Γ (.count : Measure Γ)).NeBot := by
  classical
  refine Filter.neBot_of_le (f := Filter.atTop.map fun F : Finset Γ => (Subgroup.closure (F : Set Γ) : Set Γ)) ?_
  refine le_inf (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun F => ⟨.of_discrete, ?_, ?_⟩)))
    (le_iInf fun g => ?_)
  · exact Measure.count_ne_zero ⟨1, one_mem _⟩
  · exact (Measure.count_apply_lt_top.2 (Set.finite_coe_iff.1 (finite F))).ne
  · refine Filter.tendsto_iff_comap.1 (Filter.tendsto_map'_iff.2 (tendsto_const_nhds.congr' ?_))
    filter_upwards [Filter.eventually_ge_atTop {g}] with F hF
    have : g ∈ Subgroup.closure (F : Set Γ) := Subgroup.subset_closure (singleton_subset_iff.1 hF)
    simp [smul_coe_set this]

open MeasureTheory Pointwise in
/-- Følner's condition, in terms of finite sets. -/
theorem exists_foelner_set {Γ : Type} [Group Γ] [DecidableEq Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
    [(maxFoelner Γ (.count : Measure Γ)).NeBot] (F : Finset Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset Γ, A.Nonempty ∧ ∀ g ∈ F, #{a ∈ A | g * a ∉ A} ≤ ε * #A := by
  have h := isFoelner_maxFoelner Γ (.count : Measure Γ)
  have small (g : Γ) := (h.tendsto_meas_smul_symmDiff g).eventually_le_const (ENNReal.ofReal_pos.2 hε)
  obtain ⟨A, nonzero, finite, small⟩ :=
    (h.eventually_meas_ne_zero.and <| h.eventually_meas_ne_top.and <| F.eventually_all.2 fun g _ => small g⁻¹).exists
  lift A to Finset Γ using Measure.count_apply_lt_top.1 finite.lt_top
  refine ⟨A, nonempty_iff_ne_empty.2 (by simpa using nonzero), fun g hg => ?_⟩
  have sub : (↑{a ∈ A | g * a ∉ A} : Set Γ) ⊆ symmDiff (g⁻¹ • (A : Set Γ)) A := fun a ha =>
    .inr (by simpa [Set.mem_inv_smul_set_iff] using ha)
  have := (measure_mono sub).trans ((ENNReal.div_le_iff nonzero finite).1 (small g hg))
  rw [id, Measure.count_apply_finset, Measure.count_apply_finset] at this
  simpa [hε.le] using ENNReal.toReal_mono (by finiteness) this

/-- Multiplication by `g` is defined on most of a Følner set, and extends to a permutation of it. -/
theorem amenable_groups_are_sofic : AmenableGroupsAreSofic := by
  classical
  refine fun Γ _ _ _ _ => sofic_of_finite_sets fun F ε hε => ?_
  obtain ⟨A, ⟨a₀, ha₀⟩, invariant⟩ := exists_foelner_set (F ∪ (F ×ˢ F).image fun p => p.1 * p.2) (half_pos hε)
  have extend (g : Γ) : ∃ σ : Perm A, ∀ a : A, g * a ∈ A → σ a = g * a := by
    obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair (α := {a : A // g * a ∈ A}) (·.1) (fun a => ⟨_, a.2⟩)
      Subtype.val_injective fun a b e => by ext; simpa using e
    exact ⟨σ, fun a ha => congrArg Subtype.val (hσ ⟨a, ha⟩)⟩
  choose σ hσ using extend
  have leaving (g : Γ) : #{a : A | g * a ∉ A} = #{a ∈ A | g * a ∉ A} :=
    card_bij (fun a _ => a.1) (by simp +contextual) (by simp) (by simp +contextual)
  simp only [← leaving] at invariant
  refine ⟨A, inferInstance, inferInstance, ⟨⟨a₀, ha₀⟩⟩, σ, fun g hg h hh => ?_, fun g hg ne => ?_⟩
  · have wrong : #{a | σ g (σ h a) ≠ σ (g * h) a} ≤ #{a : A | h * a ∉ A} + #{a : A | g * h * a ∉ A} := by
      refine (card_le_card fun a => ?_).trans (card_union_le _ _)
      simp only [mem_filter, mem_univ, true_and, mem_union, ← not_and_or]
      refine mt fun ⟨first, both⟩ => Subtype.ext ?_
      have e : g * σ h a = g * h * a := by rw [hσ h a first, mul_assoc]
      rw [hσ _ a both, hσ g _ (e ▸ both), e]
    have := invariant h (mem_union_left _ hh)
    have := invariant (g * h) (mem_union_right _ (mem_image.2 ⟨(g, h), mem_product.2 ⟨hg, hh⟩, rfl⟩))
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add] at wrong
    rw [Fintype.card_coe]
    linarith
  · have fixed : #{a | σ g a = a} ≤ #{a : A | g * a ∉ A} := by
      refine card_le_card fun a => ?_
      simp only [mem_filter, mem_univ, true_and]
      exact fun e stays => ne (by simpa [e] using hσ g a stays)
    rw [Fintype.card_coe]
    exact ((Nat.cast_le.2 fixed).trans (invariant g (mem_union_left _ hg))).trans
      (mul_le_mul_of_nonneg_right (half_le_self hε.le) (Nat.cast_nonneg _))

/-- The group `ℚ/ℤ` satisfies Følner's condition, so it is sofic. It is divisible, so it is not residually finite. -/
theorem sofic_not_residuallyFinite : Sofic (Multiplicative (AddCircle (1 : ℚ))) ∧
    ¬ Group.ResiduallyFinite (Multiplicative (AddCircle (1 : ℚ))) := by
  constructor
  · let : MeasurableSpace (Multiplicative (AddCircle (1 : ℚ))) := ⊤
    have : DiscreteMeasurableSpace (Multiplicative (AddCircle (1 : ℚ))) := ⟨fun _ => trivial⟩
    refine amenable_groups_are_sofic _ (foelner_of_locallyFinite fun F => CommGroup.finite_of_fg_isMulTorsion _ fun g => ?_)
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective g.1.toAdd
    have : IsOfFinAddOrder g.1.toAdd := hq ▸ AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.2 ⟨q, by simp⟩
    exact (Subgroup.subtype_injective _).isOfFinOrder_iff.1 (isOfFinOrder_ofAdd_iff (x := g.1.toAdd) |>.2 this)
  · intro h
    have := Group.residuallyFinite_iff_forall_finiteIndex.1 h (.ofAdd ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) fun H _ => by
      have := H.pow_mem_of_index_ne_zero_of_dvd Subgroup.FiniteIndex.index_ne_zero
        (.ofAdd ((1 / 2 / H.index.factorial : ℚ) : AddCircle (1 : ℚ))) fun _ => Nat.dvd_factorial
      rwa [← ofAdd_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)] at this
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 (ofAdd_eq_one.1 this)
    have : (2 * n : ℤ) = 1 := by exact_mod_cast (by simp at hn; linarith : (2 * n : ℚ) = 1)
    omega

/-- Two maps, applied to each entry of a `k`-tuple, agree on the tuple if they agree on every entry. -/
theorem card_agree_on_tuples {W : Type} [Fintype W] [DecidableEq W] (k : ℕ) (f g : W → W) :
    #{w : Fin k → W | f ∘ w = g ∘ w} = #{w | f w = g w} ^ k := by
  rw [← Fintype.card_piFinset_const]
  congr 1
  ext w
  simp [funext_iff]

/-- Acting on `k`-tuples raises the fraction of fixed points to the `k`th power, and multiplies the errors by at most
`k`. -/
theorem sofic_amplification : SoficAmplification := by
  refine fun Γ _ weak => sofic_of_finite_sets fun F ε hε => ?_
  obtain ⟨c, hc, weak⟩ := weak F
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (sub_lt_self 1 hc)
  obtain ⟨n, σ, hn, products, moves⟩ := weak (ε / (k + 1)) (by positivity)
  have complement {W : Type} [Fintype W] (p : W → Prop) [DecidablePred p] :
      (#{w | ¬ p w} : ℝ) = Fintype.card W - #{w | p w} :=
    eq_sub_of_add_eq' (mod_cast card_filter_add_card_filter_not p)
  have size : (Fintype.card (Fin k → Fin n) : ℝ) = n ^ k := by simp
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨Fin k → Fin n, inferInstance, inferInstance, ⟨fun _ => ⟨0, hn⟩⟩, fun g => piCongrRight fun _ => σ g,
    fun g hg h hh => ?_, fun g hg ne => ?_⟩
  · show (#{w : Fin k → Fin n | ¬ ⇑(σ g * σ h) ∘ w = σ (g * h) ∘ w} : ℝ) ≤ _
    have few : (#{w | ¬ (σ g * σ h) w = σ (g * h) w} : ℝ) ≤ ε / (k + 1) * n := products g hg h hh
    obtain ⟨a, a_nonneg, agree⟩ : ∃ a : ℝ, 0 ≤ a ∧ #{w | (σ g * σ h) w = σ (g * h) w} = a * n :=
      ⟨_, div_nonneg (Nat.cast_nonneg _) n_pos.le, (div_mul_cancel₀ _ n_pos.ne').symm⟩
    rw [complement, agree, Fintype.card_fin, ← one_sub_mul] at few
    rw [complement, card_agree_on_tuples, Nat.cast_pow, agree, size, mul_pow, ← one_sub_mul]
    gcongr
    calc 1 - a ^ k ≤ k * (1 - a) := by linarith [one_add_mul_sub_le_pow (a := a) (by linarith) k]
      _ ≤ k * (ε / (k + 1)) := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right few n_pos) k.cast_nonneg
      _ ≤ (k + 1) * (ε / (k + 1)) := by gcongr; linarith
      _ = ε := by field_simp
  · show (#{w : Fin k → Fin n | σ g ∘ w = (·) ∘ w} : ℝ) ≤ _
    have few : (#{w | σ g w = w} : ℝ) ≤ (1 - c) * n := by
      have := (moves g hg ne).trans_eq (complement _)
      rw [Fintype.card_fin] at this
      linarith
    rw [card_agree_on_tuples, Nat.cast_pow, size]
    calc _ ≤ ((1 - c) * n) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) few k
      _ ≤ ε * n ^ k := by rw [mul_pow]; gcongr

/-! ## Ultraproducts -/

open Filter Topology

variable {W : Type} [Fintype W] [DecidableEq W]

theorem hammingDist_inv_mul (a b : Perm W) : hammingDist ⇑(a⁻¹ * b) id = hammingDist ⇑a ⇑b :=
  congrArg card (filter_congr fun w _ => not_congr (Perm.inv_eq_iff_eq.trans eq_comm))

theorem hammingDist_id (a : Perm W) : hammingDist ⇑a id = #{w | a w ≠ w} := rfl

/-- The families of permutations that move a vanishing fraction of the points. -/
def negligible {ι : Type} (U : Filter ι) (n : ι → ℕ) : Subgroup (∀ i, Perm (Fin (n i))) where
  carrier := {σ | Tendsto (fun i => (hammingDist ⇑(σ i) id / n i : ℝ)) U (𝓝 0)}
  one_mem' := by simpa using tendsto_const_nhds
  inv_mem' {σ} h := h.congr fun i => by
    rw [Pi.inv_apply, ← mul_one (σ i)⁻¹, hammingDist_inv_mul, Perm.coe_one]
  mul_mem' {σ τ} h h' := by
    refine squeeze_zero (fun _ => by positivity) (fun i => ?_) (by simpa using h.add h')
    rw [← add_div]
    gcongr
    have := hammingDist_triangle_right ⇑(σ i)⁻¹ ⇑(τ i) id
    rw [← hammingDist_inv_mul, inv_inv, ← mul_one (σ i)⁻¹, hammingDist_inv_mul, Perm.coe_one] at this
    exact_mod_cast this

theorem negligible_normal {ι : Type} (U : Filter ι) (n : ι → ℕ) : (negligible U n).Normal :=
  ⟨fun σ h τ => Tendsto.congr (fun i => by
    congr 2
    exact card_equiv (τ i) fun w => by rw [mem_filter, mem_filter]; simp) h⟩

/-- Approximations on larger and larger sets `F` form a homomorphism to the ultraproduct. Conversely, any lift of an
embedding is a good approximation at most indices. -/
theorem sofic_iff_ultraproduct : SoficIffUltraproduct := by
  classical
  refine fun Γ _ => ⟨fun sofic => ?_, fun ⟨ι, U, n, N, _, hN, f, injective⟩ => sofic_amplification Γ fun F => ?_⟩
  · choose n σ pos products free using fun i : Finset Γ × ℕ => sofic i.1 (1 / (i.2 + 1)) (by positivity)
    let U : Ultrafilter (Finset Γ × ℕ) := .of atTop
    have le : (U : Filter (Finset Γ × ℕ)) ≤ atTop ×ˢ atTop := (Ultrafilter.of_le _).trans prod_atTop_atTop_eq.ge
    have mem (g : Γ) : ∀ᶠ i : Finset Γ × ℕ in U, g ∈ i.1 :=
      (tendsto_fst.mono_left le).eventually ((eventually_ge_atTop {g}).mono fun _ => singleton_subset_iff.1)
    have small : Tendsto (fun i : Finset Γ × ℕ => (1 / (i.2 + 1) : ℝ)) U (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_snd.mono_left le)
    have := negligible_normal U n
    refine ⟨_, U, n, negligible U n, this, fun _ => .rfl,
      .mk' (fun g => QuotientGroup.mk fun i => σ i g) fun g h => ?_, (injective_iff_map_eq_one _).2 fun g hg => ?_⟩
    · refine (QuotientGroup.eq.2 ?_).symm
      refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ small
      filter_upwards [mem g, mem h] with i hg hh
      rw [div_le_iff₀ (Nat.cast_pos.2 (pos i)), Pi.mul_apply, Pi.inv_apply, hammingDist_inv_mul]
      exact products i g hg h hh
    · by_contra ne
      have few : Tendsto (fun i => (hammingDist ⇑(σ i g) id / n i : ℝ)) U (𝓝 0) := (QuotientGroup.eq_one_iff _).1 hg
      obtain ⟨i, lt, hi⟩ := (((few.add small).eventually_lt_const (by norm_num : (0 : ℝ) + 0 < 1)).and (mem g)).exists
      have total := (Nat.cast_inj (R := ℝ)).2 (card_filter_add_card_filter_not (s := univ) fun w => σ i g w = w)
      have := free i g hi ne
      rw [← lt_sub_iff_add_lt, div_lt_iff₀ (Nat.cast_pos.2 (pos i)), hammingDist_id] at lt
      simp only [Nat.cast_add, card_fin] at total
      linarith
  · choose σ hσ using fun g => QuotientGroup.mk_surjective (f g)
    have moves (g) (ne : g ≠ 1) : ∃ c > 0, ∀ᶠ i in U, c ≤ (hammingDist ⇑(σ g i) id / n i : ℝ) := by
      have : σ g ∉ N := fun h => ne (injective (by rw [← hσ, map_one, (QuotientGroup.eq_one_iff _).2 h]))
      contrapose! this
      exact (hN _).2 (tendsto_order.2 ⟨fun a ha => .of_forall fun _ => ha.trans_le (by positivity), this⟩)
    choose! c pos hc using moves
    obtain ⟨c', pos', le⟩ : ∃ c' > 0, ∀ g ∈ F, g ≠ 1 → c' ≤ c g := by
      have (g) (hg : g ≠ 1) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ c g := nhdsWithin_le_nhds (Iic_mem_nhds (pos g hg))
      exact (eventually_mem_nhdsWithin.and
        (F.eventually_all.2 fun g _ => eventually_imp_distrib_left.2 (this g))).exists
    refine ⟨c', pos', fun ε hε => ?_⟩
    by_cases trivial : ∀ g ∈ F, g = 1
    · exact ⟨1, 1, one_pos, fun _ _ _ _ => by simpa using hε.le, fun g hg ne => (ne (trivial g hg)).elim⟩
    have products (g h) : ∀ᶠ i in U, (hammingDist ⇑(σ g i * σ h i) ⇑(σ (g * h) i) / n i : ℝ) < ε := by
      have : (σ g * σ h)⁻¹ * σ (g * h) ∈ N := QuotientGroup.eq.1 (by rw [QuotientGroup.mk_mul, hσ, hσ, hσ, map_mul])
      simpa only [Pi.mul_apply, Pi.inv_apply, hammingDist_inv_mul] using ((hN _).1 this).eventually_lt_const hε
    obtain ⟨i, close, far⟩ := ((F.eventually_all.2 fun g _ => F.eventually_all.2 fun h _ => products g h).and
      (F.eventually_all.2 fun g _ => eventually_imp_distrib_left.2 (hc g))).exists
    have n_pos : 0 < n i := by
      push Not at trivial
      obtain ⟨g, hg, ne⟩ := trivial
      exact Nat.pos_of_ne_zero fun e => by simpa [e] using (pos g ne).trans_le (far g hg ne)
    exact ⟨n i, (σ · i), n_pos, fun g hg h hh => ((div_lt_iff₀ (Nat.cast_pos.2 n_pos)).1 (close g hg h hh)).le,
      fun g hg ne => (le_div_iff₀ (Nat.cast_pos.2 n_pos)).1 ((le g hg ne).trans (far g hg ne))⟩

end HyperbolicNonsofic
