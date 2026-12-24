import ProjectedQuotients.StaggeredTestRow
import ProjectedQuotients.CompiledKnowledge
/-! Items of the staggered test, and pairs of items. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator Pr_mono Pr_false)
open PinProtocolCounts (cross)
variable {B W ι : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d n s As r : ℕ} {x : ι → B}
  {U : ι → W → B} {S : Finset ι} {φ : Vec B W}

lemma mult_of_smul (hφ : IsFrac φ) {χ : Vec B W} {g f : B[X]} (g0 : g ≠ 0) (e : g • χ = f • φ) :
    ∃ f' : B[X], χ = f' • φ := by
  have e1 : g * χ.1 = f * φ.1 := congrArg Prod.fst e
  have e2 : ∀ i, g * χ.2 i = f * φ.2 i := fun i => congrFun (congrArg Prod.snd e) i
  obtain ⟨-, a, b, h⟩ := isFrac_iff.1 hφ
  obtain ⟨k, rfl⟩ : g ∣ f := by
    rw [← mul_one f, ← h, mul_add, mul_sum]
    exact dvd_add ⟨a * χ.1, by linear_combination -a * e1⟩
      (dvd_sum fun i _ => ⟨b i * χ.2 i, by linear_combination -b i * e2 i⟩)
  exact ⟨k, smul_right_injective _ g0 (e.trans (mul_smul _ _ _))⟩

lemma Z_smul_mem {E : Finset ι} {f : B[X]} {j : ℕ} (h : f.natDegree + #E + nrm d φ < j)
    (hS : ∀ p ∈ S, p ∉ E → Fits x U φ p) : (f * Z x E) • φ ∈ Lev d x U S j := by
  have h1 : (f * Z x E) • φ ∈ Lev d x U ∅ j :=
    smul_mem_Lev ((Nat.add_le_add_right natDegree_mul_le _).trans_lt (by rwa [Z_eq, PinProtocolCounts.Z_deg])) (by simp)
  refine ⟨h1.1, h1.2.1, fun p hp i => ?_⟩
  by_cases e : p ∈ E
  · simp [Z_eq, PinProtocolCounts.Z_root e]
  · simp [mul_assoc, hS p hp e i]

section
variable {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  {ψ : W → M} {v : M}

lemma kinds0 (hM : Gap B M 2) (hA : d + 1 + r ≤ As) (hS : Tr x S) (hc : #S = As) :
    r + 1 ≤ cost d x U ∅ ψ v S ∨ (cost d x U ∅ ψ v S ∈ costs d As r ∧ Rank2 (NS d x U ∅ ψ v S)) ∨
    cost d x U ∅ ψ v S ≤ r ∧ ∃ φ ∈ cands d x U As r, Wh d x U ∅ ψ v As φ S := by
  subst hc
  refine (le_or_gt _ _).imp_right fun h => ?_
  have hd : d ≤ #S := by omega
  have := VS_fin (U := U) hS hd
  have : FiniteDimensional B (NS d x U ∅ ψ v S) := Submodule.finiteDimensional_of_le NS_le
  have h1 := cost_add (U := U) (O := ∅) (ψ := ψ) (v := v) hM hS hd
  refine (em _).imp (fun h2 => ⟨?_, h2⟩) fun h2 => ?_
  · have := h2.two_le
    exact mem_filter.2 ⟨mem_range.2 h, by omega⟩
  · have h0 : NS d x U ∅ ψ v S ≠ ⊥ := fun e => by rw [e, finrank_bot] at h1; omega
    obtain ⟨φ, f1, f2⟩ := whole_frac hS hd NS_le h0 h2
    have h3 := (whole_cost hM hS hd f1 h0 f2).1
    have h4 := miss_le (U := U) hS φ
    exact ⟨by omega, φ, mem_cands.2 ⟨f1, by omega⟩, hS, rfl, h0, f2⟩

/-- drop some of the points that are not fitted -/
lemma Wh.shrink (hM : Gap B M 2) (hφ : IsFrac φ) (h : Wh d x U ∅ ψ v As φ S) (hd : d ≤ As) {T : Finset ι}
    (hT : T ⊆ {p ∈ S | ¬ Fits x U φ p}) :
    ∃ S' ⊆ S, d ≤ #S' ∧ Wh d x U ∅ ψ v #S' φ S' ∧ {p ∈ S' | ¬ Fits x U φ p} = T := by
  obtain ⟨h1, rfl, h3, h4⟩ := h
  obtain ⟨c1, c2⟩ := whole_cost hM h1 hd hφ h3 h4
  obtain ⟨G, g1, g2, g3, -⟩ := ord_spec (B := B) (defect ψ v φ)
  have hc : #{p ∈ S | Fits x U φ p} + #{p ∈ S | ¬ Fits x U φ p} = #S := card_filter_add_card_filter_not _
  have hu : #({p ∈ S | Fits x U φ p} ∪ T) = #{p ∈ S | Fits x U φ p} + #T :=
    card_union_of_disjoint (disjoint_left.2 fun p a b => (mem_filter.1 (hT b)).2 (mem_filter.1 a).2)
  have s : {p ∈ S | Fits x U φ p} ∪ T ⊆ S := union_subset (filter_subset _ _) (hT.trans (filter_subset _ _))
  refine ⟨_, s, by omega, ⟨PinProtocolCounts.Tr.mono h1 s, rfl, (Submodule.ne_bot_iff _).2 ⟨(G * Z x T) • φ, mem_NS.2
    ⟨Z_smul_mem (by omega) fun p hp e => (mem_filter.1 ((mem_union.1 hp).resolve_right e)).2,
      by rw [map_smul, mul_comm, mul_smul, g2, smul_zero], by simp⟩,
    smul_ne_zero (mul_ne_zero g1.ne_zero PinProtocolCounts.Z_monic.ne_zero) fun e => hφ.1.ne_zero (congrArg Prod.fst e)⟩,
    fun χ hχ => ?_⟩, ?_⟩
  · obtain ⟨f, e⟩ := h4 _ (NS_up hM h1 s (by omega) hχ)
    exact mult_of_smul hφ PinProtocolCounts.Z_monic.ne_zero e
  · ext p
    simp only [mem_filter, mem_union]
    exact ⟨fun h => h.1.resolve_left fun a => h.2 a.2, fun h => ⟨.inr h, (mem_filter.1 (hT h)).2⟩⟩

/-- `γ` kills `I(S)` for a set `S`, whole with `φ`, whose unfitted points are `T` -/
def EvItem (d : ℕ) (x : ι → B) (U : ι → W → B) (ψ : W → M) (v : M) (φ : Vec B W) (T : Finset ι)
    (γ : M × ((∅ : Finset W) → B) →ₗ[B] Fin 1 → B) : Prop :=
  ∃ S, (d ≤ #S ∧ Wh d x U ∅ ψ v #S φ S ∧ {p ∈ S | ¬ Fits x U φ p} = T) ∧ ∀ a ∈ IS d x U ∅ ψ v S, γ a = 0

lemma Pr_EvItem (hM : Gap B M 2) (hφ : IsFrac φ) (T : Finset ι) {ν : ℕ}
    (hν : ν ≤ nrm d φ + #T + ord B (defect ψ v φ)) :
    Pr (EvItem d x U ψ v φ T) ≤ 1 / (Fintype.card B : ℝ) ^ ν := by
  by_cases h : ∃ S, d ≤ #S ∧ Wh d x U ∅ ψ v #S φ S ∧ {p ∈ S | ¬ Fits x U φ p} = T
  · obtain ⟨S₀, a0, ⟨a1, -, a3, a4⟩, rfl⟩ := h
    exact (Pr_mono fun γ ⟨S, ⟨b0, ⟨b1, _, b3, b4⟩, b5⟩, b6⟩ a ha => b6 a (whole_image hM b1 b0 hφ b3 b4
      a1 a0 (fun p hp hf => filter_subset _ _ (b5 ▸ mem_filter.2 ⟨hp, hf⟩)) ha)).trans
      ((Pr_kills_le (s := 1) (hν.trans (whole_cost hM a1 a0 hφ a3 a4).1)).trans_eq (by rw [one_mul]))
  · rw [Pr_false fun γ ⟨S, h1, _⟩ => h ⟨S, h1⟩]
    positivity

lemma Wh.evWhole (hM : Gap B M 2) (hφ : IsFrac φ) (h : Wh d x U ∅ ψ v As φ S) (hd : d ≤ As) {T : Finset ι}
    (hT : T ⊆ {p ∈ S | ¬ Fits x U φ p}) {γ} (k : ∀ a ∈ IS d x U ∅ ψ v S, γ a = 0) : EvItem d x U ψ v φ T γ :=
  let ⟨S', a, b⟩ := h.shrink hM hφ hd hT
  ⟨S', b, fun y hy => k y (IS_mono hM h.1 a b.1 hy)⟩

lemma Pr_EGap (hM : Gap B M 2) (hn : Fintype.card ι ≤ n) (hφ : IsFrac φ) (u : ℕ) :
    Pr (fun γ => ∃ T ∈ powersetCard u univ, EvItem d x U ψ v φ T γ) ≤ ws (Fintype.card B) n 1 (nrm d φ, u) :=
  (union_le' _ _ (N := n.choose u) (by positivity)
    (by exact_mod_cast (card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn))
    (fun T hT => Pr_EvItem hM hφ T (ν := nrm d φ + u) (by have := (mem_powersetCard.1 hT).2; omega))
    fun _ h => h).trans (le_of_eq (by simp [ws, div_eq_mul_inv]))

lemma cost_exact (hM : Gap B M 2) (hS : Tr x S) (hd : d ≤ #S) (h0 : φ.1 ≠ 0) (h : defect ψ v φ = 0) :
    cost d x U ∅ ψ v S ≤ nrm d φ + #{p ∈ S | ¬ Fits x U φ p} := by
  obtain ⟨E, hE⟩ : ∃ E, {p ∈ S | ¬ Fits x U φ p} = E := ⟨_, rfl⟩
  have := VS_fin (U := U) hS hd
  have : FiniteDimensional B (NS d x U ∅ ψ v S) := Submodule.finiteDimensional_of_le NS_le
  have h1 := cost_add (U := U) (O := ∅) (ψ := ψ) (v := v) hM hS hd
  have ne : Z x E • φ ≠ 0 := smul_ne_zero PinProtocolCounts.Z_monic.ne_zero fun e => h0 (congrArg Prod.fst e)
  have le : ∀ f ∈ degreeLT B (#S - d - #E - nrm d φ), f • Z x E • φ ∈ NS d x U ∅ ψ v S := fun f hf => by
    rcases (PolyMultLevels.deg_lt_iff _ _).1 (mem_degreeLT.1 hf) with rfl | hf
    · rw [zero_smul]; exact zero_mem _
    · rw [← mul_smul]
      exact mem_NS.2 ⟨Z_smul_mem (by omega) fun p hp e => by_contra fun c => e (hE ▸ mem_filter.2 ⟨hp, c⟩),
        by rw [map_smul, h, smul_zero], by simp⟩
  have h2 := LinearMap.finrank_le_finrank_of_injective
    (f := ((LinearMap.toSpanSingleton B[X] (Vec B W) (Z x E • φ)).restrictScalars B).restrict le)
    fun a b e => Subtype.ext (smul_left_injective B[X] ne (congrArg Subtype.val e))
  rw [(degreeLTEquiv B _).finrank_eq, finrank_fin_fun] at h2
  rw [hE]
  omega

variable {R' : Type} [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R']
  {ψ' : W → R'} {v' : R'}
lemma NS_pair : NS d x U ∅ (fun i => (ψ i, ψ' i)) (v, v') S =
    NS d x U ∅ ψ v S ⊓ LinearMap.ker ((defect ψ' v').restrictScalars B) := by
  ext φ
  simp [mem_NS, defect_pair, and_assoc]

lemma cost_pair (hM : Gap B M 2) (hR : Gap B R' 2) (hS : Tr x S) (hd : d ≤ #S) :
    cost d x U ∅ ψ v S ≤ cost d x U ∅ (fun i => (ψ i, ψ' i)) (v, v') S ∧
      cost d x U ∅ (fun i => (ψ i, ψ' i)) (v, v') S ≤ cost d x U ∅ ψ v S + finrank B R' := by
  have := VS_fin (U := U) hS hd
  have : FiniteDimensional B (NS d x U ∅ ψ v S) := Submodule.finiteDimensional_of_le NS_le
  have : Module.Finite B R' := Module.Finite.of_finite
  have h1 := cost_add (U := U) (O := ∅) (ψ := ψ) (v := v) hM hS hd
  have h2 := cost_add (U := U) (O := ∅) (ψ := fun i => (ψ i, ψ' i)) (v := (v, v')) (hM.prod hR) hS hd
  have h3 := SampledLists.rank_null ((defect ψ' v').restrictScalars B) (NS d x U ∅ ψ v S)
  have h4 := ((NS d x U ∅ ψ v S).map ((defect ψ' v').restrictScalars B)).finrank_le
  rw [NS_pair] at h2
  omega
end

lemma one_cls {α : Type} (I : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (g : α → ℝ) {e : ℝ} (he : 0 < e)
    (h : ∑ a ∈ I, f a * g a < e ^ 2) : ∑ a ∈ I, f a < e ∨ ∃ a ∈ I, g a < e := by
  by_contra c
  push Not at c
  have := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (c.2 a ha) (hf a)
  rw [← sum_mul] at this
  nlinarith [c.1]

lemma full_count (hS : Tr x S) {ν : ℕ} (hν : d + ν < #S) (P : Finset (Vec B W))
    (hP : ∀ φ ∈ P, IsFrac φ ∧ nrm d φ + #{p ∈ S | ¬ Fits x U φ p} = ν) :
    (#P : ℝ) ≤ max 1 (((Fintype.card B : ℝ) ^ (2 * ν + 2 - (#S - d)) - 1) / (Fintype.card B - 1)) := by
  have hQ := Q_gt (B := B)
  by_cases h : #P ≤ 1
  · exact le_max_of_le_left (by exact_mod_cast h)
  have mem : ∀ φ ∈ P, ∀ c : B, (C c * Z x {p ∈ S | ¬ Fits x U φ p}) • φ ∈ Lev d x U S (ν + 1) := fun φ h c =>
    Z_smul_mem (by have := (hP φ h).2; rw [natDegree_C]; omega) fun p hp e =>
      by_contra fun c => e (mem_filter.2 ⟨hp, c⟩)
  have nz : ∀ (c : B) E, c ≠ 0 → C c * Z x E ≠ 0 := fun c E h => mul_ne_zero (C_ne_zero.2 h) PinProtocolCounts.Z_monic.ne_zero
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 (not_le.1 h)
  have := Lev_fin (U := U) (j := ν + 1) hS hν
  have h1 := SampledLists.Vs_dim (m := #S - d) (j := ν + 1) hS (by omega) (by omega) (Lev_eq (d := d) (x := x) (U := U) S _ ▸ mem a ha 1)
    (Lev_eq (d := d) (x := x) (U := U) S _ ▸ mem b hb 1) (by
      rw [cross_smul]
      exact smul_ne_zero (mul_ne_zero (nz _ _ one_ne_zero) (nz _ _ one_ne_zero)) fun e =>
        ab (PinProtocolCounts.red_eq (isFrac_iff.1 (hP a ha).1) (isFrac_iff.1 (hP b hb).1) e))
  rw [← Lev_eq] at h1
  replace h1 : finrank B (Lev d x U S (ν + 1)) + (#S - d) ≤ 2 * (ν + 1) := h1
  have h2 := card_le_card_of_injOn (s := (univ.erase (0 : B)) ×ˢ P) (t := (SampledLists.fs (Lev d x U S (ν + 1))).erase 0)
    (fun y => (C y.1 * Z x {p ∈ S | ¬ Fits x U y.2 p}) • y.2) (fun y hy => by
      obtain ⟨y1, y2⟩ := mem_product.1 hy
      exact mem_erase.2 ⟨smul_ne_zero (nz _ _ (mem_erase.1 y1).1) fun e => (hP _ y2).1.1.ne_zero
        (congrArg Prod.fst e), SampledLists.mem_fs.2 (mem _ y2 _)⟩) (by
      rintro ⟨c, φ⟩ hy ⟨c', φ'⟩ hy' e
      obtain ⟨y1, y2⟩ := mem_product.1 hy
      obtain rfl : φ = φ' := frac_unique (hP _ y2).1 (hP _ (mem_product.1 hy').2).1 (nz _ _ (mem_erase.1 y1).1) e
      have := smul_left_injective _ (fun e => (hP _ y2).1.1.ne_zero (congrArg Prod.fst e) : φ ≠ 0) e
      exact Prod.ext (C_injective (mul_right_cancel₀ PinProtocolCounts.Z_monic.ne_zero this)) rfl)
  rw [card_product, card_erase_of_mem (mem_univ _), card_erase_of_mem (SampledLists.mem_fs.2 (zero_mem _)), SampledLists.card_fs,
    card_univ] at h2
  refine le_max_of_le_right ((le_div_iff₀' (by linarith)).2 ?_)
  have h3 := Nat.pow_le_pow_right (Fintype.card_pos (α := B))
    (show finrank B (Lev d x U S (ν + 1)) ≤ 2 * ν + 2 - (#S - d) by omega)
  have h4 : 1 ≤ Fintype.card B := Fintype.card_pos
  have h5 := h2.trans (Nat.sub_le_sub_right h3 1)
  have h6 : 1 ≤ Fintype.card B ^ (2 * ν + 2 - (#S - d)) := Nat.one_le_pow _ _ h4
  exact_mod_cast h5

variable {K : Type} [Field K] [Algebra B K] [Fintype K] {𝒜 : Finset K}

/-- whole items below `ρ₂` have one fraction, but for weight `es` -/
theorem fulls (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (he : max r 1 < finrank B K)
    (h𝒜 : ∀ ξ ∈ 𝒜, IsGenerator B ξ) (ν₀ : ℕ) {ρ₂ : ℕ} (h2 : ρ₂ ≤ r + 1) {es : ℝ} (hes : 0 < es) :
    Pr (fun o : 𝒜 × (W → K) => ¬ ∀ v : K, ∃ φ₀ : Vec B W,
      ∑ ν ∈ Ico ν₀ ρ₂, 1 / (Fintype.card B : ℝ) ^ (ν + (As - d)) *
        #{S : Finset ι | cost d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) S = ν ∧
          ∃ φ ≠ φ₀, IsFrac φ ∧ Wh d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) As φ S} ≤ es) ≤
      term4 (Fintype.card B) n d As r (finrank B K) #𝒜 ν₀ ρ₂ es := by
  have hQ := Q_gt (B := B)
  let nu : Finset ι × Vec B W → ℕ := fun a => nrm d a.2 + #{p ∈ a.1 | ¬ Fits x U a.2 p}
  let I := {a ∈ {S ∈ powersetCard As (univ : Finset ι) | Tr x S} ×ˢ cands d x U As r | nu a ∈ Ico ν₀ ρ₂}
  let f : Finset ι × Vec B W → ℝ := fun a => 1 / (Fintype.card B : ℝ) ^ (nu a + (As - d))
  have f0 : ∀ a, 0 ≤ f a := fun a => by positivity
  have fib : ∀ J ⊆ I, ∑ a ∈ J, f a = ∑ ν ∈ Ico ν₀ ρ₂, 1 / (Fintype.card B : ℝ) ^ (ν + (As - d)) *
      #{a ∈ J | nu a = ν} := fun J hJ => by
    rw [← sum_fiberwise_of_maps_to (g := nu) fun a h => (mem_filter.1 (hJ h)).2]
    refine sum_congr rfl fun ν _ => ?_
    rw [sum_congr rfl (g := fun _ => 1 / (Fintype.card B : ℝ) ^ (ν + (As - d))) fun a h => by
      rw [← (mem_filter.1 h).2], sum_const, nsmul_eq_mul, mul_comm]
  have tot : ∑ a ∈ I, f a ≤ n.choose As * ∑ ν ∈ Ico ν₀ ρ₂, max 1 (((Fintype.card B : ℝ) ^ (2 * ν + 2 - (As - d)) - 1) /
      (Fintype.card B - 1)) / Fintype.card B ^ (ν + (As - d)) := by
    rw [fib I Subset.rfl, mul_sum]
    refine sum_le_sum fun ν hν => ?_
    have := (mem_Ico.1 hν).2
    rw [one_div_mul_eq_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (le_trans (Nat.cast_le.2 (card_le_card (filter_subset_filter _
      (filter_subset _ _)))) ?_) (by positivity)
    rw [card_filter, sum_product, Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ _ fun S hS => ?_).trans ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_filter_le _ _).trans ((card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn)))
      (by positivity)))
    obtain ⟨s1, s2⟩ := mem_filter.1 hS
    obtain rfl := (mem_powersetCard.1 s1).2
    rw [← card_filter]
    exact full_count s2 (by omega) _ fun φ h => ⟨(mem_cands.1 (mem_filter.1 h).1).1, (mem_filter.1 h).2⟩
  have memI : ∀ a, a ∈ I ↔ #a.1 = As ∧ Tr x a.1 ∧ Cand d x U As r a.2 ∧ nu a ∈ Ico ν₀ ρ₂ := fun a => by
    simp only [I, mem_filter, mem_product, mem_powersetCard, mem_cands, subset_univ, true_and, and_assoc]
  have hnu : ∀ S φ, nu (S, φ) = nrm d φ + #{p ∈ S | ¬ Fits x U φ p} := fun _ _ => rfl
  clear_value I f nu
  have hK : Fintype.card K = Fintype.card B ^ finrank B K := Module.card_eq_pow_finrank
  have col := col_long (B := B) (𝒜 := 𝒜) (ψ := fun y : W → K => y) (db := d + 2 * r) (by positivity) (by positivity)
    delta_unif fun g hg hd => Pr_root 𝒜 hg hd
  rw [hK, Nat.cast_pow] at col
  have mk := markov (f := fun o : 𝒜 × (W → K) =>
    ∑ a ∈ I, f a * ∑ b ∈ I with b.2 ≠ a.2, f b * 0 ^ ord B (∑ i, cross a.2 b.2 i • AEval.of B K o.1.1 (o.2 i)))
    (fun o => sum_nonneg fun a _ => mul_nonneg (f0 a) (sum_nonneg fun b _ => mul_nonneg (f0 b) (pow_nonneg le_rfl _)))
    (pow_pos hes 2)
  refine le_trans (Pr_mono fun o => not_imp_comm.1 fun ho v => ?_) (mk.trans ?_)
  · obtain ⟨J, hJ⟩ : ∃ J : Finset (Finset ι × Vec B W), ∀ a, a ∈ J ↔ a ∈ I ∧
        defect (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) a.2 = 0 := ⟨_, fun _ => mem_filter⟩
    have JI : J ⊆ I := fun a h => ((hJ a).1 h).1
    have hg := gap_field (h𝒜 _ o.1.2)
    have lt : ∑ a ∈ J, f a * ∑ b ∈ J with b.2 ≠ a.2, f b < es ^ 2 := by
      refine lt_of_le_of_lt (le_trans (sum_le_sum fun a ha => ?_) (sum_le_sum_of_subset_of_nonneg JI
        fun a _ _ => mul_nonneg (f0 a) (sum_nonneg fun b _ => mul_nonneg (f0 b) (pow_nonneg le_rfl _)))) (not_le.1 ho)
      refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun b hb => ?_) (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ JI) fun b _ _ => mul_nonneg (f0 b) (pow_nonneg le_rfl _))) (f0 a)
      rw [cross_defect _ (AEval.of B K o.1.1 v), ((hJ a).1 ha).2, ((hJ b).1 (mem_filter.1 hb).1).2, smul_zero,
        smul_zero, add_zero, ord_eq_zero.2 rfl, pow_zero, mul_one]
    have key : ∃ φ₀, ∑ b ∈ J with b.2 ≠ φ₀, f b ≤ es := by
      rcases one_cls J f f0 _ hes lt with h | ⟨a, -, h⟩
      · exact ⟨0, (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => f0 a).trans h.le⟩
      · exact ⟨_, h.le⟩
    obtain ⟨φ₀, h⟩ := key
    refine ⟨φ₀, le_trans ?_ h⟩
    rw [fib _ ((filter_subset _ _).trans JI)]
    refine sum_le_sum fun ν hν => mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card_of_surjOn Prod.fst
      fun S hS => ?_)) (by positivity)
    obtain ⟨c, φ, ne, a0, a1, rfl, a3, a4⟩ := (mem_filter.1 hS).2
    have := (mem_Ico.1 hν).2
    have c1 := (whole_cost (hg.mono (by omega)) a1 (by omega) a0 a3 a4).1
    have c2 : defect (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) φ = 0 :=
      by_contra fun e => by have := hg.le_ord e; omega
    have c3 := cost_exact (d := d) (U := U) (hg.mono (by omega)) a1 (by omega) a0.1.ne_zero c2
    have c4 := miss_le (U := U) a1 φ
    have c5 : nu (S, φ) = ν := by rw [hnu]; omega
    exact ⟨(S, φ), mem_filter.2 ⟨mem_filter.2 ⟨(hJ _).2 ⟨(memI _).2 ⟨rfl, a1, ⟨a0, by
      show nrm d φ + miss x U #S φ ≤ r; omega⟩, c5 ▸ hν⟩, c2⟩, ne⟩, c5⟩, rfl⟩
  · simp only [Ex_sum, Ex_mul]
    rw [term4, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg fun a _ => f0 a) tot 2) col.1)) (by positivity)
    rw [sq, mul_left_comm, sum_mul]
    refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (f0 a)
    rw [mul_comm, sum_mul]
    refine (sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (f0 b)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ => mul_nonneg (f0 b) col.1)
    have ca := ((memI _).1 ha).2.2.1
    have cb := ((memI _).1 (mem_filter.1 hb).1).2.2.1
    exact col.2 _ (fun e => (mem_filter.1 hb).2 (PinProtocolCounts.red_eq (isFrac_iff.1 ca.1) (isFrac_iff.1 cb.1) e).symm)
      (PinProtocolCounts.cross_deg (le_of_add_le_left ca.2) (le_of_add_le_left cb.2))
end ProjQuotientTest
