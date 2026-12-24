import ProjectedQuotients.FixedListSpreadBound
import Support.GoodSetReduction
import Support.EndBound
/-! Duality and deletion. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex)
open PinProtocolCounts (dual pg)
variable {B W ι : Type} [Field B] [Fintype W] [Fintype ι] {d : ℕ} {x : ι → B} {U : ι → W → B}
  {S T : Finset ι}

lemma pg_mem (hd : d ≤ #S) {l : ι → B} (hl : l ∈ dual x d S) : pg x U S l ∈ VS d x U S := by
  rw [VS, Lev_eq]
  refine ⟨fun n hn => PinProtocolCounts.P_coeff hl (by omega), fun i n hn => ?_, fun p hp => PinProtocolCounts.mem_Ag.1 (PinProtocolCounts.pg_Ag l hp)⟩
  exact PinProtocolCounts.P_coeff (κ := 0) (l := fun s => l s * U s i) ⟨fun s hs => by simp [hl.1 s hs], by simp⟩ (by omega)

/-- the parity check `D(x)/Z_S'(x)` -/
noncomputable def chk (x : ι → B) (S : Finset ι) (D : B[X]) (p : ι) : B :=
  if p ∈ S then D.eval (x p) / (Z x (S.erase p)).eval (x p) else 0

lemma chk_sum (hS : Tr x S) {D g : B[X]} (h : (D * g).degree < #S) :
    ∑ p, chk x S D p * g.eval (x p) = (D * g).coeff (#S - 1) := by
  rw [Lagrange.coeff_eq_sum hS h]
  simp only [chk, ite_mul, zero_mul, sum_ite_mem, univ_inter, Z, eval_prod, eval_mul, eval_sub, eval_X, eval_C]
  exact sum_congr rfl fun p _ => by ring

lemma chk_dual (hS : Tr x S) (hd : d ≤ #S) {D : B[X]} (h : D.degree < (#S - d : ℕ)) :
    chk x S D ∈ dual x d S := by
  refine ⟨fun p hp => if_neg hp, fun t ht => ?_⟩
  have h1 : (D * X ^ t : B[X]).degree < ((#S - 1 : ℕ) : WithBot ℕ) := by
    rw [mul_comm]; exact PolyMultLevels.deg_mul_lt (natDegree_X_pow_le t) h (by omega)
  have := chk_sum hS (PolyMultLevels.deg_lt_mono h1 (Nat.sub_le _ _))
  rw [coeff_eq_zero_of_degree_lt h1] at this
  simpa using this

lemma pg_chk (hS : Tr x S) (hd : d ≤ #S) {D : B[X]} (h : D.degree < (#S - d : ℕ)) :
    (pg x U S (chk x S D)).1 = D := by
  refine eq_of_degrees_lt_of_eval_index_eq S hS (PolyMultLevels.deg_lt_mono (pg_mem (U := U) hd (chk_dual hS hd h)).1
    (Nat.sub_le _ _)) (PolyMultLevels.deg_lt_mono h (Nat.sub_le _ _)) fun p hp => ?_
  refine (PinProtocolCounts.P_eval hp _).trans ?_
  rw [chk, if_pos hp]
  exact div_mul_cancel₀ _ (PinProtocolCounts.Z_ne hS hp)

lemma ex_pg (hS : Tr x S) (hd : d ≤ #S) {φ : Vec B W} (h : φ ∈ VS d x U S) :
    ∃ l ∈ dual x d S, φ = pg x U S l :=
  ⟨_, chk_dual hS hd h.1, sub_eq_zero.1 (Lev_det hS (by omega) (sub_mem h (pg_mem hd (chk_dual hS hd h.1)))
    (by rw [Prod.fst_sub, pg_chk hS hd h.1, sub_self]))⟩

lemma pg_sub (h : T ⊆ S) {l : ι → B} (hl : ∀ p, p ∉ T → l p = 0) :
    pg x U S l = Z x (S \ T) • pg x U T l := by
  rw [PinProtocolCounts.pg_eq, PinProtocolCounts.pg_eq]
  exact Prod.ext (PinProtocolCounts.P_sub h hl) (funext fun i => PinProtocolCounts.P_sub h fun p hp => by simp [hl p hp])

/-- duality: `Prod.fst` is a bijection on `VS d x U S` -/
theorem VS_bij (hS : Tr x S) (hd : d ≤ #S) :
    Set.BijOn Prod.fst (VS d x U S : Set (Vec B W)) (degreeLT B (#S - d)) :=
  ⟨fun φ h => mem_degreeLT.2 h.1, fun a ha b hb e => sub_eq_zero.1 (Lev_det hS (by omega) (sub_mem ha hb)
    (sub_eq_zero.2 e)), fun D h => ⟨_, pg_mem hd (chk_dual hS hd (mem_degreeLT.1 h)),
      pg_chk hS hd (mem_degreeLT.1 h)⟩⟩

lemma VS_fin (hS : Tr x S) (hd : d ≤ #S) : FiniteDimensional B (VS d x U S) := by
  rw [VS, Lev_eq]; exact (SampledLists.Vs_top hS (by omega)).1

lemma VS_rank (hS : Tr x S) (hd : d ≤ #S) : finrank B (VS d x U S) = #S - d := by
  have := VS_fin (U := U) hS hd
  refine le_antisymm (by rw [VS, Lev_eq]; exact (SampledLists.Vs_top hS (by omega)).2) ?_
  have h : degreeLT B (#S - d) ≤ (VS d x U S).map (LinearMap.fst B B[X] (W → B[X])) :=
    fun D hD => (VS_bij hS hd).surjOn hD
  have h2 := (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)
  rwa [(degreeLTEquiv B _).finrank_eq, finrank_fin_fun] at h2

variable {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  {O : Finset W} {ψ : W → M} {v : M}

lemma mem_NS {φ : Vec B W} : φ ∈ NS d x U O ψ v S ↔
    φ ∈ VS d x U S ∧ defect ψ v φ = 0 ∧ ∀ i ∈ O, (φ.2 i).degree < (#S - 1 : ℕ) := by
  simp [NS, kerOn, mem_degreeLT, and_assoc]

/-- Lagrange's formula -/
lemma syn_pg (hM : Gap B M 2) {l : ι → B} (hl : ∀ p, p ∉ S → l p = 0) :
    syn x O ψ v S (pg x U S l) = - ∑ p, l p • word x U O ψ v p := by
  rw [← sum_subset (subset_univ S) fun p _ hp => by simp [hl p hp]]
  refine Prod.ext ?_ (funext fun i => ?_)
  · have e : pg x U S l = ∑ p ∈ S, (C (l p) * Z x (S.erase p)) • ((1, fun i => C (U p i)) : Vec B W) := by
      refine Prod.ext (by simp [pg, Prod.fst_sum, Z]) (funext fun i => ?_)
      simp only [pg, Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Z, map_mul]
      exact sum_congr rfl fun p _ => by ring
    show inv _ (defect ψ v _) = _
    rw [e, map_sum, map_sum, Prod.fst_neg, Prod.fst_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    have e2 : C (l p) * Z x (S.erase p) * (C (x p) - X) = Z x S * (- C (l p)) := by
      rw [Z_eq S, PinProtocolCounts.Z_erase hp, Z_eq]; ring
    rw [map_smul, ← smul_inv (hM.lin' (x p)) (defect ψ v _), ← mul_smul, e2, mul_smul, inv_smul (hM.Z x S),
      neg_smul, ← algebraMap_eq, algebraMap_smul]
    rfl
  · show - coeff (∑ p ∈ S, _) _ = _
    simp only [Prod.snd_neg, Prod.snd_sum, Pi.neg_apply, Finset.sum_apply, finsetSum_coeff, coeff_C_mul]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have := (PinProtocolCounts.Z_monic (x := x) (S := S.erase p)).coeff_natDegree
    rw [PinProtocolCounts.Z_deg, card_erase_of_mem hp] at this
    rw [show coeff (∏ s' ∈ S.erase p, (X - C (x s'))) (#S - 1) = 1 from this, mul_one]
    rfl

lemma IS_eq (hM : Gap B M 2) (hS : Tr x S) (hd : d ≤ #S) :
    IS d x U O ψ v S = PinProtocolCounts.I x d (word x U O ψ v) S := by
  ext a
  constructor
  · rintro ⟨φ, h, rfl⟩
    obtain ⟨l, hl, rfl⟩ := ex_pg hS hd h
    rw [syn_pg hM hl.1]
    exact neg_mem ⟨l, hl, Fintype.linearCombination_apply _ _ _⟩
  · rintro ⟨l, hl, rfl⟩
    rw [← neg_mem_iff, Fintype.linearCombination_apply, ← syn_pg hM hl.1]
    exact ⟨_, pg_mem hd hl, rfl⟩

lemma NS_eq (hM : Gap B M 2) (hd : d ≤ #S) :
    NS d x U O ψ v S = VS d x U S ⊓ LinearMap.ker (syn x O ψ v S) := by
  ext φ
  rw [mem_NS, Submodule.mem_inf, LinearMap.mem_ker]
  refine and_congr_right fun h => ⟨fun ⟨h1, h2⟩ => Prod.ext ?_ (funext fun i => ?_), fun e => ⟨?_, fun i hi => ?_⟩⟩
  · show inv _ _ = 0
    rw [h1, map_zero]
  · exact neg_eq_zero.2 (coeff_eq_zero_of_degree_lt (h2 i i.2))
  · have e1 : inv (Z x S) (defect ψ v φ) = 0 := congrArg Prod.fst e
    rw [← smul_inv (hM.Z x S) (defect ψ v φ), e1, smul_zero]
  · have e2 : (φ.2 i).coeff (#S - 1) = 0 := neg_eq_zero.1 (congrFun (congrArg Prod.snd e) ⟨i, hi⟩)
    have h3 := h.2.1 i
    rw [degree_lt_iff_coeff_zero] at h3 ⊢
    intro m hm
    rcases hm.eq_or_lt with rfl | hm
    · exact e2
    · exact h3 m (by omega)

lemma mem_NS_pg (hM : Gap B M 2) (hS : Tr x S) (hd : d ≤ #S) {φ : Vec B W} : φ ∈ NS d x U O ψ v S ↔
    ∃ l ∈ dual x d S, ∑ p, l p • word x U O ψ v p = 0 ∧ φ = pg x U S l := by
  rw [NS_eq hM hd]
  constructor
  · rintro ⟨h, e⟩
    obtain ⟨l, hl, rfl⟩ := ex_pg hS hd h
    exact ⟨l, hl, neg_eq_zero.1 ((syn_pg hM hl.1).symm.trans e), rfl⟩
  · rintro ⟨l, hl, e, rfl⟩
    exact ⟨pg_mem hd hl, (syn_pg hM hl.1).trans (neg_eq_zero.2 e)⟩

lemma NS_le : NS d x U O ψ v S ≤ VS d x U S := fun _ h => (mem_NS.1 h).1

theorem cost_add (hM : Gap B M 2) (hS : Tr x S) (hd : d ≤ #S) :
    cost d x U O ψ v S + finrank B (NS d x U O ψ v S) = #S - d := by
  have := VS_fin (U := U) hS hd
  rw [NS_eq hM hd, ← VS_rank (U := U) hS hd]
  exact SampledLists.rank_null _ _

/-- duality: when a column agrees -/
theorem agrees_iff (hM : Gap B M 2) (hS : Tr x S) (hd : d ≤ #S) {s : ℕ} (γ : M × (O → B) →ₗ[B] Fin s → B) :
    (∃ g, ∀ p ∈ S, Agrees d x U O ψ v γ g p) ↔ ∀ a ∈ IS d x U O ψ v S, γ a = 0 := by
  have key : ∀ (D g : B[X]) (a : Fin s), (D * g).degree < #S →
      (∀ p ∈ S, g.eval (x p) = γ (word x U O ψ v p) a) →
      γ (syn x O ψ v S (pg x U S (chk x S D))) a = - (D * g).coeff (#S - 1) := fun D g a h hg => by
    rw [syn_pg hM (l := chk x S D) fun p hp => if_neg hp, ← chk_sum hS h]
    simp only [map_neg, map_sum, map_smul, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ S
    · rw [hg p hp]
    · simp [chk, hp]
  constructor
  · rintro ⟨g, hg⟩ _ ⟨φ, h, rfl⟩
    funext a
    have e : φ = pg x U S (chk x S φ.1) := (VS_bij hS hd).injOn h (pg_mem hd (chk_dual hS hd h.1))
      (pg_chk hS hd h.1).symm
    have h1 : (φ.1 * (g a).1).degree < (#S - 1 : ℕ) := by
      rcases (PolyMultLevels.deg_lt_iff _ _).1 h.1 with h0 | h0
      · simp [h0]
      · exact PolyMultLevels.deg_mul_lt le_rfl (mem_degreeLT.1 (g a).2) (by omega)
    rw [e, key _ _ a (PolyMultLevels.deg_lt_mono h1 (Nat.sub_le _ _)) fun p hp => hg p hp a,
      coeff_eq_zero_of_degree_lt h1]
    simp
  · intro h
    have hg : ∀ a, Lagrange.interpolate S x (fun p => γ (word x U O ψ v p) a) ∈ degreeLT B d := fun a => by
      set g := Lagrange.interpolate S x (fun p => γ (word x U O ψ v p) a)
      have h1 : g.degree < #S := Lagrange.degree_interpolate_lt _ hS
      rw [mem_degreeLT, PolyMultLevels.deg_lt_iff] at *
      by_contra hc
      push Not at hc
      have h2 := h1.resolve_left hc.1
      have hD : (X ^ (#S - 1 - g.natDegree) : B[X]).degree < (#S - d : ℕ) := by
        rw [degree_X_pow]; exact_mod_cast by omega
      have := key (X ^ (#S - 1 - g.natDegree)) g a (PolyMultLevels.deg_mul_lt (n := g.natDegree + 1) (natDegree_X_pow_le _)
        ((PolyMultLevels.deg_lt_iff _ _).2 (.inr (by omega))) (by omega))
        fun p hp => Lagrange.eval_interpolate_at_node _ hS hp
      rw [h _ ⟨_, pg_mem hd (chk_dual hS hd hD), rfl⟩, coeff_X_pow_mul', if_pos (by omega),
        show #S - 1 - (#S - 1 - g.natDegree) = g.natDegree by omega] at this
      exact hc.1 (by simpa using this)
    exact ⟨fun a => ⟨_, hg a⟩, fun p hp a => Lagrange.eval_interpolate_at_node _ hS hp⟩

theorem Pr_kills [Fintype B] {A : Type} [AddCommGroup A] [Module B A] [Finite A] (V : Submodule B A) (s : ℕ) :
    Pr (fun γ : A →ₗ[B] Fin s → B => ∀ a ∈ V, γ a = 0) = 1 / (Fintype.card B : ℝ) ^ (s * finrank B V) := by
  have : Module.Finite B V := Module.Finite.of_finite
  let r : (A →ₗ[B] Fin s → B) →+ (V →ₗ[B] Fin s → B) := (LinearMap.lcomp B _ V.subtype).toAddMonoidHom
  have hr : Function.Surjective r := fun f => LinearMap.exists_extend f
  have c1 : Nat.card (V →ₗ[B] Fin s → B) = Fintype.card B ^ (s * finrank B V) := by
    rw [← Nat.card_congr ((finBasis B V).constr B (M' := Fin s → B)).toEquiv]; simp [pow_mul]
  have c2 := AddSubgroup.card_mul_index r.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hr, AddSubgroup.card_top, c1] at c2
  have c3 : Nat.card r.ker = #{γ : A →ₗ[B] Fin s → B | ∀ a ∈ V, γ a = 0} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun γ => ?_)
    simp [r, LinearMap.ext_iff]
  have hG : 0 < Fintype.card B := Fintype.card_pos
  unfold Pr
  rw [div_eq_div_iff (by exact_mod_cast Fintype.card_pos.ne') (by positivity), one_mul]
  norm_cast
  rw [← Nat.card_eq_fintype_card (α := A →ₗ[B] Fin s → B), ← c2, c3]

/-- duality: passing to a subset -/
theorem VS_up (hS : Tr x S) (h : T ⊆ S) (hd : d ≤ #T) {φ : Vec B W} (hφ : φ ∈ VS d x U T) :
    Z x (S \ T) • φ ∈ VS d x U S := by
  obtain ⟨l, hl, rfl⟩ := ex_pg (PinProtocolCounts.Tr.mono hS h) hd hφ
  rw [← pg_sub h hl.1]
  exact pg_mem (hd.trans (card_le_card h)) (PinProtocolCounts.dual_mono h hl)
theorem NS_up (hM : Gap B M 2) (hS : Tr x S) (h : T ⊆ S) (hd : d ≤ #T) {φ : Vec B W}
    (hφ : φ ∈ NS d x U O ψ v T) : Z x (S \ T) • φ ∈ NS d x U O ψ v S := by
  obtain ⟨l, hl, e, rfl⟩ := (mem_NS_pg hM (PinProtocolCounts.Tr.mono hS h) hd).1 hφ
  exact (mem_NS_pg hM hS (hd.trans (card_le_card h))).2 ⟨l, PinProtocolCounts.dual_mono h hl, e, (pg_sub h hl.1).symm⟩
theorem IS_mono (hM : Gap B M 2) (hS : Tr x S) (h : T ⊆ S) (hd : d ≤ #T) :
    IS d x U O ψ v T ≤ IS d x U O ψ v S := by
  rw [IS_eq hM hS (hd.trans (card_le_card h)), IS_eq hM (PinProtocolCounts.Tr.mono hS h) hd]
  exact PinProtocolCounts.I_mono h

variable [Finite B]
lemma cost_mono (hM : Gap B M 2) (hS : Tr x S) (h : T ⊆ S) (hd : d ≤ #T) :
    cost d x U O ψ v T ≤ cost d x U O ψ v S :=
  have : Module.Finite B (M × (O → B)) := Module.Finite.of_finite
  Submodule.finrank_mono (IS_mono hM hS h hd)

/-- duality: the cost over a base -/
theorem cost_base (hM : Gap B M 2) (hS : Tr x S) {S₀ : Finset ι} (h : S₀ ⊆ S) (hd : #S₀ = d) {ν : ℕ}
    (hν : ν ≤ cost d x U O ψ v S) : ∃ T ⊆ S, S₀ ⊆ T ∧ #T = d + ν ∧ cost d x U O ψ v T = ν := by
  have : Module.Finite B (M × (O → B)) := Module.Finite.of_finite
  rw [cost, IS_eq hM hS (hd ▸ card_le_card h)] at hν
  obtain ⟨T, h1, h2, h3, h4⟩ := PinProtocolCounts.greedy hS h hd ν hν
  refine ⟨T, h1, h2, h3, ?_⟩
  rw [cost, IS_eq hM (PinProtocolCounts.Tr.mono hS h1) (by omega)]
  exact le_antisymm (PinProtocolCounts.I_rank (PinProtocolCounts.Tr.mono hS h1) h3.le) h4

omit [Finite B] in
/-- deletion -/
theorem deletion (Good : Finset ι → Prop) {l j : ℕ} (hS : Good S)
    (up : ∀ T T', T ⊆ T' → T' ⊆ S → Good T → Good T')
    (ex : ∀ E ⊆ S, Good E → ∀ S₀ ⊆ E, #S₀ = d → ∃ T ⊆ E, S₀ ⊆ T ∧ #T ≤ d + l ∧ Good T)
    (h1 : l ≤ j) (h2 : d + j ≤ #S) :
    (#S - l).choose (#S - d - j) ≤ #{T ∈ powersetCard (d + j) S | Good T} := by
  have := SampledLists.up_aux Good (d + j - l) l S up (fun E hE g _ C hC hc => by
    obtain ⟨S₀, s1, s2⟩ := exists_subset_card_eq (s := C) (n := d) (by omega)
    obtain ⟨T, t1, t2, t3, t4⟩ := ex E hE g S₀ (s1.trans hC) s2
    refine ⟨T ∪ C, union_subset t1 hC, subset_union_right, ?_,
      up _ _ subset_union_left ((union_subset t1 hC).trans hE) t4⟩
    have := card_union_add_card_inter T C
    have := card_le_card (subset_inter t2 s1)
    omega) _ ∅ S rfl Subset.rfl (empty_subset _) (by simp) (by omega) hS
  rw [show d + j - l + l = d + j by omega] at this
  simp only [card_empty, Nat.sub_zero, empty_subset, true_and] at this
  rw [← Nat.choose_symm (by omega), show #S - l - (#S - d - j) = d + j - l by omega]
  convert this
end ProjQuotientTest
