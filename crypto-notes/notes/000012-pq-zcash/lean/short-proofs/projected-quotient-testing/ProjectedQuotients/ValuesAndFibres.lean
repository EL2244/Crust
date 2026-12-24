import ProjectedQuotients.PlanePairsAndTriples
import ProjectedQuotients.PlaneMeetConvexity
import ProjectedQuotients.FibreDefinitions
/-! The lemma on values and fibres. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts Submodule
variable {F ι R : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  {κ ω : ℕ} {π π' : PG F R} {P : Submodule F[X] (PG F R)} {x : ι → F} {v : ι → R → F}
theorem common_points_cross {K : Type} [Field K] [Algebra F K] [Fintype K] (H : IsPl κ ω P) (h : π ∈ P) (h' : π' ∈ P) (r : Red π)
    (cr : cross π π' ≠ 0) {S : Finset ι} (s1 : S ⊆ Ag x v π) (s2 : S ⊆ Ag x v π') {ξ : K}
    (hξ : ∀ u, ∃ f : F[X], aeval ξ f = u) (dep : ¬ LinearIndependent K ![evx F R ξ π, evx F R ξ π']) :
    ∃ f : F[X], f ≠ 0 ∧ f.natDegree + ω ≤ κ + nrm κ π + nrm κ π' ∧ aeval ξ f = 0 ∧ ∀ s ∈ S, f.eval (x s) = 0 := by
  obtain ⟨e1, e2, N1, N2, B, rfl⟩ := H
  obtain ⟨c1, c2, e⟩ := mem_span_pair.1 h
  obtain ⟨d1, d2, e'⟩ := mem_span_pair.1 h'
  obtain ⟨a1, a2⟩ := B.pd _ _ _ (e ▸ Lw_nrm π)
  obtain ⟨b1, b2⟩ := B.pd _ _ _ (e' ▸ Lw_nrm π')
  rw [e] at a1 a2
  rw [e'] at b1 b2
  have k0 : c1 * d2 - c2 * d1 ≠ 0 := fun z => cr (funext fun i => by
    rw [← e, ← e']
    simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    linear_combination (e1.2 i * e2.1 - e2.2 i * e1.1) * z)
  have k1 : ∀ s ∈ S, (c1 * d2 - c2 * d1).eval (x s) = 0 := fun s hs => by
    have := B.ev (ξ := x s) (π'.1 * c1 - π.1 * d1) (π'.1 * c2 - π.1 * d2) (by
      rw [show _ + _ = π'.1 • π - π.1 • π' by
        generalize π.1 = p, π'.1 = p'; rw [← e, ← e']; module]
      ext i <;> simp [evx, ← mem_Ag.1 (s1 hs), ← mem_Ag.1 (s2 hs)] <;> ring)
    simp only [coe_aeval_eq_eval, eval_sub, eval_mul] at this ⊢
    refine mul_left_cancel₀ (fit_p r (s1 hs)) ?_
    linear_combination (c2.eval (x s)) * this.1 - (c1.eval (x s)) * this.2
  have k2 : ∀ {f g : F[X]} {i j M M' : ℕ}, (∀ n, i + 1 ≤ n + M → f.coeff n = 0) → (∀ n, j + 1 ≤ n + M' → g.coeff n = 0) →
      ∀ n, i + j + 1 ≤ n + (M + M') → (f * g).coeff n = 0 := fun {f g _ _ _ _} p q n c => by
    by_cases f0 : f = 0; · simp [f0]
    by_cases g0 : g = 0; · simp [g0]
    have := deg_lt f0 p; have := deg_lt g0 q
    exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  have := deg_lt (j := κ + nrm κ π + (κ + nrm κ π') + 1) (N := N1 + N2) k0 fun n c => by rw [coeff_sub, k2 a1 b2 n c, k2 a2 b1 n (by omega), sub_zero]
  have := B.sum
  refine ⟨_, k0, by omega, by_contra fun z => dep (LinearIndependent.pair_iff.2 fun s t e0 => ?_), k1⟩
  obtain ⟨p, rfl⟩ := hξ s
  obtain ⟨q, rfl⟩ := hξ t
  have := B.ev (ξ := ξ) (p * c1 + q * d1) (p * c2 + q * d2) (by
    rw [show _ + _ = p • π + q • π' by rw [← e, ← e']; module, map_add, evx_smul, evx_smul, e0])
  simp only [map_add, map_mul, map_sub] at this z
  exact ⟨(mul_eq_zero.1 (by linear_combination aeval ξ d2 * this.1 - aeval ξ d1 * this.2)).resolve_right z,
    (mul_eq_zero.1 (by linear_combination aeval ξ c1 * this.2 - aeval ξ c2 * this.1)).resolve_right z⟩

end SampledLists
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator Pr_mono Pr_false)
open SampledLists (evx satX satu det3)
open PinProtocolCounts (Fit cross)
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d r t : ℕ} {x : ι → B} {U : ι → W → B} {𝒜 : Finset K} {Pl Pl' : Submodule B[X] (Vec B W)} {φ φ' : Vec B W}
  {S : Finset ι}

lemma frac_cross (h : IsFrac φ) (h' : IsFrac φ') (ne : φ ≠ φ') : cross φ φ' ≠ 0 :=
  fun z => ne (PinProtocolCounts.red_eq (isFrac_iff.1 h) (isFrac_iff.1 h') z)

theorem plane_through (h0 : φ.1 ≠ 0) (h : LinearIndependent B[X] ![φ, φ']) : ∃ t Pl, IsPlane d t Pl ∧
    ∀ a, a ∈ Pl ↔ ∃ f g g' : B[X], f ≠ 0 ∧ f • a = g • φ + g' • φ' := by
  obtain ⟨t, Pl, p1, p2, p3, p4⟩ := SampledLists.pl_ex (κ := d) h0 (cross_of_indep (fun z => absurd z h0) h)
  refine ⟨t, Pl, isPlane_iff.2 p1, fun a => ⟨fun ha => ?_, fun ⟨f, g, g', f0, e⟩ => ?_⟩⟩
  · obtain ⟨f, f0, hf⟩ := p4 a ha
    obtain ⟨g, g', e⟩ := Submodule.mem_span_pair.1 hf
    exact ⟨f, g, g', f0, e.symm⟩
  · obtain ⟨_, _, _, _, -, -, -, -, k⟩ := isPlane_iff.2 p1
    exact k f a f0 (e ▸ add_mem (Pl.smul_mem _ p2) (Pl.smul_mem _ p3))

theorem two_fractions_one_plane (H : IsPlane d t Pl) (h : φ ∈ Pl) (h' : φ' ∈ Pl) (f : IsFrac φ) (f' : IsFrac φ') (ne : φ ≠ φ')
    (hS : Tr x S) (hf : ∀ p ∈ S, Fits x U φ p ∧ Fits x U φ' p) : #S + t ≤ d + nrm d φ + nrm d φ' ∧
    ∀ ξ : K, IsGenerator B ξ → 1 < finrank B K → ¬ LinearIndependent K ![valAt ξ φ, valAt ξ φ'] →
      #S + t + finrank B K ≤ d + nrm d φ + nrm d φ' := by
  have : Module.Finite B K := Module.Finite.of_finite
  have s1 : S ⊆ PinProtocolCounts.Ag x U φ := fun p hp => PinProtocolCounts.mem_Ag.2 (hf p hp).1
  have s2 : S ⊆ PinProtocolCounts.Ag x U φ' := fun p hp => PinProtocolCounts.mem_Ag.2 (hf p hp).2
  refine ⟨SampledLists.common_points_le (isPlane_iff.1 H) h h' (isFrac_iff.1 f) (isFrac_iff.1 f') (frac_cross f f' ne) hS s1 s2,
    fun ξ hξ he dep => ?_⟩
  obtain ⟨g, g0, g1, g2, g3⟩ := SampledLists.common_points_cross (isPlane_iff.1 H) h h' (isFrac_iff.1 f) (frac_cross f f' ne) s1 s2
    (fun u => by
      have h1 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite B ξ)
      have h2 : u ∈ Algebra.adjoin B {ξ} := by rw [← h1, hξ]; trivial
      rwa [Algebra.adjoin_singleton_eq_range_aeval] at h2) dep
  have := cong_pts hξ he hS g0 g2 g3
  rw [nrm_eq, nrm_eq]; omega

theorem one_fraction_two_planes (H : IsPlane d t Pl) (H' : IsPlane d t Pl') (ne : Pl ≠ Pl') (h : φ ∈ Pl) (h' : φ ∈ Pl')
    (f : IsFrac φ) (hS : Tr x S) (hf : ∀ p ∈ S, ¬ Fits x U φ p ∧ InFibre x U Pl p ∧ InFibre x U Pl' p) :
    #S + nrm d φ ≤ 2 * t := not_lt.1 fun z => ne (SampledLists.plane_eq_of_points (isPlane_iff.1 H) (isPlane_iff.1 H') h h'
  (isFrac_iff.1 f) hS (fun p hp => ⟨fun y => (hf p hp).1 (PinProtocolCounts.mem_Ag.1 y), (hf p hp).2⟩) z)

theorem plane_fraction_norm {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
    {ψ : W → M} {v : M} (hM : Gap B M 2) (H : SampledLists.IsPl d t Pl) (h0 : ∀ a ∈ Pl, defect ψ v a = 0) (h : φ ∈ Pl)
    (f : IsFrac φ) (hS : Tr x S) (hd : d ≤ #S) (n0 : NS d x U ∅ ψ v S ≠ ⊥)
    (hw : ∀ χ ∈ NS d x U ∅ ψ v S, ∃ g : B[X], χ = g • φ) : nrm d φ ≤ t := by
  obtain ⟨c1, c2⟩ := whole_cost hM hS hd f n0 hw
  obtain ⟨E, E1, E2, c3⟩ : ∃ E ⊆ S, (∀ p ∈ E, Fits x U φ p) ∧ #E + #{p ∈ S | ¬ Fits x U φ p} = #S :=
    ⟨S \ {p ∈ S | ¬ Fits x U φ p}, sdiff_subset, fun p hp => by_contra fun z =>
      (mem_sdiff.1 hp).2 (mem_filter.2 ⟨(mem_sdiff.1 hp).1, z⟩), card_sdiff_add_card_eq_card (filter_subset _ _)⟩
  have hc : #E = d + (#E - d) := by omega
  refine SampledLists.norm_le_plane_degree H h (isFrac_iff.1 f) (PinProtocolCounts.Tr.mono hS E1)
    (fun p hp => PinProtocolCounts.mem_Ag.2 (E2 p hp)) hc (by rw [← nrm_eq]; omega) fun a ha hv => ?_
  rw [← Lev_eq] at hv
  obtain ⟨g, e⟩ := hw _ (NS_up hM hS E1 (by omega) (mem_NS.2 ⟨hv, h0 a ha, by simp⟩))
  have e1 := cross_smul 1 (Z x (S \ E)) φ a
  rw [e, cross_smul, show cross φ φ = 0 from funext fun i => sub_self _, smul_zero, one_mul] at e1
  exact (smul_eq_zero.1 e1.symm).resolve_left PinProtocolCounts.Z_monic.ne_zero

lemma indep3 {a b c : Vec B W} (h : ∀ s t u : B[X], s • a + t • b + u • c = 0 → s = 0 ∧ t = 0 ∧ u = 0)
    (a0 : a.1 ≠ 0) : cross a b ≠ 0 ∧ c ∉ satu (Submodule.span B[X] {a, b}) :=
  ⟨cross_of_indep (fun z => absurd z a0) (LinearIndependent.pair_iff.2 fun s t e =>
    ⟨(h s t 0 (by simpa using e)).1, (h s t 0 (by simpa using e)).2.1⟩), fun ⟨f, f0, hf⟩ => by
    obtain ⟨s, t, e⟩ := Submodule.mem_span_pair.1 hf
    exact f0 (neg_eq_zero.1 (h s t (-f) (by rw [e, neg_smul, add_neg_cancel])).2.2)⟩

theorem three_values_chance {a b c : Vec B W} (ha : nrm d a ≤ r + 1) (hb : nrm d b ≤ r + 1) (hc : nrm d c ≤ r + 1)
    (h : LinearIndependent B[X] ![a, b, c]) :
    Pr (fun o : 𝒜 × (W → K) => LinearIndependent K ![valAt o.1.1 a, valAt o.1.1 b] ∧ ∃ v : K,
      ∀ φ ∈ ({a, b, c} : Set (Vec B W)),
        defect (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) φ = 0) ≤
      p3 (Fintype.card B) d r (finrank B K) #𝒜 := by
  have h : ∀ s t u : B[X], s • a + t • b + u • c = 0 → s = 0 ∧ t = 0 ∧ u = 0 := fun s t u e => by
    have := Fintype.linearIndependent_iff.1 h ![s, t, u] (by simpa [Fin.sum_univ_three] using e)
    exact ⟨this 0, this 1, this 2⟩
  refine (Pr_mono (F := fun o : 𝒜 × (W → K) => LinearIndependent K ![evx B W o.1.1 a, evx B W o.1.1 b] ∧
      ∃ v, Fit o.1.1 o.2 v a ∧ Fit o.1.1 o.2 v b ∧ Fit o.1.1 o.2 v c) fun o ⟨h1, v, h2⟩ =>
    ⟨h1, v, dfit.1 (h2 a (by simp)), dfit.1 (h2 b (by simp)), dfit.1 (h2 c (by simp))⟩).trans ?_
  by_cases a0 : a.1 = 0
  swap
  · exact three ha hb hc a0 (indep3 h a0).1 (indep3 h a0).2
  by_cases b0 : b.1 = 0
  swap
  · have k := indep3 (a := b) (b := a) (c := c) (fun s t u e => by
      have := h t s u (by rw [← e]; abel)
      tauto) b0
    obtain ⟨f, f0, f1, f2⟩ := det_data (K := K) hb ha hc b0 k.1 k.2
    exact three_det f0 f1 fun ξ z _ => (f2 ξ z).imp fun y hy => ⟨hy.1, fun ψ v p1 p2 p3 => hy.2 ψ v p2 p1 p3⟩
  refine three_det (f := 1) one_ne_zero (by simp) fun ξ _ i => ⟨![(1, 0), evx B W ξ a, evx B W ξ b],
    Fintype.linearIndependent_iff.2 fun s e => ?_, fun ψ v p1 p2 _ => ⟨0, fun t => ?_⟩⟩
  · rw [Fin.sum_univ_three] at e
    have s0 : s 0 = 0 := by simpa [evx, a0, b0] using congrArg Prod.fst e
    rw [s0, zero_smul, zero_add] at e
    have := LinearIndependent.pair_iff.1 i _ _ e
    intro t
    fin_cases t
    exacts [s0, this.1, this.2]
  · rw [Fit, a0, map_zero, mul_zero] at p1
    rw [Fit, b0, map_zero, mul_zero] at p2
    rw [zero_mul]
    fin_cases t
    exacts [by simp, p1, p2]
end ProjQuotientTest
