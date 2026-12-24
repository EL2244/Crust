-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldSlotMartingale
import SignatureFloors.WorldCamouflagePath
import SignatureFloors.WorldRepeatedTryDefs
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable [Tilt R0 X Y]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par}
variable (st : State X (Om X Y M R0 R pa)) (s : Fin pa.S) (c : Fin pa.np)
variable (BadF : PK → View X Y M R0 R pa → Finset X)

def meetBad (i : Fin pa.mp) (ω : (Om X Y M R0 R pa)) : Prop :=
  ∃ b ∈ univ.erase (s, .inl (c, i)), ∃ x ∈ sc.Vr ω (ω.cell (slotBad s c i)).1,
    x ∈ sc.Qr ω (ω.cell (.inr b)).1 ∧ ∀ h, x ∉ sc.Qr ω (ω.cell (.inl h)).1
def fineBad (i : Fin pa.mp) (ω : (Om X Y M R0 R pa)) : Prop :=
  sc.fg s (c, i) ω ∧ ¬ sc.meetBad s c i ω ∧ ∀ x ∈ sc.Vr ω (ω.pool s (c, i)).1,
    x ∈ BadF (sc.pkO ω) (sc.sig st s ω) → x ∈ st.O ω (sc.Cl st s ω)
def YBad (c0 ε : ℝ) (cd : (Om X Y M R0 R pa) → Fam X → ℝ) (ω : (Om X Y M R0 R pa)) : ℝ :=
  cd ω (sc.ClT st s c ω) * ∏ i, sc.Xslot st s c BadF c0 ε (sc.ClT st s c ω) i ω

variable {sc st}
lemma meetBad_le (h : sc.Hyp pa) (i : Fin pa.mp) :
    ((sc.PO pa).E fun ω => ind (sc.meetBad s c i ω)) ≤ pa.v * pa.nw / (pa.t + 1) := by
  refine (Law.E_mono _ fun ω => ind_exists_le _ _).trans ?_
  rw [Law.E_sum]
  refine (sum_le_card_nsmul _ _ _ fun b hb => sc.meet h (fun r f ρ =>
    ((sc.Sign (sc.sk r f) ρ.1 ρ.2).calls f).toFinset ∪ sc.V r f ρ f) (s, .inl (c, i)) b
    (ne_of_mem_erase hb).symm).trans ?_
  have : (univ.erase ((s, .inl (c, i)) : Fin pa.S × (pa.PJ ⊕ Fin pa.N))).card ≤ pa.nw :=
    card_erase_le.trans (by simp [Par.nw, Par.m])
  have h2 : ((univ.erase ((s, .inl (c, i)) : Fin pa.S × (pa.PJ ⊕ Fin pa.N))).card : ℝ) ≤ pa.nw := by
    exact_mod_cast this
  rw [nsmul_eq_mul, mul_comm (pa.v : ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

lemma ClBad (ω : (Om X Y M R0 R pa)) : sc.ClN st s c ω ∪ sc.ClT st s c ω = sc.Cl st s ω := by
  ext U
  simp only [ClN, ClT, Cl, mem_union, CountingWeights.mem_ClA, true_and]
  constructor
  · rintro (⟨j, -, h⟩ | ⟨j, -, h⟩) <;> exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    by_cases e : ω.IsTest s c (.inr (s, .inl j))
    exacts [Or.inr ⟨j, e, h⟩, Or.inl ⟨j, e, h⟩]

variable {s c}
lemma domOpen (hi : sc.Inv st s) {j} {ω : (Om X Y M R0 R pa)} (h : sc.fg s j ω) {x} (hx : x ∈ sc.Vr ω (ω.pool s j).1)
    (hd : x ∈ sc.dom ω (pa.early 0)) : x ∈ st.O ω (sc.Cl st s ω) := by
  by_cases hs : x ∈ sc.Seen0 ω
  · exact mem_O.2 (Or.inl (hi.seen ω hs))
  · have : x ∈ sc.W ω (ω.pool s j).1 := mem_inter.2 ⟨hx, mem_sdiff.2 ⟨hd, hs⟩⟩
    rw [← (hi.part ω (sc.W ω (ω.pool s j).1)).union] at this
    obtain ⟨U, hU, hxU⟩ := mem_biUnion.1 this
    exact mem_O.2 (Or.inr ⟨U, CountingWeights.mem_ClA.2 ⟨j, trivial, by rwa [CountingWeights.leak_fg _ st h]⟩, hi.sub ω U hxU⟩)

lemma nomeetBad (hi : sc.Inv st s) {i} {ω : (Om X Y M R0 R pa)} (h : sc.fg s (c, i) ω) (hm : ¬ sc.meetBad s c i ω) {x}
    (hx : x ∈ sc.Vr ω (ω.pool s (c, i)).1) {a} (ha : a ≠ slotBad s c i) (hq : x ∈ sc.Qr ω (ω.cell a).1) :
    x ∈ st.O ω (sc.Cl st s ω) := by
  have k : ∀ h0, x ∈ sc.Qr ω (ω.cell (.inl h0)).1 → x ∈ st.O ω (sc.Cl st s ω) := fun h0 hh =>
    domOpen hi h hx (mem_union_right _ (mem_biUnion.2 ⟨.inl h0, by simp [Par.early], hh⟩))
  rcases a with h0 | b
  · exact k h0 hq
  · by_contra hn
    exact hm ⟨b, mem_erase.2 ⟨fun e => ha (by rw [e]), mem_univ _⟩, x, hx, hq, fun h0 hh => hn (k h0 hh)⟩

lemma fine_EBad (hi : sc.Inv st s) {i} {ω : (Om X Y M R0 R pa)} (h : sc.fineBad st s c BadF i ω) :
    sc.EBad st s c BadF (sc.ClT st s c ω) i ω (ω.cell (slotBad s c i)).1 ω.f := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [EBad, evBad, svBad, ClBad, tryT, Q.run_bind, Q.run_traceK]
  refine ⟨h1.2.1, fun x hx hc => ?_⟩
  have hx' : x ∈ sc.Vr ω (ω.pool s (c, i)).1 := List.mem_toFinset.2 hx
  have : x ∈ st.O ω (sc.Cl st s ω) := by
    rcases hc with hc | hc
    · have hd : x ∈ sc.dom ω (ABad s c i ω) := by
        by_contra hn; exact hc (by simp [Om.tab, hn])
      rcases mem_union.1 hd with hd | hd
      · exact domOpen hi h1 hx' (mem_union_left _ hd)
      · obtain ⟨a, ha, hq⟩ := mem_biUnion.1 hd
        refine nomeetBad hi h1 h2 hx' (fun e => ?_) hq
        rcases (mem_filter.1 ha).2 with ha | ⟨j, hj, e'⟩
        · exact ha ⟨i, e, e ▸ h1.1⟩
        · rw [e] at e'
          simp only [Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq, true_and] at e'
          omega
    · exact h3 x hx' hc
  simp [view, Om.tab, this]

lemma meeting_core (hi : sc.Inv st s) {c0 H : ℝ} (h0 : 0 < c0) (h1 : c0 ≤ 1 / 2) (hH : 0 ≤ H)
    (cd : (Om X Y M R0 R pa) → Fam X → ℝ) (ω : (Om X Y M R0 R pa)) (pos : 0 < cd ω (sc.ClT st s c ω)) (G : Prop)
    (hG : ¬ G → ∀ sk' ct, sc.bet (sc.pkO ω) (sc.sig st s ω).2.2 (BadF (sc.pkO ω) (sc.sig st s ω)) sk' ct
      < Real.exp (-H)) :
    0 < sc.YBad st s c BadF c0 (Real.exp (-H)) cd ω ∧
    Real.log (cd ω (sc.ClT st s c ω)) + (∑ i, ind (sc.fineBad st s c BadF i ω))
        * (Real.log c0 + H * (1 - ind G)) - pa.mp * (2 * c0)
      ≤ Real.log (sc.YBad st s c BadF c0 (Real.exp (-H)) cd ω) := by
  have hε := Real.exp_pos (-H)
  have xp := fun i => Xslot_pos (sc := sc) (st := st) (s := s) (c := c) BadF h0.le (by linarith) hε
    (sc.ClT st s c ω) i ω
  have pp := prod_pos fun i (_ : i ∈ univ) => xp i
  refine ⟨mul_pos pos pp, ?_⟩
  rw [YBad, Real.log_mul pos.ne' pp.ne', Real.log_prod fun i _ => (xp i).ne']
  have key : ∀ i, ind (sc.fineBad st s c BadF i ω) * (Real.log c0 + H * (1 - ind G)) - 2 * c0
      ≤ Real.log (sc.Xslot st s c BadF c0 (Real.exp (-H)) (sc.ClT st s c ω) i ω) := by
    intro i
    have hm : 0 < max (sc.bBad st s c BadF (sc.ClT st s c ω) i ω) (Real.exp (-H)) :=
      lt_max_of_lt_right hε
    by_cases hf : sc.fineBad st s c BadF i ω
    · have a : H * (1 - ind G) ≤ -Real.log (max (sc.bBad st s c BadF (sc.ClT st s c ω) i ω) (Real.exp (-H))) := by
        by_cases hg : G
        · rw [ind_pos hg, sub_self, mul_zero, neg_nonneg]
          exact Real.log_nonpos hm.le (max_le (Law.E_le _ fun _ => Law.E_le _ fun _ => ind_le_one _)
            (Real.exp_le_one_iff.2 (by linarith)))
        · have : sc.bBad st s c BadF (sc.ClT st s c ω) i ω ≤ Real.exp (-H) := by
            simp only [bBad, svBad, ClBad]; exact (hG hg _ _).le
          rw [ind_neg hg, max_eq_right this, Real.log_exp]; simp
      have b : c0 / max (sc.bBad st s c BadF (sc.ClT st s c ω) i ω) (Real.exp (-H))
          ≤ sc.Xslot st s c BadF c0 (Real.exp (-H)) (sc.ClT st s c ω) i ω := by
        have t : (ω.cell (slotBad s c i)).2.1 = 1 := hf.1.1
        simp only [Xslot, X1, ind_pos t, ind_pos (fine_EBad BadF hi hf)]; linarith
      have := Real.log_le_log (div_pos h0 hm) b
      rw [Real.log_div h0.ne' hm.ne'] at this
      rw [ind_pos hf]; linarith
    · have b : 1 - c0 ≤ sc.Xslot st s c BadF c0 (Real.exp (-H)) (sc.ClT st s c ω) i ω := by
        unfold Xslot X1
        by_cases t : (ω.cell (slotBad s c i)).2.1 = 1
        · rw [ind_pos t, one_mul, sub_self, add_zero]
          exact le_add_of_nonneg_left (mul_nonneg (div_pos h0 hm).le (ind_nonneg _))
        · rw [ind_neg t]; linarith
      have p : 0 < 1 - c0 := by linarith
      have l1 := Real.log_le_log p b
      have l2 := Real.one_sub_inv_le_log_of_pos p
      have l3 : (1 - c0)⁻¹ ≤ 1 + 2 * c0 := by rw [inv_le_iff_one_le_mul₀ p]; nlinarith
      rw [ind_neg hf]; linarith
  have := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [sum_sub_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

end Scheme
end PlainSigFloors
