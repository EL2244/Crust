-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.SlotMartingale
import SignatureFloors.InvariantBounds
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable {tok : Finset ℕ}
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par}
variable (st : State X (Om X Y M R0 R pa)) (s : Fin pa.S) (c : Fin pa.np)
variable (BadF : PK → View X Y M R0 R pa → Finset X)

/-- The run is full, good and open: its old cells W all lie in the set O that its clusters determine. -/
def foBad (j : pa.PJ) (ω : (Om X Y M R0 R pa)) : Prop :=
  sc.fg s j ω ∧ sc.W ω (ω.pool s j).1 ⊆ st.O ω (st.pi ω (sc.W ω (ω.pool s j).1))
def unBad (j : pa.PJ) (ω : (Om X Y M R0 R pa)) : Prop :=
  sc.good ω (ω.pool s j).1 ∧ ¬ sc.W ω (ω.pool s j).1 ⊆ st.O ω (st.pi ω (sc.W ω (ω.pool s j).1))
def meetBad (i : Fin pa.mp) (ω : (Om X Y M R0 R pa)) : Prop :=
  ∃ b ∈ univ.erase (s, .inl (c, i)), ∃ x ∈ sc.Vr ω (ω.cell (slotBad s c i)).1,
    x ∈ sc.Qr ω (ω.cell (.inr b)).1 ∧ ∀ h, x ∉ sc.Qr ω (ω.cell (.inl h)).1
def fineBad (i : Fin pa.mp) (ω : (Om X Y M R0 R pa)) : Prop :=
  sc.foBad st s (c, i) ω ∧ ¬ sc.meetBad s c i ω ∧ ∀ x ∈ sc.Vr ω (ω.pool s (c, i)).1,
    x ∈ BadF (sc.pkO ω) (sc.sig st s ω) → x ∈ st.O ω (sc.Cl st s ω)
def YBad (c0 ε : ℝ) (cd : (Om X Y M R0 R pa) → Fam X → ℝ) (ω : (Om X Y M R0 R pa)) : ℝ :=
  cd ω (sc.ClT st s c ω) * ∏ i, sc.Xslot st s c BadF c0 ε (sc.ClT st s c ω) i ω

variable {sc st}
lemma mem_ClABad {n : Fin pa.S} {A : pa.PJ → Prop} {ω : (Om X Y M R0 R pa)} {U} :
    U ∈ sc.ClA st n A ω ↔ ∃ j, A j ∧ U ∈ sc.leak st ω (ω.pool n j) := by
  simp [ClA]

lemma E_fgBad (j) : ((sc.PO pa).E fun ω => ind (sc.fg s j ω)) = sc.gam pa / 3 := by
  rw [sc.PO_set (.inr (s, .inl j)), gam, Ef, div_eq_mul_inv, ← Law.E_mul']
  congr 1; funext ω
  have : ∀ c, sc.good (ω.set (.inr (s, .inl j)) c) = sc.good ω := fun c =>
    (sc.h0_congr (ω := ω) (ω' := ω.set (.inr (s, .inl j)) c) rfl rfl
      fun i => ω.set_cell_ne (by simp) c).2.2.2.1
  have u : ((Law.unif (Fin 3)).E fun t => ind (t = 1)) = 3⁻¹ := by
    simp only [Law.E, Law.unif, ind]
    rw [sum_eq_single 1] <;> simp +contextual
  simp only [fg, this, Om.pool_eq, Om.set_cell, ind_and', cell_E, Law.E_const, Law.E_mul', u, Law.E_mul]
  ring

lemma E_unBad (hi : sc.Inv st s) (j) : ((sc.PO pa).E fun ω => ind (sc.unBad st s j ω)) = sc.unop st := by
  rw [sc.PO_run (.inr (s, .inl j)), unop, Ef]
  congr 1; funext ω; congr 1; funext ρ
  have e : ∀ a, pa.early s a → (ω.set (.inr (s, .inl j)) (ρ, (ω.cell (.inr (s, .inl j))).2)).cell a
      = ω.cell a := fun a ha => ω.set_cell_ne (by rintro rfl; exact lt_irrefl _ ha) _
  obtain ⟨-, -, b3, b4, -⟩ := sc.h0_congr (ω.set_fst _ _) (ω.set_f _ _) fun i => e (.inl i) trivial
  simp only [unBad, Om.pool_eq, Om.set_cell, b3, b4, (hi.loc ω _ (ω.set_fst _ _) (ω.set_f _ _) e).2.2,
    (hi.loc' (ω.set_fst _ _) (ω.set_f _ _) e).2.2.1]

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
  simp only [ClN, ClT, Cl, mem_union, mem_ClABad, true_and]
  constructor
  · rintro (⟨j, -, h⟩ | ⟨j, -, h⟩) <;> exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    by_cases e : ω.IsTest s c (.inr (s, .inl j))
    exacts [Or.inr ⟨j, e, h⟩, Or.inl ⟨j, e, h⟩]

variable {s c}
lemma domOpen (hi : sc.Inv st s) {j} {ω : (Om X Y M R0 R pa)} (h : sc.foBad st s j ω) {x} (hx : x ∈ sc.Vr ω (ω.pool s j).1)
    (hd : x ∈ sc.dom ω (pa.early 0)) : x ∈ st.O ω (sc.Cl st s ω) := by
  by_cases hs : x ∈ sc.Seen0 ω
  · exact mem_O.2 (Or.inl (hi.seen ω hs))
  · have : x ∈ sc.W ω (ω.pool s j).1 := mem_inter.2 ⟨hx, mem_sdiff.2 ⟨hd, hs⟩⟩
    refine O_mono st ω (fun U hU => mem_ClABad.2 ⟨j, trivial, ?_⟩) (h.2 this)
    simp only [leak, if_pos h.1.2, if_pos h.1.1]; exact hU

lemma nomeetBad (hi : sc.Inv st s) {i} {ω : (Om X Y M R0 R pa)} (h : sc.foBad st s (c, i) ω) (hm : ¬ sc.meetBad s c i ω) {x}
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
  refine ⟨h1.1.2.1, fun x hx hc => ?_⟩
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
        · exact ha ⟨i, e, e ▸ h1.1.1⟩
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
        have t : (ω.cell (slotBad s c i)).2.1 = 1 := hf.1.1.1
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

theorem smoothing_bound (h : sc.Hyp pa) : sc.LCode pa tok := by
  intro s c B H cd hc hγ hH
  have hi := sc.inv h tok s s.2.le
  set st := sc.St pa tok s
  set γ := sc.gam pa with hγd
  have γ1 : γ ≤ 1 := Law.E_le _ fun _ => Law.E_le _ fun _ => ind_le_one _
  have lg : Real.log (γ / 2) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
  have H0 : 0 ≤ H := by linarith
  let BadF : PK → View X Y M R0 R pa → Finset X := fun _ b => sc.Hv st s b
  have hY : (sc.PO pa).E (sc.YBad st s c BadF (γ / 2) (Real.exp (-H)) cd) ≤ 1 :=
    mixBad BadF hi (by positivity) (by linarith) (Real.exp_pos _) cd hc.nonneg hc.sum_le hc.meas
  have pt : ∀ ω, (H + Real.log (γ / 2)) * (∑ i, (ind (sc.fg s (c, i) ω) - ind (sc.meetBad s c i ω) - ind (sc.unBad st s (c, i) ω)
        - ind (sc.fg s (c, i) ω ∧ ∃ y ∈ sc.Vr ω (ω.pool s (c, i)).1, y ∈ sc.Hv st s (sc.sig st s ω))))
      ≤ sc.YBad st s c BadF (γ / 2) (Real.exp (-H)) cd ω + -Real.log (cd ω (sc.ClT st s c ω))
        + (pa.mp * γ - 1) + pa.mp * H * ind (sc.Gd st s (Real.exp (-H)) ω) := by
    intro ω
    obtain ⟨p1, p2⟩ := meeting_core BadF hi (c0 := γ / 2) (by positivity) (by linarith) H0 cd ω (hc.pos ω)
      (sc.Gd st s (Real.exp (-H)) ω) fun hg sk' ct => lt_of_not_ge fun hh => hg ⟨sk', ct, hh⟩
    have p3 := Real.log_le_sub_one_of_pos p1
    have p4 : (∑ i, (ind (sc.fg s (c, i) ω) - ind (sc.meetBad s c i ω) - ind (sc.unBad st s (c, i) ω)
        - ind (sc.fg s (c, i) ω ∧ ∃ y ∈ sc.Vr ω (ω.pool s (c, i)).1, y ∈ sc.Hv st s (sc.sig st s ω))))
        ≤ ∑ i, ind (sc.fineBad st s c BadF i ω) := sum_le_sum fun i _ => by
      have a1 := ind_nonneg (sc.meetBad s c i ω)
      have a2 := ind_nonneg (sc.fg s (c, i) ω ∧ ∃ y ∈ sc.Vr ω (ω.pool s (c, i)).1,
        y ∈ sc.Hv st s (sc.sig st s ω))
      have a3 := ind_nonneg (sc.fineBad st s c BadF i ω)
      have a4 := ind_nonneg (sc.unBad st s (c, i) ω)
      by_cases b1 : sc.fg s (c, i) ω
      · rw [ind_pos b1]
        by_cases b0 : sc.unBad st s (c, i) ω
        · rw [ind_pos b0]; linarith
        by_cases b2 : sc.meetBad s c i ω
        · rw [ind_pos b2]; linarith
        by_cases b3 : ∃ y ∈ sc.Vr ω (ω.pool s (c, i)).1, y ∈ sc.Hv st s (sc.sig st s ω)
        · rw [ind_pos (And.intro b1 b3)]; linarith
        · rw [ind_pos (p := sc.fineBad st s c BadF i ω) ⟨⟨b1, not_not.1 fun e => b0 ⟨b1.2, e⟩⟩, b2,
            fun x h1 h2 => absurd ⟨x, h1, h2⟩ b3⟩]
          linarith
      · rw [ind_neg b1]; linarith
    have p5 : ∑ i, ind (sc.fineBad st s c BadF i ω) ≤ pa.mp := by
      simpa using sum_le_card_nsmul univ (fun i => ind (sc.fineBad st s c BadF i ω)) 1 fun i _ => ind_le_one _
    have p6 := mul_le_mul_of_nonneg_left p4 hH
    have p7 := mul_le_mul_of_nonneg_right p5 (mul_nonneg H0 (ind_nonneg (sc.Gd st s (Real.exp (-H)) ω)))
    nlinarith
  have e := (sc.PO pa).E_mono pt
  simp only [Law.E_add, Law.E_mul, Law.E_const, Law.E_sum, Law.E_sub, E_fgBad, E_unBad s hi, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  have m1 := sum_le_card_nsmul univ _ _ fun i _ => meetBad_le s c h i
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at m1
  have m2 := mul_le_mul_of_nonneg_left m1 hH
  have := hc.len
  simp only [Hit]
  nlinarith
end Scheme
end PlainSigFloors
