-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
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

abbrev slotBad (i : Fin pa.mp) : pa.Idx := .inr (s, .inl (c, i))
def ABad (i : ℕ) (ω : (Om X Y M R0 R pa)) (a : pa.Idx) : Prop :=
  ¬ ω.IsTest s c a ∨ ∃ i' : Fin pa.mp, (i' : ℕ) < i ∧ a = slotBad s c i'
def OBad (τ : Fam X) (ω : (Om X Y M R0 R pa)) : Finset X := st.O ω (sc.ClN st s c ω ∪ τ)
def svBad (τ : Fam X) (ω : (Om X Y M R0 R pa)) := sc.view st s (sc.ClN st s c ω ∪ τ) ω
structure SmBad (τ : Fam X) (i : ℕ) (ω ω' : (Om X Y M R0 R pa)) : Prop where
  same : sc.Same0 st s c τ ω ω'
  run : ∀ a, ABad s c i ω a → (ω'.cell a).1 = (ω.cell a).1
  val : ∀ x ∈ sc.dom ω (ABad s c i ω), ω'.f x = ω.f x

variable {sc st s c}
lemma active_mono {i i' : ℕ} (h : i ≤ i') {ω : (Om X Y M R0 R pa)} (a) (ha : ABad s c i ω a) : ABad s c i' ω a :=
  ha.imp id fun ⟨j, h1, h2⟩ => ⟨j, by omega, h2⟩
lemma SmBad.mono {τ i i'} {ω ω' : (Om X Y M R0 R pa)} (H : sc.SmBad st s c τ i' ω ω') (h : i ≤ i') :
    sc.SmBad st s c τ i ω ω' :=
  ⟨H.same, fun a ha => H.run a (active_mono h a ha), fun x hx => H.val x (sc.dom_mono ω (active_mono h) hx)⟩

lemma notTestBad (ω : (Om X Y M R0 R pa)) {a} (ha : pa.early s a) : ¬ ω.IsTest s c a := by
  rintro ⟨i, rfl, -⟩; exact lt_irrefl _ ha

lemma Same0.svBad (hi : sc.Inv st s) {τ} {ω ω' : (Om X Y M R0 R pa)} (H : sc.Same0 st s c τ ω ω') :
    ω'.IsTest s c = ω.IsTest s c ∧ sc.OBad st s c τ ω' = sc.OBad st s c τ ω ∧
      sc.svBad st s c τ ω' = sc.svBad st s c τ ω := by
  have t : ω'.IsTest s c = ω.IsTest s c := by funext a; simp only [Om.IsTest, H.ty]
  have hO : ∀ x ∈ st.O ω (sc.ClN st s c ω ∪ τ), ω'.f x = ω.f x := fun x hx =>
    H.val x (mem_union_right _ hx)
  have hC := hi.CC_hist H.r0 (fun a ha => H.cell a (notTestBad ω ha)) fun x hx => by
    rcases mem_union.1 hx with hx | hx
    · exact H.val x (mem_union_left _ (sc.dom_mono ω (fun a ha => notTestBad ω ha) hx))
    · exact hO x (mem_O.2 (Or.inl hx))
  have hd := ((sc.dom_congr (fun a => ¬ ω.IsTest s c a) H.r0 (fun a ha => by rw [H.cell a ha])
    fun x hx => H.val x (mem_union_left _ hx)).2.2.2.2 fun i => notTestBad ω (a := .inl i) trivial).2.2
  have hN : sc.ClN st s c ω' = sc.ClN st s c ω := by
    unfold ClN ClA
    rw [t]
    refine biUnion_congr rfl fun j hj => ?_
    have hj' : ¬ ω.IsTest s c (.inr (s, .inl j)) := by simpa only [mem_filter, mem_univ, true_and] using hj
    obtain ⟨b1, b2⟩ := hd _ hj'
    have hsub : sc.leak st ω (ω.pool s j) ⊆ sc.ClN st s c ω ∪ τ :=
      (subset_biUnion_of_mem (fun j => sc.leak st ω (ω.pool s j)) hj).trans subset_union_left
    rw [Om.pool_eq] at hsub
    rw [Om.pool_eq, Om.pool_eq, H.cell _ hj']
    simp only [leak, b1, b2] at hsub ⊢
    split_ifs at hsub ⊢
    · exact hi.pistop ω ω' _ hC (by
        rw [(sc.hist_eq (sc.hist_congr (A := fun a => ¬ ω.IsTest s c a) H.r0 (fun a ha => by rw [H.cell a ha])
          (fun x hx => H.val x (mem_union_left _ hx)) fun i => notTestBad ω (a := .inl i) trivial)).1]) fun x hx => hO x (O_mono st ω hsub hx)
    all_goals rfl
  refine ⟨t, ?_, ?_⟩
  · unfold OBad; rw [hN]; exact hi.O_stop _ (congrArg Prod.fst hC) hO
  · unfold Scheme.svBad; rw [hN]; exact hi.view_eq _ hC hO

variable (sc st s c)
variable (BadF : PK → View X Y M R0 R pa → Finset X) (c0 ε : ℝ)

def evBad (pk : PK) (tb : X → Option Y) (Bad : Finset X) (sk' : SK) (ct : X → Option Y) (ρ : M × R)
    (g : X → Y) : Prop :=
  ((sc.tryT sk' pk ρ).run g).2.1 = true ∧
    ∀ x ∈ ((sc.tryT sk' pk ρ).run g).2.2, ct x ≠ none ∨ x ∈ Bad → tb x ≠ none
def bBad (τ : Fam X) (i : ℕ) (ω : (Om X Y M R0 R pa)) : ℝ :=
  sc.bet (sc.pkO ω) (sc.svBad st s c τ ω).2.2 (BadF (sc.pkO ω) (sc.svBad st s c τ ω)) (sc.sk ω.1 ω.f)
    (ω.tab (sc.dom ω (ABad s c i ω)))
def EBad (τ : Fam X) (i : ℕ) (ω : (Om X Y M R0 R pa)) : M × R → (X → Y) → Prop :=
  sc.evBad (sc.pkO ω) (sc.svBad st s c τ ω).2.2 (BadF (sc.pkO ω) (sc.svBad st s c τ ω)) (sc.sk ω.1 ω.f)
    (ω.tab (sc.dom ω (ABad s c i ω)))
def X1 (τ : Fam X) (i : ℕ) (ω : (Om X Y M R0 R pa)) (ρ : M × R) (g : X → Y) : ℝ :=
  c0 / max (sc.bBad st s c BadF τ i ω) ε * ind (sc.EBad st s c BadF τ i ω ρ g) + (1 - c0)
def Xslot (τ : Fam X) (i : Fin pa.mp) (ω : (Om X Y M R0 R pa)) : ℝ :=
  ind ((ω.cell (slotBad s c i)).2.1 = 1) * sc.X1 st s c BadF c0 ε τ i ω (ω.cell (slotBad s c i)).1 ω.f
    + (1 - ind ((ω.cell (slotBad s c i)).2.1 = 1))

variable {sc st s c c0 ε}
lemma SmBad.data (hi : sc.Inv st s) {τ i} {ω ω' : (Om X Y M R0 R pa)} (H : sc.SmBad st s c τ i ω ω') :
    sc.dom ω' (ABad s c i ω') = sc.dom ω (ABad s c i ω) ∧
      sc.X1 st s c BadF c0 ε τ i ω' = sc.X1 st s c BadF c0 ε τ i ω := by
  obtain ⟨t, -, v⟩ := H.same.svBad hi
  have a : ABad s c i ω' = ABad s c i ω := by funext a; simp only [ABad, t]
  obtain ⟨a1, a2, a3, -⟩ := sc.dom_congr (ABad s c i ω) H.same.r0 H.run H.val
  have a4 : ω'.tab (sc.dom ω' (ABad s c i ω)) = ω.tab (sc.dom ω (ABad s c i ω)) := Om.tab_eq.2 ⟨a3, H.val⟩
  refine ⟨by rw [a, a3], ?_⟩
  funext ρ g
  simp only [X1, bBad, EBad, a, a1, a2, a4, v]

lemma try_callsBad (ω : (Om X Y M R0 R pa)) (ρ : M × R) (x : X) :
    x ∈ (sc.tryT (sc.sk ω.1 ω.f) (sc.pkO ω) ρ).calls ω.f ↔ x ∈ sc.Qr ω ρ := by
  simp [tryT, Q.calls_bind, Q.calls_traceK, Qr, Vr, V, verT, pkO]

lemma SmBad.weight_invariant (hi : sc.Inv st s) {τ} {i : Fin pa.mp} {ω ω' : (Om X Y M R0 R pa)} (H : sc.SmBad st s c τ (i + 1) ω ω') :
    sc.Xslot st s c BadF c0 ε τ i ω' = sc.Xslot st s c BadF c0 ε τ i ω := by
  have hA : ABad s c (i + 1) ω (slotBad s c i) := Or.inr ⟨i, Nat.lt_succ_self _, rfl⟩
  have e := ((sc.tryT (sc.sk ω.1 ω.f) (sc.pkO ω) (ω.cell (slotBad s c i)).1).congr (f := ω.f) (g := ω'.f)
    fun x hx => H.val x (mem_union_right _ (mem_biUnion.2
      ⟨_, mem_filter.2 ⟨mem_univ _, hA⟩, (try_callsBad ω _ x).1 hx⟩))).1
  simp only [Scheme.Xslot, H.same.ty, ((H.mono (Nat.le_succ _)).data BadF hi).2, H.run _ hA]
  simp only [X1, EBad, evBad, e]

lemma stepBadEvent (hi : sc.Inv st s) (h0 : 0 ≤ c0) (hε : 0 < ε) (τ : Fam X) (i : Fin pa.mp) (W : (Om X Y M R0 R pa) → ℝ)
    (hW : ∀ ω ω', sc.SmBad st s c τ i ω ω' → W ω' = W ω) (W0 : ∀ ω, 0 ≤ W ω) :
    ((sc.PO pa).E fun ω => W ω * sc.Xslot st s c BadF c0 ε τ i ω) ≤ (sc.PO pa).E W := by
  have key : ((sc.PO pa).E fun ω => W ω * ind ((ω.cell (slotBad s c i)).2.1 = 1) *
      sc.X1 st s c BadF c0 ε τ i ω (ω.cell (slotBad s c i)).1 ω.f)
      ≤ (sc.PO pa).E fun ω => W ω * ind ((ω.cell (slotBad s c i)).2.1 = 1) := by
    have hf : ∀ (ω : (Om X Y M R0 R pa)) g, (∀ x ∈ sc.dom ω (ABad s c i ω) ∪ sc.OBad st s c τ ω, g x = ω.f x) →
        sc.SmBad st s c τ i ω (ω.setf g) := fun ω g hg =>
      ⟨⟨rfl, fun _ => rfl, fun _ _ => rfl, fun x hx => hg x (union_subset_union_left
        (sc.dom_mono ω fun a ha => Or.inl ha) hx)⟩, fun _ _ => rfl, fun x hx => hg x (mem_union_left _ hx)⟩
    calc _ = (sc.PO pa).E fun ω => sc.rho.E fun ρ => W ω * ind ((ω.cell (slotBad s c i)).2.1 = 1) *
          sc.X1 st s c BadF c0 ε τ i ω ρ ω.f := by
          rw [sc.PO_run (slotBad s c i)]
          congr 1; funext ω; congr 1; funext ρ
          simp only [Om.set_cell, Om.set_f]
          by_cases ht : (ω.cell (slotBad s c i)).2.1 = 1
          · have hne : ∀ a, ABad s c i ω a → a ≠ slotBad s c i := by
              rintro a (ha | ⟨j, hj, rfl⟩) e
              · exact ha ⟨i, e, e ▸ ht⟩
              · simp only [Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq, true_and] at e
                omega
            have H : sc.SmBad st s c τ i ω (ω.set (slotBad s c i) (ρ, (ω.cell (slotBad s c i)).2)) :=
              ⟨⟨rfl, fun a => by
                  by_cases e : a = slotBad s c i
                  · rw [e, Om.set_cell]
                  · rw [ω.set_cell_ne e],
                fun a ha => ω.set_cell_ne (hne a (Or.inl ha)) _, fun _ _ => rfl⟩,
                fun a ha => by rw [ω.set_cell_ne (hne a ha)], fun _ _ => rfl⟩
            rw [hW _ _ H, (H.data BadF hi).2]
          · simp only [ind_neg ht, mul_zero, zero_mul]
      _ ≤ _ := by
          rw [sc.PO_stop (fun ω => sc.dom ω (ABad s c i ω) ∪ sc.OBad st s c τ ω) fun ω g hg => by
            rw [((hf ω g hg).data (c0 := c0) (ε := ε) BadF hi).1, ((hf ω g hg).same.svBad hi).2.1]]
          refine Law.E_mono _ fun ω => ?_
          have H : ∀ f' : X → Y, sc.SmBad st s c τ i ω (ω.setf fun x =>
              if x ∈ sc.dom ω (ABad s c i ω) ∪ sc.OBad st s c τ ω then ω.f x else f' x) :=
            fun f' => hf ω _ fun x hx => if_pos hx
          simp only [fun f' => hW _ _ (H f'), fun f' => ((H f').data (c0 := c0) (ε := ε) BadF hi).2,
            Om.setf_cell, Om.setf_f, Law.E_mul]
          refine mul_le_of_le_one_right (mul_nonneg (W0 ω) (ind_nonneg _)) ?_
          simp only [X1, Law.E_add, Law.E_mul, Law.E_const]
          have e : ((Law.pi sc.μ).E fun f' => sc.rho.E fun ρ => ind (sc.EBad st s c BadF τ i ω ρ fun x =>
              if x ∈ sc.dom ω (ABad s c i ω) ∪ sc.OBad st s c τ ω then ω.f x else f' x))
              = sc.bBad st s c BadF τ i ω := by
            rw [Law.E_comm]
            unfold bBad bet
            congr 1; funext ρ; congr 1; funext f'
            have : (fun x => if x ∈ sc.dom ω (ABad s c i ω) ∪ sc.OBad st s c τ ω then ω.f x else f' x)
                = over (sc.svBad st s c τ ω).2.2 (over (ω.tab (sc.dom ω (ABad s c i ω))) f') := by
              funext x
              simp only [over, Scheme.svBad, view, Om.tab, OBad, mem_union]
              by_cases h1 : x ∈ sc.dom ω (ABad s c i ω) <;>
                by_cases h2 : x ∈ st.O ω (sc.ClN st s c ω ∪ τ) <;> simp [h1, h2]
            rw [this]; rfl
          rw [e, div_mul_eq_mul_div, mul_div_assoc]
          have := mul_le_of_le_one_right h0 (div_le_one_of_le₀
            (le_max_left (sc.bBad st s c BadF τ i ω) ε) (le_max_of_le_right hε.le))
          linarith
  have e : ∀ ω, W ω * sc.Xslot st s c BadF c0 ε τ i ω = W ω * ind ((ω.cell (slotBad s c i)).2.1 = 1) *
      sc.X1 st s c BadF c0 ε τ i ω (ω.cell (slotBad s c i)).1 ω.f
      + (W ω - W ω * ind ((ω.cell (slotBad s c i)).2.1 = 1)) := fun ω => by unfold Scheme.Xslot; ring
  simp only [e, Law.E_add, Law.E_sub]
  linarith

lemma Xslot_pos (h0 : 0 ≤ c0) (h1 : c0 < 1) (hε : 0 < ε) (τ : Fam X) (i : Fin pa.mp) (ω : (Om X Y M R0 R pa)) :
    0 < sc.Xslot st s c BadF c0 ε τ i ω := by
  unfold Scheme.Xslot
  by_cases ht : (ω.cell (slotBad s c i)).2.1 = 1
  · rw [ind_pos ht, one_mul, sub_self, add_zero]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg h0 (le_max_of_le_right hε.le))
      (ind_nonneg _)) (by linarith)
  · rw [ind_neg ht]; norm_num

lemma martBad (hi : sc.Inv st s) (h0 : 0 ≤ c0) (h1 : c0 < 1) (hε : 0 < ε) (τ : Fam X) (Z : (Om X Y M R0 R pa) → ℝ)
    (hZ : ∀ ω ω', sc.Same0 st s c τ ω ω' → Z ω' = Z ω) (Z0 : ∀ ω, 0 ≤ Z ω) : ∀ n ≤ pa.mp,
    ((sc.PO pa).E fun ω => Z ω * ∏ i ∈ univ.filter fun i : Fin pa.mp => (i : ℕ) < n,
      sc.Xslot st s c BadF c0 ε τ i ω) ≤ (sc.PO pa).E Z
  | 0, _ => by simp
  | n + 1, hn => by
      refine le_trans ?_ (martBad hi h0 h1 hε τ Z hZ Z0 n (by omega))
      have e : (univ.filter fun i : Fin pa.mp => (i : ℕ) < n + 1)
          = insert ⟨n, hn⟩ (univ.filter fun i : Fin pa.mp => (i : ℕ) < n) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      refine le_trans (le_of_eq ?_) (stepBadEvent (c := c) BadF hi h0 hε τ ⟨n, hn⟩ _ (fun ω ω' H => ?_) fun ω =>
        mul_nonneg (Z0 ω) (prod_nonneg fun i _ => (Xslot_pos BadF h0 h1 hε τ i ω).le))
      · congr 1; funext ω
        rw [e, prod_insert (by simp)]; ring
      · rw [hZ _ _ H.same]
        congr 1
        exact prod_congr rfl fun i hi' => (H.mono (Nat.succ_le_of_lt (mem_filter.1 hi').2)).weight_invariant BadF hi

lemma mixBad (hi : sc.Inv st s) (h0 : 0 ≤ c0) (h1 : c0 < 1) (hε : 0 < ε) (cd : (Om X Y M R0 R pa) → Fam X → ℝ)
    (n0 : ∀ ω τ, 0 ≤ cd ω τ) (s1 : ∀ ω, ∑ τ, cd ω τ ≤ 1)
    (ms : ∀ τ ω ω', sc.Same0 st s c τ ω ω' → cd ω' τ = cd ω τ) :
    ((sc.PO pa).E fun ω => cd ω (sc.ClT st s c ω) *
      ∏ i, sc.Xslot st s c BadF c0 ε (sc.ClT st s c ω) i ω) ≤ 1 := by
  calc _ ≤ (sc.PO pa).E fun ω => ∑ τ, cd ω τ * ∏ i, sc.Xslot st s c BadF c0 ε τ i ω :=
        Law.E_mono _ fun ω => single_le_sum (f := fun τ => cd ω τ * ∏ i, sc.Xslot st s c BadF c0 ε τ i ω)
          (fun τ _ => mul_nonneg (n0 ω τ) (prod_nonneg fun i _ => (Xslot_pos BadF h0 h1 hε τ i ω).le))
          (mem_univ _)
    _ ≤ ∑ τ, (sc.PO pa).E fun ω => cd ω τ := by
        rw [Law.E_sum]
        refine sum_le_sum fun τ _ => ?_
        have := martBad BadF hi h0 h1 hε τ (fun ω => cd ω τ) (ms τ) (fun ω => n0 ω τ) pa.mp le_rfl
        simpa using this
    _ ≤ 1 := by rw [← Law.E_sum]; exact Law.E_le _ s1
end Scheme
end PlainSigFloors
