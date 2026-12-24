import TerminalRounds
import RefusalAwareCompleteness

/-! Back end after any front (ring descent of any arity, masks, tails). -/
open Polynomial Finset Module
namespace SampledLists.TerminalLayers
open Pt BuiltInstances PinProtocolCounts PinRoundKnowledge Fold
open UniformProbability (Pr Pr_mono Pr_false)

/-- a basis over F2, its trace dual, squaring, descent steps -/
structure FB (K U : Type) [Field K] [Algebra Z2 K] [DecidableEq U] where
  e : Basis U Z2 K
  es : U → K
  dual : ∀ c c', Algebra.trace Z2 K (es c * e c') = if c = c' then 1 else 0
  fr : RingAut K
  hfr : ∀ o a, (fr ^ o) a = a ^ Nat.card Z2 ^ o
  hs : List (ℕ × ℕ)
  steps : Steps 1 (finrank Z2 K) hs
section
variable {K U P : Type} [Field K] [Fintype K] [Algebra Z2 K] [Fintype U] [DecidableEq U] [Fintype P] (B : FB K U)
noncomputable def FB.mk' (e : Basis U Z2 K) (hs) (h : Steps 1 (finrank Z2 K) hs) : FB K U :=
  have := ch2 K
  have : Module.Finite Z2 K := Module.Finite.of_finite
  ⟨e, (Algebra.traceForm Z2 K).dualBasis (traceForm_nondegenerate _ _) e, fun c c' => by
    rw [← Algebra.traceForm_apply, LinearMap.BilinForm.apply_dualBasis_left]; simp [eq_comm],
   frobeniusEquiv K 2, fun o a => by simpa using frob_pow 2 o a, hs, h⟩
noncomputable def FB.bit (a : K) (u : U) : K := algebraMap Z2 K (B.e.repr a u)
noncomputable def FB.ph (co : ℕ → K) (a : K) : K := ∑ n ∈ range (finrank Z2 K), co n * (B.fr⁻¹ ^ n) a
lemma FB.ph_lin {I : Type} [Fintype I] (co) (a : I → K) (b : I → Z2) :
    B.ph co (∑ i, a i * algebraMap Z2 K (b i)) = ∑ i, B.ph co (a i) * algebraMap Z2 K (b i) := by
  have : ∀ (g : RingAut K) (c : Z2), g (algebraMap Z2 K c) = algebraMap Z2 K c := fun g c => by
    obtain rfl | rfl : c = 0 ∨ c = 1 := by revert c; decide
    all_goals simp
  simp only [FB.ph, map_sum, map_mul, this, mul_sum, sum_mul, mul_assoc]
  exact sum_comm
/-- the mask term del = Σ Gx fr^n(Om), and the symbol weights after the descent -/
noncomputable def FB.del (Gx : ℕ → P → K) (Om : P → K) : K := ∑ n ∈ range (finrank Z2 K), ∑ p, Gx n p * (B.fr ^ n) (Om p)
noncomputable def FB.sw (Gx : ℕ → P → K) (Wt : P → U → K) (co : ℕ → K) (p : P) : K :=
  ∑ u, B.es u * B.ph co (Wt p u) + ∑ n ∈ range (finrank Z2 K), co n * (B.fr⁻¹ ^ n) (Gx n p)
theorem FB.ring (Gx) (Wt : P → U → K) (Om : P → K) (v ρ : K) : Rd1 (desc B.fr B.hs v)
    (v = ∑ p, ∑ u, B.bit (Om p) u * Wt p u + B.del Gx Om + ρ) fun o => o.2 = ∑ p, B.sw Gx Wt o.1 p * Om p + ρ := by
  have := desc_rd B.fr ρ B.hs _ v (fun n => if n < finrank Z2 K then
    ∑ p, (∑ u, Wt p u * (B.fr ^ n) (B.es u) + Gx n p) * (B.fr ^ n) (Om p) else 0) B.steps fun o c => ite_eq_right (by omega)
  convert this using 4 with o
  · rw [sum_congr (s₁ := range _) (f := fun o => ite _ _ _) rfl fun o c => ite_eq_left (mem_range.1 c)]
    simp only [FB.bit, FB.del, bit_eq B.e B.es B.dual, B.hfr, add_mul, sum_add_distrib, sum_mul]
    congr 1
    symm
    iterate 2 rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    exact sum_congr rfl fun _ _ => by ring
  · rw [sum_congr (s₁ := range _) rfl fun n c => by rw [ite_eq_left (mem_range.1 c)]]
    simp only [FB.sw, FB.ph, map_sum, map_mul, map_add, inv_pow_pow, add_mul, mul_add, sum_add_distrib, sum_mul, mul_sum]
    congr 1 <;> symm
    · iterate 2 rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
      exact sum_congr rfl fun _ _ => by ring
    · rw [sum_comm]; simp only [mul_assoc]
lemma Pr_map {K' : Type} [Field K'] [Fintype K'] [Algebra Z2 K'] {e : K'} (he : e ≠ 0) (d : K) :
    Pr (fun T : K' →ₗ[Z2] K => T e = d) ≤ 1 / (Fintype.card K : ℚ) := by
  by_cases h : ∃ T : K' →ₗ[Z2] K, T e = d
  · obtain ⟨T0, rfl⟩ := h
    rw [← Pr_equiv (Equiv.addRight T0)]
    refine (Pr_mono fun T k a ha => ?_).trans ((Pr_kill _ (finrank_span_singleton he).ge).trans (by simp))
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rw [map_smul, show T e = 0 by simpa using k, smul_zero]
  · rw [Pr_false fun T k => h ⟨T, k⟩]; positivity
end

/-- end of a front: (not refused, symbol weights, value) -/
abbrev Out (P K : Type) := Prop × (P → K) × K
def Out.no {P K : Type} [Fintype P] [Field K] (Om : P → K) (s : Out P K) : Prop := s.1 → s.2.2 ≠ ∑ p, s.2.1 p * Om p
def Out.yes {P K : Type} [Fintype P] [Field K] (Om : P → K) (s : Out P K) : Prop := s.1 → s.2.2 = ∑ p, s.2.1 p * Om p

section Back
variable {F Kp J K0 R Ω X Qs U ι : Type} [Field F] [Field Kp] [Fintype Kp] [Algebra F Kp] [Fintype J] [Algebra Z2 Kp]
  [Fintype U] [DecidableEq U] [DecidableEq J] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Field K0]
  [Algebra F K0] [Finite K0] [Fintype Ω] [Fintype Qs] {b D : ℕ} (S : TS F Kp J U b D) (zk : ℕ) (pos : Qs → Finset F)
  (mid : X → Pt (Out (R × Fin b × J) Kp)) (η κ : ℕ)
variable (K0 Ω X R) in
/-- TS.td with h longer by zk -/
noncomputable def td := { S.td K0 Ω (K := Kp) (W := Kp) (Wr := Unit) (Tm := Unit) (l := 0) (R := R) (fun _ : X => ret ⟨0, 0, 0, 0, 0, True⟩) 0 0 pos with
  dh := 2 * (D * Fintype.card J - 1) + zk }
instance (ζ : Kp) : Finite (Rt S.T ζ) := rt_finite S.hT ζ
variable (K0 Ω) in
noncomputable def back : Back F R Unit K0 (Fin η → F) Unit Ω X (Out (R × Fin b × J) Kp) F[X] (Xi F Kp D) Qs (fun ζ => Rt S.T ζ.1)
    (fun ζ => ((Unit → K0) × Rt S.T ζ.1) × Unit →ₗ[F] (Fin η → F)) κ := { (td K0 R Ω X S zk pos).back η κ with mid := fun st _ _ => mid st }
variable {mid} {ξ : Ω → Unit → K0} {φ : Ω → Unit → R → K0} {a σ0 : ℕ} {e1 e2 e3 εQ : ℚ}
/-- strict and staggered pins after any front -/
theorem back_sound {Wit : X → (R × Fin b × J → Kp) → Prop} (hσ : σ0 < D) (hκ : κ / b ≤ D * Fintype.card J - 1 + zk)
    (H : ∀ st Om, Holds (fun s => ¬ Wit st Om → s.no Om) (mid st))
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    let εζ := ((2 * (D * Fintype.card J - 1) + zk + σ0 : ℕ) : ℚ) / (Xi F Kp D).card
    let cl := fun st (acc : Prop) (good : (PG F R → Prop) → Prop) => acc → good fun π => Wit st fun p => Om S.T S.Xc S.zt π p.1 p.2.1 p.2.2
    ((∀ (x : ι → F) v, SampledLists.PinOK (Fin η → F) ξ φ x v κ a D σ0 e1 e2) →
      Holds id ((back K0 Ω S zk pos mid η κ).tree ι ξ φ a e1 εζ e2 εQ cl)) ∧
    ((∀ (x : ι → F) v, PinST ξ φ x v κ a D σ0 (D * b) e1 e2 e3) →
      Holds id ((back K0 Ω S zk pos mid 1 κ).treeS ι ξ φ (fun _ _ _ _ _ => 0) a e1 e2 εζ e3 εQ cl)) := by
  intro εζ cl
  set E := td K0 R Ω X S zk pos
  let al := fun (s : Out (R × Fin b × J) Kp) (h : F[X]) (π : PG F R) => h.natDegree ≤ E.dh ∧ Psi E.T E.Xc (h.map (algebraMap F Kp))
    (fun i c => (E.Bh s.2.1 i c).map (algebraMap F Kp)) π ≠ 0
  have hθ : ∀ ζ : E.Zs, Gen F (th E.T ζ.1) D := fun ζ => gen_th _ (gen_of_minpoly (mem_filter.1 ζ.2).2)
  have h1 : ∀ st π, PinProtocolCounts.Red π → nrm κ π ≤ σ0 → Holds (fun s => (¬ Wit st fun p => Om S.T S.Xc S.zt π p.1 p.2.1 p.2.2) → ∀ h : F[X],
      s.1 ∧ h.natDegree ≤ E.dh ∧ ∑ j, aeval (E.zt j) h = s.2.2 → al s h π) (mid st) := fun st π r n =>
    (H st _).mono fun s ho w h c => ⟨c.2.1, fun z => ho w c.1 (by
      have := claim_of_psi_F (gen_pi fun j => gen_of_minpoly (S.hz j)) r.1.ne_zero (n.trans_lt hσ) z
      refine c.2.2.symm.trans ?_
      have hl : ∀ B, aeval S.zt (E.lift B) = B := E.hl
      simp only [show E.zt = S.zt from rfl, ← aeval_pi', this, TD.Bh, hl, Finset.sum_apply, Pi.mul_apply, Fintype.sum_prod_type]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm)⟩
  have h2 : ∀ s h π, PinProtocolCounts.Red π → nrm κ π ≤ σ0 → al s h π → Pr (fun ζ : E.Zs => ∃ y', Fold.co E.hT ζ.1 (b - 1) y' = aeval ζ.1 h ∧
      Fit (th E.T ζ.1) (fun i => ∑ c, aeval ζ.1 (E.Bh s.2.1 i c) • aeval (th E.T ζ.1) (E.Xs c)) y' π) ≤ εζ := fun s h π r n al => by
    have := fold_round E.hT E.hX r.1.ne_zero _ _ E.Zs (fun ζ i => ∑ c, aeval ζ (E.Bh s.2.1 i c) •
      aeval (th E.T ζ) (E.Xs c)) (fun ζ _ i c => by rw [eval_map_algebraMap]; exact E.hS.psi ζ _ c) al.2
      (psi_deg E.hT E.hX r.1.ne_zero n (natDegree_map_le.trans al.1) fun i c => natDegree_map_le.trans (E.hB _))
    simp only [eval_map_algebraMap] at this
    rwa [max_eq_left (a := E.dh) (b := E.dB + κ / b) (show D * Fintype.card J - 1 + κ / b ≤ 2 * (D * Fintype.card J - 1) + zk by omega)] at this
  exact ⟨fun hp => rbr_knowledge_form (back K0 Ω S zk pos mid η κ) ξ φ _ al hp hθ (fun st _ _ => h1 st) (by positivity) h2 hQ hQ0,
    fun hp => rbr_knowledge_stag (back K0 Ω S zk pos mid 1 κ) ξ φ _ _ al hp hθ (fun ζ => (rt_rank E.hT ζ.1).trans (by rw [S.hK])) (fun st _ _ => h1 st) (by positivity) h2 hQ hQ0⟩
theorem back_complete {e4 e5 sh} (hκ : 1 ≤ κ) (hD : 2 ≤ D) (hξ : ∀ ω j, Gen F (ξ ω j) 2) (x : ι → F)
    (hpos : ∀ q, ∀ u ∈ pos q, ∃ i, x i = u) (st0 : X) (f : R → Fin b → F[X])
    (hf : ∀ i, (asmX S.T S.Xc (f i)).natDegree ≤ κ) (hd : ∀ i c, (f i c).natDegree ≤ D * Fintype.card J - 1 + zk)
    (H : Wins (Out.yes fun p => aeval (S.zt p.2.2) (f p.1 p.2.1)) (mid st0)) :
    Wins id ((back K0 Ω S zk pos mid η κ).treeR ι ξ φ (·.1) a e1 e2 e3 e4 fun st good acc _ => good → st = st0 ∧ acc) ∧
    Wins id ((back K0 Ω S zk pos mid η κ).treeSR ι ξ φ sh (·.1) a e1 e2 e3 e4 e5 fun st good acc _ => good → st = st0 ∧ acc) := by
  set E := td K0 R Ω X S zk pos
  refine treeR_complete (back K0 Ω S zk pos mid η κ) ξ φ sh hκ hξ
    (fun ζ => gen_th _ (gen_of_minpoly (hD.trans (mem_filter.1 ζ.2).2))) x hpos st0 _ hf rfl fun ω y => H.mono fun o ho =>
      ⟨∑ i, ∑ c, E.Bh o.2.1 i c * f i c, fun k => ⟨k, natDegree_sum_le_of_forall_le _ _ fun i _ =>
        natDegree_sum_le_of_forall_le _ _ fun c _ => natDegree_mul_le.trans ((add_le_add (E.hB _) (hd i c)).trans
          (show D * Fintype.card J - 1 + _ ≤ 2 * (D * Fintype.card J - 1) + zk by omega)), ?_⟩, fun ζ => ?_⟩
  · refine Eq.trans ?_ (ho k).symm
    change ∑ j, aeval (E.zt j) _ = _
    simp only [map_sum, map_mul, TD.Bh, ← aeval_pi' E.zt (E.lift _), E.hl, Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  · have := fold_completeX E.hT ζ.1 f (fun i c => (E.Bh o.2.1 i c).map (algebraMap F Kp))
      (ψ := fun i => ∑ c, aeval ζ.1 (E.Bh o.2.1 i c) • aeval (th E.T ζ.1) (E.Xs c))
      fun i c => by rw [eval_map_algebraMap]; exact E.hS.psi ζ.1 _ c
    refine this.trans ?_
    simp [eval_finsetSum, eval_map_algebraMap]
theorem back_lab {L e4 e5 sh cl} (H : ∀ st, LabS L (mid st)) (h : ∀ ε ∈ [0, e1, e2, e3, e4], ε ∈ L) :
    LabS L ((back K0 Ω S zk pos mid η κ).tree ι ξ φ a e1 e2 e3 e4 cl) ∧
    (e5 ∈ L → LabS L ((back K0 Ω S zk pos mid η κ).treeS ι ξ φ sh a e1 e5 e2 e3 e4 cl)) := by
  simp only [List.forall_mem_cons] at h
  obtain ⟨z, a, b, c, d, -⟩ := h
  exact ⟨.round a fun _ _ => .round z fun _ _ => (H _).bind fun _ => .round b fun _ _ => .round c fun _ _ => .round d fun _ _ => .ret,
    fun e => .round a fun _ _ => .round e fun _ _ => .round z fun _ _ => (H _).bind fun _ =>
      .round b fun _ _ => .round c fun _ _ => .round d fun _ _ => .ret⟩
end Back

end SampledLists.TerminalLayers
#print axioms SampledLists.TerminalLayers.FB.ring
#print axioms SampledLists.TerminalLayers.back_sound
#print axioms SampledLists.TerminalLayers.back_complete
