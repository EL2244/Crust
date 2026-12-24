import StaggeredDefinitions
import LayeredFrontLabels

/-! Knowledge soundness for staggered rows, and Compress with the staggered pin. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts PinRoundKnowledge Fold Pt
open UniformProbability (Pr Pr_mono Pr_false)
section
variable {F ι R J K G M Ω X St H Z Qs : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  [Fintype J] [Field K] [Algebra F K] [Finite K] [AddCommGroup G] [Module F G]
  [AddCommGroup M] [Module F M] [Fintype Ω] [Fintype Z] [Fintype Qs]
  {B Cg : Z → Type} [∀ ζ, CommRing (B ζ)] [∀ ζ, Algebra F (B ζ)] [∀ ζ, Finite (B ζ)]
  {κ : ℕ} (P : Back F R J K G M Ω X St H Z Qs B Cg κ) (ξ : Ω → J → K) (φ : Ω → J → R → K)
  (sh : St → H → ∀ ζ, B ζ → (((J → K) × B ζ) × Unit →ₗ[F] F) → Fin κ → F)

theorem PinST.widen {Ω' : Type} [Fintype Ω'] {ξ : Ω' → J → K} {φ : Ω' → J → R → K} {x : ι → F} {v κ a D' σ0 t'}
    {e1 e2 e3 δ : ℚ} {f : Ω → Ω'} (hf : Function.Injective f) (hδ : Pr (fun c' => ¬ ∃ c, f c = c') ≤ δ)
    (h : PinST (fun ω => ξ (f ω)) (fun ω => φ (f ω)) x v κ a D' σ0 t' e1 e2 e3) :
    PinST ξ φ x v κ a D' σ0 t' (e1 + δ) e2 e3 := by
  obtain ⟨bad, a1, a2⟩ := h
  refine ⟨_, Pr_or ((Pr_inj hf bad).trans a1) hδ, fun ω n => ?_⟩
  obtain ⟨c, rfl⟩ := not_not.1 (not_or.1 n).2
  exact a2 c fun b => n (.inl ⟨c, rfl, b⟩)

variable (ι) in
/-- oracle → samples; y → γ1; z1; Π; h → ζ; y' → γ2; z2 → queries (mask, g, sh of P are not read) -/
noncomputable def Back.treeS (a : ℕ) (ε1 ε1' εζ ε2 εQ : ℚ)
    (cl : X → Prop → ((PG F R → Prop) → Prop) → Prop) : Pt Prop :=
  .round ε1 (X × (ι → F) × (ι → R → F) × (ι → Prop)) Ω inferInstance fun m ω =>
  .round ε1' (J → K) ((J → K) →ₗ[F] F) inferInstance fun y0 g =>
  .round 0 (Fin κ → F) Unit inferInstance fun z1 _ =>
  (P.mid m.1 ω y0).bind fun s =>
  .round εζ H Z inferInstance fun h ζ =>
  .round ε2 (B ζ) (((J → K) × B ζ) × Unit →ₗ[F] F) inferInstance fun y' c =>
  .round εQ (Fin κ → F) Qs inferInstance fun z q =>
  let W := Wk m.2.1 m.2.2.1 (ξ ω) (φ ω) y0 (P.θ ζ) (P.ψ s h ζ) y' (0 : _ →ₗ[F] Unit)
  let ok := fun i => m.2.2.2 i ∧
    Chk m.2.1 (fun s j => quo (ξ ω j) (φ ω j) (y0 j) (m.2.1 s) (m.2.2.1 s)) g z1 i ∧
    Chk m.2.1 W c (z + sh s h ζ y' c) i
  .ret (cl m.1 (P.ck1 m.1 s h ∧ P.ck2 s h ζ y' ∧ ∀ u ∈ P.pos q, ∃ i, m.2.1 i = u ∧ ok i)
    (Good m.2.1 m.2.2.1 κ a W ok))

theorem rbr_knowledge_stag {a D' σ0 t' : ℕ} {ε1 ε1' εζ ε2 εQ : ℚ} (Wit : X → PG F R → Prop) (alive : St → H → PG F R → Prop)
    (hpin : ∀ (x : ι → F) v, PinST ξ φ x v κ a D' σ0 t' ε1 ε1' ε2) (hθ : ∀ ζ, Gen F (P.θ ζ) D')
    (ht : ∀ ζ, finrank F (B ζ) ≤ t')
    (hmid : ∀ st ω y0 π, Red π → nrm κ π ≤ σ0 →
      Holds (fun s => ¬ Wit st π → ∀ h, P.ck1 st s h → alive s h π) (P.mid st ω y0))
    (h0 : 0 ≤ εζ) (hζ : ∀ s h π, Red π → nrm κ π ≤ σ0 → alive s h π →
      Pr (fun ζ => ∃ y', P.ck2 s h ζ y' ∧ Fit (P.θ ζ) (P.ψ s h ζ) y' π) ≤ εζ)
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => P.pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    Holds id (P.treeS ι ξ φ sh a ε1 ε1' εζ ε2 εQ fun st acc good => acc → good (Wit st)) := by
  classical
  choose bad hbad H using hpin
  refine .round (fun m => bad m.2.1 m.2.2.1) (fun m => hbad _ _) ?_
  rintro ⟨st, x, v, live⟩ ω hω
  choose bad' hb' H using H x v ω hω
  refine .round bad' hb' fun y0 g hg => .round (fun _ _ => False) (fun _ => (Pr_false (by simp)).le) fun z1 _ _ => ?_
  obtain ⟨π, hr, hn, hγ⟩ := H y0 g hg z1
  refine (hmid st ω y0 π hr hn).bind fun s hs => ?_
  refine .round (fun h ζ => alive s h π ∧ ∃ y', P.ck2 s h ζ y' ∧ Fit (P.θ ζ) (P.ψ s h ζ) y' π)
    (fun h => ?_) fun h ζ hz => ?_
  · by_cases e : alive s h π
    · exact (Pr_mono fun _ k => k.2).trans (hζ s h π hr hn e)
    · rw [Pr_false fun _ k => e k.1]; exact h0
  refine .round _ (fun y' => hγ _ (P.θ ζ) (P.ψ s h ζ) y' (hθ ζ) (ht ζ)) fun y' c hc => ?_
  set W := Wk x v (ξ ω) (φ ω) y0 (P.θ ζ) (P.ψ s h ζ) y' (0 : _ →ₗ[F] Unit)
  let ok := fun z i => live i ∧ Chk x (fun s j => quo (ξ ω j) (φ ω j) (y0 j) (x s) (v s)) g z1 i ∧
    Chk x W c (z + sh s h ζ y' c) i
  refine .round (fun z q => (¬ ∃ E, Tr x E ∧ E.card = a ∧ ∀ i ∈ E, ok z i) ∧
    P.pos q ⊆ (univ.filter (ok z)).image x) (fun z => ?_) fun z q hq => .ret ?_
  · by_cases e : ∃ E, Tr x E ∧ E.card = a ∧ ∀ i ∈ E, ok z i
    · rw [Pr_false fun _ k => k.1 e]; exact hQ0
    · exact (Pr_mono fun _ k => k.2).trans (hQ _ (by convert few e))
  rintro ⟨a1, a2, a3⟩
  refine ⟨by_contra fun e => hq ⟨e, fun u hu => ?_⟩, fun E e1 e2 e3 => ?_⟩
  · obtain ⟨i, rfl, hi⟩ := a3 u hu
    exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩
  · have k := not_not.1 fun k => hc ⟨_, E, e1, e2, fun i hi => (e3 i hi).2, k⟩
    exact ⟨π, hr, k.2, by_contra fun w => hz ⟨hs w h a1, y', a2, k.1⟩⟩

theorem rbr_knowledge_stag_complete {a : ℕ} {ε1 ε1' εζ ε2 εQ : ℚ} (hκ : 1 ≤ κ) (hξ : ∀ ω j, Gen F (ξ ω j) 2)
    (hθ : ∀ ζ, Gen F (P.θ ζ) 2) (x : ι → F) (hpos : ∀ q, ∀ u ∈ P.pos q, ∃ i, x i = u) (st0 : X)
    (f : R → F[X]) (hf : ∀ i, (f i).natDegree ≤ κ)
    (hmid : ∀ ω y0, Wins (fun s => ∃ h, P.ck1 st0 s h ∧
      ∀ ζ, P.ck2 s h ζ (∑ i, P.ψ s h ζ i * aeval (P.θ ζ) (f i))) (P.mid st0 ω y0)) :
    Wins id (P.treeS ι ξ φ sh a ε1 ε1' εζ ε2 εQ fun st acc _ => st = st0 ∧ acc) := by
  choose c1 hc1 using fun ω j => quo_poly hκ (ξ ω j) (hξ ω j) (φ ω j) f hf
  refine .round (st0, x, fun s i => (f i).eval (x s), fun _ => True) fun ω =>
    .round (fun j => ∑ i, φ ω j i * aeval (ξ ω j) (f i)) fun g =>
    .round (fun t => g fun j => c1 ω j t) fun _ => (hmid ω _).bind ?_
  rintro s ⟨h, h1, h2⟩
  refine .round h fun ζ => .round (∑ i, P.ψ s h ζ i * aeval (P.θ ζ) (f i)) fun c => ?_
  obtain ⟨c2, hc2⟩ := quo_poly hκ _ (hθ ζ) (P.ψ s h ζ) f hf
  refine .round ((fun t => c ((fun j => c1 ω j t, c2 t), 0)) -
    sh s h ζ (∑ i, P.ψ s h ζ i * aeval (P.θ ζ) (f i)) c) fun q => .ret ⟨rfl, h1, h2 ζ, fun u hu => ?_⟩
  obtain ⟨i, hi⟩ := hpos q u hu
  refine ⟨i, hi, trivial, ?_, ?_⟩
  · simp only [Chk, hc1, ← map_smul, ← map_sum]
    congr 1; ext; simp
  rw [sub_add_cancel]
  simp only [Chk, Wk, hc1, hc2, ← map_smul, ← map_sum]
  congr 1
  ext
  · simp [Prod.fst_sum]
  · simp [Prod.fst_sum, Prod.snd_sum]
end

lemma rt_rank {F K : Type} [Field F] [Field K] [Algebra F K] {T : F[X]} {b : ℕ} (hT : Blk T b) (ζ : K) :
    finrank F (Rt T ζ) ≤ finrank F K * b := by
  rw [← Module.finrank_mul_finrank F K, (AdjoinRoot.powerBasis' (hT.mon' ζ)).finrank]
  refine Nat.mul_le_mul_left _ ?_
  simp [hT.deg]

section
variable {F0 F ι R J K K0 Kp Ω X S0 Qs U : Type} [Field F0] [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
  [Fintype R] [Fintype J] [Field K] [Fintype K] [Algebra F0 K] [Field K0] [Algebra F K0] [Finite K0]
  [Field Kp] [Fintype Kp] [Algebra F Kp] [Algebra F0 Kp] [Fintype Ω] [Fintype Qs] [Fintype U] [DecidableEq U]
  {b : ℕ} (D : TD F0 F R J K K0 Kp Ω X S0 Qs U b) (κ : ℕ)
/-- staggered form -/
theorem TD.layered_front_stag_gen {a D' D1 σ0 t' : ℕ} {ε1 ε1' ε2 εQ : ℚ} (ξ : Ω → Unit → K0) (φ : Ω → Unit → R → K0)
    (Wit : X → (R × Fin b × J → U → F0) → Prop) (hz : ∀ j, Gen F (D.zt j) D1) (hσ : σ0 < D1)
    (hpin : ∀ (x : ι → F) v, PinST ξ φ x v κ a D' σ0 t' ε1 ε1' ε2) (ht : finrank F Kp * b ≤ t')
    (hZ : ∀ ζ ∈ D.Zs, Gen F ζ D')
    (front : ∀ st ω y W, Holds (fun s => ¬ Wit st W → D.ck st s →
      D.val s ≠ ∑ p, ∑ u, W p u • D.Wt s p u) (D.front st ω y))
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => D.pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    Holds id ((D.back 1 κ).treeS ι ξ φ (fun _ _ _ _ _ => 0) a ε1 ε1' (((max D.dh (D.dB + κ / b) + σ0 : ℕ) : ℚ) / D.Zs.card) ε2 εQ
      fun st acc good => acc → good fun π =>
        Wit st fun p u => D.e.repr (Om D.T D.Xc D.zt π p.1 p.2.1 p.2.2) u) := by
  refine rbr_knowledge_stag (D.back 1 κ) ξ φ (fun _ _ _ _ _ => 0) _ (fun s h π => h.natDegree ≤ D.dh ∧ Psi D.T D.Xc (h.map (algebraMap F Kp))
    (fun i c => (D.Bh s.2.1 i c).map (algebraMap F Kp)) π ≠ 0) hpin (fun ζ => gen_th _ (hZ _ ζ.2))
    (fun ζ => (rt_rank D.hT ζ.1).trans ht)
    (fun st ω y π r n => (front st ω y fun p u => D.e.repr (Om D.T D.Xc D.zt π p.1 p.2.1 p.2.2) u).bind
      fun s hs => ?_) (by positivity) (fun s h π r n al => ?_) hQ hQ0
  · set w : R × Fin b × J → Kp := fun p => Om D.T D.Xc D.zt π p.1 p.2.1 p.2.2 with hw
    by_cases k : D.val s = ∑ p, ∑ u, D.e.repr (w p) u • D.Wt s p u
    · exact .round (fun _ _ => False) (fun _ => by rw [Pr_false (by simp)]; positivity) fun _ _ _ =>
        (desc_triv _ _ _).bind fun _ _ => .ret fun a _ c => absurd k (hs a c.1)
    refine .round (fun _ Θ => ∀ a ∈ Submodule.span F0 {D.val s - ∑ p, ∑ u, D.e.repr (w p) u • D.Wt s p u},
      Θ a = 0) (fun _ => (Pr_kill _ (finrank_span_singleton (sub_ne_zero.2 k)).ge).trans (by simp))
      fun _ Θ n' => (desc_sound D.fr w _ _ _ D.steps (fun o c => funext fun _ => ite_eq_right (by omega))
        fun e => n' fun a ha => ?_).bind fun o ho => .ret fun _ h c => ⟨c.2.1, fun z => ho ?_⟩
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [map_smul, map_sub, show Θ (D.val s) = _ from e, sum_comm, map_sum, ← sum_sub_distrib, sum_eq_zero,
        smul_zero]
      intro p _
      dsimp only
      rw [sum_congr rfl fun o c => by rw [ite_eq_left (mem_range.1 c)], sub_eq_zero]
      simp only [map_sum, map_smul, Algebra.smul_def (A := Kp), bit_eq D.e D.es D.dual, D.hfr, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · have := claim_of_psi_F (gen_pi hz) r.1.ne_zero (n.trans_lt hσ) z
      refine c.2.2.symm.trans ?_
      simp only [← aeval_pi', this, TD.Bh, D.hl, Finset.sum_apply, Pi.mul_apply, Fintype.sum_prod_type, hw]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
  · have := fold_round D.hT D.hX r.1.ne_zero _ _ D.Zs (fun ζ i => ∑ c, aeval ζ (D.Bh s.2.1 i c) •
      aeval (th D.T ζ) (D.Xs c)) (fun ζ _ i c => by rw [eval_map_algebraMap]; exact D.hS.psi ζ _ c) al.2
      (psi_deg D.hT D.hX r.1.ne_zero n (natDegree_map_le.trans al.1) fun i c => natDegree_map_le.trans (D.hB _))
    simp only [eval_map_algebraMap] at this
    exact this
end

namespace BuiltInstances
open MaskedFront
variable {F Kp J K K0 W Wr Tm R Ω X Qs U ι : Type} [Field F] [Field Kp] [Fintype Kp] [Algebra F Kp] [Fintype J]
  [Algebra Z2 Kp] [Field K] [Fintype K] [Algebra Z2 K] [AddCommGroup W] [Module K W]
  [Fintype U] [DecidableEq U] [DecidableEq J] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Field K0]
  [Algebra F K0] [Finite K0] [Fintype Ω] [Fintype Qs] {b D l : ℕ} (S : TS F Kp J U b D)
  (fr : X → Pt (St K W Wr Tm l)) (cst : X → Cube l → W) (emb : R × Fin b × J → U → Cube l → W)
  (pos : Qs → Finset F)
variable (ι) in
noncomputable def TS.treeS (ξ : Ω → Unit → K0) (φ : Ω → Unit → R → K0) (Rel : X → (R × Fin b × J → U → Z2) → Prop)
    (a σ0 : ℕ) (ε1 ε1' ε2 εQ : ℚ) : Pt Prop :=
  ((S.td K0 Ω fr cst emb pos).back 1 (b * (D * Fintype.card J) - 1)).treeS ι ξ φ (fun _ _ _ _ _ => 0) a ε1 ε1'
    (((2 * (D * Fintype.card J - 1) + σ0 : ℕ) : ℚ) / (Xi F Kp D).card) ε2 εQ fun st acc good => acc → good fun π =>
      Rel st fun p u => S.e.repr (Om S.T S.Xc S.zt π p.1 p.2.1 p.2.2) u
variable {ξ : Ω → Unit → K0} {φ : Ω → Unit → R → K0} {a σ0 : ℕ} {ε1 ε1' ε2 εQ : ℚ} (hσ : σ0 < D)
  (hpin : ∀ (x : ι → F) v, PinST ξ φ x v (b * (D * Fintype.card J) - 1) a D σ0 (D * b) ε1 ε1' ε2)
  (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ)
include hσ hpin hQ hQ0
theorem TS.soundS {Rel : X → (R × Fin b × J → U → Z2) → Prop}
    (H : ∀ st B, Holds (fun s => ¬ Rel st B → s.ok → s.v ≠ ∑ c, ten eqw s.τ c *
      s.U c (cst st c + ∑ p, ∑ u, algebraMap Z2 K (B p u) • emb p u c)) (fr st)) :
    Holds id (S.treeS ι fr cst emb pos ξ φ Rel a σ0 ε1 ε1' ε2 εQ) := by
  have := (S.td K0 Ω fr cst emb pos).layered_front_stag_gen _ ξ φ Rel (fun j => gen_of_minpoly (S.hz j)) hσ hpin (by rw [S.hK])
    (fun ζ h => gen_of_minpoly (mem_filter.1 h).2) (fun st _ _ B => (H st B).bind fun s h =>
      .ret fun n c z => h n c ?_) hQ hQ0
  · rw [max_eq_left] at this
    · exact this
    show _ - 1 + _ ≤ 2 * (D * Fintype.card J - 1)
    have : (b * (D * Fintype.card J) - 1) / b ≤ D * Fintype.card J - 1 := by
      rcases Nat.eq_zero_or_pos (D * Fintype.card J) with e | e
      · simp [e]
      · have := S.hT.pos
        exact Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul (Nat.sub_lt (by positivity) one_pos))
    show D * Fintype.card J - 1 + _ ≤ _
    omega
  · have z : s.v - ∑ c, ten eqw s.τ c * s.U c (cst st c) =
      ∑ p, ∑ u, B p u • ∑ c, ten eqw s.τ c * s.U c (emb p u c) := z
    rw [sub_eq_iff_eq_add'.1 z]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, Algebra.smul_def (R := Z2)]
    congr 1
    symm
    iterate 2 rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    exact sum_congr rfl fun _ _ => by ring

variable {G I V : Type} [Fintype G] [DecidableEq G] [Fintype Wr] [DecidableEq Wr] [Fintype Tm] [DecidableEq Tm]
  [Fintype I] [DecidableEq R] [Fintype V] [DecidableEq V] {N : ℕ} {C : X → Circ K G Wr Tm I l N}
  (cell : Cube l → G → Option ((R × Fin b × J) × U))
/-- Compress, staggered pin -/
theorem layered_front_stag : Holds id (S.treeS ι (fun st => front (C st).p (C st).top (C st).lay (N + 1))
    (fun st c => upb K ((C st).c0 c)) (embT K cell) pos ξ φ (fun st B => (C st).Rel (rowT (C st).c0 cell B))
    a σ0 ε1 ε1' ε2 εQ) :=
  S.soundS _ _ _ _ hσ hpin hQ hQ0 fun st B => by
    simpa only [rowT_eq] using (C st).front_ok (rowT (C st).c0 cell B)
end BuiltInstances
end SampledLists
#print axioms SampledLists.rbr_knowledge_stag
#print axioms SampledLists.rbr_knowledge_stag_complete
#print axioms SampledLists.TD.layered_front_stag_gen
#print axioms SampledLists.BuiltInstances.layered_front_stag
