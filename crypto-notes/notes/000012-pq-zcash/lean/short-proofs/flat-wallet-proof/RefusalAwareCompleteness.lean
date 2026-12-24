import ClosedProofsGrinding
import StaggeredTrees

/-! Completeness of the same trees as the soundness theorems, on coins that V does not refuse: the leaf also reads
the flag 'not refused' (treeR_eq, xtreeR_eq: forgetting the flag gives the tree back). -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts PinRoundKnowledge Fold Pt
section
variable {F ι R J K G M Ω X St H Z Qs : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  [Fintype J] [Field K] [Algebra F K] [Finite K] [AddCommGroup G] [Module F G]
  [AddCommGroup M] [Module F M] [Fintype Ω] [Fintype Z] [Fintype Qs]
  {B Cg : Z → Type} [∀ ζ, CommRing (B ζ)] [∀ ζ, Algebra F (B ζ)] [∀ ζ, Finite (B ζ)] [∀ ζ, Fintype (Cg ζ)] [Finite G] [Finite M]
  {κ : ℕ} (P : Back F R J K G M Ω X St H Z Qs B Cg κ) (ξ : Ω → J → K) (φ : Ω → J → R → K)
  (sh : St → H → ∀ ζ, B ζ → (((J → K) × B ζ) × Unit →ₗ[F] F) → Fin κ → F)

variable (ι) in
noncomputable def Back.treeR (rs : St → Prop) (a : ℕ) (εp εζ εg εQ : ℚ)
    (cl : X → Prop → Prop → ((PG F R → Prop) → Prop) → Prop) : Pt Prop :=
  .round εp (X × (ι → F) × (ι → R → F) × (ι → Prop)) Ω inferInstance fun m ω =>
  .round 0 (J → K) Unit inferInstance fun y0 _ =>
  (P.mid m.1 ω y0).bind fun s =>
  .round εζ H Z inferInstance fun h ζ =>
  .round εg (B ζ) (Cg ζ) inferInstance fun y' c =>
  .round εQ (Fin κ → G) Qs inferInstance fun z q =>
  let W := Wk m.2.1 m.2.2.1 (ξ ω) (φ ω) y0 (P.θ ζ) (P.ψ s h ζ) y' P.mask
  let ok := fun i => m.2.2.2 i ∧ Chk m.2.1 W (P.g ζ c) (z + P.sh s h ζ y' c) i
  .ret (cl m.1 (rs s) (P.ck1 m.1 s h ∧ P.ck2 s h ζ y' ∧ ∀ u ∈ P.pos q, ∃ i, m.2.1 i = u ∧ ok i)
    (Good m.2.1 m.2.2.1 κ a W ok))

variable (ι) in
noncomputable def Back.treeSR (rs : St → Prop) (a : ℕ) (ε1 ε1' εζ ε2 εQ : ℚ)
    (cl : X → Prop → Prop → ((PG F R → Prop) → Prop) → Prop) : Pt Prop :=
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
  .ret (cl m.1 (rs s) (P.ck1 m.1 s h ∧ P.ck2 s h ζ y' ∧ ∀ u ∈ P.pos q, ∃ i, m.2.1 i = u ∧ ok i)
    (Good m.2.1 m.2.2.1 κ a W ok))

theorem treeR_eq (rs a e1 e2 e3 e4 e5 cl) :
    P.treeR ι ξ φ rs a e1 e2 e3 e4 (fun st _ => cl st) = P.tree ι ξ φ a e1 e2 e3 e4 cl ∧
    P.treeSR ι ξ φ sh rs a e1 e2 e3 e4 e5 (fun st _ => cl st) = P.treeS ι ξ φ sh a e1 e2 e3 e4 e5 cl := ⟨rfl, rfl⟩
theorem treeR_complete {rs a} {e1 e2 e3 e4 e5 : ℚ} (hκ : 1 ≤ κ) (hξ : ∀ ω j, Gen F (ξ ω j) 2)
    (hθ : ∀ ζ, Gen F (P.θ ζ) 2) (x : ι → F) (hpos : ∀ q, ∀ u ∈ P.pos q, ∃ i, x i = u) (st0 : X)
    (f : R → F[X]) (hf : ∀ i, (f i).natDegree ≤ κ) (hm : P.mask (fun i => (f i).coeff κ) = 0)
    (hmid : ∀ ω y0, Wins (fun s => ∃ h, (rs s → P.ck1 st0 s h) ∧
      ∀ ζ, P.ck2 s h ζ (∑ i, P.ψ s h ζ i * aeval (P.θ ζ) (f i))) (P.mid st0 ω y0)) :
    Wins id (P.treeR ι ξ φ rs a e1 e2 e3 e4 fun st good acc _ => good → st = st0 ∧ acc) ∧
    Wins id (P.treeSR ι ξ φ sh rs a e1 e2 e3 e4 e5 fun st good acc _ => good → st = st0 ∧ acc) :=
  ⟨Sim.wins (.round fun _ _ => .round fun _ _ => Sim.bind _ fun _ => .round fun _ _ => .round fun _ _ =>
      .round fun _ _ => .ret fun k g => ⟨k.1, k.2.1 g, k.2.2⟩)
    (rbr_knowledge_complete (a := a) { P with ck1 := fun st s h => rs s → P.ck1 st s h } ξ φ hκ hξ hθ x hpos st0 f hf hm hmid),
   Sim.wins (.round fun _ _ => .round fun _ _ => .round fun _ _ => Sim.bind _ fun _ => .round fun _ _ =>
      .round fun _ _ => .round fun _ _ => .ret fun k g => ⟨k.1, k.2.1 g, k.2.2⟩)
    (rbr_knowledge_stag_complete (a := a) { P with ck1 := fun st s h => rs s → P.ck1 st s h } ξ φ sh hκ hξ hθ x hpos st0 f hf hmid)⟩
end
section Transcript
variable {F0 F ι R J K K0 Kp Ω X S0 Qs U : Type} [Field F0] [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
  [Fintype R] [Fintype J] [Field K] [Fintype K] [Algebra F0 K] [Field K0] [Algebra F K0] [Finite K0]
  [Field Kp] [Fintype Kp] [Algebra F Kp] [Algebra F0 Kp] [Fintype Ω] [Fintype Qs] [Fintype U] [DecidableEq U]
  {b : ℕ} (D : TD F0 F R J K K0 Kp Ω X S0 Qs U b) (η κ : ℕ)
theorem TD.complete_refusing {a : ℕ} {e1 e2 e3 e4 e5 : ℚ} {sh} (ξ : Ω → Unit → K0) (φ : Ω → Unit → R → K0) (hκ : 1 ≤ κ)
    (hξ : ∀ ω j, Gen F (ξ ω j) 2) (hZ : ∀ ζ ∈ D.Zs, Gen F ζ 2) (x : ι → F)
    (hpos : ∀ q, ∀ u ∈ D.pos q, ∃ i, x i = u) (st0 : X) (f : R → Fin b → F[X])
    (hf : ∀ i, (asmX D.T D.Xc (f i)).natDegree ≤ κ) (hd : ∀ i c, D.dB + (f i c).natDegree ≤ D.dh)
    (front : ∀ ω y, Wins (fun s => D.ck st0 s → D.val s =
      ∑ p, ∑ u, D.e.repr (aeval (D.zt p.2.2) (f p.1 p.2.1)) u • D.Wt s p u) (D.front st0 ω y)) :
    Wins id ((D.back η κ).treeR ι ξ φ (·.1) a e1 e2 e3 e4 fun st good acc _ => good → st = st0 ∧ acc) ∧
    Wins id ((D.back η κ).treeSR ι ξ φ sh (·.1) a e1 e2 e3 e4 e5 fun st good acc _ => good → st = st0 ∧ acc) := by
  refine treeR_complete (D.back η κ) ξ φ sh hκ hξ (fun ζ => gen_th _ (hZ _ ζ.2)) x hpos st0 _ hf rfl fun ω y =>
    (front ω y).bind fun s hs => .round () fun Θ => Wins.bind (P := fun o => D.ck st0 s →
      o.2 = ∑ p : R × Fin b × J, o.1 0 p * aeval (D.zt p.2.2) (f p.1 p.2.1) + 0) ?_ fun o ho => .ret
      ⟨∑ i, ∑ c, D.Bh (o.1 0) i c * f i c, fun k => ⟨k, natDegree_sum_le_of_forall_le _ _ fun i _ =>
        natDegree_sum_le_of_forall_le _ _ fun c _ => natDegree_mul_le.trans
        ((add_le_add (D.hB _) le_rfl).trans (hd i c)), ?_⟩, fun ζ => ?_⟩
  · by_cases k : D.ck st0 s
    swap
    · exact (desc_triv' _ _ _).mono fun _ _ z => absurd z k
    refine ((desc_rd D.fr (fun p : R × Fin b × J => aeval (D.zt p.2.2) (f p.1 p.2.1)) 0 _ _ _ D.steps
      fun o c => funext fun _ => ite_eq_right (by omega)).2 ?_).mono fun _ e _ => e
    dsimp only
    rw [hs k, add_zero, sum_comm (s := range _), map_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_congr (s₁ := range _) rfl fun o c => by rw [ite_eq_left (mem_range.1 c)]]
    simp only [map_sum, map_smul, Algebra.smul_def (A := Kp), bit_eq D.e D.es D.dual, D.hfr, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · refine Eq.trans ?_ (ho k).symm
    simp only [map_sum, map_mul, TD.Bh, ← aeval_pi' D.zt (D.lift _), D.hl, add_zero, Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  · have := fold_completeX D.hT ζ.1 f (fun i c => (D.Bh (o.1 0) i c).map (algebraMap F Kp))
      (ψ := fun i => ∑ c, aeval ζ.1 (D.Bh (o.1 0) i c) • aeval (th D.T ζ.1) (D.Xs c))
      fun i c => by rw [eval_map_algebraMap]; exact D.hS.psi ζ.1 _ c
    refine this.trans ?_
    simp [eval_finsetSum, eval_map_algebraMap]
end Transcript

namespace BuiltInstances
open MaskedFront
section
variable {F Kp J K K0 W Wr Tm R Ω X Qs U ι : Type} [Field F] [Field Kp] [Fintype Kp] [Algebra F Kp] [Fintype J]
  [Algebra Z2 Kp] [Field K] [Fintype K] [Algebra Z2 K] [AddCommGroup W] [Module K W]
  [Fintype U] [DecidableEq U] [DecidableEq J] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Field K0]
  [Algebra F K0] [Finite K0] [Fintype Ω] [Fintype Qs] {b D l : ℕ} (S : TS F Kp J U b D)
  (fr : X → Pt (St K W Wr Tm l)) (cst : X → Cube l → W) (emb : R × Fin b × J → U → Cube l → W)
  (pos : Qs → Finset F)
variable {ξ : Ω → Unit → K0} {φ : Ω → Unit → R → K0} {η a : ℕ} {e1 e2 e3 e4 e5 : ℚ}
variable (ι ξ φ η a e1 e2 e3 e4 e5) in
/-- both trees of the back end (plain, staggered) accept st0 unless the front refused a coin -/
def TS.Cpl (st0 : X) : Prop :=
  let P := (S.td K0 Ω fr cst emb pos).back η (b * (D * Fintype.card J) - 1)
  Wins id (P.treeR ι ξ φ (·.1) a e1 e2 e3 e4 fun st good acc _ => good → st = st0 ∧ acc) ∧
  Wins id (P.treeSR ι ξ φ (fun _ _ _ _ _ => 0) (·.1) a e1 e2 e3 e4 e5 fun st good acc _ => good → st = st0 ∧ acc)
variable (hκ : 2 ≤ b * (D * Fintype.card J)) (hD : 2 ≤ D) (hξ : ∀ ω j, Gen F (ξ ω j) 2)
  (x : ι → F) (hpos : ∀ q, ∀ u ∈ pos q, ∃ i, x i = u) (st0 : X) (f : R → Fin b → F[X])
  (hd : ∀ i c, (f i c).natDegree ≤ D * Fintype.card J - 1)
include hκ hD hξ hpos hd
theorem TS.cpl (H : Wins (fun s => s.ok → s.v = ∑ c, ten eqw s.τ c * s.U c (cst st0 c + ∑ p, ∑ u,
      algebraMap Z2 K (S.e.repr (aeval (S.zt p.2.2) (f p.1 p.2.1)) u) • emb p u c)) (fr st0)) :
    S.Cpl ι fr cst emb pos ξ φ η a e1 e2 e3 e4 e5 st0 := by
  refine TD.complete_refusing _ η _ ξ φ (by omega) hξ (fun ζ h => by
    have := (mem_filter.1 h).2
    exact gen_of_minpoly (hD.trans this)) x hpos st0 f
    (fun i => ?_) (fun i c => ?_) fun ω y => H.bind fun s hs => .ret fun k => ?_
  · have := asmX_deg S.hT S.hX (hd i)
    rw [Nat.sub_add_cancel (Nat.pos_of_mul_pos_left (by omega : 0 < b * _))] at this
    exact Nat.le_sub_one_of_lt this
  · have := hd i c
    show D * Fintype.card J - 1 + _ ≤ 2 * (D * Fintype.card J - 1)
    omega
  show s.v - ∑ c, ten eqw s.τ c * s.U c (cst st0 c) = ∑ p : R × Fin b × J, ∑ u,
    S.e.repr (aeval (S.zt p.2.2) (f p.1 p.2.1)) u • ∑ c, ten eqw s.τ c * s.U c (emb p u c)
  rw [sub_eq_iff_eq_add', hs k]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, Algebra.smul_def (R := Z2)]
  congr 1
  iterate 2 rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
  exact sum_congr rfl fun _ _ => by ring
variable {G I V : Type} [Fintype G] [DecidableEq G] [Fintype Wr] [DecidableEq Wr] [Fintype Tm] [DecidableEq Tm]
  [Fintype I] [DecidableEq R] [Fintype V] [DecidableEq V] {N : ℕ} {C : X → Circ K G Wr Tm I l N}
  (cell : Cube l → G → Option ((R × Fin b × J) × U))
omit hκ hD hξ hpos hd in
theorem front_cpl (C : Circ K G Wr Tm I l N) (b : Cube l → G → Z2) (r : C.Rel b) : Wins (fun s => s.ok →
    s.v = ∑ c, ten eqw s.τ c * s.U c (upb K (b c))) (front C.p C.top C.lay (N + 1)) := by
  refine ((layered_front (x := fun i c => upb K (C.bw b i c)) (fun i _ => ⟨C.lay_true b i, by
    simp only [Circ.lay]; split_ifs <;> omega⟩) (by simp [Circ.lay]) (fun _ => C.sums b) (fun _ => C.vws b)
    C.sched).2 ⟨r.1, fun c j => ?_⟩).mono fun s ⟨V, e, h⟩ => by rw [e]; exact h
  show (∑ i, C.bX i • lft K (C.je j i)) (upb K _) = 0
  simp [LinearMap.sum_apply, lft_up, r.2 c j]
theorem layered_complete (hw : (C st0).Rel (rowT (C st0).c0 cell fun p u => S.e.repr (aeval (S.zt p.2.2) (f p.1 p.2.1)) u)) :
    S.Cpl ι (fun st => front (C st).p (C st).top (C st).lay (N + 1)) (fun st c => upb K ((C st).c0 c))
      (embT K cell) pos ξ φ η a e1 e2 e3 e4 e5 st0 :=
  S.cpl _ _ _ _ hκ hD hξ x hpos st0 f hd (by simpa only [rowT_eq] using front_cpl _ _ hw)
end
section
variable {F K R J Ω X Qs U ι : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] [Fintype R] [Fintype J]
  [DecidableEq J] [Fintype Ω] [Fintype Qs] [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι] {l m : ℕ}
theorem layered_complete_refusing {F0 W Wr Tm Im : Type} [Field F0] [Algebra F0 F] [Algebra F0 K] [IsScalarTower F0 F K]
    [AddCommGroup W] [Module K W] [Fintype Wr] [DecidableEq Wr] [Fintype Tm] [DecidableEq Tm] [Fintype Im]
    [DecidableEq Im] {b lf lr lc N η κ a : ℕ} {εp εζ εg εQ : ℚ}
    {D : KD F0 F R J K Im Ω X (MaskedFront.St K W Wr Tm l) Qs U b m lf lr lc} (Φ : MaskedFront.Fmt D N) {rq : Qs → Prop}
    (ck : ∀ st s, s.ok → D.P0.ck st s ())
    (h1 : 1 / (Fintype.card K : ℚ) ≤ D.ε1) (h2 : 2 / (Fintype.card K : ℚ) ≤ D.ε2)
    (hk : κ + 1 = b * (m + 1)) (hκ : 1 ≤ κ) (hξ : ∀ ω j, Gen F (D.P0.ξ ω j) 2)
    (hZ : ∀ ζ ∈ D.P0.Zs, Gen F ζ 2) (p : ι → F) (hpos : ∀ q, rq q → ∀ u ∈ D.P0.pos q, ∃ i, p i = u) (st0 : X) (x)
    (hm : ∀ i, (asmX D.P0.T D.P0.Xc (D.comp x (D.P0.im i))).coeff κ = 0) (hw : Φ.Rel st0 (D.bits x)) :
    Wins id (D.form.xtreeR ι η κ (fun s => s.1.ok) rq a εp εζ εg εQ fun st good acc _ => good → st = st0 ∧ acc) := by
  have hb := D.P0.hT.pos
  have fr : ∀ ω y, Wins (fun s => s.ok → D.val s = D.tv s (D.bits x)) (D.P0.mid st0 ω y) := fun ω y => by
    rw [Φ.mid]
    refine ((layered_front (Φ.lay st0 _) (Φ.top st0) (Φ.sums st0 _) (Φ.outs st0 _) (Φ.sched st0)).2 hw).bind ?_
    rintro s ⟨V, e, h⟩
    refine .ret fun c => ?_
    rw [Φ.vl]
    simp only [KD.tv, Φ.wt, e, h c]
    rw [sub_eq_iff_eq_add']
    simp only [Φ.row, map_add, map_sum, map_smul, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, sum_mul]
    congr 1
    iterate 4 rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    exact sum_congr rfl fun _ _ => by ring
  refine XP.xtreeR_complete (XP.const_ok _ κ (by nlinarith) D.u D.ta fun _ _ _ => rfl) hκ hξ
    (fun ζ h => gen_th _ (hZ ζ h)) p hpos st0 (D.comp x) (fun i => Nat.le_of_succ_le_succ
      ((asmX_deg D.P0.hT D.P0.hX (D.comp_deg x i)).trans hk.ge)) hm fun ω y =>
    (fr ω y).bind fun s hs => Wins.mono (P := fun o => o.1.ok → o.2.2.2.2 = ∑ j, D.At o j * D.hh o x j) ?_
      fun o a => ⟨D.hh o x, (D.hp_hh _ _).trans (by simp only [smul_eq_C_mul]; rfl), ?_, fun k => ⟨ck _ _ k, a k⟩⟩
  · by_cases k : s.ok
    · exact ((D.rest_rd h1 h2 s x).2 (hs k)).mono fun o a _ => a.2
    · exact (iter_triv' _ _ _).bind fun _ _ => (iter_triv' _ _ _).bind fun _ _ => (iter_triv' _ _ _).bind
        fun _ _ => .ret fun z => absurd z k
  · refine (congrArg natDegree (D.hp_hh _ _)).trans_le ?_
    exact natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_sum_le_of_forall_le _ _ fun c _ =>
      (natDegree_smul_le _ _).trans (natDegree_map_le.trans (D.comp_deg x i c))
end
variable {F K G Wr Tm I X U ι J Ω : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra Z2 K]
  [Fintype G] [DecidableEq G] [Fintype Wr] [DecidableEq Wr] [Fintype Tm] [DecidableEq Tm] [Fintype I] [Fintype U]
  [DecidableEq U] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype Ω] {l N d0 : ℕ}
  [Algebra Z2 F] [Algebra F K] [IsScalarTower Z2 F K] {r lr m n : ℕ} (A : WrapData F K G Wr Tm I X U l N r lr m n d0)
open Classical in
/-- WrapData.tree's protocol on n points: accepted unless the front refused a coin or a field is ≥ n -/
theorem WrapData.complete {ξ a : Ω → J → K} (hξ : ∀ ω j, Gen F (ξ ω j) 2) {η a0 q h : ℕ} {e1 e2 e3 e4 : ℚ} (st0 : X) :
    let D := kd A.hF A.e A.hr A.C A.cell ξ (fun ω j i => a ω j ^ (i.1 / 4) * A.ka ⟨i.1 % 4, by omega⟩) (Zk A.τ)
      (Fin.elim0 : Fin 0 → _) fun Q : Fin q → Fin (2 ^ h) =>
        if ∀ s, (Q s).1 < n then univ.image fun s => A.pt (Q s) else univ
    ∀ x, (A.C st0).Rel (rowb A.C A.cell st0 (D.bits x)) →
    Wins id (D.form.xtreeR (Fin n) η (16 * (m + 1) - 1) (fun s => s.1.ok) (fun Q => ∀ s, (Q s).1 < n) a0 e1 e2 e3 e4
      fun st good acc _ => good → st = st0 ∧ acc) := by
  intro D x hw
  refine layered_complete_refusing (fmt ..) (fun _ _ => id) le_rfl le_rfl (by omega) (by omega) hξ
    (fun ζ e g g0 d => (Zk_ok A.hF A.hK).1 A.τ ζ e g g0 (by omega)) (fun i : Fin n => A.pt i) (fun Q c u e => ?_) st0 x
    (fun i => i.elim0) ((fmt_rel ..).2 hw)
  have e : u ∈ (if ∀ s, (Q s).1 < n then univ.image fun s => A.pt (Q s) else univ : Finset F) := e
  rw [ite_eq_left c] at e
  obtain ⟨s, -, rfl⟩ := mem_image.1 e
  exact ⟨⟨_, c s⟩, rfl⟩

variable {Row Z : Type} [Fintype Row] [DecidableEq Row] [Fintype Z] [DecidableEq Z] {hc q lh : ℕ}
  (S : Shape F K G Row Z I (Fin r) X U l hc m n) (ka : Basis (Fin 4) F K) (B : Fin q → Finset F) (r4 : Rows4 r lh)
open Classical in
/-- fl's protocol: a table of degree < k with del = 0 whose cells are a witness is accepted off refused coins -/
theorem fl_complete [Nonempty ι] {ξ a : Ω → J → K} (hξ : ∀ ω j, Gen F (ξ ω j) 2) {a0 : ℕ} {e1 e2 e3 e4 e5 : ℚ}
    (hq : 0 < q) (p : ι → F) (hp : ∀ s, ∀ u ∈ B s, ∃ i, p i = u) (st0 : X) (f : Fin r → Fin (2 ^ m) → F[X]) :
    let D := S.fd ξ (fun ω j i => a ω j ^ (i.1 / 4) * ka ⟨i.1 % 4, by omega⟩)
      fun Q : ∀ s, B s => univ.image fun s => (Q s).1
    let om := D.sym fun i c => aeval D.t0 (f i c)
    (∀ i, (asmX D.P0.T D.P0.Xc (f i)).natDegree ≤ 4 * 2 ^ m * n + (q + 1) - 1) →
    (∀ i c, D.P0.dB + (f i c).natDegree ≤ D.P0.dh) → (S.τ st0).Rel (S.bits om) om →
    (D.del fun i c => aeval D.t0 (f i c)) = 0 →
    Wins id (D.xp.ytree ι (ka.coord 0) (fun Q s => (Q s).1) r4.dig
      (r4.Bx D.xp fun ω j i => a ω j ^ (i / 4) * ka ⟨i % 4, by omega⟩) (fun s => s.1.ok)
      (4 * 2 ^ m * n + (q + 1) - 1) a0 e1 e2 e3 e4 e5 (6 / Fintype.card K)
      fun st good acc _ => good → st = st0 ∧ acc) := by
  intro D om h1 h2 h3 h4
  refine FlatSoundness.walletComplete (S.fmt ξ _ _) (r4.hB _ fun _ _ _ => rfl) (fun _ _ => id)
    (fun e => by simpa using LinearMap.congr_fun e (ka 0)) r4.inj (fun Q u => mem_image.trans (by simp)) le_rfl le_rfl
    (by omega) hξ (fun ζ e g g0 d => A_gen S.hF S.hK e g g0 (by omega)) p (fun Q u e => ?_) st0 f h1 h2
    (by simp only [Shape.rel]; exact h3) h4
  obtain ⟨s, -, rfl⟩ := mem_image.1 e
  exact hp s _ (Q s).2
end BuiltInstances
end SampledLists
#print axioms SampledLists.treeR_complete
#print axioms SampledLists.BuiltInstances.layered_complete
#print axioms SampledLists.BuiltInstances.layered_complete_refusing
#print axioms SampledLists.BuiltInstances.WrapData.complete
#print axioms SampledLists.BuiltInstances.fl_complete
