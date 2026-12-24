import Join.LeafByteLayout
import Join.SlotOverFourNode
import Join.ByteDevice
/-! Tables for the lists group and pair: hints in local calls, the check at the opened points on K, the approval's four tests. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car
section
variable {B K Gk Gm Rc Bd Sc Hn Ca : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
  [Fintype Gm] [Fintype Sc] [Fintype Ca] {ga : Gm → (Gk → K) → K} {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)}
variable (ga) in
noncomputable def HLin.packB {V Cn U : Type} [Fintype Cn] [Fintype U] {κ : U → K} (hκ : LinearIndependent B κ)
    (a : Rc → Cn → U → (V → B) →ₗ[B] B) : HLin ga fun r s => ∀ e u, a r e u s = 0 :=
  (HLin.lin ga fun r e => (∑ u, (a r e u).smulRight (κ u), 0)).congr fun r s => forall_congr' fun e => by
    simp only [Af.ev, add_zero, LinearMap.sum_apply, LinearMap.smulRight_apply]
    exact ⟨Fintype.linearIndependent_iff.mp hκ _, fun h => by simp [h]⟩
namespace HL.Wires
variable {Dom : Rc → Prop} {Good : Rc → Bd → Prop} {c : HL ga (blocks p) Dom Good} (w : c.Wires)
  (t : Tests B K Gk Gm Rc (c.X ⊕ Hn) Sc) (ι : w.Ca ↪ Ca) (hl : Hn ↪ Ca × Fin 68) {ub : Sc → Fin 2 → K}
/-- Hints Hn are block symbols of further cells. -/
noncomputable def tabH : Tab B K Gk Gm Rc Ca Sc := {(w.tab (Sc := Unit) ⟨fun _ _ => (0, 1), 0, 0, 0⟩).cells ι with
  t := t.at fun r => Sum.elim (fun x => (ι (w.pl r x).1, false, (w.pl r x).2)) fun h => ((hl h).1, false, (hl h).2)}
noncomputable def hasH (h : ∀ r d, Dom r → t.Hold ga ub r d → w.A r (d ∘ .inl)) : (w.tabH t ι hl).Has ub c :=
  {(w.has (Sc := Unit) (ub := 0) ⟨fun _ _ => (0, 1), 0, 0, 0⟩ fun _ _ _ x => absurd (x ()) (by simp [Af.ev])).cells ι with
    rest := fun r s d a b => by
      have a := (Tab.cells_ties _ ι).mp ⟨a.1, a.2, a.3, a.4⟩
      exact (w.iff _ _).mpr ⟨fun g o x e => a.dig _ _ x ((w.tab_end _ r g o).1.trans e), fun g o x e => a.lnk (w.q ⟨g, Fin.last _⟩) o (w.pl r x) (by
        rw [(w.tab_end _ r g o).2, Option.mem_def.mp e]; exact (w.pl_at r x).one), h r _ d b⟩}
theorem exactH {h} (out : ∀ x y, ι y ≠ (hl x).1) (h' : ∀ r d, Dom r → w.A r d → ∃ f, t.Hold ga ub r (Sum.elim d f)) :
    (w.hasH t ι hl (ub := ub) h).Exact := fun r u d a => by
  obtain ⟨a1, a2, a3⟩ := (w.iff _ _).mp a
  obtain ⟨f, hf⟩ := h' r _ d a3
  have i := ι.injective.extend_apply (fun y a => (c.ptok r (y.1, a)).elim u id) fun y a => Function.extend hl f 0 (y, a)
  refine ⟨_, fun z => (congrFun (i _) _).trans (congrArg _ (w.q_tok _ _ _)), fun s b e => ⟨?_, ?_⟩⟩
  · have b : ∀ y a, (s ∘ Prod.map ι id) (y, false, a) = (c.ptok r (y.1, a)).elim u id := fun y a => (b _ _).trans (congrFun (i _) _)
    have k : ∀ g o, (s ∘ Prod.map ι id) (w.q ⟨g, Fin.last _⟩, true, o32 o) = u (.inr (g, o)) := fun g o => congrFun e (.inr (g, o))
    refine (fun x => ⟨x.1, x.2, x.3, x.4⟩) ((Tab.cells_ties (w.tab (Sc := Unit) ⟨fun _ _ => (0, 1), 0, 0, 0⟩) ι).mpr
      ⟨fun y a x e => by rw [b, Sum.getRight?_eq_some_iff.mp e]; rfl, fun y a x e => ?_, fun y o z e => ?_, fun y o z e => ?_⟩)
    · obtain ⟨g, i, j⟩ := Option.mem_bind_iff.mp e
      split_ifs at j with l
      exacts [pick_mem i ▸ (k g ⟨a, l⟩).trans (a1 g _ x j), nomatch j]
    · obtain ⟨g, i, j⟩ := Option.mem_bind_iff.mp e
      rw [b, (pick_mem j).1, ← pick_mem i, k]
      cases x : w.tp r g o
      exacts [rfl, a2 g o _ x]
    · simp only [tab] at e
      split_ifs at e with l
      · obtain ⟨g, i, rfl⟩ := Option.mem_map.mp e
        rw [b, k, ptok_tk, l, zero_mul, zero_add]
        exact congrArg (Sum.elim _ id) (w.lx_eq r _ o g i)
      · cases e
  · refine (congrArg (t.Hold ga ub r) (funext ?_)).mpr hf
    rintro (x | x)
    exacts [congrFun e (.inl x), (b _ _).trans ((congrFun (Function.extend_apply' _ _ _ fun ⟨y, z⟩ => out x y z) _).trans
      (hl.injective.extend_apply _ _ _))]
end HL.Wires
end
variable {C : Car} {B V Gk Gm : Type} [Field B] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [IsScalarTower F2 B C.K] [Fintype B]
  [Fintype V] [Fintype Gm] {ga : Gm → (Gk → C.K) → C.K}
section
variable {Z : Seven C F2 B C.K} {Q Ve : Type} [Fintype Q] [Fintype Ve] (e : Z.Enc ga V Q Ve)
/-- The check at the opened points, before τ is applied. -/
noncomputable def Seven.Enc.k5 (r : C.Rec) (q : Q) : (V → B) →ₗ[B] C.K :=
  let o := Z.c1 (r.st 0).ρ; let c := Z.c6 (r.st 5).ρ; let n := Z.n r.hd default; let x := e.at r q
  Algebra.linearMap B C.K ∘ₗ (leval x ∘ₗ e.z - ∑ i, (Z.y.R' Z.𝓘 Z.iM (n.γ (Z.rs r) + c.1.2.1 • n.γ0 (Z.rs r)) c.1.1.1 c.2 i).eval x •
    LinearMap.proj (e.col q i)) - (Z.y.m c.1.1.1).eval x • (lcoeff _ (Z.s - 1) ∘ₗ AdjoinRoot.modByMonicHom (ClaimLayer.Mod_monic o.1) ∘ₗ
    LinearMap.mulLeft _ (AdjoinRoot.mk _ (ClaimLayer.pol c.1.2.2))).restrictScalars B ∘ₗ
    LinearMap.mulLeft B (Ring.inverse (algebraMap B _ x - AdjoinRoot.root _)) ∘ₗ (∑ i, (LinearMap.proj (e.col q i) : _ →ₗ[B] B).smulRight
      (Z.x.ψ o i) - (AdjoinRoot.mkₐ (ClaimLayer.Mod o.1)).toLinearMap.restrictScalars B ∘ₗ e.η)
def Seven.Enc.Free (r : C.Rec) : Prop := ∀ q, ClaimLayer.Free (AdjoinRoot.root (ClaimLayer.Mod (Z.c1 (r.st 0).ρ).1)) (e.at r q)
theorem Seven.Enc.k5_iff (t1 : Z.τ 1 = 1) {r s b} (h : e.Reads r s b) :
    (e.Free r ∧ e.Four r s ∧ ∀ q, Z.τ (e.k5 r q s) = 0) ↔ Z.acc r.hd b.col (b.τ 6) (r.past 6) (r.st 6).ρ := by
  refine (and_left_comm.trans (and_congr_right' (forall_and.symm.trans (forall_congr' fun q => and_congr_right' ?_)))).trans (e.lin_iff h)
  simp only [Seven.Enc.k5, ClaimLayer.qu, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.smulRight_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one (A := C.K), Z.τ.map_sub, Z.τ.map_smul, t1,
    smul_eq_mul, mul_one, sub_eq_iff_eq_add', add_zero]
  rfl
end
open ApprovalProof ApprovalProof.Plan Seven
noncomputable def padL {α : Type} [AddCommGroup α] [Module B α] {n : ℕ} (i : ℕ) : (Fin n → α) →ₗ[B] α :=
  if h : i < n then LinearMap.proj ⟨i, h⟩ else 0
theorem padL_eq {α : Type} [AddCommGroup α] [Module B α] {n : ℕ} (i : ℕ) (v : Fin n → α) : padL (B := B) i v = pad v i := by
  unfold padL pad; split_ifs <;> rfl
section
variable {Rc H D U I S J Je G0 Gp Wc Qc G Hn : Type} {m d n3 : ℕ} [Fintype H] [Fintype D] [Fintype U] [Fintype I] [Fintype S] [Fintype J]
  [Fintype Je] [Fintype G0] [Fintype Gp] [Fintype Wc] [Fintype Qc] [Fintype G] [Fintype Hn] [Nonempty (G0 ⊕ Gp)]
  (Y : Rc → ApprovalProof.Lay B C.K D I S J Je G0 Gp Wc Qc m) (ρ : ∀ r σ, (Y r).gates.Rs σ) (θ : Rc → Coin2 C.K S J Je)
  (m2 : (V → B) →ₗ[B] M2 B C.K H (Cl Je J × S) S Hn d) (m3 : (V → B) →ₗ[B] Fin n3 → C.K) (k : ℕ)
theorem T4_at (Y0 : ApprovalProof.Lay B C.K D I S J Je G0 Gp Wc Qc m) {Hd Port : Type} (Yf : Hd → Port → _) {hd q q'}
    (a : (Yf hd q).co = (Yf hd q').co) (b : (Yf hd q).cc = (Yf hd q').cc) (κ : Module.Basis U B C.K) (x)
    (Γ : G → (Rw D U → B) →ₗ[B] (H → B)) (g r θ) (u : Msgs B C.K H _ S Hn) (z v) :
    (Y0.at Yf hd q).T4 κ x Γ k d g r θ u z v ↔ (Y0.at Yf hd q').T4 κ x Γ k d g r θ u z v := by
  simp only [ApprovalProof.Lay.T4, ApprovalProof.Lay.vrest, ApprovalProof.Lay.a, ApprovalProof.Lay.wgt, ApprovalProof.Lay.ex, ApprovalProof.Lay.at, a, b]; rfl
variable (ga)
/-- The approval's first three tests: one form on bits, one product, and the third test. -/
noncomputable def first_three_tests (ν : Hn ↪ C.K) (ι : S ↪ Hn) (c : (V → B) →ₗ[B] Fin m → C.K) (kq cq : Rc → _) (j : Gm) (n n' : Gk) (ne : n' ≠ n)
    (hj : ∀ v, ga j v = v n * v n') : HLin ga fun r s => let b := toMsgs (m2 s) (m3 s)
      (Y r).T1 ι (c s) (ρ r) (θ r) b ∧ ApprovalProof.Lay.T2 ν ι (θ r) b ∧ (Y r).T3 k (kq r) (cq r) (ρ r) (θ r) b :=
  let y := fun z => LinearMap.proj z ∘ₗ .fst B _ _ ∘ₗ .snd B _ _ ∘ₗ m2
  let t := LinearMap.snd B _ _ ∘ₗ .snd B _ _ ∘ₗ m2
  let ψ := fun r j z => ((Y r).τ.ψ j).toAddMonoidHom.toZModLinearMap 2 ∘ₗ (y z).restrictScalars F2
  { Bf := Unit, Ve := Unit, Cn := Fin 3
    ub x _ := ![1, 0, 0] x
    a r := ![(∑ σ, ((θ r).2.1 (.inl σ) • .proj σ ∘ₗ .fst B _ _ ∘ₗ t + (θ r).2.1 (.inr (.inl σ)) • .proj σ ∘ₗ .fst B _ _ ∘ₗ .snd B _ _ ∘ₗ t +
          (θ r).2.1 (.inr (.inr σ)) • (.proj (ι σ) ∘ₗ .snd B _ _ ∘ₗ .snd B _ _ ∘ₗ t +
            ∑ i : Fin m, ((Y r).Z (ρ r σ) ^ 2 * (ρ r σ : C.K) ^ (i : ℕ)) • .proj i ∘ₗ c)), 0),
        (-evB (θ r).2.2 ((Lagrange.interpolate univ ν).restrictScalars B ∘ₗ .snd B _ _ ∘ₗ .snd B _ _ ∘ₗ t), 0),
        (padL (k - 1) ∘ₗ m3 - ∑ z, (Y r).dl (θ r) z • y z, -∑ z, (Y r).dl (θ r) z * (Y r).shift (kq r) (cq r) (ρ r) z)]
    γ r _ := ∑ σ, ((θ r).2.1 (.inl σ) • ∑ j, ψ r ((Y r).je j) (.inl j, σ) + (θ r).2.1 (.inr (.inl σ)) • ∑ j, ψ r j (.inr (.inl j), σ) +
        (θ r).2.1 (.inr (.inr σ)) • ∑ j, ψ r j (.inr (.inr j), σ))
    va r _ x := (evB (θ r).2.2 ((Lagrange.interpolate univ (ι.trans ν)).restrictScalars B ∘ₗ
      if x = n then .fst B _ _ ∘ₗ t else .fst B _ _ ∘ₗ .snd B _ _ ∘ₗ t), 0)
    g _ x _ i := ![0, if i = j then 1 else 0, 0] x
    iff r s := by
      simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero, Matrix.cons_val_succ, Af.ev, Fintype.sum_unique,
        zero_mul, sum_const_zero, add_zero, one_mul, ite_mul, sum_ite_eq', mem_univ, if_true, hj, if_neg ne, LinearMap.sum_apply,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.sub_apply, smul_eq_mul, evB_eq, ← sum_add_distrib,
        LinearMap.comp_apply (padL _), padL_eq]
      refine and_congr (Eq.congr_left (sum_congr rfl fun σ _ => ?_)) (and_congr (neg_add_eq_zero.trans eq_comm) ?_)
      · simp only [ApprovalProof.Lay.sv, mul_add]
        exact (by intros; ring : ∀ a b c d e f g : C.K, a + b + (c + d) + (e + f + g) = a + e + (b + f) + (c + (g + d))) _ _ _ _ _ _ _
      · rw [add_neg_eq_zero, sub_eq_iff_eq_add]; rfl }
/-- The approval's fourth test: the fits of R in four packs, the fit of V in one equation. -/
noncomputable def t4 {Q : Type} [Fintype Q] (κ : Module.Basis U B C.K) (x) (Γ : G → (Rw D U → B) →ₗ[B] (H → B)) (g : Rc → G) (a : Rc → Q → B)
    (col : Q → (V → B) →ₗ[B] Col B H D U) (pk : Fin 4 → U → (H → B) →ₗ[B] B) (hp : ∀ v, (∀ k u, pk k u v = 0) ↔ ∀ x, v x = 0) :
    HLin ga fun r s => ∀ q, (Y r).T4 κ x Γ k d (g r) (ρ r) (θ r) (toMsgs (m2 s) (m3 s)) (a r q) (col q s) :=
  ((HLin.packB ga κ.linearIndependent fun r (z : Q × Fin 4) u => pk z.2 u ∘ₗ (∑ i ∈ range (d + 1),
    (nov B i).eval (a r z.1) • padL i ∘ₗ .fst B _ _ ∘ₗ m2 - (.fst B _ _ + Γ (g r) ∘ₗ .snd B _ _) ∘ₗ col z.1)).and (HLin.lin ga fun r q =>
    let v := fun i => LinearMap.proj i ∘ₗ .snd B _ _ ∘ₗ col q
    (∑ i ∈ range (d + k + 1), (nov B i).eval (a r q) • padL i ∘ₗ m3 - (∑ u, (v (.inr (0, u))).smulRight (κ u) +
      ((nov B k).eval (a r q) • ∑ u, (v (.inr (1, u))).smulRight (κ u) + ∑ i, (v (.inl i)).smulRight ((Lagrange.interpolate univ
        (fun ω => algebraMap B C.K (x ω)) fun ω => ∑ z, (Y r).dl (θ r) z * (Y r).a (ρ r) z i ω).eval
          (algebraMap B C.K (a r q))))), 0))).congr fun r s => by
    rw [Prod.forall, ← forall_and]
    refine forall_congr' fun q => and_congr ?_ ?_
    · simp only [LinearMap.comp_apply (pk _ _), hp, LinearMap.comp_apply (padL _), padL_eq, LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero, mul_comm (eval _ _)]
      rfl
    · simp only [Af.ev, add_zero, LinearMap.comp_apply (padL _), padL_eq, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.add_apply, LinearMap.smulRight_apply, sub_eq_zero]
      rfl
end
variable {E Gc Gs Cs Sp A : Type} [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc]
  [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {p : Plan E B C.K Gc Gs Cs Sp A rowP}
  (Q : p.Reading 4096 7 C.Hd C.Port C.Msg C.Sym C.Chal)
variable (V) in
/-- The approval's vectors, port and opened columns as linear reads; weights read no port. -/
structure AEnc where
  m2 : (V → B) →ₗ[B] V2 B C.K rowP
  m3 : (V → B) →ₗ[B] p.V3
  c : (V → B) →ₗ[B] Fin 7 → C.K
  col : Fin 37 → (V → B) →ₗ[B] p.Cm
  free : ∀ hd q, (Q.Yf hd q).co = (Q.Yf hd default).co ∧ (Q.Yf hd q).cc = (Q.Yf hd default).cc ∧ Q.kq hd q = Q.kq hd default ∧
    Q.cq hd q = Q.cq hd default
noncomputable def stA (ρ : C.Chal) (q : Fin 37) : Fin rowP.S × Fin rowP.P :=
  let a := Draw.str (fun m w => w * m / 2 ^ 32) (Q.w3 ρ).1 q; (a, (p.draw 4096 (Q.w3 ρ)).2 a)
namespace AEnc
variable {Q} (e : AEnc V Q)
def Pass (r : C.Rec) (s : V → B) : Prop := let Y := p.lay Q.Yf r.hd default; let b := toMsgs (e.m2 s) (e.m3 s)
  let ρ := Q.rs (r.st 0).ρ; let θ := Q.w2 (r.st 1).ρ
  (Y.T1 (ι rowP) (e.c s) ρ θ b ∧ ApprovalProof.Lay.T2 p.ν (ι rowP) θ b ∧ Y.T3 (2 ^ p.ka) (Q.kq r.hd default) (Q.cq r.hd default) ρ θ b) ∧
    ∀ q, Y.T4 p.κ p.x (hankel (.refl _) p.ew) (2 ^ p.ka) rowP.d (Q.w1 (r.st 0).ρ).1 ρ θ b (p.pt (stA Q (r.st 2).ρ q)) (e.col q s)
def Reads (r : C.Rec) (s : V → B) (b : C.Body) : Prop := Q.rd2 (b.m 1) = e.m2 s ∧ Q.rd3 (b.m 2) = e.m3 s ∧ Q.c r.hd b.y = e.c s ∧
  ∀ q, Q.col (b.col (finProdFinEquiv (stA Q (r.st 2).ρ q))) = e.col q s
theorem acc {r s b} (h : e.Reads r s b) : e.Pass r s ↔ Q.Acc r.hd b.y (r.st 0).ρ (r.st 1).ρ (r.st 2).ρ b.col (b.m 1) (b.m 2) := by
  obtain ⟨f1, f2, f3, f4⟩ := e.free r.hd b.y
  rw [← Q.check, h.1, h.2.1, h.2.2.1, f3, f4]
  refine and_assoc.trans (and_congr Iff.rfl (and_assoc.trans (and_congr Iff.rfl (and_congr Iff.rfl ((forall_congr' fun q => ?_).trans
    ⟨fun a _ m => (mem_image.mp m).elim fun q e => e.2 ▸ a q, fun a q => a _ (mem_image_of_mem _ (mem_univ q))⟩)))))
  rw [← h.2.2.2 q, ← p.ix_pt]
  exact (T4_at _ _ _ f1 f2 ..).symm.trans (and_iff_right (mem_univ _)).symm
variable (ga) in
noncomputable def hlin (j : Gm) (n n' : Gk) (ne : n' ≠ n) (hj : ∀ v, ga j v = v n * v n') : HLin ga e.Pass :=
  (first_three_tests ga (fun r : C.Rec => p.lay Q.Yf r.hd default) (fun r => Q.rs (r.st 0).ρ) (fun r => Q.w2 (r.st 1).ρ) e.m2 e.m3 _ p.ν (ι rowP) e.c
    (fun r => Q.kq r.hd default) (fun r => Q.cq r.hd default) j n n' ne hj).and
  (t4 ga (fun r : C.Rec => p.lay Q.Yf r.hd default) (fun r => Q.rs (r.st 0).ρ) (fun r => Q.w2 (r.st 1).ρ) e.m2 e.m3 _ p.κ p.x
    (hankel (.refl _) p.ew) (fun r => (Q.w1 (r.st 0).ρ).1) (fun r q => p.pt (stA Q (r.st 2).ρ q)) e.col (fun k u => padL (8 * k + u)) fun v => by
    simp only [padL_eq]
    exact ⟨fun h x => by have : x.1 < 26 := x.2; simpa [pad, Nat.div_add_mod] using h ⟨x / 8, by omega⟩ ⟨x % 8, by omega⟩,
      fun h _ _ => by unfold pad; split_ifs; exacts [h _, rfl]⟩)
end AEnc
end LoggedLedger
