import TowerBytes.OneExtractionSum
import TowerBytes.PlainCipherSteps
import TowerProofs.ThreeOracles
/-! One attacker. A asks three oracles and outputs a block; the real hashes are points of the three ideal spaces. The programs of the three steps and their logs are derived from A and two extractors X, Y.
wins is coin-free. FinY applies the bounds of Fin to these logs: one Q at every level, the bounds add. -/
open Classical
namespace TowerProofs.ByteImages.FTwoLanes
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
def lk {β : Type} : OP (List TowerField.K) (List TowerField.K) β → OP (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.St) β
  | .ret a => .ret a
  | .ask x k => .ask (.inl fun i => x.getD i 0) fun g => lk (k (List.ofFn g.2))
theorem kL_eq (x) : List.ofFn (KeccakPerm.f fun i => x.getD i 0) = KeccakPerm.kL x := by
  have l : (KeccakPerm.kL x).length = 25 := Words.length_keccakP ..
  rw [← KeccakPerm.kL_f]; generalize KeccakPerm.kL x = y at l; exact List.ext_getElem (by simp [l]) fun i _ u => by rw [List.getElem_ofFn, List.getD_eq_getElem _ _ u]
theorem lk_seen {β} {P : Pm} (e : ⇑P = KeccakPerm.f) (p : OP _ _ β) : ∀ c ∈ p.calls KeccakPerm.kL, KeccakPrograms.ByteWires.onL (seen (lk p) P) c := by
  induction p with
  | ret => nofun
  | ask x k i => exact List.forall_mem_cons.2 ⟨⟨_, .head _, Prod.ext rfl (congrFun e _)⟩, fun c m => (i _ c m).imp fun _ z => ⟨.tail _ (by simp only [SliceQuantum.pair, e, kL_eq]; exact z.1), z.2⟩⟩
variable {σ τ ρ Ω : Type} [Fintype Ω] (i : (fam σ τ ρ).ι) (ptr : ReferenceVerifier.Tm → ℕ) (pa : Array Q → ℕ)
abbrev Blk := List (ℕ × ByteArray) × List Ob
noncomputable abbrev wH := ideal ((fam σ τ ρ).t i).π (TL.hJ (hk i))
noncomputable abbrev wK := FamilyFormats.ideal ((fam σ τ ρ).t i).κ2 ((fam σ τ ρ).t i).hK
variable (X : TShort.LgShort → Ob → TLanes.Lv × List (List Dg × ByteArray)) (Y : ((fam σ τ ρ).t i).toBt.Lg → List (List Dg × ByteArray) → TLanes.Lv)
/-- X, Y return evidence whenever the log decodes to some -/
def Finds : Prop := let I := opn i.1; let t := (fam σ τ ρ).t i; let c := fun L V => I.claim fun y => t.EvBase RealK L y ∨ I.EvC RealB V y; let d := fun D V L => ∀ y, I.EvC (prim t.π (· ∈ D)) V y → t.EvBase RealK L y
  (∀ D e, (∃ L V, Got i D e L V ∧ c L V e) → c (X D e).1 (X D e).2 e) ∧ ∀ D V, (∃ L, GotH i D V L ∧ d D V L) → d D V (Y D V)
theorem finds : Finds i (xG i) (xH i) := ⟨fun D e ⟨l, v, g⟩ => (epsilon_spec (p := fun p : TLanes.Lv × _ => Got i D e p.1 p.2 ∧ (opn i.1).claim (fun y => ((fam σ τ ρ).t i).EvBase RealK p.1 y ∨ (opn i.1).EvC RealB p.2 y) e) ⟨(l, v), g⟩).2, fun _ _ g => (epsilon_spec g).2⟩
/-! the validators of the three games -/
def vG (x : Blk) := OP.seq (x.2.map fun e => GSeal.up (chkAt i.1 ptr pa e))
noncomputable def vH (x : Blk) (u : TShort.LgShort) := OP.seq (x.2.flatMap fun e => (X u e).2.map fun v => BlakeCipher.up ((fam σ τ ρ).t i).π (fw ((opn i.1).cli v.1 v.2)))
noncomputable def vK (x : Blk) (u : TShort.LgShort) (v : ((fam σ τ ρ).t i).toBt.Lg) := OP.seq ((x.1.map (fun b => lk ((opn i.1).leaf b)) ++ x.2.flatMap fun e => ((X u e).1 ++ Y v (X u e).2).flatMap fun y : SliceQuantum.Ty × (ℕ → TowerField.K) =>
  (List.range (((fam σ τ ρ).t i).lf y.1.1).KP.ncall).map fun c => OP.ask (Sum.inl (KeccakPrograms.gate y.2 c).1) fun _ => .ret true).map (liftK ((fam σ τ ρ).t i).κ2))
variable (g : GSeal.ideal.Ω) (h : (wH i).Ω) (k : (wK i).Ω) (A : P3 Rows.In (Rows.In × GSeal.Cell) Qc (Rows.In × BlakeCipher.Cell ((fam σ τ ρ).t i).π) (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.Cell ((fam σ τ ρ).t i).κ2) Blk)
noncomputable def out : Blk := (A.p1 ((wH i).ans h) ((wK i).ans k)).run (GSeal.ideal.ans g)
noncomputable def aG := (A.p1 ((wH i).ans h) ((wK i).ans k)).bind (vG i ptr pa)
noncomputable def aH := (A.p2 (GSeal.ideal.ans g) ((wK i).ans k) ∅).bind fun z => vH i X z.1 (GSeal.ideal.log g (vG i ptr pa z.1) z.2)
noncomputable def aK := (A.p3 (GSeal.ideal.ans g) ((wH i).ans h) ∅ ∅).bind fun z => let u := GSeal.ideal.log g (vG i ptr pa z.1.1) z.1.2; vK i X Y z.1.1 u ((wH i).log h (vH i X z.1.1 u) z.2)
/-- the block passes under the real hashes, and a listed word has no witness decoded from the calls of Keccak-f -/
def Wins : Prop := let x := out i g h k A; let e := fun y : SliceQuantum.Ty => ∃ w, DecK (hk i) ((wK i).log k (aK i ptr pa X Y g h A) ∅) y.1 w ∧ Cel (opn i.1) y.1 y.2 w
  ((opn i.1).block ((opn i.1).pre ptr pa) x.1 x.2).run gB = true ∧ ¬ ((∀ b ∈ x.1, e (b.1, itemB b.2)) ∧ ∀ o ∈ x.2, (opn i.1).claim e o)
/-- the form of the heuristic: some program of Q calls meets R in the ideal world as often as the play's log does -/
def IH {Qy Ent : Type} (I : Ideal Qy Ent) (R : Finset Ent → Prop) (D : Ω → Finset Ent) (Q : ℕ) : Prop :=
  ∃ (β : Type) (A : OP Qy Ent β), (∀ ω, (A.calls (I.ans ω)).length ≤ Q) ∧ (pr fun ω => R (D ω)) ≤ I.PrC ∅ fun ω => I.Ever R ω A ∅
theorem IH.le {Qy Ent : Type} {I : Ideal Qy Ent} {R} {D : Ω → Finset Ent} {Q b} (h : IH I R D Q) (r : I.Rare R ∅ Q b) : (pr fun ω => R (D ω)) ≤ b := have ⟨_, A, a, k⟩ := h; k.trans (r _ A a)
variable {i ptr pa X Y g h k} (f : Finds i X Y) (eg : GSeal.gv g = gB) (eh : fwd (cph _ _ h) = Rows.E) (ek : ⇑(k none) = KeccakPerm.f)
include f eg eh ek
attribute [local irreducible] opn gs tLanes pinF Cel Im.pre Im.chk chkAt Got Im.cli Im.leaf in
theorem core {x u0 v0 w0 u v w} (eu : GSeal.ideal.log g (vG i ptr pa x) u0 = u) (ev : (wH i).log h (vH i X x u) v0 = v) (ew : (wK i).log k (vK i X Y x u v) w0 = w) (r : ((opn i.1).block ((opn i.1).pre ptr pa) x.1 x.2).run gB = true)
    (z : DownAImage σ τ ρ u ∧ (opn i.1).DownC _ v ∧ DownKLeaf i w) : let e := fun y : SliceQuantum.Ty => ∃ a, DecK (hk i) w y.1 a ∧ Cel (opn i.1) y.1 y.2 a; (∀ b ∈ x.1, e (b.1, itemB b.2)) ∧ ∀ o ∈ x.2, (opn i.1).claim e o := by
  have cg : ∀ e ∈ x.2, ∀ c ∈ (chkAt i.1 ptr pa e).calls gB, GSeal.prim (· ∈ u) c := fun e m c n => eu ▸
    have ⟨v, s⟩ := GSeal.ideal.log_seq g _ u0 _ (List.mem_map_of_mem m); ((GSeal.up_ok g _).2 v c (eg ▸ n)).imp fun _ y => ⟨s y.1, y.2⟩
  have ch : ∀ e ∈ x.2, ∀ a ∈ (X u e).2, ∀ c ∈ ((opn i.1).cli a.1 a.2).calls Rows.E, prim _ (· ∈ v) c := fun e m a l c n => by
    subst ev; obtain ⟨v, s⟩ : ∃ v, (wH i).log h (BlakeCipher.up _ (fw ((opn i.1).cli a.1 a.2))) v ⊆ (wH i).log h (vH i X x u) v0 := (wH i).log_seq h _ v0 _ (List.mem_flatMap.2 ⟨e, m, List.mem_map_of_mem l⟩)
    rw [← eh, ← fw_calls] at n; obtain ⟨d, o, rfl⟩ := List.mem_map.1 n
    exact ((BlakeCipher.up_ok _ _ h _).2 v d o).imp fun _ y => ⟨s y.1, y.2⟩
  have ck : ∀ p ∈ _, ∀ c, seen p (k none) c → FamilyFormats.prim _ (· ∈ (wK i).log k (vK i X Y x u v) w0) c := fun p m c n =>
    have ⟨v, s⟩ := (wK i).log_seq k _ w0 _ (List.mem_map_of_mem m); ((liftK_ok _ _ p k).2 v c n).imp fun _ y => ⟨s y.1, y.2⟩
  rw [ew] at ck; clear eu ev ew
  refine ⟨((Fin.2.2.2 i).2.2 ptr pa _ _ r).1 _ (fun b m c n => ck _ (List.mem_append_left _ (List.mem_map_of_mem m)) _ (lk_seen ek _ c n)) z.2.2, fun o s => ?_⟩
  have a := f.1 _ _ (z.1 i ptr pa o ((chkAt_eq i.2.choose_spec.el.1).trans (run_of (chks_run _ _ (gd_ok (r ▸ run_runs gB _)).2 o s)) ▸ OP.runs_of_calls _ _ (cg o s)))
  have b := f.2 _ _ ((z.2.1 (X u o).2).imp fun _ x => And.intro ⟨x.1, x.2.1⟩ x.2.2)
  obtain ⟨W, -, c, d⟩ := z.2.2 [] ((X u o).1 ++ Y v (X u o).2)
  refine a.mono fun y q => (d y (.inr ?_)).imp fun _ q => ⟨c _ q.1, q.2⟩
  obtain ⟨l, ln, p, r⟩ : ((fam σ τ ρ).t i).EvBase RealK (_ ++ _) y := q.elim (fun ⟨l, _, p, r⟩ => ⟨l, _, List.mem_append_left _ p, r⟩) fun ⟨a, p, r, j⟩ =>
    have ⟨l, _, p, r⟩ := b y ⟨a, p, run_of r ▸ OP.runs_of_calls _ _ (ch o s a p), j⟩; ⟨l, _, List.mem_append_right _ p, r⟩
  exact ⟨l, _, p, r.1, fun j n => ck _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨o, s, List.mem_flatMap.2 ⟨_, p, List.mem_map_of_mem (List.mem_range.2 n)⟩⟩)) _ ⟨_, .head _, Prod.ext rfl ((congrFun ek _).trans (r.2 j n).symm)⟩⟩
attribute [local irreducible] opn gs tLanes pinF Cel Im.pre vG vH vK DownAImage DownKLeaf DownC Im.claim Im.block in
theorem wins (w : Wins i ptr pa X Y g h k A) : ¬ DownAImage σ τ ρ (GSeal.ideal.log g (aG i ptr pa h k A) ∅) ∨ ¬ (opn i.1).DownC _ ((wH i).log h (aH i ptr pa X g k A) ∅) ∨ ¬ DownKLeaf i ((wK i).log k (aK i ptr pa X Y g h A) ∅) := by
  by_contra z; simp only [not_or, not_not] at z
  obtain ⟨⟨_, a⟩, ⟨_, b⟩, _, c⟩ := P3.logs GSeal.ideal (wH i) (wK i) g h k A (vG i ptr pa) (vH i X) (vK i X Y)
  exact w.2 (core f eg eh ek a b c w.1 z)
attribute [local irreducible] opn gs tLanes pinF Wins DownAImage DownKLeaf DownC aG aH aK in
theorem FinY (A : Ω → _) {Q : ℕ} (q : Q ≤ 2 ^ 130) (a : IH GSeal.ideal (¬ DownAImage σ τ ρ ·) (fun c => GSeal.ideal.log g (aG i ptr pa h k (A c)) ∅) Q) (b : IH (wH i) (¬ (opn i.1).DownC _ ·) (fun c => (wH i).log h (aH i ptr pa X g k (A c)) ∅) Q)
    (c : IH (wK i) (¬ DownKLeaf i ·) (fun c => (wK i).log k (aK i ptr pa X Y g h (A c)) ∅) Q) : (pr fun c => Wins i ptr pa X Y g h k (A c)) ≤
      Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257 + (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * Q ^ 2 / 2 ^ 256) + BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 132) + 5 / 6 * Q ^ 2 / 2 ^ 256)) := by
  have F := Fin (σ := σ) (τ := τ) (ρ := ρ)
  have hb := (F.2.2.2 i).1 ∅ Q (fun _ m => (Finset.notMem_empty _ m).elim) (fun ⟨_, _, n, _⟩ => (Finset.notMem_empty _ n).elim) (by simpa using q)
  have hc := (F.2.2.2 i).2.1 ∅ Q k ((Ideal.mem_con _).2 fun _ m => (Finset.notMem_empty _ m).elim) (fun _ m => (Finset.notMem_empty _ m).elim) (by simpa using q)
  rw [Finset.card_empty, Nat.cast_zero, zero_add] at hb hc
  exact (pr_or fun c => wins (A c) f eg eh ek).trans (add_le_add (a.le (F.2.1 Q)) ((pr_or fun _ => id).trans (add_le_add (b.le hb) (c.le hc))))
#print axioms wins
#print axioms FinY
end TowerProofs.ByteImages.FTwoLanes
