import LedgerRules.TowerNode
import LedgerRules.TopLiftHash
import LedgerRules.BranchRow
import TowerBytes.EveryAdviceEnd
/-! The check of a stamp on the two-lane image, and the three steps in the design's words: the SAME chain, its evidence replaced by objects decoded from the log. The namespace SliceQuantum holds the tower's definitions, classical ones included. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe List
open TowerProofs (OP)
open TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
abbrev Ask := StmTop W4 × LedgerRules.Bytes
/-- how the evidence is cut: records of bare leaves (V, S in turn), or a format and ep | proof; ANY function -/
abbrev CutTop := Ask → List ByteArray ⊕ ℕ × ByteArray
abbrev Pre := ℕ → GD 1 × TowerProofs.GSeal.ImagePinning.Wr × List TowerProofs.ReferenceVerifier.Ins × ((ℕ → TowerProofs.Q) → Bool)
variable (J : Im) (cut : CutTop)
def ob (q : StmTop W4) (x : ℕ × ByteArray) : Ob := let t := if J.top x.1 then q.table else []; (x.1, t.length, (q.list (J.top x.1) ++ t).map encW, x.2)
def lfs (q : Ask) : List (ℕ × ByteArray) := (cut q).elim (·.zipIdx.map fun x => (x.2 % 2, x.1)) fun _ => []
def obs (q : Ask) : List Ob := (cut q).elim (fun _ => []) fun x => [ob J q.1 x]
def bare (q : Ask) : Bool := (∀ l ∈ (cut q).getLeft?, l.map itemB = (q.1.list false).map encW) && (lfs cut q).all fun b => (J.leaf b).run TowerProofs.KeccakPerm.kL
/-- THE CHECK OF A STAMP under the real functions -/
def stamp (p : Pre) (q : Ask) : Bool := bare J cut q && (obs J cut q).all fun e => (J.chk p e).run TowerProofs.GSeal.ImagePinning.gB
/-- the least top with room for the list l -/
def obT (l t : List W4) (b : LedgerRules.Bytes) : Ob := (((List.range J.nf).find? fun i => J.top i && l.length ≤ J.room i).getD J.nf, t.length, (l ++ t).map encW, ⟨b.toArray⟩)
/-- the top's check in closedTop, the object behind a closed stamp, and its cut -/
def topClosed (p : Pre) (l t : List W4) (b : LedgerRules.Bytes) : Bool := (J.chk p (obT J l t b)).run TowerProofs.GSeal.ImagePinning.gB
def obC (q : Ask) : Ob := obT J (q.1.list true) q.1.table ((openTop q.2).getD [])
def cutT : CutTop := fun q => .inr ((obC J q).1, (obC J q).2.2.2)
theorem obs_cutT (q) : obs J (cutT J) q = [obC J q] := by
  have : J.top (obC J q).1 = true := by
    unfold obC obT; dsimp only; cases e : List.find? _ _; exact decide_eq_true (Nat.le_add_right ..); exact (Bool.and_eq_true_iff.1 (find?_some e :)).1
  simp only [obs, cutT, Sum.elim_inr, ob, this]; rfl
theorem closed_stamp {cap p} (q) (h : closedTop cap (topClosed J p) q = true) : stamp J (cutT J) p q = true := by
  obtain ⟨b, e, h⟩ := (Option.any_eq_true ..).1 (Bool.and_eq_true_iff.1 h).2
  rw [stamp, obs_cutT, obC, e]; simpa [bare, cutT, lfs, topClosed] using h
variable {J cut} {I : Inst}
theorem two_get {α β} {f g : α → β} : ∀ {l : List α} {c}, c ∈ l → ∃ j, (l.flatMap fun c => [f c, g c])[2 * j]? = some (f c) ∧ (l.flatMap fun c => [f c, g c])[2 * j + 1]? = some (g c)
  | _, _, .head _ => ⟨0, rfl, rfl⟩
  | _, _, .tail _ m => have ⟨j, a⟩ := two_get m; ⟨j + 1, a⟩
/-- lane 0 = V -/
def ln (e : Ty → Prop) (b : Bool) (y : Leaf.Dg) : Prop := e (if b then 0 else 1, y)
theorem hasTop {e q} (n : I.cv DomainTagNumber.it ≠ Leaf.Z) (t : J.h = pq (I.cv DomainTagNumber.it)) (r : ∀ l ∈ (cut q).getLeft?, l.map itemB = (q.1.list false).map encW)
    (a : ∀ b ∈ lfs cut q, e (b.1, itemB b.2)) (o : ∀ x ∈ obs J cut q, J.claim e x) :
    HasTop I (ln e) q.1 := fun c m => by
  unfold lfs at a; unfold obs at o; generalize cut q = z at r a o; obtain l | x := z
  · have k : ∀ i y, (q.1.list false)[i]? = some y → e (i % 2, encW y) := fun i y u => by
      have v : (l.map itemB)[i]? = some (encW y) := by rw [r l rfl, getElem?_map, u]; rfl
      obtain ⟨b, v, w⟩ := Option.map_eq_some_iff.1 (getElem?_map ▸ v)
      exact w ▸ a _ (mem_map_of_mem (a := (b, i)) (mem_zipIdx_iff_getElem?.2 v))
    obtain ⟨j, u, v⟩ := two_get (f := fun c : W4 × W4 × W4 => if false then c.1 else c.2.1) (g := (·.2.2)) m
    exact ⟨by simpa [ln] using k _ _ v, .inl (by simpa [ln] using k _ _ u)⟩
  · have o := o _ (.head _)
    simp only [Im.claim, ob, length_map, length_append, Nat.add_sub_cancel, ← map_drop, drop_left, getElem?_map] at o
    have k := fun i y (u : (q.1.list (J.top x.1))[i]? = some y) => have l := (List.getElem?_eq_some_iff.1 u).1; o i l (encW y) (by rw [getElem?_append_left l, u]; rfl)
    obtain ⟨j, u, v⟩ := two_get (f := fun c : W4 × W4 × W4 => if J.top x.1 then c.1 else c.2.1) (g := (·.2.2)) m
    have u := k _ _ u; have v := k _ _ v
    refine ⟨by simpa [ln] using v, ?_⟩
    cases z : J.top x.1 <;> simp only [z, Nat.mul_mod_right, and_true, Bool.false_eq_true, ite_true, ite_false] at u
    · exact .inl u
    · obtain ⟨_, w0, y, h, u⟩ := u; obtain ⟨A, w, rfl⟩ := mem_map.1 w0
      exact .inr ⟨A, w, hsh_it n (t ▸ h) ▸ u⟩
variable {P : Par} {Hs : Hist} {Ln : Lane W4}
variable (I P Hs Ln) in
/-- the chain passes the native rules, and each cell has evidence e -/
def Play (e : Ty → Prop) := NodeTop I P Hs Ln (HasTop I (ln e))
theorem Play.mono {a b ch s} (i : ∀ y, a y → b y) (h : Play I P Hs Ln a ch s) : Play I P Hs Ln b ch s :=
  NodeTop.mono (fun _ => .mono fun _ _ => i _) h
variable (J) in
/-- a bare leaf that passes under real Keccak-f -/
def BareR (lf : List (ℕ × ByteArray)) (y : Ty) : Prop := ∃ b ∈ lf, b.1 < 2 ∧ (J.leaf b).run TowerProofs.KeccakPerm.kL = true ∧ y = (b.1, itemB b.2)
abbrev Bs := List (List Leaf.Dg × ByteArray)
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (I P Hs Ln) (i : (famA τ ρ adv).ι) (Φ : List (Blk W4 × List (Mt W4)) → List (Bool × (ℕ → TowerField.K)) → Prop)
/-- bytes accepted with seals and tops that pass on the log D of G: the lane tables and batches decoded from D pass on TRUE calls -/
def StepG (D : TShort.LgShort) : Prop := let J := opn i.1; ∀ ptr pa cut M Ck ch st A, AccTop I P Hs Ln M Ck ch st A →
  (∀ q ∈ A, Ck q = true → bare J cut q = true ∧ ∀ e ∈ obs J cut q, (chkAt i.1 ptr pa e).Runs (TowerProofs.GSeal.prim (· ∈ D)) true) →
  ∃ X : List (Ob × TLanes.Lv × Bs), X.map (·.1) = A.flatMap (obs J cut) ∧ (∀ x ∈ X, GotA i D x.1 x.2.1 x.2.2) ∧
    Play I P Hs Ln (fun y => (BareR J (A.flatMap (lfs cut)) y ∨ ((famA τ ρ adv).t i).EvBase Bt.RealK (X.flatMap (·.2.1)) y) ∨ J.EvC Nt.RealB (X.flatMap (·.2.2)) y) ch st
/-- L = lane tables decoded from D for the batches V -/
def GotH (D : ((famA τ ρ adv).t i).toBt.Lg) (V : Bs) (L : TLanes.Lv) : Prop := let t := (famA τ ρ adv).t i
  L.length ≤ V.length * (opn i.1).nb ∧ ∀ y ∈ L, ∃ v ∈ V, ∃ f j, t.Dec D 0 f ∧ y = ((j % 2, Bt.item (wds v.1) j), t.lz (t.vk 0) (t.la 0) (t.em 0) f j)
/-- batches that pass on the log D of BLAKE3's cipher: the lane tables decoded from D pass on TRUE calls; other evidence e stays -/
def StepH (D : ((famA τ ρ adv).t i).toBt.Lg) : Prop := ∀ V, ∃ L, GotH i D V L ∧ ∀ (e : Ty → Prop) ch st,
  Play I P Hs Ln (fun y => e y ∨ (opn i.1).EvC (TowerProofs.BlakeCipher.prim _ (· ∈ D)) V y) ch st → Play I P Hs Ln (fun y => e y ∨ ((famA τ ρ adv).t i).EvBase Bt.RealK L y) ch st
/-- leaves and lane tables that pass on the log D of Keccak-f: assignments W decoded from D give Φ -/
def StepK (D : ((famA τ ρ adv).t i).LgK) : Prop := ∀ lf (L : TLanes.Lv), ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ lf.length + L.length ∧ (∀ w ∈ W, DecK (hkA i) D w.1 w.2) ∧
  ∀ ch st, Play I P Hs Ln (fun y => (opn i.1).Bare (TowerProofs.FamilyFormats.prim _ (· ∈ D)) lf y ∨ ((famA τ ρ adv).t i).EvBase (TowerProofs.FamilyFormats.prim _ (· ∈ D)) L y) ch st → Φ ch (W.map fun w => (w.1 == 0, w.2))
/-- THE CHAIN, from bytes that the node accepts under the real functions. Each log holds the calls that check what was accepted or decoded.
    The heuristic (Plain) is that the log of ALL calls of the play, these included, is good. -/
def ChainTop : Prop := let J := opn i.1; let t := (famA τ ρ adv).t i
  ∀ ptr pa cut M ch st A, AccTop I P Hs Ln M (stamp J cut (J.pre ptr pa)) ch st A → let lf := A.flatMap (lfs cut)
  ∀ DG, (∀ e ∈ A.flatMap (obs J cut), ∀ c ∈ (chkAt i.1 ptr pa e).calls TowerProofs.GSeal.ImagePinning.gB, TowerProofs.GSeal.prim (· ∈ DG) c) → StepG I P Hs Ln i DG →
  ∃ X : List (Ob × TLanes.Lv × Bs), X.map (·.1) = A.flatMap (obs J cut) ∧ (∀ x ∈ X, GotA i DG x.1 x.2.1 x.2.2) ∧ let V := X.flatMap (·.2.2)
  ∀ DH, (∀ v ∈ V, ∀ c ∈ (J.cli v.1 v.2).calls TowerProofs.Rows.E, TowerProofs.BlakeCipher.prim t.π (· ∈ DH) c) → StepH I P Hs Ln i DH → ∃ L', GotH i DH V L' ∧ let L := X.flatMap (·.2.1) ++ L'
  ∀ DK, (∀ b ∈ lf, ∀ c ∈ (J.leaf b).calls TowerProofs.KeccakPerm.kL, TowerProofs.KeccakPrograms.ByteWires.onL (TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK)) c) →
    (∀ y ∈ L, ∀ c < (t.lf y.1.1).KP.ncall, Bt.RealK (TowerProofs.KeccakPrograms.gate y.2 c) → TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK) (TowerProofs.KeccakPrograms.gate y.2 c)) → StepK I P Hs Ln i Φ DK →
  ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ lf.length + L.length ∧ (∀ w ∈ W, DecK (hkA i) DK w.1 w.2) ∧ Φ ch (W.map fun w => (w.1 == 0, w.2))
variable {I P Hs Ln i Φ}
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj Cel Im.chk Im.pre chkAt
theorem stepG {D} (n : I.cv DomainTagNumber.it ≠ Leaf.Z) (e : (opn i.1).h = pq (I.cv DomainTagNumber.it)) (d : DownAA τ ρ adv D) : StepG I P Hs Ln i D := fun ptr pa cut _ _ _ _ A a k => by
  obtain ⟨x, y⟩ := a.node
  obtain ⟨X, g, u⟩ := LedgerRules.Safe.table (Q := fun z : Ob × TLanes.Lv × Bs => GotA i D z.1 z.2.1 z.2.2 ∧ (opn i.1).claim (fun y => ((famA τ ρ adv).t i).EvBase Bt.RealK z.2.1 y ∨ (opn i.1).EvC Nt.RealB z.2.2 y) z.1)
    (A.flatMap (obs (opn i.1) cut)) fun o m => have ⟨q, m, v⟩ := mem_flatMap.1 m; have ⟨L, V, z⟩ := d i ptr pa o ((k q m (x q m)).2 o v); ⟨(L, V), z⟩
  refine ⟨X, u, fun z m => (g z m).1, y.mono fun _ m => ?_⟩
  obtain ⟨q, v, rfl⟩ := mem_map.1 m; have r := Bool.and_eq_true_iff.1 (k q v (x q v)).1
  refine hasTop n e (of_decide_eq_true r.1) (fun b w => .inl (.inl ⟨b, mem_flatMap.2 ⟨q, v, w⟩, ?_, all_eq_true.1 r.2 b w, rfl⟩)) fun o w => ?_
  · unfold lfs at w; generalize cut q = z at w; cases z; swap; cases w
    obtain ⟨_, -, rfl⟩ := mem_map.1 w; exact Nat.mod_lt _ (by decide)
  · obtain ⟨z, t, rfl⟩ := mem_map.1 (u ▸ mem_flatMap.2 ⟨q, v, w⟩ : o ∈ X.map (·.1))
    exact (g z t).2.mono fun _ => .imp (fun ⟨l, _, p, r⟩ => .inr ⟨l, _, mem_flatMap.2 ⟨z, t, p⟩, r⟩) fun ⟨l, p, r⟩ => ⟨l, mem_flatMap.2 ⟨z, t, p⟩, r⟩
theorem stepH {D} (d : (opn i.1).DownC ((famA τ ρ adv).t i) D) : StepH I P Hs Ln i D := fun V => (d V).imp fun _ z => ⟨⟨z.1, z.2.1⟩, fun _ _ _ => .mono fun y => .imp_right (z.2.2 y)⟩
theorem stepK {D} (f : ∀ (W : List (ℕ × (ℕ → TowerField.K))) ch st, Play I P Hs Ln (fun y => ∃ w, (y.1, w) ∈ W ∧ Cel (opn i.1) y.1 y.2 w) ch st → Φ ch (W.map fun w => (w.1 == 0, w.2))) (d : DownKA i D) :
    StepK I P Hs Ln i Φ D := fun lf L => (d lf L).imp fun W z => ⟨z.1, z.2.1, fun ch st x => f W ch st (x.mono z.2.2)⟩
theorem chainTop : ChainTop I P Hs Ln i Φ := fun ptr pa cut _ ch st A a DG r g => by
  refine (g ptr pa cut _ _ _ _ _ a fun q m k => have k := Bool.and_eq_true_iff.1 k; ⟨k.1, fun e u => (chkAt_eq i.2.el.1).trans (all_eq_true.1 k.2 e u) ▸
    OP.runs_of_calls _ _ (r e (mem_flatMap.2 ⟨q, m, u⟩))⟩).imp fun X y => ⟨y.1, y.2.1, fun DH r1 d1 => (d1 _).imp fun L' z => ⟨z.1, fun DK r0 r0' d0 => (d0 _ _).imp fun W u =>
    ⟨u.1, u.2.1, u.2.2 ch st ((z.2 _ ch st (y.2.2.mono fun y => .imp_right fun ⟨e, n, p, q⟩ => ⟨e, n, Im.run_of p ▸ OP.runs_of_calls _ _ (r1 e n), q⟩)).mono fun y v => ?_)⟩⟩⟩
  obtain (⟨b, m, u, v, w⟩ | ⟨u, _, m, v⟩) | ⟨u, _, m, v⟩ := v
  exacts [.inl ⟨b, m, u, v ▸ OP.runs_of_calls _ _ (r0 b m), w⟩, have m := mem_append_left _ m; .inr ⟨u, _, m, v.1, fun i j => r0' _ m i j (v.2 i j)⟩,
    have m := mem_append_right _ m; .inr ⟨u, _, m, v.1, fun i j => r0' _ m i j (v.2 i j)⟩]
theorem rare_mono {Qy Ent} {I : TowerProofs.Ideal Qy Ent} {R R' : Finset Ent → Prop} {D0 Q b} (k : ∀ D, R D → R' D) (h : I.Rare R' D0 Q b) : I.Rare R D0 Q b := fun β A a => by
  refine (I.PrC_mono fun ω _ => ?_).trans (h β A a); clear * - k
  induction A generalizing D0 with | ret => exact k _ | ask _ _ ih => exact .imp (k _) (ih _)
#print axioms stepG
#print axioms chainTop
end CompiledCircuits
