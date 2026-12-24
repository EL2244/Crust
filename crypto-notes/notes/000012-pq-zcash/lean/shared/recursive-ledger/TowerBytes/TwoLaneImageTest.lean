import TowerBytes.SingleLaneImageTest
import TowerBytes.UnionImageHeader
import TowerProofs.SealFromBytes
import TowerProofs.LiftedTopKind
/-! The image with two lanes in one slot (word 15 = 2): the checks of leaves, seals, tops and blocks on bytes, and one test. -/
set_option maxRecDepth 20000
namespace TowerProofs.ByteImages.FTwoLanes
open SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf TL
def lyLanes {c} (d : GD c) (ep : Rows.D) (n nt : ℕ) (L : List Dg) : Ly := ⟨fun x => ⟨d.fd, ⟨0, ep.d, 0, 0⟩, x, ⟨.ofNat 64 (n + 2 ^ 32 * (d.id % 256 + 256 * nt)), ep.a, ep.b, ep.c⟩⟩, lg ((L.length + 2) / 3),
  flat L ++ List.replicate (12 * ((L.length + 2) / 3) - 4 * L.length) 0, fl (d.stm n L), d.skip, d.dp, d.nw⟩
/-- K = the union; V, S = the programs of the lanes; z = places of the union's lanes -/
structure Im extends FOneLane.Im where
  (V S : KeccakPrograms.ByteWires.Raw)
  z : Thunk (Array (Option ℕ) × Array TowerField.K × ℕ)
def opn (m : ByteArray) : Im := let I := FOneLane.opn m; ⟨I, KeccakPrograms.ByteWires.parse (sec m 16), KeccakPrograms.ByteWires.parse (sec m 15), .mk fun _ => places I.K (r32 (sec m 4) 4)⟩
/-- format, anchors, list, ep and proof -/
abbrev Ob := ℕ × ℕ × List Dg × ByteArray
namespace Im
variable (I : Im)
def kp (j : ℕ) : KeccakPrograms.ByteWires.Raw := if j = 0 then I.V else I.S
def su (i j : ℕ) : ℕ := r32 (sec I.m 0) (240 * i + 4 * j)
def two (k : Vk) : Vk := { k with f := { k.f with ns := 2 ^ (k.f.gg + 5) } }
def vA (i : ℕ) : Vk := two { I.v with f := nF (fmtS (sec I.m 0) I.K.P.ncall i) }
def vC (i : ℕ) : Vs := let s := vsOf (sec I.m 0) i 2 I.v I.z.get; { s with k := two s.k }
def lu (i : ℕ) (s : Vs) : VO.Lu × List VO.Lu × VO.Lu := let l := lus (sec I.m 0) i s; let a := l.headD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩; (a, l.tail.dropLast, l.getLastD a)
def c0 : LvC := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
def tl (P : Prog) (c : (LvC ⊕ UdC) × List LvC) (i : ℕ) : TopL := let u := fmtT (sec I.m 1) I.R (i - I.ns); let lb := min (hw I.m 11) 15; let la := min (hw I.m 14) 15
  ⟨{ u with ns := 2 * (2 ^ (u.gg + lb) + 2 ^ la + 2 ^ (u.gg + lb)), nU := u.nU + 3 >>> u.gg + 2, cls := (I.R.P.z12.cls.getD · 0), CB := cbQ, ct := ctOf I.R.P, tab := 15 }, P, lb, la, I.R.hd.getD 45 0, c.1.getLeft?.getD c0, c.2.headD c0, c.2.tail⟩
/-- the margin of format i under G -/
def xg (i : ℕ) : ℕ := if I.top i then (fmtT (sec I.m 1) I.R (i - I.ns)).X else if I.su i 4 = 0 then (I.vA i).f.X else (I.vC i).k.f.X
/-- the list of top i is matched as a multiset -/
def fp (i : ℕ) : Bool := r32 (sec I.m 1) (448 * (i - I.ns) + 12) = 1
/-- unused slots repeat the last pair -/
def hd (i skip : ℕ) (c : (LvC ⊕ UdC) × List LvC) : Hd := ⟨I.fd, i, skip, fun L J => L.getD (L.length - 2 + J % 2) ⟨0, 0, 0, 0⟩, c⟩
/-- seals with hb = 0, small seals, tops -/
def gd (tv : ℕ → List (List Q) → Q) (i : ℕ) : GD 1 := let c := (.inl c0, []); if I.top i then liftD I.fd i 4 (I.tl I.R.P c i) id tv 0 (I.fp i) else if I.su i 4 = 0 then let k := I.vA i; sealD (I.hd i 4 c) k id tv fun _ => k.ref else
  let s := I.vC i; let l := I.lu i s; sealD (I.hd i (2 * I.su i 6) c) s.k id (s.tvU l.1 l.2.1 l.2.2) fun _ => s.refU l.1 l.2.2 l.2.1
def wire (i : ℕ) : Wr := if I.top i then wr (fun e => (e + 15) / 8) false (I.f0 i).lv else if I.su i 4 = 0 then wr nbA false (I.f0 i).lv else let e := I.su i 19 / 4 % 2 = 1; wr (if e then (· / 8 + 1) else nbA) e (I.vC i).k.f.lv
/-- once a format; ptr, pa only choose memo slots -/
def pre (ptr : Tm → ℕ) (pa : Array Q → ℕ) (i : ℕ) : GD 1 × Wr × List ReferenceVerifier.Ins × ((ℕ → Q) → Bool) := let d := I.gd (tvOf fun _ => I.R.P) i; let r := d.ref (); let s := cps ptr pa r {} []
  (d, I.wire i, r, if I.top i ∨ I.su i 4 = 0 then let w := W.pw I.R.P; (test (W.tw fun _ => w) · s) else (test (lift d.tv) · s))
/-- The leaf check of lane b.1, over the permutation -/
def leaf (b : ℕ × ByteArray) : OP (List TowerField.K) (List TowerField.K) Bool := KeccakPrograms.ByteWires.check (I.kp b.1) b.2
def room (i : ℕ) : ℕ := let g := (I.f0 i).gg; 2 ^ g * if I.top i then (if I.fp i then min g 1 + 2 else 4) * (I.nb / 8) else 8
/-- i is the first format of its kind with room for n -/
def least (i n : ℕ) : Bool := n ≤ I.room i && (List.range i).all fun j => I.top j ≠ I.top i ∨ I.room j < n
variable (p : ℕ → GD 1 × Wr × List ReferenceVerifier.Ins × ((ℕ → Q) → Bool))
/-- The check of a seal or top, over G; p = pre -/
def chk (e : Ob) : P := let q := p e.1; let d := q.1; let nt := e.2.1; let L := e.2.2.1; let b := e.2.2.2; let n := (L.length - nt) / d.k
  GSeal.ImagePinning.gd (e.1 < I.nf ∧ (L.length = d.k * n + nt ∧ n < 2 ^ 32 ∧ nt < 2 ^ 24) ∧ d.adm n L ∧ 32 ≤ b.size ∧ 0 < n ∧ ⟨0, 0, 0, 0⟩ ∉ L.take (d.k * n) ∧ I.least e.1 n ∧ (I.top e.1 → b.size < 2 ^ 18 + 32)) <| checkRef (lyLanes d (GSeal.ImagePinning.d32 b 0) n nt L) d.tv q.2.1 q.2.2.2 q.2.2.1 (b.extract 32 b.size)
def chks : List Ob → P
  | [] => .ret true
  | e :: l => (I.chk p e).bind fun r => GSeal.ImagePinning.gd r (chks l)
/-- The block check: bare leaves under real Keccak-f, seals and tops over G -/
def block (lf : List (ℕ × ByteArray)) (ev : List Ob) : P := GSeal.ImagePinning.gd (lf.all fun b => b.1 < 2 && KeccakPrograms.ByteWires.leafOk (I.kp b.1) b.2) (I.chks p ev)
/-- the chaining value after the tag block -/
def h : Q × Q := tagLift I.m
/-- What a seal or top claims: word J of the list is an item of lane J mod 2 with evidence e; in a top an even word is D, and the item is BLAKE3(tag | D | A) for a listed anchor A within the bound of J -/
def claim (e : SliceQuantum.Ty → Prop) (o : Ob) : Prop := let L := o.2.2.1; let n := L.length - o.2.1
  ∀ J < n, ∀ y, L[J]? = some y → if I.top o.1 ∧ J % 2 = 0 then ∃ A ∈ tabU n L J, ∃ u, Hsh Nt.RealB I.h (pq y) (pq A) (pq u) ∧ e (0, u) else e (J % 2, y)
variable {σ τ ρ : Type} (a : ListProofImage.Ad σ) (f : ℕ → AdF)
def lf (j : ℕ) : Lf := lfOf (I.kp j) (sec I.m (6 + 11 * j)) { f j with sh := shpLane I.m j, ex := sec I.m (7 + 11 * j) }
def em : KeccakPrograms.Emb × KeccakPrograms.Emb := (.pm I.K.P I.V.P ⟨0, #[], #[], [], []⟩ 0, .pm I.K.P I.S.P I.V.P (r32 (sec I.m 16) 4))
def t0 : TL := let d := I.fdBatch; let U := ren a.VT (a.μ 0) I.R.P; let v : Vk := { I.v with f := { fmtK (sec I.m 3) with ns := I.nb } }; let l := I.lf f 0; let l' := I.lf f 1; let e := I.em
  TL.norm ⟨⟨⟨l, 0, fun _ => d, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _, fun _ => 1, fun _ => a.ro 0, fun _ => a.tbl 0, a.VT, fun _ => I.ns < I.nf, fun _ => a.body 0, fun _ => v, fun _ => a.lv 0⟩, a.bv, fun _ => U, fun _ => 0⟩,
    2, fun j => if j = 0 then l else l', fun _ => id, fun _ r => if r = 0 then e.1 else e.2⟩
theorem gd_id (tv i) : (I.gd tv i).id = i := by unfold gd; dsimp only; split_ifs <;> rfl
def tLanes : TLanes := ⟨I.t0 a f, I.nf, fun i => I.gd (I.t0 a f).tv i, fun i j _ e => Fin.ext (by have := i.2; have := j.2; rw [gd_id, gd_id] at e; unfold FOneLane.Im.nf FOneLane.Im.ns at *; omega)⟩
def sf : List Fm := (heads I.R I.R.op.toList I.nb).getD []
def cs (i : ℕ) (s : Vs) : (VO.Lu × LvC) × (VO.Lu × LvC) × List (VO.Lu × LvC) := let l := I.lu i s; let c := a.lv (1 + i); ((l.1, c.1.getLeft?.getD c0), (l.2.2, c.2.getLastD c0), l.2.1.zipIdx.map fun x => (x.1, c.2.getD x.2 c0))
noncomputable def gs (i : Fin I.nf) : GS := let t := I.t0 a f; let c := a.lv (1 + i); if I.top i then t.liftS (I.tl (t.T 15) c i) 0 I.h I.sf (I.fp i) else if I.su i 4 = 0 then t.sealA (I.hd i 4 c) (I.vA i) id (t.em 0) else
  let s := I.vC i; let l := I.cs a i s; t.sealC id (t.em 0) s l.1 l.2.1 l.2.2
def okF (u : TopL) (b : Bool) (r : ℕ → ℕ → ℕ) : Bool := b && u.okS r
theorem okF_of {u b r} (hc : u.f.cls = (u.P.z12.cls.getD · 0)) (ht : u.f.ct = ctOf u.P.z12) (cb : u.f.CB = cbQ) (h : okF u b r = true) : u.Ok ∧ (b → u.OkS) := by
  exact have o := TopL.okS_of hc ht cb (Bool.and_eq_true_iff.1 h).2; ⟨o.1, fun _ => o⟩
theorem okF_fp {u b r} (h : okF u b r = true) : b = true := (Bool.and_eq_true_iff.1 h).1
variable (aL : ℕ → AdL τ ρ) (row : ℕ → ℕ)
def parts (t : TL) : List (Unit → Bool) := [fun _ => renOk a.VT (a.μ 0) I.R.P, fun _ => I.nf ≤ I.ns || let P := t.T 15; let y := a.AT 0 P.tb; (t.vk 0).ni = 2 && checkL P y.1 y.2 (t.kid 0) (t.fd 0) I.h (min (hw I.m 14) 15) I.sf] ++
  t.parts ⟨a.vid, 1, a.ptr, fun _ => a.V 0⟩ aL ++ (List.range I.nf).map fun i _ => let c := a.lv (1 + i)
    if I.top i then let u := I.tl (t.T 15) c i; let D := u.f.padsT u.po; 4 ≤ u.f.X && okF u (I.fp i) fun i j => row (D.lp i j) else if I.su i 4 = 0 then let k := I.vA i; TL.gU k c && decide (t.Un k id (t.em 0)) else
    let s := I.vC i; let l := I.cs a i s; (goodP s I.z.get.1 l.1 l.2.1 l.2.2).all id && decide (t.Un s.k id (t.em 0))
/-- The test of the tower; the pin is its one parameter, all else is advice -/
def ok (pin : Rows.D) : Bool := (I.fd = pin && hdLanes I.m I.R I.K I.V I.S I.fdBatch I.f0) && tasks (I.parts a aL row (I.t0 a f))
variable {I a f aL row} {ptr : Tm → ℕ} {pa : Array Q → ℕ}
theorem _root_.TowerProofs.SliceQuantum.TL.Un.x4 {t : TL} {k la em} (u : t.Un k la em) : 4 ≤ k.f.X := u.1
theorem ni2 (k) : (two k).ni = 2 := by rw [Vk.ni]; show 2 ^ (_ + 4 + 1) / _ = 2; rw [pow_succ]; exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)
theorem tv_ren {t : Nt} {VT μ P} (e : ∀ i, t.T i = ren VT μ P) (o : renOk VT μ P = true) : tvOf (fun _ => P) = t.tv ∧ ∀ i v, W.φ (W.tw (fun _ => W.pw P) i v) = t.tv i (v.map (List.map W.φ)) := by
  have v : Nt.tv { t with T := fun _ => P } = t.tv := by funext i y; unfold Nt.tv Nt.tab; rw [e]; split; rfl; exact (tab_ren _ _ _ o _).symm
  exact v ▸ ⟨funext₂ (tvOf_eq _), W.φ_tw { t with T := fun _ => P }⟩
theorem tl_eq {P P' : Prog} (e : P.cls = P'.cls) (c c' i tv b) : liftD I.fd i 4 (I.tl P c i) id tv (0 : Fin 1) b = liftD I.fd i 4 (I.tl P' c' i) id tv 0 b := by unfold liftD TopL.ref TopL.refS; dsimp only [tl]; rw [e]; rfl
attribute [local irreducible] lf FOneLane.Im.fdBatch checkRef GSeal.ImagePinning.gd gd GSeal.ImagePinning.d32 cps W.pw tabP tabN em wire in
theorem chk_ok (o : renOk a.VT (a.μ 0) I.R.P = true) {B e} (h : (I.chk (I.pre ptr pa) e).Runs B true) : ∃ x : (I.tLanes a f).St, (x.i.1, x.nt, x.L) = (e.1, e.2.1, e.2.2.1) ∧ x.ep = GSeal.ImagePinning.d32 e.2.2.2 0 ∧ (I.tLanes a f).PassLanes B x := by
  obtain ⟨v, w⟩ := tv_ren (t := (I.t0 a f).toNt) (fun _ => rfl) o
  unfold pre at h; rw [v] at h
  obtain ⟨u, h⟩ := gd_ok h
  let x : (I.tLanes a f).St := ⟨⟨e.1, u.1⟩, GSeal.ImagePinning.d32 e.2.2.2 0, _, _, _, u.2.1⟩
  refine ⟨x, rfl, rfl, u.2.2.1, checkRef_ok (N := (I.tLanes a f).Nq) (x := x) (fun _ r => ?_) h⟩
  dsimp only at r; split at r; swap; exact test_ok (lift_ok _) r
  exact (show (I.gd (I.t0 a f).tv e.1).tv = (I.t0 a f).tv by unfold gd; dsimp only; split_ifs <;> first | rfl | tauto).symm ▸ test_ok w r
theorem chks_ok (o : renOk a.VT (a.μ 0) I.R.P = true) {B} : ∀ l, (I.chks (I.pre ptr pa) l).Runs B true → ∃ U : List (I.tLanes a f).St, U.map (fun x => (x.i.1, x.nt, x.L)) = l.map (fun e => (e.1, e.2.1, e.2.2.1)) ∧ ∀ x ∈ U, (I.tLanes a f).PassLanes B x
  | [], _ => ⟨[], rfl, nofun⟩
  | e :: l, h => by
    obtain ⟨r, h, g⟩ := OP.runs_bind.1 h; obtain ⟨rfl, g⟩ := gd_ok g
    obtain ⟨x, u, -, p⟩ := chk_ok (f := f) o h; obtain ⟨U, v, q⟩ := chks_ok o l g
    exact ⟨x :: U, by rw [List.map_cons, u, v]; rfl, List.forall_mem_cons.2 ⟨p, q⟩⟩
attribute [local irreducible] lf FOneLane.Im.fdBatch em h two vsOf in
theorem cl_claim {e b} {x : (I.tLanes a f).St} (c : (I.tLanes a f).Cl (I.gs a f) e x) : I.claim e (x.i, x.nt, x.L, b) := fun J l y m => by
  have n := x.len.1; change J < x.L.length - x.nt at l
  obtain ⟨u, r, z⟩ := c (((I.tLanes a f).gd x.i).ty J, y) (List.mem_map_of_mem (a := (y, J)) (List.mem_zipIdx_iff_getElem?.2 ((List.getElem?_take_of_lt (by omega)).trans m)))
  change (I.gs a f x.i).R _ _ ((I.gd _ x.i).ty J, y) u at r; change _ = (I.gd _ x.i).k * _ + _ at n
  unfold gs gd at r; unfold gd at n; dsimp only at r n ⊢
  by_cases t : I.top x.i
  · simp only [t, if_true, true_and] at r n ⊢
    obtain ⟨_, _⟩ := u; obtain ⟨(rfl : _ = J % 2), r⟩ := r
    split
    · obtain ⟨A, q, r⟩ := (if_pos ‹_›).mp r; rw [show _ - _ = x.n by change _ = 1 * _ + _ at n; omega] at l ⊢; exact ⟨A, q J l ‹_› m, _, r, ‹_ = 0› ▸ z⟩
    · exact (show _ = y from (if_neg ‹_›).mp r) ▸ z
  · simp only [t, Bool.false_eq_true, if_false, false_and] at r ⊢
    split at r <;> cases r <;> exact ni2 _ ▸ z
attribute [local irreducible] fmtT fmtK liftD liftS sealA sealC hw hdLanes TL.parts renOk FOneLane.Im.fdBatch em h sf checkL okF Fmt.refMS fp TL.gU goodP lf Un lu Vs.refU Vs.tvU Vk.ref Fmt.refML in
theorem ok_allX {pin} (o : I.ok a f aL row pin = true) : I.fd = pin ∧ renOk a.VT (a.μ 0) I.R.P = true ∧ (I.tLanes a f).Ok ∧ ∀ i : Fin I.nf, 4 ≤ I.xg i ∧ SliceQuantum.Law (I.t0 a f) (I.gd (I.t0 a f).tv i) (I.gs a f i) (I.xg i) := by
  simp only [ok, parts, tasks_iff, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_range, List.not_mem_nil, false_implies, implies_true, and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at o
  obtain ⟨⟨o1, -⟩, ⟨⟨o4, o5⟩, o2⟩, o3⟩ := o
  have k : (I.t0 a f).Ok := TL.ok_of o2
  refine ⟨o1, o4, k, fun i => ?_⟩
  have := o3 i i.2
  unfold gd gs xg; dsimp only
  split_ifs at this ⊢ with t <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  · have u : I.ns < I.nf := (of_decide_eq_true t).trans_lt i.2; have c := o5.resolve_left (by omega)
    refine ⟨this.1, (congrArg (SliceQuantum.Law (I.t0 a f) · _ _) (tl_eq (P := I.R.P) (P' := (I.t0 a f).T 15) rfl _ (a.lv (1 + i)) _ _ _)).mpr ?_⟩
    exact have y := okF_of rfl rfl rfl this.2; lift_law (x := 0) _ _ _ k ⟨y.1, ⟨this.1, show 11 ≤ 15 by omega, decide_eq_true u, c.1, one_ne_zero, rfl⟩, rfl, rfl, _, _, _, c.2⟩ (okF_fp this.2) (y.2 (okF_fp this.2))
  · exact ⟨this.2.x4, sealA_law (a := I.hd i 4 _) _ (gU_ok rfl this.1) this.2⟩
  · refine ⟨this.2.x4, ?_⟩
    have := sealC_law (a := I.hd i (2 * I.su i 6) (.inl c0, [])) (goodP_of rfl rfl this.1) this.2
    rwa [show (I.cs a i (I.vC i)).2.2.map (·.1) = (I.lu i (I.vC i)).2.1 by simp [cs, Function.comp_def]] at this
theorem ok_all {pin} (o : I.ok a f aL row pin = true) : I.fd = pin ∧ renOk a.VT (a.μ 0) I.R.P = true ∧ (I.tLanes a f).OkLink (I.gs a f) :=
  have ⟨x, y, z, w⟩ := ok_allX o; ⟨x, y, z, fun i => (w i).2.le (w i).1⟩
#print axioms ok_all
end Im
end TowerProofs.ByteImages.FTwoLanes
