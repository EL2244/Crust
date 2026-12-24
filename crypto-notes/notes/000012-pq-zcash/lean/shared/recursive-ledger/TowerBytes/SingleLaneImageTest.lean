import TowerBytes.ListProofImage
import TowerBytes.TowerTests
import TowerBytes.BytesConverse
import TowerBytes.RangeTests
import TowerProofs.GameLadder
/-! The image: opened once; one test ok on its bytes; the checks of leaf, batch, seal, top and block on bytes. -/
set_option synthInstance.maxSize 4000
namespace TowerProofs.ByteImages.FOneLane
open SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf
open Rows (In Out)
structure Im where
  m : ByteArray
  fd : Rows.D
  K : KeccakPrograms.ByteWires.Raw
  R : Raw
  v : Vk
def opn (m : ByteArray) : Im := let K := KeccakPrograms.ByteWires.parse (sec m 4); ⟨m, fdOf gB m, K, pg (sec m 2), vk0 K (sec m 5) (fmtK m)⟩
/-- run before opn -/
def rawOne (m : ByteArray) : Bool := raw (sec m 2) [sec m 4] (sec m 5) [sec m 7] [(List.range' 16 8).map (hw m)]
namespace Im
variable (I : Im)
def ns : ℕ := min (hw I.m 12) 32
def nf : ℕ := I.ns + min (hw I.m 13) 16
def top (i : ℕ) : Bool := I.ns ≤ i
/-- words in the statement of a batch -/
def nb : ℕ := 2 * 2 ^ min (hw I.m 11) 15
def f0 (i : ℕ) : ReferenceVerifier.Fmt := if I.top i then fmtT (sec I.m 1) I.R (i - I.ns) else fmtS (sec I.m 0) I.K.P.ncall i
def vk (i : ℕ) : Vk := { I.v with P := I.K.P, f := { I.f0 i with CB := cbQ, v := fun i => Q.of (rvL.getD i 0), th := fun i => Q.of (thL.getD i 0), cls := (I.R.P.cls.getD · 0), ct := ctOf I.R.P } }
def ref (i : ℕ) : List ReferenceVerifier.Ins := if I.top i then (I.vk i).f.ref else (I.vk i).ref
def pad (i : ℕ) : List Dg → ℕ → Dg := padT (if I.top i then I.nb / 2 else 2 ^ 20)
/-- The leaf check of a record (item, proof), over the permutation -/
def leaf (b : ByteArray) : OP (List TowerField.K) (List TowerField.K) Bool := KeccakPrograms.ByteWires.check I.K b
/-- The batch check, over BLAKE3's cipher -/
def batch (L : List Dg) (p : ByteArray) : P := GSeal.ImagePinning.gd (I.ns < I.nf ∧ 2 * L.length = I.nb) (nodeCheck I.R (fun _ _ => 0) (wds L) p)
/-- the batch on bytes that is cut from a client W of the top with public words d: the words that the op list reads -/
def cut (W : Rows.Client) (d : List Q) : List Q × ByteArray := let ρ := I.R.op.toList.flatMap (rds I.R fun y => wd W (fun i => d.getD (i - 1) 0) (lc I.R y)); ((ρ.take I.nb).map (·.1), ser (ρ.drop I.nb))
/-- y is the item of a record in lf that passes on calls in K -/
def Bare (K : KeccakPerm.S × KeccakPerm.S → Prop) (lf : List ByteArray) (y : Dg) : Prop := ∃ b ∈ lf, (I.leaf b).Runs (KeccakPrograms.ByteWires.onL K) true ∧ y = itemB b
/-- once a format; ptr, pa only choose memo slots -/
def pre (ptr : Tm → ℕ) (pa : Array Q → ℕ) (i : ℕ) : Pre := let r := I.ref i; ⟨r, cps ptr pa r {} [], W.pw I.R.P⟩
variable (p : ℕ → Pre)
/-- The check of a seal or top (format, list, ep and proof), over G; p = pre -/
def chk (e : ℕ × List Dg × ByteArray) : P := let i := e.1; let L := e.2.1; let b := e.2.2; let f := (I.vk i).f; let q := p i
  GSeal.ImagePinning.gd (i < I.nf ∧ L.length < 2 ^ 32 ∧ 32 ≤ b.size ∧ L.length ≤ (if I.top i then 2 ^ f.gg * (I.nb / 2) else 2 ^ (f.gg + 3)) ∧ L ≠ [] ∧ ⟨0, 0, 0, 0⟩ ∉ L ∧ (I.top i ∨ i = 0 ∨ 2 ^ ((I.f0 (i - 1)).gg + 3) < L.length)) <|
    checkRef (lyShort I.fd i 4 f.lv (GSeal.ImagePinning.d32 b 0) L (stmF (I.top i) f.gg (I.nb / 2) 1 (I.pad i L) L)) (tvOf fun _ => I.R.P) (wr nbA false f.lv) (test (W.tw fun _ => q.pw) · q.sl) q.rf (b.extract 32 b.size)
def chks : List (ℕ × List Dg × ByteArray) → P
  | [] => .ret true
  | e :: l => (I.chk p e).bind fun r => GSeal.ImagePinning.gd r (chks l)
/-- The block check: bare leaves under real Keccak-f, seals and tops over G -/
def block (lf : List ByteArray) (ev : List (ℕ × List Dg × ByteArray)) : P := GSeal.ImagePinning.gd (lf.all (KeccakPrograms.ByteWires.leafOk I.K)) (I.chks p ev)
/-- FD of the batch -/
def fdBatch : Q × Q := let r := sec I.m 3; let y := hashW (ws "pq/proof/node/fmt-k".toUTF8 0 4 ++ ws I.m 64 2 ++ ws r 72 40 ++ ws r 0 8 ++ (ByteImages.hash (sec I.m 4)).l ++ (ByteImages.hash (sec I.m 5)).l); (SlotProgramsModel.q2 y.a y.b, SlotProgramsModel.q2 y.c y.d)
variable {σ τ ρ : Type} (a : ListProofImage.Ad σ) (f : AdF)
/-- advice: format 0 is the batch, a.lv (1 + i) certifies format i under G -/
def tShort : TShort := let d := I.fdBatch; let U := ren a.VT (a.μ 0) I.R.P; let v : Vk := { I.v with f := { fmtK (sec I.m 3) with ns := I.nb } }
  ⟨⟨⟨lfOf I.K (sec I.m 6) { f with sh := (List.range' 16 8).map (hw I.m) ++ [15], ex := sec I.m 7 }, 0, fun _ => d, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _, fun _ => 1, fun _ => a.ro 0, fun _ => a.tbl 0, a.VT,
    fun _ => I.ns < I.nf, fun _ => a.body 0, fun _ => v, fun _ => a.lv 0⟩, a.bv, fun _ => U, fun _ => 0⟩, I.nf, fun i => ⟨I.fd, i, I.top i, I.vk i, a.lv (1 + i), 0, 4⟩,
    fun i j _ e => Fin.ext (by have := i.2; have := j.2; unfold nf ns at *; dsimp only at e; omega), (I.pad ·)⟩
/-- every word of header and format records that is not read above is forced: BLAKE2b; plain tops on digests; no seeded level; a batch of rank 1 with no claims -/
def hdOk : Bool := let h := hw I.m; let s := r32 (sec I.m 0); let t := r32 (sec I.m 1); let r := sec I.m 3
  rawOne I.m && ([0, 1, 2, 3, 4, 5, 6, 7, 10, 14, 15, 24, 25].map h = [0x6567616d692d7170, 0, 0, 11, 0, 0, 0, 1, 1, 0, 0, 240 * h 12, 448 * h 13] ∧ (List.range' 35 93).all (h · = 0) ∧ I.m.size = 1024 + ((List.range' 24 11).map fun j => (h j + 63) / 64 * 64).sum ∧
    h 11 ≤ 15 ∧ h 12 + h 13 ≤ 16 ∧ if h 13 = 0 then h 11 + h 26 + h 27 = 0 else rngP (sec I.m 2) I.R ∧ I.R.P.cls.getD 13 0 = 0 ∧ r32 r 0 = 1 ∧ r32 r 4 ≤ 12 ∧ r32 r 88 ≤ 9 ∧ (rq r 432 16, rq r 448 16) = I.fdBatch) &&
  (rngK (sec I.m 4) (sec I.m 5) I.K && (fmtK r :: (List.range I.nf).map I.f0).all fun f => (f.X ≤ 12 ∧ f.LN ≤ 24 ∧ f.nU ≤ 256 ∧ f.mf ≤ 65536) && f.lv.all fun q => q.lk ≤ 30 && rngL q.fb q.nco q.t q.gq q.gf) &&
  ((List.range I.ns).all fun i => let u := fun j => s (240 * i + 4 * j); ([0, 1, 3, 4, 6].map u = [1818322291, 1, 2 ^ ((I.f0 i).gg + 3), 0, 130] ∧ u 5 ≤ 6 ∧ ws (sec I.m 0) (240 * i + 32) 2 = ws I.m 64 2) && (List.range 48).all fun j => j / 8 < u 5 ∧ j % 8 < 6 ∨ u (12 + j) = 0) &&
  (List.range (I.nf - I.ns)).all fun i => let u := fun j => t (448 * i + 4 * j); let f := I.f0 (I.ns + i); let c := 2 ^ min (f.LN - 3) 32
    ([0, 1, 2, 3, 5, 6, 10, 11].map u = [f.gg, 0, 0, 2, (f.nU * 2 ^ f.gg + c - 1) / c, 1, f.gg, 1] ∧ u 8 ≤ 9) && (List.range 72).all fun j => j / 8 < u 8 ∧ j % 8 < 7 ∨ u (12 + j) = 0
variable (aL : AdL τ ρ)
/-- the converse of the batch check: each op is forced by the top's rows, and the words read first are those that the rows digest -/
def back (τ : Tb) : Bool := let y := a.AD τ; (okBack I.R (a.μ 0) τ y.1.find a.ad && I.R.loc.all (· % 4096 ≤ 54)) && (heads I.R I.R.op.toList I.nb).any fun X => (sym τ y.1 (dig 1 X fun d => out2 1 d (.ret [])) y.2).isSome
def parts (t : TShort) : List (Unit → Bool) := [fun _ => I.nf ≤ I.ns || I.back a (t.T 15).tb, fun _ => renOk a.VT (a.μ 0) I.R.P, fun _ => I.nf ≤ I.ns || okN I.R a.VT (a.μ 0) (a.inv 0) (a.ix 0) (a.A 0) I.nb (last (t.kid 0) (t.fd 0))] ++
  t.toBt.parts ⟨a.vid, 1, a.ptr, fun _ => a.V 0⟩ aL ++ t.parts fun i => a.AT 0 (t.PT i).tb
/-- The test of the tower; the pin is its one parameter, all else is advice -/
def okTower (pin : Rows.D) : Bool := (I.fd = pin && I.hdOk) && tasks (I.parts a aL (I.tShort a f).norm)
variable (c : Ce) (n : ℕ) (cols : Array ℕ)
/-- The test of the cell against the constants c -/
def okCell : Bool := tasks [fun _ => c.c1 (I.tShort a f).norm.toLf aL, fun _ => c.sig aL n cols]
def ok (pin : Rows.D) : Bool := I.hdOk && tasks [fun _ => I.okTower a f aL pin, fun _ => I.okCell a f aL c n cols]
variable {I a f c aL n cols} {ptr : Tm → ℕ} {pa : Array Q → ℕ}
attribute [local irreducible] KeccakPrograms.ByteWires.cid nlOf f0 fdBatch checkRef stmF TShort.S GSeal.ImagePinning.gd Vk.ref Fmt.ref nb top pad GSeal.ImagePinning.d32 cps W.pw tabP tabN in
theorem chk_ok (o : renOk a.VT (a.μ 0) I.R.P = true) {B e} (h : (I.chk (I.pre ptr pa) e).Runs B true) : ∃ x : (I.tShort a f).norm.St, (x.i.1, x.L) = (e.1, e.2.1) ∧ x.ep = GSeal.ImagePinning.d32 e.2.2 0 ∧ (I.tShort a f).norm.PassShort B x := by
  obtain ⟨u, h⟩ := gd_ok h
  have v : Nt.tv { (I.tShort a f).toNt with T := fun _ => I.R.P } = (I.tShort a f).norm.tv := by funext i y; unfold Nt.tv Nt.tab; split; rfl; exact (tab_ren a.VT (a.μ 0) I.R.P o _).symm
  let x : (I.tShort a f).norm.St := ⟨⟨e.1, u.1⟩, GSeal.ImagePinning.d32 e.2.2 0, e.2.1, u.2.1⟩
  rw [show tvOf (fun _ => I.R.P) = _ from (funext₂ (tvOf_eq _)).trans v, show stmF (I.top e.1) (I.vk e.1).f.gg (I.nb / 2) 1 (I.pad e.1 e.2.1) e.2.1 = _ from stmF_eq _ x] at h
  have w := W.φ_tw { (I.tShort a f).toNt with T := fun _ => I.R.P }; rw [v] at w
  exact have ⟨ρ, r⟩ := checkRef_ok (N := (I.tShort a f).norm.NShort) (x := x) (fun _ => test_ok w) h; ⟨x, rfl, rfl, u.2.2.2.1, ρ, fun p o => r p o⟩
theorem chks_ok (o : renOk a.VT (a.μ 0) I.R.P = true) {B} : ∀ l, (I.chks (I.pre ptr pa) l).Runs B true → ∃ U : List (I.tShort a f).norm.St, U.map (fun x => (x.i.1, x.L)) = l.map (fun e => (e.1, e.2.1)) ∧ ∀ x ∈ U, (I.tShort a f).norm.PassShort B x
  | [], _ => ⟨[], rfl, nofun⟩
  | e :: l, h => by
    obtain ⟨r, h, g⟩ := OP.runs_bind.1 h; obtain ⟨rfl, g⟩ := gd_ok g
    obtain ⟨x, u, -, p⟩ := chk_ok (f := f) o h; obtain ⟨U, v, q⟩ := chks_ok o l g
    exact ⟨x :: U, by rw [List.map_cons, u, v]; rfl, List.forall_mem_cons.2 ⟨p, q⟩⟩
variable (I) in
/-- each check on bytes gives the evidence of its game -/
structure Sound (t : TShort) : Prop where
  leaf : ∀ b B, (I.leaf b).Runs (KeccakPrograms.ByteWires.onL B) true → ∃ ln, t.Row B (itemB b) ln
  num : t.ns 0 = I.nb ∧ ∀ i, t.bs i = I.nb / 2
  batch : ∀ L p B, (I.batch L p).Runs B true → t.Pass B 0 (wds L) ∧ 2 * L.length = I.nb
  block : ∀ ptr pa lf ev B, (I.block (I.pre ptr pa) lf ev).Runs B true → ∃ U : List t.St, U.map (fun x => (x.i.1, x.L)) = ev.map (fun e => (e.1, e.2.1)) ∧
    ∀ y ∈ lf.map itemB ++ ev.flatMap (·.2.1), I.Bare Bt.RealK lf y ∨ t.EvPass B [] U y
  /-- the batch that is cut from a client that meets the top's rows passes, on a list with the same digest -/
  back : ∀ i B W S, t.RowB i B W S → ∃ L d, wds L = (I.cut W d).1 ∧ (I.batch L (I.cut W d).2).Runs B true ∧ Dig B 1 S d ∧ Dig B 1 (wds L) d
theorem wds_ex : ∀ n (S : List Q), S.length = 2 * n → ∃ L : List Dg, wds L = S
  | 0, [], _ => ⟨[], rfl⟩
  | n + 1, x :: y :: S, h => have ⟨L, e⟩ := wds_ex n S (by simp at h; omega); ⟨dg x y :: L, by rw [← e]; simp only [wds, List.flatMap_cons, dg, BlakeCipher.cvD, d2, q2_eta]; rfl⟩
attribute [local irreducible] opOk okBack sym heads Bt.parts TShort.parts renOk hdOk lfOf fdBatch in
theorem okTower_all {pin} (o : I.okTower a f aL pin = true) : I.fd = pin ∧ (I.tShort a f).norm.Ok ∧ I.Sound (I.tShort a f).norm := by
  simp only [okTower, parts, tasks_iff, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at o
  obtain ⟨⟨o1, -⟩, ⟨⟨o6, o4, o5⟩, o2⟩, o3⟩ := o
  have t := TShort.tow (Bt.tow o2) o3; have kp : (I.tShort a f).norm.KP = I.K.P := by unfold tShort lfOf; rfl
  refine ⟨o1, t, fun b B => row_of kp, ⟨rfl, fun _ => rfl⟩, fun L p B r => ?_, fun _ _ lf ev B r => ?_, fun i B W S ⟨b, pub, r2, r3, g, d⟩ => ?_⟩
  · obtain ⟨u, r⟩ := gd_ok r; have b : (I.tShort a f).norm.bat 0 = true := decide_eq_true u.1
    exact ⟨⟨b, _, 0, fun _ _ _ _ => rfl, node_acc (Bt.regd t.1 b) rfl (o5.resolve_left (by omega)) ((wds_len L).trans u.2) r⟩, u.2⟩
  · obtain ⟨u, r⟩ := gd_ok r; obtain ⟨U, v, q⟩ := chks_ok (f := f) o4 _ r
    refine ⟨U, v, List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun b m => .inl ⟨b, m, KeccakPrograms.ByteWires.leafOk_runs (List.all_eq_true.1 u b m), rfl⟩, fun y m => .inr ?_⟩⟩
    obtain ⟨e, m, z⟩ := List.mem_flatMap.1 m
    obtain ⟨x, w, j⟩ := List.mem_map.1 (show (e.1, e.2.1) ∈ U.map _ from v ▸ List.mem_map_of_mem m)
    exact .inr ⟨x, w, q x w, (show x.L = _ from (Prod.mk.inj j).2) ▸ z⟩
  · have u : I.ns < I.nf := (of_decide_eq_true b).trans_lt i.2
    have k := (t.2.2 i).2; rw [if_pos b] at k; obtain ⟨-, _, _, _, c⟩ := k.txt
    have O : Ok B ((I.tShort a f).norm.T 15).tb _ _ _ := tb_ok (Bool.and_eq_true_iff.1 c).1 W pub r2 r3 g
    have := o6.resolve_left (by omega); simp only [back, Bool.and_eq_true, Option.any_eq_true, Option.isSome_iff_exists] at this
    obtain ⟨⟨k, q⟩, X, e, z, s⟩ := this
    obtain ⟨l, r⟩ := node_back (tv' := fun _ _ => 0) O (fun n e => by simp [wd, e]) (Bool.and_eq_true_iff.1 (o5.resolve_left (by omega))).1 k e
    have hf : ∀ c, SlotProgramsModel.ev (atom ((I.tShort a f).norm.T 15).tb.VT (wd W pub)) (cst c) = cst c := fun c => by simp [cst, SlotProgramsModel.ev, atom]
    obtain ⟨y, v, w⟩ := dig_run (sym_ok O (dig_sim hf 1 X (k' := fun d => out2 1 d (.ret [])) fun x => out2_sim hf 1 x (.ret [])) _ z.1 z.2 s)
    obtain ⟨L, j⟩ := wds_ex _ _ ((List.length_map ..).trans l)
    have c : I.cut W [pub 1, pub 2] = (wds L, ser ((I.R.op.toList.drop I.nb).flatMap (rds I.R fun y => wd W pub (lc I.R y)))) := by
      have : (fun y => wd W (fun i => [pub 1, pub 2].getD (i - 1) 0) (lc I.R y)) = fun y => wd W pub (lc I.R y) := funext fun y => by
        have : lc I.R y % 4096 ≤ 54 := by
          rw [lc, Array.getD_eq_getD_getElem?]; cases u : I.R.loc[y]?; decide; exact of_decide_eq_true (Array.all_eq_true_iff_forall_mem.1 q _ (Array.mem_of_getElem? u))
        simp only [wd]; split_ifs <;> first | rfl | (obtain u | u : lc I.R y % 4096 = 53 ∨ lc I.R y % 4096 = 54 := (by omega) <;> rw [u] <;> rfl)
      rw [cut, this, (heads_rds _ _ _ e).2, ← j, List.take_left' (by rw [List.length_map, j, List.length_map, l]), List.drop_left' (by rw [List.length_map, j, List.length_map, l]), List.map_map]; exact Prod.ext (List.map_id _) rfl
    exact ⟨L, _, by rw [c], by rw [c, batch, GSeal.ImagePinning.gd, if_pos ⟨u, by rw [← wds_len, j, List.length_map, l]⟩, j]; exact r, d, j ▸ (out2_inv v.1 w).1 ▸ v⟩
theorem okCell_all (o : I.okCell a f aL c n cols = true) : c.Ok (I.tShort a f).norm.toLf ∧ c.sig aL n cols = true :=
  have := tasks_iff.1 o; ⟨Ce.ok_of (this _ (.head _)), this _ (.tail _ (.head _))⟩
theorem ok_all {pin} (o : I.ok a f aL c n cols pin = true) : (I.fd = pin ∧ (I.tShort a f).norm.Ok ∧ I.Sound (I.tShort a f).norm) ∧ c.Ok (I.tShort a f).norm.toLf ∧ c.sig aL n cols = true :=
  have := tasks_iff.1 (Bool.and_eq_true_iff.1 o).2; ⟨okTower_all (this _ (.head _)), okCell_all (this _ (.tail _ (.head _)))⟩
#print axioms ok_all
end Im
end TowerProofs.ByteImages.FOneLane
