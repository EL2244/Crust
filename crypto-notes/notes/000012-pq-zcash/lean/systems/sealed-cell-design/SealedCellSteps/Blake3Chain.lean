import SealedCellSteps.MaskBinding
import SealedCellSteps.Branch
import SealedCellSteps.Liveness
import SealedCellSteps.Variants
import SealedCellSteps.KernelBlake3
/-! The hypotheses hold together on real BLAKE3, with the keys, the map T and the depth 48 of the test network, the pins 32, 1216 and 8192, and Merkle's one-time signature over BLAKE3.
Two mints, 8,202 more blocks, then one sealed transaction of two cells: a 2-of-2 account in class 1 (Au0, Au) and a single account in class 0 (NULL, Au), joined by J and an idle Au, bumped to rung 1.
On the same chain, each variant of Variants.lean loses. -/
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4000
set_option Elab.async false
noncomputable section
namespace SealedCell.Chain
open TowerField Leaf
/-- SHAKE256 of the tag for T in A.11 -/
def alpha : List K := [0x4abd8c21814606f6, 0x7adbc28257524a73, 0xb2dae7dd8654b852, 0x448a3f23c63188f6, 0x507e88b3feca8ac3, 0xa3127cd47ccddee7, 0x4a10fb1c7a072f35, 0x287af813b541ccc6,
  0x19fd78a33aa46af2, 0xfa4694cd024387ca, 0xbeffdffa08ed1505, 0xb331d6252a1e403c, 0x62b3e01e378e6ee2, 0xc3864b7f24c7b89d, 0x2a6b0f67b0ad36fa]
def C : Cell.Par := ⟨"test", 0, 1, 48, 0, (alpha.getD · 0)⟩
attribute [local irreducible] Fast.H Fast.T Fast.xof Fast.last
def h := Fast.H "test"
/-! Merkle's one-time signature: a secret is shown for each set bit of the message and of the count of its zero bits, and its hash for every other position. -/
def bits (msg : Dg) : Nat := Fast.pk msg + 2 ^ 256 * (256 - (List.range 256).countP (Fast.pk msg).testBit)
def pub (y : Nat → Dg) : Dg := h "ok" ((List.range 9).flatMap fun c => (h "oc" ((List.range 32).flatMap fun j => (y (32 * c + j)).l)).l)
def Sig (kd msg : Dg) (sig : Nat → K) : Prop := kd = pub fun i => let w := ofL [sig (4 * i), sig (4 * i + 1), sig (4 * i + 2), sig (4 * i + 3)]; if (bits msg).testBit i then h "os" w.l else w
def secret (seed i : Nat) : Dg := ⟨n64 seed, n64 i, 0, 0⟩
def key (seed : Nat) : Dg := pub fun i => h "os" (secret seed i).l
def sign (seed : Nat) (msg : Dg) (w : Nat) : K := (if (bits msg).testBit (w / 4) then secret seed (w / 4) else h "os" (secret seed (w / 4)).l).l.getD (w % 4) 0
theorem ofL_words (d : Dg) : d = ofL [d.l.getD 0 0, d.l.getD 1 0, d.l.getD 2 0, d.l.getD 3 0] := rfl
theorem sign_ok (seed msg) : Sig (key seed) msg (sign seed msg) := congrArg pub (funext fun i => by
  simp only [sign, show 4 * i / 4 = i by omega, show (4 * i + 1) / 4 = i by omega, show (4 * i + 2) / 4 = i by omega, show (4 * i + 3) / 4 = i by omega,
    show 4 * i % 4 = 0 by omega, show (4 * i + 1) % 4 = 1 by omega, show (4 * i + 2) % 4 = 2 by omega, show (4 * i + 3) % 4 = 3 by omega]
  split
  · rfl
  · exact ofL_words _)
def kd : Nat → Dg
  | 0 => ⟨0xa759ccc4dcd21640, 0x38fcf873cd38a654, 0x54447818a6ce5d32, 0xe4cc5caac5e227d5⟩
  | 1 => ⟨0x3d60c22881a5c0b6, 0xab377d09d679c940, 0xed0f706536a5e34e, 0x63e3731eb0ac4148⟩
  | _ => ⟨0xa2e8833154df296e, 0x7b803140a1f29aad, 0xe248c97555f01c0c, 0x1a7adae49fc880e5⟩
def mA : Dg := ⟨0x6741339d040b0d36, 0xc599b5f29b952edf, 0xa3b8d0462ba17573, 0x3f2946d08a8b0bac⟩
def mB : Dg := ⟨0x7c440d3c3a6d8a1c, 0xf7c131bf5ae207d0, 0x88879a1c1c574251, 0xe64f48819d7e3d54⟩
def mT : Dg := ⟨0x64545fad7aa64325, 0x0c6423eb20a51b4f, 0x8954768d418bf3a1, 0x0b740caccb61a3af⟩
/-- the keys and messages of the signatures in the run: keys 0 and 1 are A's, key 2 is B's -/
def rows : List (Dg × Dg) := [(kd 0, mA), (kd 1, mA), (kd 2, mB), (kd 2, mT)]
def E : Env := Fast.env C fun k m s => (k, m) ∈ rows ∧ Sig k m s
/-- E is the model's BLAKE3 instance, and h is its keyed hash -/
theorem E_real : E = real C E.Vf ∧ h = Cell.H C := ⟨Fast.env_eq C _, Fast.H_eq C⟩
def dg (n : Nat) : Dg := ⟨n64 n, 0, 0, 0⟩
def mk (n : Nat) : Mask := (dg n, Z, Z)
/-- keyed BLAKE3 also stands for B2 in the sighash and m_k, and its XOF for Ex -/
def P : Par := ⟨fun _ => 1000, fun t => if t = 0 then 1500000 else 0, fun k => [32, 1216, 8192].getD k 0,
  fun e => h "sh" (e.cells.flatMap (fun c => [c.nf0, c.nf1, c.cm0, c.cm1, c.rk, c.lk].flatMap D.l) ++ [e.h, e.xin, e.xout, e.nX, e.e].map n64 ++ e.rest),
  fun k m b => h "pin" (n64 k :: (m.l ++ b.l)), fun s => Fast.xof s Z⟩
def aA : Acct := ⟨2, 2, kd, fun i => dg (20 + i), fun i => dg (30 + i), mk 1, 1, dg 100, mk 100⟩
def aB : Acct := ⟨1, 1, fun _ => kd 2, fun i => dg (60 + i), fun i => dg (70 + i), mk 2, 0, dg 200, mk 200⟩
def note (a : Acct) (x amt r : Nat) (md : Bool) : Note := ⟨a.pol E, dg x, dg (x + 1), dg (x + 2), dg (x + 3), 0, n64 amt, 0, n64 r, md, mk x, mk x, mk x⟩
def nA := note aA 100 1000000 0 true
def nB := note aB 200 500000 1 true
def cmOf (N : Note) := ev E (com2 E "cm" (N.cmIn E) N.srcm)
def pkOf (N : Note) := ev E (com2 E "pk" (N.pkM E) N.sbl)
def mints := [(1000000, cmOf nA), (500000, cmOf nB)]
def lay (i : Nat) : Dg := if i = 0 then nA.lam E else if i = 1 then nB.lam E else ev E emptyQ
def emp : Nat → Dg
  | 0 => ev E emptyQ
  | k+1 => ev E ("nt", (emp k).l ++ (emp k).l)
/-- the root of depth k + 1 -/
def spine : Nat → Dg
  | 0 => ev E ("nt", (nA.lam E).l ++ (nB.lam E).l)
  | k+1 => ev E ("nt", (spine k).l ++ (emp (k + 1)).l)
def treeL (n : Nat) : List Qy := ("nt", (nA.lam E).l ++ (nB.lam E).l) :: (List.range n).flatMap fun k => [("nt", (spine k).l ++ (emp (k + 1)).l), ("nt", (emp k).l ++ (emp k).l)]
def act (N : Note) (p : Bool × Dg) (v : K) (x : Nat) (pk : Dg) : Act := ⟨N, fun l => if l = 0 then p else (false, emp l), v, dg x, pk, mk x⟩
def top : K := 0x4000000000000000
def w0 : PWit := ⟨act nA (false, nB.lam E) 595000 300 (pkOf nA), act (note aA 110 0 0 false) (false, Z) 400000 310 (dg 311), top - 7000, top + 398000, top - 2000, 7000, 21000, P.exg (dg 5), mk 6, mk 0, mk 7, mk 8⟩
def w1 : PWit := ⟨act nB (true, nA.lam E) 498000 320 (dg 321), act (note aB 210 0 0 false) (false, Z) 0 330 (dg 331), top - 2000, top, top, 0, 0, mk 0, mk 0, mk 7, mk 0, mk 9⟩
def oc (a : Act) := ev E (com2 E "cm" (cmM a.v' (a.n.nf E) a.rcm' a.pk') a.s')
def cl (w : PWit) (lk : Dg) : Cl := ⟨w.a0.n.nf E, w.a1.n.nf E, oc w.a0, oc w.a1, ev E (com2 E "rk" (w.a0.n.pol.l ++ w.a1.n.pol.l) w.srk), lk⟩
def tx : Tx := ⟨⟨[cl w0 (ev E (fgQ (ev E (cvQ E 7000 w0.s1)) (ev E (cvQ E 21000 w0.s2)))), cl w1 (ev E (cvQ E (top - 2000) (mk 7)))], 8192, 0, 0, 0, [], 0⟩, 1, dg 5, ev E (cvQ E 21000 w0.s2)⟩
/-- after block n, with depth 47 below height c and 48 from there on -/
def st (c n : Nat) : Led := { ctx := (List.range (n + 1)).map fun i => (spine (if i < c then 46 else 47), dg i), leaves := (mintQ 0 0 mints).map (ev E), pool := 1500000 }
def x := (st 0 8202).ctx
def sg (a : Acct) (i seed : Nat) (nw : Bool) (msg : Dg) : Sg := ⟨true, nw, a.t, a.kr E, a.kd i, a.uw i,
  fun l => (l == 0 && i == 1, ktree E (fun i => ev E (a.leaf i)) l (if l = 0 then 1 - i else 2 ^ l)), sign seed msg, a.s⟩
def ok (a : Acct) (n l : Nat) : Ok := ⟨n, l, ⟨a.pol E, Z, Z, Z⟩⟩
def uA : AWit := ⟨Z, ev E (okQ mA (ok aA 1 1)), mA, tx.m P x, 1, tx.rks, false, true, true, false, 0, 1, ok aA 1 1, ok aA 0 2, sg aA 1 1 false mA, fun _ => (aA.pol E, aA.pol E, mk 8)⟩
def uB : AWit := ⟨Z, Z, mB, tx.m P x, 0, tx.rks, false, false, true, false, 0, 2, .empty, ok aB 0 1, sg aB 0 2 true mB, fun _ => (aB.pol E, aB.pol E, mk 9)⟩
def uJ : JWit := ⟨Z, Z, uA.M E, uA.R E, 1, 2⟩
def uF : AWit := { uB with p := ev E (tx.bQ E P x), onp := true, cl := false, cov := 3, s' := .empty, g := { uB.g with act := false } }
def d0 (t : Tx) := (t.ds P x).headD ⟨true, true, 0, Z, Z, Z, Z, Z, Z, Z, Z⟩
def d1 := (tx.ds P x).tail.headD (d0 tx)
/-! The attacks: B spends N beside a dummy, and pays v to itself and v' to nobody. -/
def wX (N : Note) (p : Bool × Dg) (v v' u : K) : PWit := ⟨act N p v 400 (pkOf nB), act (note aB 220 0 0 false) (false, Z) v' 410 Z, top - 5000, u, top, 0, 0, mk 0, mk 0, mk 0, mk 0, mk 10⟩
def gate0 := ev E (fgQ (ev E (cvQ E 0 (mk 0))) (ev E (cvQ E 0 (mk 0))))
def wit : Rule → PWit
  | .member => wX { nB with mode := false, v := 2005000, amt := 0 } (true, nA.lam E) 2000000 0 top
  | .range => wX nB (true, nA.lam E) 2000000 (-1505000) (top - 1505000)
  | .balance => wX nB (true, nA.lam E) 2000000 0 top
  | _ => wX nA (false, nB.lam E) 995000 0 top
def bad (r : Rule) : Tx := ⟨⟨[{ cl (wit r) gate0 with rk := ev E (com2 E "rk" ((if r = .tie then aB.pol E else (wit r).a0.n.pol).l ++ (aB.pol E).l) (mk 10)) }], 8192, 0, 0, 0, [], 0⟩, 0, Z, Z⟩
def loot (r : Rule) : Note := { nB with rho := (wit r).a0.n.nf E, rcm := dg 400, srcm := mk 400, v := (wit r).a0.v', amt := 0, w3 := 0, mode := false }
def change : Note := { nA with rho := nA.nf E, rcm := dg 300, srcm := mk 300, v := 595000, amt := 7000, mode := false }
def uT : AWit := ⟨Z, Z, mT, (bad .tie).m P x, 0, (bad .tie).rks, false, false, true, false, 0, 1, .empty, ok aB 0 1, sg aB 0 2 true mT, fun _ => (aB.pol E, aB.pol E, mk 10)⟩
def badQ (r : Rule) := PQ E (d0 (bad r)) (wit r) ++ (bad r).Q E P x ++ (loot r).Q E
def out (a : Act) (o : Bool) : Out := ⟨a.v', a.rcm', a.pk', a.s', o, dg 101, mk 100⟩
def pA (j := 0) : Press := ⟨aA.kd j, [aA], tx.toEff, 1, dg 6976, 1, 1000, fun _ => w0.a0.n, fun _ => w0.a1.n, fun _ => out w0.a0 true, fun _ => out w0.a1 false, 7000, 21000, aA⟩
/-- the full signature check, and a request of A under it -/
abbrev Full : Env := { E with Vf := Sig }
def req : Spend := ⟨aA, nA, w0.a1.n, 8192, 0, w0.a0.path, [1], 1, sign, dg 500, dg 501, mk 502⟩
/-- B's authority proof for a shadow of cell 1, on the digest 900 -/
def uS : AWit := let m := ev E (msgQ (dg 900) 1); { uB with msg := m, m := fun _ => dg 900, rk := fun i => if i = 0 then d1.rk else Z, mask := 1, g := sg aB 0 2 true m }
/-- every hash input of the chain, the proofs, the devices and the attacks -/
def LL : List (List Qy) := [emptyQ :: mintQ 0 0 mints, treeL 47, PQ E (d0 tx) w0, PQ E d1 w1, au0Q E mA [(sg aA 0 0 true mA, ok aA 1 1)] (ok aA 1 1),
  uA.Q E, uB.Q E, uJ.Q E, uF.Q E, tx.Q E P x, (sealT E P [(x, tx)]).qs E, [auQ (ev E (tx.aQ E P x)), msgQ ((pA 0).m P) 1], aA.qs E, aB.qs E,
  change.Q E, uT.Q E, badQ .member, badQ .range, badQ .balance, badQ .fresh, badQ .tie, req.Q Full P x, uS.Q Full]
def Q (q : Qy) : Prop := q ∈ LL.flatten
theorem inQ (i : Nat) (h : i < LL.length := by decide) : All Q LL[i] := fun _ m => List.mem_flatten.2 ⟨_, List.getElem_mem h, m⟩
theorem inj : Inj E Q := Fast.inj_of_chk (by decide +kernel)
theorem keys : kd 0 = key 0 ∧ kd 1 = key 1 ∧ kd 2 = key 2 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem vf : E.Vf (kd 0) mA (sign 0 mA) ∧ E.Vf (kd 1) mA (sign 1 mA) ∧ E.Vf (kd 2) mB (sign 2 mB) ∧ E.Vf (kd 2) mT (sign 2 mT) :=
  ⟨⟨.head _, keys.1 ▸ sign_ok 0 _⟩, ⟨.tail _ (.head _), keys.2.1 ▸ sign_ok 1 _⟩, ⟨.tail _ (.tail _ (.head _)), keys.2.2 ▸ sign_ok 2 _⟩, .tail _ (.tail _ (.tail _ (.head _))), keys.2.2 ▸ sign_ok 2 _⟩
deriving instance DecidableEq for Ok
abbrev E1 : Env := { E with Vf := fun _ _ _ => True }
instance : Decidable (SgRel E1 a b c d) := by unfold SgRel; infer_instance
instance : Decidable (Ok.rng a) := by unfold Ok.rng; infer_instance
instance : Decidable (Step E a b c d e f) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun r => ⟨r.S1, r.S2, r.O, r.B⟩⟩
instance : Decidable (PRel E a b) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun r => ⟨r.start, r.act0, r.act1, r.rk, r.fin⟩⟩
instance : Decidable (StepX E r a b c d e f) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun r => ⟨r.S1, r.S2, r.O, r.B⟩⟩
instance : Decidable (PRelX E r a b) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun r => ⟨r.start, r.act0, r.act1, r.rk, r.fin⟩⟩
theorem p0 : PRel E (d0 tx) w0 ∧ PRel E d1 w1 := by decide +kernel
theorem row {E : Env} {m g s s'} (r : SgRel { E with Vf := fun _ _ _ => True } m g s s') (v : E.Vf g.kd m g.sig) : SgRel E m g s s' := r.mono (V := E.Vf) fun _ => v
theorem low {m : Nat} {p : Nat → Prop} (l : m < 2 ^ 2) (h : ∀ i < 2, m.testBit i → p i) : ∀ i, m.testBit i → p i := fun i b => h i (bit_lt l b) b
abbrev Closes (w : AWit) : Prop := SgRel E1 w.msg w.g w.s w.s' ∧ w.msg = ev E (msgQ (w.m w.k) w.mask) ∧ ∀ i < 2, w.mask.testBit i → w.rk i = ev E (com2 E "rk" (w.opM i) (w.op i).2.2) ∧
  ((w.op i).1 ≠ Z ∧ (w.op i).1 ∈ w.s'.ak.l) ∧ (w.op i).2.1 ≠ Z ∧ (w.op i).2.1 ∈ w.s'.ak.l
theorem au : SgRel E1 mA (sg aA 0 0 true mA) .empty (ok aA 1 1) ∧ Closes uA ∧ Closes uB ∧ Closes uT := by decide +kernel
theorem oA : ObjA E Q (ev E (uA.out E)) := .au (.au0 (l := [(sg aA 0 0 true mA, ok aA 1 1)]) ⟨row au.1 vf.1, rfl⟩ (inQ 4))
  ⟨fun _ => rfl, rfl, ⟨rfl, by decide⟩, row au.2.1.1 vf.2.1, fun _ => ⟨rfl, by decide, au.2.1.2.1, rfl, low (by decide) au.2.1.2.2⟩⟩ (inQ 5)
theorem oB : ObjA E Q (ev E (uB.out E)) := .au .null ⟨nofun, rfl, rfl, row au.2.2.1.1 vf.2.2.1, fun _ => ⟨rfl, by decide, au.2.2.1.2.1, rfl, low (by decide) au.2.2.1.2.2⟩⟩ (inQ 6)
theorem oT : ObjA E Q (ev E (uT.out E)) := .au .null ⟨nofun, rfl, rfl, row au.2.2.2.1 vf.2.2.2, fun _ => ⟨rfl, by decide, au.2.2.2.2.1, rfl, low (by decide) au.2.2.2.2.2⟩⟩ (inQ 15)
theorem oF : ObjA E Q (ev E (tx.aQ E P x)) := ObjA.au (w := uF) (.j (w := uJ) oA oB ⟨rfl, rfl, by decide, by decide, rfl⟩ (inQ 7)) ⟨fun _ => rfl, ⟨rfl, by decide⟩, rfl, rfl, nofun⟩ (inQ 8)
theorem st_len (c n) : (st c n).ctx.length = n + 1 := by simp [st]
theorem st_get {c n i} (l : i ≤ n) : (st c n).ctx.getD i (Z, Z) = (spine (if i < c then 46 else 47), dg i) := by simp [st, List.getD, show i < n + 1 by omega]
theorem window {y : Ctx} (l : y.length = 8203) : 8192 % 8 = 0 ∧ (∀ k, P.del k ≤ 8192) ∧ 8192 + 11 ≤ y.length ∧ y.length ≤ 8192 + 64 := by rw [l]; decide
theorem phi_eq (t : Tx) (y) : t.phi P y = (2 * t.cells.length + 3 + t.nX) * (1000 * 2 ^ t.e) := rfl
theorem sealed : Tw E Q (ObjA E Q) ((sealT E P [(x, tx)]).root E) ∧ All Q ((sealT E P [(x, tx)]).qs E) ∧ Q (auQ (ev E (tx.aQ E P x))) :=
  ⟨.sn (.sn (.p (.inl ⟨d0 tx, _, p0.1, inQ 2, rfl⟩)) (.p (.inl ⟨d1, _, p0.2, inQ 3, rfl⟩)) (inQ 10 (by decide) _ (.tail _ (.head _))))
    (.au oF (inQ 11 (by decide) _ (.head _))) (inQ 10 (by decide) _ (.head _)), inQ 10, inQ 11 (by decide) _ (.head _)⟩
theorem okTx {y : Ctx} (l : y.length = 8203) (g : ∀ i ≤ 8192, (y.getD i (Z, Z)).2 = dg i) (r : (y.getD 8192 (Z, Z)).1 = spine 47) : tx.OK E P Q (ObjA E Q) y := by
  have m : tx.m P y = tx.m P x := funext fun k => by rw [Tx.m, Tx.m, x, g (tx.h - P.del k) (Nat.sub_le 8192 _), st_get (i := tx.h - P.del k) (Nat.le_trans (Nat.sub_le 8192 _) (by decide))]
  have d : tx.ds P y = tx.ds P x := by simp only [Tx.ds, Tx.out, phi_eq]; rw [x, st_get (by decide), show tx.h = 8192 from rfl, r]; rfl
  have b : tx.bQ E P y = tx.bQ E P x := by simp only [Tx.bQ, m]
  have a : tx.aQ E P y = tx.aQ E P x := by simp only [Tx.aQ, b]
  have s : sealT E P [(y, tx)] = sealT E P [(x, tx)] := by simp only [sealT, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, d, a]
  have k : tx.tokQ E P y = tx.tokQ E P x := by simp only [Tx.tokQ, Tx.gQ, Tx.rung, phi_eq]
  have q : tx.Q E P y = tx.Q E P x := by simp only [Tx.Q, d, a, b, m, Tx.tokQ, Tx.gQ, Tx.rung, phi_eq]
  exact ⟨by rw [phi_eq]; decide, window l, .inr ⟨[(y, tx)], .head _, by rw [s, a]; exact sealed⟩, fun _ c m => by rw [k]; cases m; rfl, by rw [q]; exact inQ 9⟩
theorem okSt {c} (l : ¬ 8192 < c) : tx.OK E P Q (ObjA E Q) (st c 8202).ctx := okTx (st_len _ _) (fun i m => by rw [st_get (by omega)]) (by rw [st_get (by decide), if_neg l])
theorem nodup : (nfs tx.cells).Nodup := by decide +kernel
theorem tree_emp : ∀ k o, 2 ≤ o → tree E k lay o = emp k ∧ ∀ q ∈ treeQ E k lay o, ∃ j < k, q = ("nt", (emp j).l ++ (emp j).l)
  | 0, o, l => ⟨by simp [tree, lay, emp, show o ≠ 0 by omega, show o ≠ 1 by omega], nofun⟩
  | k+1, o, l => by
    have a := tree_emp k o l; have b := tree_emp k (o + 2 ^ k) (Nat.le_add_right_of_le l)
    simp only [tree, treeQ, a.1, b.1, emp, List.forall_mem_cons, List.forall_mem_append]
    exact ⟨trivial, ⟨k, by omega, rfl⟩, fun q m => (a.2 q m).imp fun _ z => ⟨by omega, z.2⟩, fun q m => (b.2 q m).imp fun _ z => ⟨by omega, z.2⟩⟩
theorem tree_spine : ∀ k, tree E (k + 1) lay 0 = spine k ∧ ∀ n ≥ k, ∀ q ∈ treeQ E (k + 1) lay 0, q ∈ treeL n
  | 0 => ⟨rfl, fun _ _ => List.forall_mem_singleton.2 (.head _)⟩
  | k+1 => by
    have a := tree_spine k; have b := tree_emp (k + 1) (0 + 2 ^ (k + 1)) (by have := Nat.two_pow_pos k; omega)
    rw [tree, treeQ, a.1, b.1]; refine ⟨rfl, fun n l => List.forall_mem_cons.2 ⟨.tail _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 l, .head _⟩), List.forall_mem_append.2 ⟨a.2 n (by omega), fun q m => ?_⟩⟩⟩
    obtain ⟨j, u, rfl⟩ := b.2 q m; exact .tail _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 (by omega), .tail _ (.head _)⟩)
theorem layIn (N) (i) : lay i ∈ (mintQ 0 0 mints).map (ev E) ++ N ∨ lay i = ev E emptyQ := by
  unfold lay; split; exact .inl (.head _); split; exact .inl (.tail _ (.head _)); exact .inr rfl
theorem closeQ {k M} (l : k ≤ 47) (m : All Q M) : All Q (emptyQ :: (M ++ treeQ E (k + 1) lay 0)) :=
  List.forall_mem_cons.2 ⟨inQ 0 (by decide) _ (.head _), List.forall_mem_append.2 ⟨m, fun q n => inQ 1 (by decide) q ((tree_spine k).2 47 l q n)⟩⟩
theorem mintsQ : All Q (mintQ 0 0 mints) := fun q m => inQ 0 (by decide) q (.tail _ m)
theorem blocks {A} : ∀ n ≤ 8202, Reach E P Q A (st 0 n)
  | 0, _ => by
    have := Reach.close (E := E) (P := P) (A := A) mints 0 lay (dg 0) .init (by decide) (by decide) (by simp [mints]) (by decide) (by simpa using layIn []) (closeQ (k := 47) (by omega) mintsQ)
    rwa [show E.depth = 47 + 1 from rfl, (tree_spine 47).1] at this
  | n+1, h => by
    have := Reach.close [] 0 lay (dg (n + 1)) (blocks (A := A) n (by omega)) (by rw [st_len]; omega) (by decide) (by simp) (by simp [st]) (layIn _) (closeQ (k := 47) (by omega) nofun)
    rw [show E.depth = 47 + 1 from rfl, (tree_spine 47).1] at this
    simpa [st, mintQ, List.range_succ] using this
theorem paid {A} (a : ∀ y, ObjA E Q y → A y) : ∃ s, Reach E P Q A s ∧ s.acc = [(x, tx)] ∧ s.pool = 1486000 ∧ s.filed = nfs tx.cells ∧ s.ctx = x ∧ (outQ 7000 (cms tx.cells)).map (ev E) ⊆ s.leaves :=
  ⟨_, .tx tx (blocks 8202 (by decide)) ((okSt (by decide)).mono (V := E.Vf) (fun _ => id) a) nodup fun _ _ => List.not_mem_nil, rfl, by decide, List.nil_append _, rfl, fun _ => List.mem_append_right _⟩
/-- all hypotheses of main hold on a chain with an accepted joint transaction; the pool is 1,500,000 less the fee and the bump, 7,000 each -/
theorem ex : Inj E Q ∧ ∃ s, Reach E P Q (ObjA E Q) s ∧ s.acc = [(x, tx)] ∧ s.pool = 1486000 := have ⟨s, a, b, c, _⟩ := paid fun _ => id; ⟨inj, s, a, b, c⟩
/-- a branch starts at height 64 and deepens the tree; the notes minted before it are spent after it -/
def br (t : Nat) : Br := ⟨E.Vf, 1, if t < 64 then 47 else 48, P⟩
theorem tree_at (b) {f} : ∀ k o, tree (E.at b) k f o = tree E k f o ∧ treeQ (E.at b) k f o = treeQ E k f o
  | 0, _ => ⟨rfl, rfl⟩
  | k+1, _ => by simp only [tree, treeQ, tree_at b k]; exact ⟨rfl, trivial⟩
theorem blocksB {A} : ∀ n ≤ 8202, ReachB E br Q A (st 64 n)
  | 0, _ => by
    have := ReachB.close (E := E) (br := br) (A := A) mints 0 lay (dg 0) .init rfl (by decide) (by decide) (by simp [mints]) (by decide) (by simpa using layIn [])
      ((tree_at _ _ _).2 ▸ closeQ (k := 46) (by omega) mintsQ)
    rwa [(tree_at _ _ _).1, show (br _).depth = 46 + 1 from rfl, (tree_spine 46).1] at this
  | n+1, h => by
    have d : (br (n + 1)).depth = (if n + 1 < 64 then 46 else 47) + 1 := by unfold br; split <;> rfl
    have := ReachB.close [] 0 lay (dg (n + 1)) (b := br (n + 1)) (blocksB (A := A) n (by omega)) (by rw [st_len]) (by rw [st_len]; omega) (by decide) (by simp) (by simp [st]) (layIn _)
      (by rw [(tree_at _ _ _).2, d]; exact closeQ (by split <;> omega) nofun)
    rw [(tree_at _ _ _).1, d, (tree_spine _).1] at this
    simpa [st, mintQ, List.range_succ] using this
theorem exB : ∃ s, ReachB E br Q (fun t => ObjA (E.at (br t)) Q) s ∧ s.acc = [((st 64 8202).ctx, tx)] ∧ s.pool = 1486000 :=
  ⟨_, .tx tx (blocksB 8202 (by decide)) rfl (by rw [st_len]; rfl) (by rw [st_len]; exact okSt (by decide)) nodup fun _ _ => List.not_mem_nil, rfl, by decide⟩
/-! Approvals -/
theorem parts {d w} (q : All Q (PQ E d w)) : Opens E Q w.a0.n ∧ Opens E Q w.a1.n ∧ All Q (com2Q E "cm" (cmM w.a0.v' d.nf0 w.a0.rcm' w.a0.pk') w.a0.s') ∧ All Q (com2Q E "cm" (cmM w.a1.v' d.nf1 w.a1.rcm' w.a1.pk') w.a1.s') ∧
    All Q (if d.first then [fgQ (ev E (cvQ E w.g1 w.s1)) (ev E (cvQ E w.g2 w.s2)), cvQ E w.g1 w.s1, cvQ E w.g2 w.s2] else [cvQ E w.u0 w.sIn]) := by
  simp only [All, PQ, Act.Q, List.forall_mem_append] at q; exact ⟨q.1.1.1.1.2.1.1, q.1.1.1.2.1.1, q.1.1.1.1.2.1.2, q.1.1.1.2.1.2, q.1.2⟩
/-- the screen of A's members: in 1,000,000, kept 574,000, named 400,000, cap 21,000, rest 5,000, which is the share -/
theorem press : (pA).On P x tx (1, 1) ∧ (pA).inn = 1000000 ∧ (pA).kept = 574000 ∧ (pA).named = 400000 ∧ (pA).rest = 5000 ∧ (pA).share = 5000 ∧ (pA).b = tx.unit P x :=
  ⟨⟨rfl, rfl, rfl, by rw [x, st_get (by decide)]; rfl⟩, by decide +kernel⟩
theorem pOK (j) (l : j < 2) : (pA j).OK E P Q :=
  have ⟨a, b, c, d, g⟩ := parts (inQ 2)
  ⟨⟨by show 1 < _; omega, inQ 11 (by decide) _ (.tail _ (.head _)), List.forall_mem_singleton.2 (Nat.le_refl 1)⟩, fun i _ z e => by
      obtain rfl : i = 0 := by have := bit_lt (n := 1) (m := 1) (by decide) z; omega
      cases e; exact ⟨⟨a, rfl, aA, .head _, rfl⟩, ⟨b, rfl, aA, .head _, rfl⟩, ⟨c, rfl⟩, d, rfl⟩,
    fun _ _ m => by cases m; exact ⟨w0.s1, w0.s2, g, rfl⟩, (by decide +kernel : (pA 0).rest ≤ (pA 0).share),
    ⟨.head _, fun _ _ => ⟨fun _ => ⟨rfl, by simp only [Opens, All, Note.Q, List.forall_mem_append] at a; exact List.forall_mem_append.2 ⟨a.1.2, a.2⟩⟩, nofun⟩⟩,
    fun _ => ⟨rfl, .inr rfl, .inr rfl⟩, ⟨aA, .head _, j, l, rfl⟩, List.forall_mem_singleton.2 (inQ 12)⟩
theorem msgs : mA = ev E (msgQ ((pA 0).m P) 1) ∧ mA ≠ Z ∧ (∀ k, (pA 0).m P = tx.m P x k → 1 = k ∧ dg 6976 = (x.getD (tx.h - P.del k) (Z, Z)).2) ∧ ∀ k, (pA 0).m P ≠ (bad .tie).m P x k := by decide +kernel
theorem euf (j) (l : j < 2) (m s) (e : E.Vf (aA.kd j) m s) : ∃ p ∈ [pA 0, pA 1], p.key = aA.kd j ∧ p.OK E P Q ∧ m = ev E (msgQ (p.m P) p.mask) :=
  have k : ∀ j < 2, ∀ r ∈ rows, r.1 = kd j → r.2 = mA := by decide +kernel
  ⟨pA j, by rcases j with _ | _ | _ <;> simp <;> omega, rfl, pOK j l, (k j l _ e.1 rfl).trans msgs.1⟩
theorem hon (j) (l : j < 2) : Honest E P Q [pA 0, pA 1] (fun _ => False) (aA.kd j) x tx :=
  ⟨fun m s e => .inl (euf j l m s e), List.forall_mem_cons.2 ⟨fun k e => ⟨(msgs.2.2.1 k e).1, rfl, (msgs.2.2.1 k e).2⟩,
    List.forall_mem_singleton.2 fun k e => ⟨(msgs.2.2.1 k e).1, rfl, (msgs.2.2.1 k e).2⟩⟩, fun _ => id⟩
/-- the hypotheses of no_theft, for A's note, with one member leaked -/
theorem ex_theft : ∃ s, Reach E P Q (ObjA E Q) s ∧ Opens E Q nA ∧ nA.nf E ∈ s.filed ∧ nA.pol = aA.pol E ∧ All Q (aA.qs E) ∧ [0].length < aA.t.toNat ∧
    ∀ u ∈ s.acc, ∀ j < aA.n, j ∉ [0] → Honest E P Q [pA 0, pA 1] (fun _ => False) (aA.kd j) u.1 u.2 :=
  have ⟨s, r, ac, _, fl, _⟩ := paid fun _ => id; ⟨s, r, (parts (inQ 2)).1, by rw [fl]; exact .head _, rfl, inQ 12, by decide, by rw [ac]; exact List.forall_mem_singleton.2 fun j l _ => hon j l⟩
/-- the hypotheses of cost -/
theorem ex_cost : (∃ s, Reach E P Q (ObjA E Q) s ∧ (x, tx) ∈ s.acc) ∧ (pA).OK E P Q ∧ (pA).On P x tx (1, 1) ∧ (pA).b = tx.unit P x :=
  have ⟨s, r, a, _⟩ := paid fun _ => id; ⟨⟨s, r, by rw [a]; exact .head _⟩, pOK 0 (by decide), press.1, rfl⟩
theorem pinsB (k) : ((st 64 8202).ctx.getD (tx.h - P.del k) (Z, Z)).2 = (x.getD (tx.h - P.del k) (Z, Z)).2 := by
  have l : tx.h - P.del k ≤ 8202 := Nat.le_trans (Nat.sub_le 8192 _) (by decide)
  rw [x, st_get l, st_get l]
/-- the hypotheses of no_theftB and costB, on the chain whose tree deepens between the mints and the payment -/
theorem ex_theftB : ∃ s, ReachB E br Q (fun t => ObjA (E.at (br t)) Q) s ∧ Opens E Q nA ∧ nA.nf E ∈ s.filed ∧ nA.pol = aA.pol E ∧ All Q (aA.qs E) ∧ [0].length < aA.t.toNat ∧
    (∀ u ∈ s.acc, ∀ j < aA.n, j ∉ [0] → Honest (E.at (br u.1.length)) (br u.1.length).par Q [pA 0, pA 1] (fun _ => False) (aA.kd j) u.1 u.2) ∧
    ∃ u ∈ s.acc, let b := br u.1.length; (pA).OK (E.at b) b.par Q ∧ (pA).On b.par u.1 u.2 (1, 1) ∧ (pA).b = u.2.unit b.par u.1 := by
  have m : tx.m P (st 64 8202).ctx = tx.m P x := funext fun k => by rw [Tx.m, Tx.m, pinsB]
  refine ⟨_, .tx tx (blocksB 8202 (by decide)) rfl (by rw [st_len]; rfl) (by rw [st_len]; exact okSt (by decide)) nodup fun _ _ => List.not_mem_nil,
    (parts (inQ 2)).1, .head _, rfl, inQ 12, by decide, List.forall_mem_singleton.2 fun j l _ => ?_, _, .head _, ?_⟩
  · have H := hon j l
    show Honest (E.at (br (st 64 8202).ctx.length)) P Q _ _ _ (st 64 8202).ctx tx
    rw [st_len]; exact ⟨H.euf, by rw [m]; simp only [pinsB]; exact H.b2, fun _ => id⟩
  · show (pA).OK (E.at (br (st 64 8202).ctx.length)) P Q ∧ (pA).On P (st 64 8202).ctx tx (1, 1) ∧ _
    rw [st_len]; exact ⟨pOK 0 (by decide), ⟨rfl, rfl, rfl, press.1.2.2.2.trans (pinsB 1).symm⟩, rfl⟩
/-! The full signature check -/
/-- the chain is also a run under the full check -/
theorem ex_full : ∃ s, Reach Full P Q (ObjA Full Q) s ∧ s.acc = [(x, tx)] := have ⟨s, r, a, _⟩ := paid fun _ => id; ⟨s, r.mono (fun _ => id) fun _ _ _ => And.right, a⟩
/-- under which every message has a signature, so that Honest needs the check cut down to the run -/
theorem not_honest : ¬ Honest Full P Q [pA 0, pA 1] (fun _ => False) (kd 0) x tx := fun H => by
  rcases H.euf Z _ (keys.1 ▸ sign_ok 0 Z) with ⟨p, m, -, -, e⟩ | ⟨_, _, f, _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> exact msgs.2.1 (msgs.1.trans e.symm)
  · exact f
/-- can_spend applies, on inputs that have no collision -/
theorem ex_spend : Inj Full Q ∧ ∃ s, Reach Full P Q (ObjA Full Q) s ∧ s.acc = [(x, req.tx Full P x)] :=
  have k : aA.pol Full ≠ Z ∧ climb Full nt (nA.lam Full) req.path 48 = spine 47 ∧ nA.nf Full ≠ w0.a1.n.nf Full ∧ nA.pol = aA.pol Full := by decide +kernel
  ⟨⟨inj.inj, inj.nz⟩, can_spend (E := Full) (s := st 0 8202) ((blocks 8202 (by decide)).mono (fun _ => id) fun _ _ _ => And.right) req (inQ 21) (by decide) (by decide) k.1 rfl (by decide)
    (List.forall_mem_cons.2 ⟨⟨by decide, keys.1.trans (sign_ok 0 _)⟩, List.forall_mem_singleton.2 ⟨by decide, keys.2.1.trans (sign_ok 1 _)⟩⟩) (window (st_len _ _)) (by decide)
    (by rw [st_get (by decide)]; exact k.2.1) ⟨k.2.2.2, k.2.2.2⟩ ⟨rfl, rfl, rfl⟩ (by decide) (by decide) ⟨List.not_mem_nil, List.not_mem_nil, k.2.2.1⟩⟩
/-- the check cut down to the one signature of the attestation -/
abbrev Att : Env := { E with Vf := fun k m s => (k, m, s) = (kd 2, uS.msg, uS.g.sig) }
/-- the hypotheses of attest -/
theorem ex_attest : ObjP Att Q (ev Att d1.Q) ∧ uS.rk 0 = d1.rk ∧ ObjA Att Q (ev Att (snQ (ev Att (partQ 1 (ev Att (scQ fun _ => dg 900)) (ev Att (rQ uS.rk)))) Z)) ∧
    All Q [d1.Q, snQ (ev Att (partQ 1 (ev Att (scQ fun _ => dg 900)) (ev Att (rQ uS.rk)))) Z, partQ 1 (ev Att (scQ fun _ => dg 900)) (ev Att (rQ uS.rk)), scQ fun _ => dg 900, rQ uS.rk] ∧ Opens Att Q nB ∧ nB.nf Att = d1.nf0 ∧
    Inj Att Q ∧ Sig (kd 2) uS.msg uS.g.sig :=
  have c : Closes uS := by decide +kernel
  have q := inQ 22
  ⟨ObjP.mono (E := E) (fun _ => id) (.inl ⟨d1, _, p0.2, inQ 3, rfl⟩), rfl,
    ObjA.au_kept (E := Full) (V := Att.Vf) (w := uS) .null ⟨nofun, rfl, rfl, row (E := Full) c.1 (keys.2.2.trans (sign_ok 2 _)), fun _ => ⟨rfl, by decide, c.2.1, rfl, low (by decide) c.2.2⟩⟩ (fun _ _ => rfl) q,
    List.forall_mem_cons.2 ⟨inQ 3 (by decide) _ (.head _), List.forall_mem_cons.2 ⟨q _ (.head _), List.forall_mem_cons.2 ⟨q _ (.tail _ (.head _)),
      List.forall_mem_cons.2 ⟨q _ (.tail _ (.tail _ (.tail _ (.head _)))), List.forall_mem_singleton.2 (q _ (.tail _ (.tail _ (.head _))))⟩⟩⟩⟩,
    (parts (inQ 3)).1, p0.2.act0.S1.1, ⟨inj.inj, inj.nz⟩, keys.2.2.trans (sign_ok 2 _)⟩
/-! Changed witnesses are refused: a gate above output 0, a broken link, one unit too much, a repeated signer, a foreign key, a payment shown as kept. -/
theorem neg : ¬ PRel E { d0 tx with lkIn := ev E (fgQ (ev E (cvQ E 7000 w0.s1)) (ev E (cvQ E 595001 w0.s2))) } { w0 with g2 := 595001 } ∧ ¬ PRel E d1 { w1 with u0 := top - 1, u1 := top + 1999, u2 := top + 1999 } ∧
    ¬ PRel E { d0 tx with out := 7001 } w0 ∧ ¬ SgRel E1 mA (sg aA 0 0 false mA) (ok aA 1 1) (ok aA 0 1) ∧ ¬ SgRel E1 mA (sg aB 0 2 false mA) (ok aA 1 0) (ok aA 0 1) ∧ w0.a1.pk' ≠ pkOf nA := by decide +kernel
/-! Each variant loses, although Inj holds -/
theorem attacks : ∀ r ∈ [Rule.member, .range, .balance, .fresh, .tie], PRelX E r (d0 (bad r)) (wit r) ∧ ¬ (r ≠ .fresh ∧ PRel E (d0 (bad r)) (wit r)) ∧ (nfs (bad r).cells).Nodup ∧
    (∀ N ∈ [loot r, change], N.nf E ∉ nfs tx.cells ++ nfs (bad r).cells) ∧ (loot r).lam E ≠ change.lam E ∧
    (loot r).lam E ∈ (outQ 0 (cms (bad r).cells)).map (ev E) ∧ change.lam E ∈ (outQ 7000 (cms tx.cells)).map (ev E) := by decide +kernel
theorem lax {r A s} (m : r ∈ [Rule.member, .range, .balance, .fresh, .tie]) (q : All Q (badQ r)) (R : Reach E P Q A s) (c : s.ctx = x) (a : A (ev E ((bad r).aQ E P x))) (f : r = .fresh ∨ s.filed = []) :
    ∃ s', Lax E P Q A r s' ∧ s'.pool = s.pool - 5000 ∧ s'.filed = s.filed ++ nfs (bad r).cells ∧ s'.acc = s.acc ++ [(x, bad r)] ∧ (loot r).lam E ∈ s'.leaves ∧ s.leaves ⊆ s'.leaves ∧ Opens E Q (loot r) := by
  simp only [All, badQ, List.forall_mem_append] at q; have z : (bad r).rung P s.ctx = 0 := Nat.zero_mul _
  exact ⟨_, .tx (bad r) R ⟨nofun, by show 1 ≤ _; omega, by show 0 < _; omega, by show 20000 < _; omega⟩ (window (by rw [c]; exact st_len _ _))
    (by rw [c]; exact List.forall_mem_singleton.2 ⟨_, (attacks r m).1, q.1.1⟩) (by rw [c]; exact a) (fun z => absurd rfl z) (by rw [c]; exact q.1.2)
    (attacks r m).2.2.1 (f.imp_right fun e _ _ => by rw [e]; exact List.not_mem_nil), by simp only [z, Tx.out, phi_eq]; rfl, rfl, by rw [c],
    List.mem_append_right _ (by rw [z]; exact (attacks r m).2.2.2.2.2.1), fun _ => List.mem_append_left _, q.2⟩
/-- without membership, the range of outputs, balance or the test of nullifiers, notes worth more than the pool can be opened -/
theorem needs : ∀ r ∈ [Rule.member, .range, .balance, .fresh], ∃ s, Lax E P Q (fun _ => True) r s ∧ Inflated E Q s := by
  have one : ∀ r (m : r ∈ [Rule.member, .range, .balance, .fresh, .tie]), All Q (badQ r) → (loot r).val = 2000000 → ∃ s, Lax E P Q (fun _ => True) r s ∧ Inflated E Q s := fun r m q v => by
    obtain ⟨s, a, b, c, -, d, -, e⟩ := lax (A := fun _ => True) m q (blocks 8202 (by decide)) rfl trivial (.inr rfl)
    exact ⟨s, a, [loot r], List.pairwise_singleton _ _, List.forall_mem_singleton.2 ⟨e, d, fun z => (attacks r m).2.2.2.1 _ (.head _) (by rw [c] at z; exact List.mem_append_right _ z)⟩, by rw [b, List.map_singleton, v]; decide⟩
  simp only [List.forall_mem_cons]; refine ⟨one _ (by decide) (inQ 16) rfl, one _ (by decide) (inQ 17) rfl, one _ (by decide) (inQ 18) rfl, ?_, nofun⟩
  obtain ⟨s0, r, -, p, fl, cx, lv⟩ := paid (A := fun _ => True) fun _ _ => trivial
  obtain ⟨s, a, b, c, -, d, e, f⟩ := lax (r := .fresh) (by decide) (inQ 19) r cx trivial (.inl rfl)
  have k := attacks .fresh (by decide); rw [fl] at c
  exact ⟨s, a, [loot .fresh, change], List.pairwise_pair.2 k.2.2.2.2.1, List.forall_mem_cons.2 ⟨⟨f, d, by rw [c]; exact k.2.2.2.1 _ (.head _)⟩,
    List.forall_mem_singleton.2 ⟨inQ 14, e (lv k.2.2.2.2.2.2), by rw [c]; exact k.2.2.2.1 _ (.tail _ (.head _))⟩⟩, by rw [b, p]; decide⟩
/-- if P does not open rk, B alone spends A's note: both of A's keys are honest, and neither approved the transaction -/
theorem needs_tie : ∃ s, Lax E P Q (ObjA E Q) .tie s ∧ nA.nf E ∈ s.filed ∧ ∀ u ∈ s.acc, (∀ j < aA.n, Honest E P Q [pA 0, pA 1] (fun _ => False) (aA.kd j) u.1 u.2) ∧ ∀ p ∈ [pA 0, pA 1], p.eff ≠ u.2.toEff := by
  obtain ⟨s, a, -, b, c, -⟩ := lax (r := .tie) (by decide) (inQ 20) (blocks 8202 (by decide)) rfl oT (.inr rfl)
  refine ⟨s, a, b ▸ .head _, c ▸ List.forall_mem_singleton.2 ⟨fun j l => ⟨fun m s e => .inl (euf j l m s e), ?_, fun _ => id⟩, ?_⟩⟩ <;> simp only [List.forall_mem_cons]
  · exact ⟨fun k e => absurd e (msgs.2.2.2 k), fun k e => absurd e (msgs.2.2.2 k), nofun⟩
  · exact ⟨fun e => absurd (congrArg (·.cells.length) e) (by decide), fun e => absurd (congrArg (·.cells.length) e) (by decide), nofun⟩
/-- the rules of the chain, with a check that accepts every valid signature of B and none of A -/
def onlyB : Br := ⟨fun k m s => k = kd 2 ∧ Sig k m s, 1, 48, P⟩
/-- the payment is a run, and the root of its authority proof an object, under the check that reads no signature, and the root is one under the full check; with B's signatures alone it is none -/
theorem needs_sig : (∃ s, Reach E1 P Q (ObjA E1 Q) s ∧ nA.nf E ∈ s.filed) ∧ ObjA E1 Q (ev E (tx.aQ E P x)) ∧ ObjA Full Q (ev E (tx.aQ E P x)) ∧ ¬ ObjA (E.at onlyB) Q (ev E (tx.aQ E P x)) := by
  obtain ⟨s, r, -, -, fl, -⟩ := paid fun _ => id
  refine ⟨⟨s, r.mono (fun _ => id) fun _ _ _ _ => trivial, by rw [fl]; exact .head _⟩, oF.mono (fun _ => id) fun _ _ _ _ => trivial, oF.mono (fun _ => id) fun _ _ _ => And.right, fun a => ?_⟩
  have t : tx.OK E P Q (ObjA E Q) x := okSt (c := 0) (by decide)
  have k : ∀ j < 2, kd j ≠ kd 2 := by decide
  have t : tx.OK (E.at onlyB) onlyB.par Q (ObjA (E.at onlyB) Q) x := ⟨t.c1, t.c2, .inl ⟨List.forall_mem_cons.2 ⟨ObjP.mono (E := E) (V := onlyB.Vf) (fun _ => id) (.inl ⟨d0 tx, _, p0.1, inQ 2, rfl⟩),
    List.forall_mem_singleton.2 (ObjP.mono (E := E) (V := onlyB.Vf) (fun _ => id) (.inl ⟨d1, _, p0.2, inQ 3, rfl⟩))⟩, a⟩, t.tok, t.q⟩
  obtain ⟨_, _, m, -⟩ := theft_at (log := []) (att := fun _ => False) (a := aA) (leak := []) inj t (parts (inQ 2)).1 (.head _) rfl (inQ 12) (by decide)
    fun j l _ => ⟨fun _ _ e => absurd e.1 (k j l), nofun, fun _ => id⟩
  cases m
end SealedCell.Chain
