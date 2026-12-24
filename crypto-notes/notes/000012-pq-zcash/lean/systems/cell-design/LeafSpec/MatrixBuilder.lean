import CircuitAlgebra.WitnessTapes
import LeafSpec.Blake3LeafSpec
/-! A circuit builder whose every step looks its rows up in the given matrices and returns a proof of what they imply. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Leaf
open TowerField RowChecker
def cp (f : T → K) (l : Lc) : Lc := l.map fun e => (e.1, kT (f e.2))
def split (r : RowChecker.Row) : List RowChecker.Row := if r.ps.all (fun p => cp T.c0 p.1 = p.1) then [T.c0, T.c1, T.c2].map fun f => ⟨r.ps.map fun p => (p.1, cp f p.2), cp f r.c⟩ else [r]
def raw (g : Glue) : List RowChecker.Row := ⟨[], []⟩ :: (g.mul.map (fun r => mulR r.1 r.2.1 r.2.2) ++ g.dot.map (fun r => ⟨r.1, r.2⟩) ++ g.lin.map fun l => ⟨[], l⟩)
/-- the K-components of all rows whose left factors lie in K, and every other row whole, normalised -/
def tableK (g : Glue) : Array RowChecker.Row := (((raw g).flatMap split).map normR).toArray
theorem split_holds (w) (r : RowChecker.Row) (h : r.Holds w) : ∀ s ∈ split r, s.Holds w := by
  intro s hs; unfold split at hs; split at hs
  · next a =>
    have k : ∀ ps : List (Lc × Lc), ps.all (fun p => cp T.c0 p.1 = p.1) → dotv w (ps.map fun p => (p.1, cp T.c0 p.2)) = kT (dotv w ps).c0 ∧
        dotv w (ps.map fun p => (p.1, cp T.c1 p.2)) = kT (dotv w ps).c1 ∧ dotv w (ps.map fun p => (p.1, cp T.c2 p.2)) = kT (dotv w ps).c2 := by
      intro ps; induction ps with
      | nil => intro _; exact ⟨rfl, rfl, rfl⟩
      | cons p l ih =>
        intro a; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at a
        have e : lcv w p.1 = kT (lcv w p.1).c0 := by conv_lhs => rw [← a.1]; exact (comps w p.1).1
        have c := comps w p.2
        simp only [List.map_cons, dotv, ih a.2]; unfold cp; rw [c.1, c.2.1, c.2.2, e]; simp [kT, fadd, fmul]
    have k := k _ a; have c := comps w r.c; unfold RowChecker.Row.Holds at h
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> unfold RowChecker.Row.Holds <;> simp only [k, h] <;> simp only [cp, c]
  · simp only [List.mem_singleton] at hs; exact hs ▸ h
theorem tableK_holds {g : Glue} {w} (h : g.Sat w) : ∀ r ∈ tableK g, r.Holds w := by
  intro r hr
  simp only [tableK, List.mem_toArray, List.mem_map, List.mem_flatMap] at hr
  obtain ⟨r, ⟨s, hs, hr⟩, rfl⟩ := hr
  rw [holds_norm]; refine split_holds w s ?_ r hr
  simp only [raw, List.mem_cons, List.mem_append, List.mem_map] at hs
  rcases hs with rfl | (⟨r, m, rfl⟩ | ⟨r, m, rfl⟩) | ⟨l, m, rfl⟩
  · rfl
  · exact (holds_mul ..).2 (h.1 r m)
  · exact h.2.2 r m
  · exact (h.2.1 l m).symm

structure Kv where
  c : K
  t : List (Nat × K)
deriving Inhabited
abbrev Wv := Nat → K
def kmF (a b : K) : K := (kU ⟨a⟩ ⟨b⟩).toBitVec
@[csimp] theorem kmul_fast : @kmul = @kmF := by funext a b; exact (kU_eq ⟨a⟩ ⟨b⟩).symm
def evl (w : Wv) : List (Nat × K) → K
  | [] => 0
  | e :: l => kmul e.2 (w e.1) ^^^ evl w l
@[irreducible] def Kv.e (x : Kv) (w : Wv) : K := x.c ^^^ evl w x.t
def km (a b : K) : K := if a = 1 then b else (kU ⟨a⟩ ⟨b⟩).toBitVec
theorem km_eq (a b) : km a b = kmul a b := by unfold km; split; · next h => subst h; exact (one_kmul _).symm
                                              · exact kU_eq _ _
def ck (a : K) : Kv := ⟨a, []⟩
def vr (c : Nat) : Kv := ⟨0, [(c, 1)]⟩
instance : XorOp Kv := ⟨fun a b => ⟨a.c ^^^ b.c, a.t ++ b.t⟩⟩
def Kv.sc (x : Kv) (a : K) : Kv := ⟨km x.c a, x.t.map fun e => (e.1, km e.2 a)⟩
macro "kf" : tactic => `(tactic| (apply iK_inj; simp only [iK_xor, iK_mul, iK_zero, iK_one, BitVec.ofNat_eq_ofNat]))
@[simp] theorem e_ck (a w) : (ck a).e w = a := by unfold Kv.e; simp [ck, evl]
theorem e_vr (a w) : (vr a).e w = w a := by unfold Kv.e; simp [vr, evl]
@[simp] theorem e_xor (a b : Kv) (w) : (a ^^^ b).e w = a.e w ^^^ b.e w := by
  have : ∀ l m, evl w (l ++ m) = evl w l ^^^ evl w m := by intro l m; induction l <;> simp_all [evl, BitVec.xor_assoc]
  unfold Kv.e; show (a.c ^^^ b.c) ^^^ evl w (a.t ++ b.t) = _; rw [this]; kf; ring
@[simp] theorem e_sc (x : Kv) (a w) : (x.sc a).e w = kmul (x.e w) a := by
  have : ∀ l, evl w (l.map fun e => (e.1, km e.2 a)) = kmul (evl w l) a := by
    intro l; induction l with
    | nil => simp [evl]
    | cons e l ih => simp only [List.map_cons, evl, ih]; rw [km_eq]; kf; ring
  unfold Kv.e; simp only [Kv.sc, this]; rw [km_eq]; kf; ring
def D.e (x : D Kv) (w : Wv) : Dg := ⟨x.a.e w, x.b.e w, x.c.e w, x.d.e w⟩
def cd (x : Dg) : D Kv := ⟨ck x.a, ck x.b, ck x.c, ck x.d⟩
@[simp] theorem e_cd (x w) : (cd x).e w = x := by simp [cd, D.e]
def ev (w : Wv) (l : List Kv) : List K := l.map (·.e w)
@[simp] theorem ev_l (x : D Kv) (w) : ev w x.l = (x.e w).l := rfl
@[simp] theorem ev_app (w a b) : ev w (a ++ b) = ev w a ++ ev w b := List.map_append
@[simp] theorem ev_cons (w a b) : ev w (a :: b) = a.e w :: ev w b := rfl
@[simp] theorem ev_nil (w) : ev w [] = [] := rfl
@[simp] theorem ev_len (w a) : (ev w a).length = a.length := List.length_map _
@[simp] theorem ev_drop (w a n) : ev w (a.drop n) = (ev w a).drop n := List.map_drop
theorem ev_flat (w) (f : Nat → List Kv) (l : List Nat) : ev w (l.flatMap f) = l.flatMap fun i => ev w (f i) := List.map_flatMap

class Ctx where
  (o zb cap : Nat)
  R : Array RowChecker.Row
  cols : Array Nat
  find : RowChecker.Row → Nat
  BS : (Nat → K) → Prop
  /-- false for wide shapes: no adder -/
  alu : Bool
structure St where
  (i nh na : Nat)
  used : Array Bool
abbrev M := StateT St (Except String)
variable [X : Ctx]
def BK (alu : Bool) (z : Nat → K) : Prop := Block.HashRel z ∧ Block.SelRel z ∧ (alu → Block.AluRel z)
omit X in theorem BK.of {a z} (h : Block.Sat z) : BK a z := let k := (Block.sat_iff z).1 h; ⟨k.2.1, k.2.2.1, fun _ => k.2.2.2⟩
omit X in theorem hash_rel (z) (h : Block.HashRel z) (h1 : (z 167).getLsbD 56 = true) : Bits.halves z 368 8 =
    BlakeCompression.compress (Bits.halves z 352 8) (Bits.halves z 336 16) (z 166) (Bits.half z 334 &&& 0xff#32) (Bits.half z 335 &&& 0xff#32) := by
  unfold Block.HashRel Block.iv Block.oneBit at h; simpa [h1, BlakeCompression.compress] using h
def V (w : Wv) : Prop := w X.o = 1#64 ∧ (∀ b, X.zb ≤ b → b < X.cap → BK X.alu (blk w b)) ∧ (∀ r ∈ X.R, r.Holds w) ∧ ∀ b, X.zb ≤ b → b < X.cap → X.BS (blk w b)
abbrev G (α : Type) (P : α → Wv → Prop) := M {a : α // ∀ w, V w → P a w}
abbrev C (P : Wv → Prop) := M (PLift (∀ w, V w → P w))
open Lean Elab Tactic Meta in
/-- intro w hw and specialise every fact of the form ∀ w, V w → _ -/
elab "sp" : tactic => do
  let (fs, g) ← (← getMainGoal).introN 2 [`w, `hw]
  let mut g := g
  for d in ← g.withContext getLCtx do
    if d.isImplementationDetail then continue
    if let .forallE _ _ (.forallE _ t _ _) _ := (← instantiateMVars d.type).headBeta then
      if t.isAppOf ``V then
        let e := mkApp2 d.toExpr (.fvar fs[0]!) (.fvar fs[1]!)
        let ty ← g.withContext do Core.betaReduce (← inferType e)
        let (_, g') ← (← g.assert d.userName ty e).intro1P
        g ← g'.tryClear d.fvarId
  replaceMainGoal [g]
  evalTactic (← `(tactic| try dsimp only at *))
def toL (x : Kv) : Lc := (X.o, kT x.c) :: x.t.map fun e => (e.1, kT e.2)
theorem lcv_toL {w} (h : V w) (x) : lcv w (toL x) = kT (x.e w) := by
  have : ∀ l : List (Nat × K), lcv w (l.map fun e => (e.1, kT e.2)) = kT (evl w l) := by
    intro l; induction l with
    | nil => rfl
    | cons e l ih => rw [List.map_cons, lcv_cons, ih, kT_mul, kT_add]; rfl
  unfold Kv.e; rw [toL, lcv_cons, this, kT_mul, kT_add, h.1, kmul_one]
def dot (w : Wv) : List (Kv × Kv) → K
  | [] => 0
  | p :: l => kmul (p.1.e w) (p.2.e w) ^^^ dot w l
def req (ps : List (Kv × Kv)) (c : Kv) : C fun w => dot w ps = c.e w := do
  let r := normR ⟨ps.map fun p => (toL p.1, toL p.2), toL c⟩
  let j := X.find r
  if h : X.R[j]? = some r then
    modify fun s => { s with used := s.used.setIfInBounds j true }
    pure ⟨fun w hw => by
      have := (holds_norm w _).1 (hw.2.2.1 r (Array.mem_of_getElem? h))
      unfold RowChecker.Row.Holds at this; rw [lcv_toL hw] at this; apply kT_inj; rw [← this]; clear this h
      induction ps with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons, dotv, dot, lcv_toL hw, ← ih, kT_mul, kT_add]⟩
  else let s ← get; throw s!"row missing at word {s.i} hash {s.nh} alu {s.na}"
omit X in theorem xz {a b : K} : a ^^^ b = 0#64 ↔ a = b := BitVec.xor_eq_zero_iff
def nw : M Kv := modifyGet fun s => (vr (X.cols.getD s.i 0), { s with i := s.i + 1 })
def nd : M (D Kv) := do let a ← nw; let b ← nw; let c ← nw; let d ← nw; pure ⟨a, b, c, d⟩
def eqk (a b : Kv) : C fun w => a.e w = b.e w := do let ⟨h⟩ ← req [] (a ^^^ b); pure ⟨by sp; simpa [dot, xz] using h.symm⟩
def enf (a b c : Kv) : C fun w => kmul (a.e w) (b.e w) = c.e w := do let ⟨h⟩ ← req [(a, b)] c; pure ⟨by sp; simpa [dot] using h⟩
def eqd (x y : D Kv) : C fun w => x.e w = y.e w := do
  let ⟨a⟩ ← eqk x.a y.a; let ⟨b⟩ ← eqk x.b y.b; let ⟨c⟩ ← eqk x.c y.c; let ⟨d⟩ ← eqk x.d y.d; pure ⟨by sp; simp [D.e, a, b, c, d]⟩
def mulk (a b : Kv) : G Kv fun r w => r.e w = kmul (a.e w) (b.e w) := do let r ← nw; let ⟨h⟩ ← enf a b r; pure ⟨r, by sp; exact h.symm⟩
def vd (n : Nat) : D Kv := ⟨vr n, vr (n+1), vr (n+2), vr (n+3)⟩
def okf (len fl : Nat) (c : K) : Bool := c.getLsbD 56 && c.extractLsb' 0 32 &&& 0xff#32 == .ofNat 32 len && c.extractLsb' 32 32 &&& 0xff#32 == .ofNat 32 fl
omit X in theorem cmp8 (t len fl k) (m : List K) : cmp t len fl k m = cmp t len fl k ((ofL m).l ++ (ofL (m.drop 4)).l) := by
  unfold cmp; simp [List.range, List.range.loop, ofL, D.l]
/-- one block: its output, and its cur words -/
def block (t ctl : Kv) (k p q : D Kv) : G (D Kv × D Kv) fun r w => (∀ len fl, okf len fl (ctl.e w) → r.1.e w = cmp (t.e w) len fl (k.e w) ((p.e w).l ++ (q.e w).l)) ∧
    ∀ u < 12, (ctl.e w).getLsbD (57 + u / 2) → ((k.e w).l ++ (p.e w).l ++ (q.e w).l).getD u 0 = (r.2.e w).l.getD (u % 4) 0 := do
  let b ← modifyGet fun s => (s.nh, { s with nh := s.nh + 1 })
  if hb : X.zb ≤ b ∧ b < X.cap then
    let ⟨hk⟩ ← eqd (vd (256*b+176)) k; let ⟨hp⟩ ← eqd (vd (256*b+168)) p; let ⟨hq⟩ ← eqd (vd (256*b+172)) q
    let ⟨ht⟩ ← eqk (vr (256*b+166)) t; let ⟨hc⟩ ← eqk (vr (256*b+167)) ctl
    pure ⟨(vd (256*b+184), vd (256*b+180)), by
      sp; rw [← hk, ← hp, ← hq, ← ht, ← hc]; simp only [vd, D.e, e_vr, D.l]
      have s := hw.2.1 b hb.1 hb.2
      refine ⟨fun len fl hc => ?_, fun u hu x => ?_⟩
      · simp only [okf, Bool.and_eq_true, beq_iff_eq] at hc
        have a : flat [w (256*b+184), w (256*b+185), w (256*b+186), w (256*b+187)] = BlakeCompression.compress (flat [w (256*b+176), w (256*b+177), w (256*b+178), w (256*b+179)])
          (flat [w (256*b+168), w (256*b+169), w (256*b+170), w (256*b+171), w (256*b+172), w (256*b+173), w (256*b+174), w (256*b+175)]) (w (256*b+166))
          ((w (256*b+167)).extractLsb' 0 32 &&& 0xff#32) ((w (256*b+167)).extractLsb' 32 32 &&& 0xff#32) := hash_rel _ s.1 hc.1.1
        rw [hc.1.2, hc.2] at a
        unfold cmp; refine Eq.trans ?_ (congrArg (fun x => ofL (unflat x)) a)
        simp [flat, unflat, join, ofL, -BitVec.extractLsb'_zero]
      · have := (s.2.1 u hu x).symm
        interval_cases u <;> exact this⟩
  else throw "block"
def lD (m : List Kv) : D Kv := ⟨m.getD 0 (ck 0), m.getD 1 (ck 0), m.getD 2 (ck 0), m.getD 3 (ck 0)⟩
omit X in theorem e_lD (m w) : (lD m).e w = ofL (ev w m) := by
  have : ∀ i, (m.getD i (ck 0)).e w = (ev w m).getD i 0 := by intro i; simp only [ev, List.getD_eq_getElem?_getD, List.getElem?_map]; cases m[i]? <;> simp
  simp only [lD, D.e, ofL, this]
def cmpG (t : Kv) (len fl : Nat) (k : D Kv) (m : List Kv) : G (D Kv) fun r w => r.e w = cmp (t.e w) len fl (k.e w) (ev w m) := do
  let c := n64 (1 <<< 56 + fl <<< 32 + len)
  if hc : okf len fl c then
    let ⟨r, h⟩ ← block t (ck c) k (lD m) (lD (m.drop 4)); pure ⟨r.1, by sp; rw [cmp8, h.1 len fl (by simpa using hc), e_lD, e_lD, ev_drop]⟩
  else throw "ctl"
def hG (t : Kv) (k : D Kv) (m : List Kv) : G (D Kv) fun r w => r.e w = h (t.e w) (k.e w) (ev w m) := cmpG t 64 27 k m
/-- h with selection: e has one bit per 128-bit half of the input -/
def selG (t e : Kv) (k p q cur : D Kv) : G (D Kv) fun r w => ∀ n : Nat, n ∈ [3, 12, 48, 4, 8, 16, 32] → e.e w = n64 n → r.e w = h (t.e w) (k.e w) ((p.e w).l ++ (q.e w).l) ∧
    (n = 3 → cur.e w = k.e w) ∧ (n = 12 → cur.e w = p.e w) ∧ (n = 48 → cur.e w = q.e w) ∧ (n = 4 → lb (cur.e w) = (p.a.e w, p.b.e w)) ∧ (n = 8 → (cur.c.e w, cur.d.e w) = (p.c.e w, p.d.e w)) ∧
    (n = 16 → lb (cur.e w) = (q.a.e w, q.b.e w)) ∧ (n = 32 → (cur.c.e w, cur.d.e w) = (q.c.e w, q.d.e w)) := do
  let ⟨r, h⟩ ← block t (ck 0x100001b00000040 ^^^ e.sc 0x200000000000000) k p q
  let ⟨hc⟩ ← eqd r.2 cur
  pure ⟨r.1, by
    sp; intro n hn he; rw [e_xor, e_sc, e_ck, he, hc] at h
    have a : ∀ n ∈ [3, 12, 48, 4, 8, 16, 32], okf 64 27 (0x100001b00000040 ^^^ kmul (n64 n) 0x200000000000000) ∧
      ∀ u < 12, (0x100001b00000040 ^^^ kmul (n64 n) 0x200000000000000 : K).getLsbD (57 + u / 2) = n.testBit (u / 2) := by decide +kernel
    have s := fun u hu x => (h.2 u hu (((a n hn).2 u hu).trans x)).symm
    refine ⟨h.1 _ _ (a n hn).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact D.ext (s 0 (by omega) rfl) (s 1 (by omega) rfl) (s 2 (by omega) rfl) (s 3 (by omega) rfl)
    · exact D.ext (s 4 (by omega) rfl) (s 5 (by omega) rfl) (s 6 (by omega) rfl) (s 7 (by omega) rfl)
    · exact D.ext (s 8 (by omega) rfl) (s 9 (by omega) rfl) (s 10 (by omega) rfl) (s 11 (by omega) rfl)
    · exact Prod.ext (s 4 (by omega) rfl) (s 5 (by omega) rfl)
    · exact Prod.ext (s 6 (by omega) rfl) (s 7 (by omega) rfl)
    · exact Prod.ext (s 8 (by omega) rfl) (s 9 (by omega) rfl)
    · exact Prod.ext (s 10 (by omega) rfl) (s 11 (by omega) rfl)⟩
def alu (x y cin : Kv) : G (Kv × Kv × Kv) fun r w => r.2.2.e w = x.e w &&& y.e w ∧ ∀ c : Bool, cin.e w = bitK c →
    (r.1.e w).toNat = ((x.e w).toNat + (y.e w).toNat + c.toNat) % 2 ^ 64 ∧ r.2.1.e w = bitK (decide ((x.e w).toNat + (y.e w).toNat + c.toNat ≥ 2 ^ 64)) := do
  let b ← modifyGet fun s => (s.na, { s with na := s.na + 1 })
  if hb : X.zb ≤ b ∧ b < X.cap ∧ X.alu then
    let ⟨hx⟩ ← eqk (vr (256*b+188)) x; let ⟨hy⟩ ← eqk (vr (256*b+189)) y
    let co := vr (256*b+191) ^^^ cin.sc 2; let ⟨hc⟩ ← enf co co co
    pure ⟨(vr (256*b+188) ^^^ vr (256*b+189) ^^^ vr (256*b+190), co, vr (256*b+192)), by
      sp; rw [← hx, ← hy]; simp only [co, e_xor, e_sc, e_vr, kmul_idem] at hc ⊢
      obtain ⟨a1, a2, -, a4⟩ := (hw.2.1 b hb.1 hb.2.1).2.2 hb.2.2
      simp only [blk, Block.cin] at a1 a2 a4
      refine ⟨a4, fun c e => ?_⟩; rw [e] at hc ⊢; rw [a1]
      have s : ∀ k a, w (256*b+191) ^^^ a = k → w (256*b+191) = k ^^^ a := fun k a x => by rw [← x, BitVec.xor_assoc]; simp
      have t : (w (256*b+191)).getLsbD 1 = c ∧ w (256*b+191) ^^^ kmul (bitK c) 2 = bitK ((w (256*b+191)).getLsbD 0) := by
        rcases hc with hc | hc <;> rw [s _ _ hc] <;> cases c <;> decide +kernel
      obtain ⟨rfl, t⟩ := t; refine ⟨?_, t.trans (congrArg bitK a2)⟩; cases (w (256*b+191)).getLsbD 1 <;> simp [BitVec.toNat_add]⟩
  else throw "alu"
end Leaf
