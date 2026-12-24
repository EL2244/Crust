import InBand.CheckedSymbolicPlay
import Ledger.SimulationTheorem
/-! Kernel runs on the toy hash: the game is played, each clause is needed, the premises of the theorem can be met. -/
namespace PrivacyGame.PrimeChecked.Run
open PrunedLedger Hide
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
def ω : K Tag Nat → Nat | .atom i => 1000 + i | .call t a => ToySizeRuns.H t a
/-- E = 2; an answer is accepted if it lists the words of the request and none is on L -/
def P : Par := ⟨2, 0, 0, 100, 9, 24, (·.headD 0), fun _ => none, fun Y => Y.sg.names.Pairwise (· < ·) ∧ (Y.sg.names = [] → Y.sg.v = 0), fun _ => true,
  fun q y L => y = q.map (·.2) ∧ ∀ v ∈ y, v ∉ vals L.flatten, fun p _ s => s = [p.2.2], false⟩
@[reducible] def dial (ep : Bool) (kx : Nat → Nat := id) : Dial :=   -- info is expiry :: ids; id i < 3 is signed by account i
  ⟨ep, fun a => (1, 1, 70 + a), fun l => l.tail.map fun i => (i, if i < 3 then some i else none), kx⟩
abbrev G := sig 3
/-- A outputs true iff every answer is of the kind that the script expects -/
def Scr (α : Type) := (α → Adv G) → Adv G
instance : Monad Scr where
  pure a k := k a
  bind m f k := m fun a => f a k
def Scr.adv (m : Scr Unit) : Adv G := m fun _ => .out true
def want (c : Bool) : Scr Unit := fun k => if c then k () else .out false
def ask {α} (q : Query G) (f : Ans G → Option α) : Scr α := fun k => .query q fun a => (f a).elim (.out false) k
def call (c : Own) : Scr (Nat × Multiset Obj) := Adv.call (G := G) c
def two {α} (a b : α) : Bool → α := (cond · b a)
def bij (l : List (Nat × List Nat)) : Bij := fun u j => ((l.lookup u).getD []).getD j j
/-- the member of a singleton -/
def the {α} (m : Multiset α) : Option α := Quot.liftOn m (fun l => if l.length = 1 then l.head? else none) fun l l' p => by
  have p : l.Perm l' := p
  rw [← p.length_eq]; split
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ‹_›; rw [List.singleton_perm.1 p]
  · rfl
/-- lit, lits, litF return their argument; they make the kernel compute it once -/
def lit : Nat → Scr Nat | 0, k => k 0 | n + 1, k => k (n + 1)
def lits : List Nat → Scr (List Nat) | [] => pure [] | x :: l => do return (← lit x) :: (← lits l)
def litF (Y : Body) : Scr Body := do
  return ⟨⟨← lits Y.sg.names, ← lit Y.sg.fw, Y.sg.v, Y.sg.info, ← lits Y.sg.memo⟩, ← lit Y.r,
    (← lits (Y.pairs.map (·.1))).zip (← lits (Y.pairs.map (·.2))), ← lit Y.f, ← lit Y.chg⟩
def got' {α} (x : Option α) : Scr α := fun k => x.elim (.out false) k
def addr (w w' : Fin 3) : Scr Ad := do
  let a : Ad ← ask (.seen (two (.addr w) (.addr w')) (bij [])) fun | .addr a => a | _ => none
  return (← lit a.1, ← lit a.2)
def quiet (q : Query G) (c : Bool := false) : Scr Unit :=
  ask q fun | .sent [] none o c' => if o.card = 0 ∧ c = c' then some () else none | _ => none
def sent (q : Query G) : Scr (Body × Multiset (Nat × (Ad × Nat) × Op)) := do
  let x ← ask q fun | .sent [] (some (.inl Y)) o false => some (Y, o) | _ => none
  return (← litF x.1, x.2)
def built (q : Query G) : Scr (Multiset Body × Multiset (Nat × (Ad × Nat) × Op)) :=
  ask q fun | .sent [] (some (.inr Y)) o false => some (Y, o) | .sent [] none o false => some (0, o) | _ => none
def listed (q : Query G) : Scr (List (Nat × Nat)) := ask q fun | .sent [l] none _ false => l | _ => none
def block (b : List Body) (l : List (Nat × Nat)) : Scr Unit := do
  ask (.block (← b.mapM litF)) fun | .joined l' => if l = l' then some () else none | _ => none
def took (a : Ad) (x : Op) (v t : Nat) : Scr Unit :=
  ask (.give a x) fun | .took v' t' => if v = v' ∧ t = t' then some () else none | _ => none
def fails (q : Query G) : Scr Unit := ask q fun | .fail => some () | _ => none
def refused (q : Query G) : Scr Unit := ask q fun | .refused => some () | _ => none
def side (w : Fin 3) (l : List (Slot G)) (v : Int := 0) (k := 5) (x : List Nat := []) : Side G :=
  ⟨w, v, [], .replicate k 1, l, (x.getD · 0)⟩
def pay (u : Nat) (p p' : Side G) (r f : Nat) (β : Bij := bij []) : Query G := .seen (two (.pay u p r f) (.pay u p' r f)) β
def redo (u r f : Nat) (β : Bij := bij []) : Query G := .seen (fun _ => .redo u r f) β
def asks (lo hi : Nat) (x x' : Thing G) (β : Bij := bij []) : Query G := .seen (two (.ask lo hi x) (.ask lo hi x')) β
def wait : Nat → Scr Unit | 0 => pure () | k + 1 => do block [] []; wait k
def enc (x : Note Nat × Nat) (k z : Nat) : Scr Nat := do lit (← call (.ask (.cell, plain x.1 x.2 (k, z)))).1
def opening (o : Multiset (Nat × (Ad × Nat) × Op)) : Scr (Note Nat × Nat) := got' ((the o).bind (·.2.2.getLeft?))
/-- A's calls, logged -/
abbrev Log := StateT (List Call) Scr
def hq (t : Tag) (a : List Nat) : Log Nat := fun D => do return (← lit (← call (.ask (t, a))).1, (t, a) :: D)
/-- a step, which must grant o (c = true) or not -/
def does (w : Wit) (o : Obj) (c : Bool := true) : Log Unit := fun D => do want (decide (o ∈ (← call (.step w D)).2) = c); return ((), D)
/-- fee join, approval under A's policy (au = H_ak(avk, 3)), authorization join, close, for one action (alpha, pair) with net = v -/
def finish (r s al : Nat) (p : Nat → Log (Nat × Nat)) (v : Int) (w : Nat → Sg → Wit) (me : Nat → Scr (List Nat) := fun _ => pure []) : Log Body := do
  let av ← hq .pol [1, 1, 5, 6]; let au ← hq .ak [av, 3]; let rk ← hq .rk [al, au]; let me ← (fun D => do return (← me rk, D) : Log (List Nat))
  let fm ← hq .fm [0, ← hq .fb [1, s], 0, 0]; let fw ← hq .fcw [fm, au]; let m : Sg := ⟨[rk], fw, v, [], me⟩
  let t ← hq .tx m.ser; let p ← p t; let chg ← hq .cm [← hq .cg [s, r / 2], 1, 0, t]
  let Y : Body := ⟨⟨[rk], fw, v, [], me⟩, r, [p], 0, chg⟩; let on ← hq .on [av, ← hq .tx Y.sg.ser]
  let o1 : Obj := ⟨.act v, r, {.d rk (srt p) m}⟩; let o2 : Obj := ⟨.bun 0, r, .f fw 0 chg v (r / 2) m ::ₘ o1.A⟩
  let o3 : Obj := ⟨.auths on, 0, {.a true fw Y.sg, .a false rk Y.sg}⟩; let o4 : Obj := ⟨.bun on, r, o2.A + o3.A⟩
  does (w au m) o1
  does (.feeJoin o1 1 s 0 au 0 (v + 1) r (r / 2) none 0 m) { o2 with A := .f fw 0 chg (v + 1) (r / 2) m ::ₘ o1.A } false -- the sum is tested
  does (.feeJoin o1 1 s 0 au 0 v r (r / 2) none 0 m) o2
  does (.auth (1, 1, 5) 6 Y.sg [(true, fm, 3), (false, al, 3)] [4]) o3 false                        -- no signature
  does (.auth (1, 1, 5) 6 Y.sg [(true, fm, 3), (false, al, 3)] [5]) o3
  does (.merge o2 o3) o4; does (.merge o4 o3) { o4 with A := o4.A + o3.A } false                    -- each authorization joins once
  does (.close o4) (wd P Y)
  return Y
/-- a body of A's own, with one output, at height r, by the protocol's steps; its note -/
def own (r θ pk v r0 : Nat) (me : Note Nat → Scr (List Nat) := fun _ => pure []) : Scr (Body × Note Nat) := do
  let Y ← (do
    let rcm ← hq .wf [r0, v, 0]
    finish r (θ + r) (← hq .out [θ, rcm, pk, v]) (fun k => return (← hq .cm [rcm, pk, v, k], ← hq .pad [θ])) (-v)
      (.out rcm pk v [θ] θ · r ·) (fun k => me ⟨pk, v, k, r0⟩) : Log Body) []
  return (Y.1, ⟨pk, v, Y.1.sg.names.headD 0, r0⟩)
/-- Take opens only what dec opens under a secret key of the wallet -/
theorem take_dec [Dial] {U P a y ω t L w ws B r} (h : ((scheme (U := U) P).take (a, .inr y) ω t L (w :: ws) B).1 = some r) :
    ∃ c k, y.1.memo[y.2]? = some c ∧ ((scheme (U := U) P).call (.dec (Ho ω .bt [ω (.atom (2 * w.1.a)), 0, k]) c) ω L B).1.1 ≠ 0 := by
  simp only [scheme, note, List.head?_cons, Option.bind_some, Sum.elim_inr, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h ⊢
  obtain ⟨N, ⟨l, ⟨c, e, f⟩, g⟩, h⟩ := h
  obtain ⟨⟨-, i, -⟩, -⟩ := Option.ite_none_right_eq_some.1 h
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 (List.idxOf_lt_length_iff.1 ((Nat.lt_succ_of_le i).trans_eq (by simp)))
  unfold parse at g; split at g; swap; cases g
  exact ⟨c, Dial.kx k, e, by rw [f, rd, Option.filter_some, if_pos (decide_eq_true (by exact congrArg some (Option.ite_none_right_eq_some.1 g).1))]; nofun⟩
/-! ### What the types of the game do not enforce holds of this scheme -/
section
variable [Dial] {U} (P : Par)
def Blind {α} (m : Alg (sig U) α) : Prop := ∀ ω t L ws B B' T, m ω t L ws (B, T) = ((m ω t L ws (B', T)).1, (m ω t L ws (B', T)).2.1, B, T)
/-- a sealed opening is a place in the signed part; A's calls other than dec show nothing of the table -/
theorem places (H e r f) : ∀ x ∈ (made (U := U) P H e r f).plc, ∃ i, x = .inr ((made (U := U) P H e r f).up.1.sg, i) :=
  List.forall_mem_map.2 fun _ _ => ⟨_, rfl⟩
theorem hidden (c ω L B T T') (n : ∀ d x, c ≠ .dec d x) :
    ((scheme (U := U) P).call c ω L (B, T)).1 = ((scheme (U := U) P).call c ω L (B, T')).1 := by
  cases c <;> first | rfl | exact absurd rfl (n _ _)
/-- wallets do not read the records and change neither records nor table -/
theorem blind : let s : Scheme (sig U) := scheme P
    Blind s.addr ∧ Blind s.wake ∧ (∀ y p, Blind (s.pay y p)) ∧ (∀ y, Blind (s.redo y)) ∧ (∀ x, Blind (s.take x)) ∧
    (∀ x a b, Blind (s.ask x a b)) ∧ ∀ x y, Blind (s.hear x y) := by
  refine ⟨?_, ?_, fun y p ω t L ws B B' T => ?_, ?_, ?_, fun _ _ _ _ _ _ ws _ _ _ => by cases ws <;> rfl, ?_⟩ <;>
    try (intros; intro _ _ _ _ _ _ _; rfl)
  cases ws; rfl
  simp only [scheme, List.head?_cons, Option.elim]; split <;> rfl
/-- the keyless parts read calls of H only, no seed and no coin -/
theorem keyless {ω ω' : K Tag Nat → Nat} (h : ∀ t a, ω (.call t a) = ω' (.call t a)) :
    let s : Scheme (sig U) := scheme P
    (∀ x, s.serve x ω = s.serve x ω') ∧ (∀ k l, s.build k l ω = s.build k l ω') ∧ (∀ b, s.valid b ω = s.valid b ω') ∧
    (∀ b x, s.has b x ω = s.has b x ω') ∧ ∀ c, s.call c ω = s.call c ω' := by
  have : Ho ω = Ho ω' := by funext t a; exact h t a
  simp only [scheme, this, h, implies_true, and_self]
end
def ok (q : Query G) : Scr Unit := ask q fun | .sent .. => some () | _ => none
def see (q : Query G) (f : Body → Bool) : Scr Unit := do want (f (← sent q).1)
def un (b : Bool) (i : Ins G) : Scr Unit := quiet (.unseen b i)
def bld (k : Kind) (s s' : List Nat) : Query G := .build k (two (s.map .inr) (s'.map .inr)) (bij [])
def PL : Par := { P with last := fun _ => some 1 }
/-- notes 1, 2, 3 (30 each) and rests (0) of wallet 0, born at height 1; queries 0-4 -/
def start (k : Ad → Scr Unit) : Scr Unit := do
  let a ← addr 0 0; let p := side 0 [.sealed (.inl a) 30] (-31)
  block (← [1, 2, 3].mapM fun u => do return (← sent (pay u p p 0 1)).1) [(1, 1), (2, 1), (3, 1)]; k a
def n (j : Nat) : Slot G := .inp (.slot j 0)
def p1 := side 0 [n 1]
@[reducible] def D (ep : Bool) := dial ep (· % 8)
def one (f : Book G → Ins G → Bool) (C : Pub G) : Query G → Bool | .seen i _ => ∀ d, f (C.K d) (i d) | .unseen d i => f (C.K d) i | _ => true
/-- Keys, Last epoch, Nonzero, Shape, One fee, Own inputs -/
def cl : List (Pub G → Query G → Bool) := [@Keys (D true) 3, Life PL, one fun _ i => match i with | .pay _ p .. => ∀ o ∈ p.outs, 0 < o.2.2.2 | _ => true,
  one fun _ i => match i with | .pay _ p .. => p.outs.length + 4 ≤ p.memo.length | _ => true,
  one fun K i => match i with | .pay .. => true | _ => oneFee K i, Both (@serves (D true) 3)]
def wins : List (Nat × (Ad → Scr Unit)) := [
  (0, fun a => do (List.range 7).forM fun _ => un false (.addr 0); want (a.2 = (← addr 0 0).2)),
  (1, fun _ => do wait 1; un false (.pay 4 p1 1 0); un true (.pay 4 p1 2 0); wait 2; fails (redo 4 4 0)),
  (2, fun a => fails (pay 4 (side 0 [n 1, .sealed (.inl a) 0]) (side 0 [n 1, .sealed (.inl a) 1]) 1 1)),
  (3, fun a => fails (pay 4 (side 0 [n 1, .sealed (.inl a) 1, .sealed (.inl a) 2]) (side 0 [n 1, n 2, .sealed (.inl a) 2]) 1 1)),
  (4, fun _ => do un false (.pay 4 p1 1 1); un true (.pay 4 p1 1 2); fails (redo 4 1 2)),
  (4, fun a => do
    ok (pay 4 p1 p1 1 2); block [(← sent (redo 4 1 1)).1] [(4, 1)]
    fails (pay 5 (side 0 [.inp (.rest 4), .sealed (.inl a) 29]) (side 0 [n 2, .sealed (.inl a) 29]) 2 0)),
  (5, fun _ => fails (pay 4 (side 1 [n 1]) p1 1 1)),
  (5, fun a => let q (w) : Side G := { side w [.opn a 1] (-2) with info := [0, 0] }; fails (pay 4 (q 1) (q 0) 1 1))]
theorem needed : ∀ w ∈ wins, ∀ b, play 2 100 (@scheme (D true) PL 3) (fun C q => inBand q && (cl.eraseIdx w.1).all (· C q)) ω b (start w.2).adv = !b ∧
    play 2 100 (@scheme (D true) PL 3) (@X (D true) PL 3) ω b (start w.2).adv = false := by decide +kernel
/-- an entry against a filler; Give on every word; an opening and its rcm; a copied memo; a seam; device against throw-away; two entries; A's entry; dec -/
def long : Scr Unit := start fun a => do
  let all := fun (Y : Body) (i : Nat) => ((List.range 7).erase i).forM fun j => fails (.give a (.inr (Y.sg, j)))
  let Y ← sent (pay 4 (side 0 [n 1, .sealed (.inl a) 5]) (side 0 [n 2, n 3]) 1 1); want (Y.1.sg.memo.length = 5 ∧ Y.1.pairs.length = 3)
  block [Y.1] [(4, 1)]; all Y.1 9; want ((← Y.1.sg.memo.mapM fun c => do return (← call (.dec a.2 c)).1).all (· = 0))
  let Z ← sent (pay 5 (side 0 [.inp (.rest 4), .opn a 7] (-9) 5 [0, 3]) (side 0 [n 1, .opn a 7] (-9) 5 [0, 3]) 2 1)
  let x ← opening Z.2; let r := (← call (.ask (.wf, [x.1.rcm, 7, 3]))).1
  want (Z.1.sg.memo.idxOf (← enc x a.2 3) = 4 ∧ (← call (.ask (.cm, [r, a.1, 7, x.1.ψ]))).1 ∈ vals [Z.1])
  let (c, _) ← own 2 66 a.1 4 6 fun N => return Z.1.sg.memo ++ [← enc (N, 1) a.2 0]
  block [c] []; all c 5; took a (.inr (c.sg, 5)) 4 3; wait 1
  let Z' ← sent (redo 5 4 1); block [Z'.1] [(5, 1)]; all c 9; all Z.1 4; took a (.inr (Z.1.sg, 4)) 7 5
  block [(← sent (pay 6 (side 0 [.inp (.rest 5)] (-3)) (side 2 [.sealed (.inl a) 1] (-3)) 5 1)).1] [(6, 1)]
  let l : List (Slot G) := [1, 2, 3].map (.inp <| .rest ·); fails (pay 7 (side 0 l 0 6) (side 0 l 0 6) 6 0)
  block [(← sent (pay 8 (side 0 (l ++ [n 2, .sealed (.inl a) 1, .sealed (.inl a) 2]) 0 6) (side 0 (l ++ [.inp (.rest 4), .inp (.rest 5), .sealed (.inl a) 9]) 0 6) 6 1)).1] [(8, 1)]
/-- Up to 2 ^ n steps of a play, taken in two halves so that the evaluation of a long run is nested. -/
private def hop {τ} (ω : K τ Nat → Nat) : Nat → Play τ → Play τ
  | 0, .ret b => .ret b | 0, .ask t a k => k (ω (.call t a)) | 0, .shw x k | 0, .dec x k => k (x.ev ω)
  | 0, .test x y k => k (x.ev ω = y.ev ω)
  | n + 1, p => match hop ω n p with | .ret b => .ret b | q => hop ω n q
private theorem run_hop {τ} (ω : K τ Nat → Nat) : ∀ n p, (hop ω n p).run ω = p.run ω
  | 0, p => by cases p <;> rfl
  | n + 1, p => by
    rw [hop, ← run_hop ω n p]; split
    · simp [*]
    · exact run_hop ..
theorem long_run : ∀ b, play 2 100 (@scheme (D true) { PL with loose := true } 3) (@X (D true) PL 3) ω b long.adv ∧
    (@playT (D true) { PL with loose := true } 3 b false long.adv).run ω := by
  simp only [← run_hop ω 20 (@playT (D true) ..)]; decide +kernel
/-- plants: ok public, or z constant -/
def flat (f : Tag → List Nat → Bool) : K Tag Nat → Nat | .call t a => if f t a then 1 else ω (.call t a) | c => ω c
def plants : List ((Tag → List Nat → Bool) × Scr Unit) := [
  (fun t a => t = .bt ∧ a.length = 1, start fun a => do
    let Y ← sent (pay 4 (side 0 [n 1, .sealed (.inl a) 5]) (side 0 [n 1, .sealed (.inl a) 6]) 1 1)
    want ((← call (.ask (.co, [(← call (.ask (.wf, [1, Y.1.sg.memo.headD 0]))).1, 6, 24]))).1 ∈ Y.1.sg.memo)),
  (fun t a => t = .co ∧ a[1]? = some 3, do
    let Y ← sent (pay 1 (side 0 []) (side 0 []) 0 0); see (pay 2 (side 0 []) (side 1 []) 0 0) (·.sg.memo = Y.1.sg.memo))]
theorem planted : ∀ w ∈ plants, ∀ b, play 2 100 (@scheme (D true) PL 3) (@X (D true) PL 3) (flat w.1) b w.2.adv = !b ∧
    play 2 100 (@scheme (D true) PL 3) (@X (D true) PL 3) ω b w.2.adv = false := by decide +kernel
abbrev run (ep : Bool) (m : Scr Unit) (b : Bool) := play P.E P.M (@scheme (dial ep) P 3) (@X (dial ep) P 3) ω b m.adv
/-- a test on public data that binds devices only: spend against throw-away -/
def dev (s : Scheme G) : Scheme G := { s with pay := fun y p => (if p.info = [9] ∧ 0 < p.ins.length then fun _ _ _ _ B => (none, [], B) else s.pay y p) }
theorem device_loses : ∀ b, play 2 100 (dev (@scheme (D true) PL 3)) (@X (D true) PL 3) ω b (start fun a =>
    fails (pay 4 { side 0 [n 1] (-3) with info := [9] } { side 0 [.sealed (.inl a) 1] (-3) with info := [9] } 1 1)).adv = !b := by decide +kernel
#print axioms device_loses
#print axioms take_dec
#print axioms needed
#print axioms long_run
#print axioms planted
end PrivacyGame.PrimeChecked.Run
