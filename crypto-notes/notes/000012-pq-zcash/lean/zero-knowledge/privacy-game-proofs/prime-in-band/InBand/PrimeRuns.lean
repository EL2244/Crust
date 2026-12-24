import InBand.PrimePlay
import Ledger.SimulationTheorem
/-! Kernel runs on the toy hash: the game is played, each clause is needed, the premises of the theorem can be met. -/
namespace PrivacyGame.PrimeInBand.Run
open PrunedLedger Hide
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
def ω : K Tag Nat → Nat | .atom i => 1000 + i | .call t a => ToySizeRuns.H t a
/-- E = 2; an answer is accepted if it lists the words of the request and none is on L -/
def P : Par := ⟨2, 0, 0, 100, 4, 20, (·.headD 0), fun _ => none, fun Y => Y.sg.names.Pairwise (· < ·) ∧ (Y.sg.names = [] → Y.sg.v = 0), fun _ => true,
  fun q y L => y = q.map (·.2) ∧ ∀ v ∈ y, v ∉ vals L.flatten, fun p _ s => s = [p.2.2], false⟩
@[reducible] def dial (ep : Bool) (m : Mode := .joint) (kx : Nat → Nat := id) : Dial :=   -- info is expiry :: ids; id i < 3 is signed by account i
  ⟨ep, fun a => (1, 1, 70 + a), m, fun l => l.tail.map fun i => (i, if i < 3 then some i else none), kx, fun _ => none, fun _ => none⟩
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
def side (w : Fin 3) (l : List (Slot G)) (v : Int := 0) (k := 4) (x : List Nat := []) : Side G :=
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
def own (r θ pk v rcm : Nat) (me : Note Nat → Scr (List Nat) := fun _ => pure []) : Scr (Body × Note Nat) := do
  let Y ← (do
    finish r (θ + r) (← hq .out [θ, rcm, pk, v]) (fun k => return (← hq .cm [rcm, pk, v, k], ← hq .pad [θ])) (-v)
      (.out rcm pk v [θ] θ · r ·) (fun k => me ⟨pk, v, k, rcm⟩) : Log Body) []
  return (Y.1, ⟨pk, v, Y.1.sg.names.headD 0, rcm⟩)
/-- Every move, answered on both sides; the comment is the number of the query. -/
def long : Scr Unit := do
  let β := bij [(10, [1, 2, 3, 0])]
  let γ := bij [(10, [1, 2, 3, 0]), (20, [1, 0]), (21, [1, 0]), (30, [1, 0]), (40, [1, 0])]
  let a ← addr 0 1; let a' ← addr 0 0                                                            -- 0, 1
  quiet (.unseen false (.addr 2)); quiet (.unseen true (.addr 2))                                -- 2, 3
  quiet (.seen (two (.wake 0) (.wake 2)) β); quiet (.hear 4 [1]); quiet (.unseen false (.wake 1))  -- 4-6
  let Y ← sent (pay 10 (side 0 [.sealed (.inl a) 30, .sealed (.inr 2) 20, .sealed (.inr 2) 10, .opn a 7] (-90) 5 [1, 2, 3, 8])
    (side 1 [.opn a 7, .sealed (.inl a) 12, .sealed (.inr 3) 25, .sealed (.inl a) 9] (-90) 5 [8, 4]) 0 1 β)  -- 7
  let x := .inr (Y.1.sg, Y.1.sg.memo.idxOf (← enc (← opening Y.2) a.2 8))
  block [Y.1] [(10, 1)]; took a x 7 1; fails (.give a x)                                         -- 8-10
  let m ← own 1 55 a'.1 11 5 fun N => return [← enc (N, 0) a'.2 0]
  block [m.1] []; took a' (.inr (m.1.sg, 0)) 11 2                                                -- 11, 12
  let l ← listed (asks 1 2 (.note (.slot 10 0)) (.decoy 2 5) β)                                  -- 13
  quiet (.hear 13 (l.map (·.2))) true; quiet (.unseen true (.ask 0 3 (.note (.slot 10 1))))      -- 14, 15
  let Z ← sent (pay 20 (side 1 [.inp (.slot 10 1), .inp (.given 9)])                             -- 16: three wallets | one
    (side 1 [.inp (.slot 10 1), .inp (.slot 10 3)]) 2 2 β)
  refused (asks 2 3 (.note (.slot 10 1)) (.note (.slot 10 3)) β)                                 -- 17: β no longer fits
  let l ← listed (asks 2 3 (.note (.slot 10 1)) (.note (.slot 10 3)) γ)                          -- 18: matched late
  want (l.map (·.2) ⊆ Z.1.pairs.map (·.2))
  let Z' ← sent (redo 20 2 3 γ)                                                                  -- 19
  want (Z'.1.pairs = Z.1.pairs ∧ Z'.1.chg ≠ Z.1.chg ∧ Z'.1.sg = Z.1.sg)
  let V ← sent (pay 21 (side 0 [.inp (.slot 10 1), .sealed (.inl a) 4])                          -- 20: a repeat, other splits
    (side 1 [.inp (.rest 10), .inp (.slot 10 3)]) 2 1 γ)
  want ((V.1.pairs.filter (· ∈ Z.1.pairs)).length = 1)
  block [] []; fails (.block [{ V.1 with r := 3 }])                                              -- 21, 22
  let _ ← call (.step (.lift (wd P V.1) 3) [])
  block [{ V.1 with r := 3 }] [(21, 1)]                                                          -- 23
  quiet (.unseen false (.pay 30 (side 0 [.inp (.slot 10 0), .opn (999, 998) 3]) 4 1))            -- 24
  quiet (.unseen true (.pay 31 (side 2 [.inp (.slot 10 2)]) 4 2)); block [] []                   -- 25, 26
  quiet (.unseen true (.pay 30 (side 0 [.opn (999, 998) 3, .inp (.given 12)]) 3 4))              -- 27
  quiet (.unseen true (.redo 30 5 1)); quiet (.unseen false (.pay 31 (side 2 [.inp (.slot 10 2)]) 5 2))  -- 28, 29
  fails (.build .block (two [.inr 24, .inr 24] [.inr 28, .inr 28]) γ)                            -- 30: a repeat, unbooked
  fails (.build .block (two [.inl Z.1, .inr 20] [.inr 20, .inl Z.1]) γ)                          -- 31: against a string
  fails (.build .merged (two [.inl Z.1, .inr 24] [.inr 28, .inl Z.1]) γ)                         -- 32: two epochs
  fails (.build .block (fun _ => [.inl { Z.1 with f := 9 }]) γ)                                  -- 33: no leaf
  let o ← built (.build .none (two [.inr 24] [.inr 27]) γ)                                       -- 34
  let c ← own 5 56 999 3 (← opening o.2).1.rcm
  fails (.build .block (two [.inl c.1, .inl c.1, .inr 24] [.inr 28, .inl c.1, .inl c.1]) γ)      -- 35: a string twice
  let g ← built (.build .merged (two [.inr 24, .inr 29] [.inr 25, .inr 28]) γ)                   -- 36
  let b ← built (.build .block (two [.inl Z.1, .inr 29, .inr 24] [.inr 28, .inl Z.1, .inr 25]) γ)  -- 37
  want (o.1 = 0 ∧ o.2.card = 1 ∧ o.2 = b.2 ∧ b.1 = { Z.1 with r := 3 } ::ₘ g.1)
  block [← got' (the (g.1.filter (·.f = 2))), ← got' (the (g.1.filter (·.f = 1)))] [(30, 1), (31, 2)]  -- 38
  let W ← sent (pay 40 (side 0 [.inp (.given 9), .sealed (.inl a') 2])                           -- 39: next epoch
    (side 1 [.sealed (.inl a) 5, .inp (.slot 10 1)]) 5 1 γ)
  want ((W.1.pairs.filter (·.1 ∈ Z.1.pairs.map (·.2))).length = 1)
  let W' ← sent (redo 40 6 1 γ)                                                                  -- 40: second epoch
  let O ← sent (pay 41 (side 0 []) (side 2 []) 6 0 γ)                                            -- 41: n = 0
  block [O.1, W'.1] [(40, 1), (41, 0)]; wait 9
  let T ← sent (pay 50 (side 1 [.inp (.rest 10), .inp (.rest 41)]) (side 0 [.sealed (.inl a) 0, .sealed (.inr 3) 0]) 16 0 γ)
  block [T.1] [(50, 0)]                                                                          -- old notes | no input
abbrev run (ep : Bool) (m : Scr Unit) (b : Bool) := play P.E P.M (@scheme (dial ep) P 3) (fun _ q => inBand q) ω b m.adv
theorem long_run : ∀ b, run true long b := by decide +kernel
/-- the play on terms never stops on it: with either stop bit the output is true -/
theorem long_play : ∀ s t, (@playT (dial true) P 3 s t long.adv).run ω := by decide +kernel
/-- Give on every cell of a payment, copied before it lands, at its place and copied after; on A's cells; on a note -/
def cells : Scr Unit := do
  let a ← addr 0 1; let a' ← addr 0 0
  let all := fun (Y : Body) (i : Nat) => ((List.range 6).erase i).forM fun j => do
    fails (.give a (.inr (Y.sg, j))); fails (.give a' (.inr (Y.sg, j)))
  let Y ← sent (pay 1 (side 2 [.sealed (.inl a) 5, .sealed (.inl a') 6, .opn a 7] (-30) 5 [1, 2, 3])
    (side 0 [.sealed (.inl a') 1, .opn a 7, .sealed (.inl a') 2] (-30) 5 [4, 3, 5]) 0 1 (bij [(1, [0, 2, 1])]))
  let x ← opening Y.2; let i := Y.1.sg.memo.idxOf (← enc x a.2 3)
  want (i < 5 ∧ Y.1.sg.memo.length = 5)
  let (c, N) ← own 0 66 a.1 4 6 fun _ => pure Y.1.sg.memo
  block [c] []; all c 9; all Y.1 9
  fails (.block [{ Y.1 with sg := { Y.1.sg with memo := Y.1.sg.memo.tail } }]); block [Y.1] [(1, 1)]; all Y.1 i; all c 9
  fails (.give a (.inl x)); fails (.give a' (.inr (Y.1.sg, i))); took a (.inr (Y.1.sg, i)) 7 2; fails (.give a (.inr (Y.1.sg, i)))
  let (d, _) ← own 2 77 5 0 7 fun _ => return [← enc (N, 1) a'.2 0, ← enc ({ N with v := 5 }, 2) a.2 0, ← enc x a.2 9, 123, ← enc (N, 3) a.2 1]
  block [d] []; all d 9   -- a cell opens in its own transaction only
/-- an output opened before its form is shown: A mines its cell early; the copy never opens; the payee takes the note at its place -/
def early : Scr Unit := do
  let a ← addr 0 1
  quiet (.unseen false (.pay 1 (side 2 [.opn a 7, .sealed (.inl a) 1] (-9)) 0 0))
  quiet (.unseen true (.pay 1 (side 1 [.opn a 7, .sealed (.inl a) 2] (-9)) 0 0))
  let x ← opening (← built (.build .none (two [.inr 1] [.inr 2]) (bij []))).2
  let (c, _) ← own 0 5 9 0 3 fun _ => return [← enc x a.2 0]
  block [c] []; fails (.give a (.inr (c.sg, 0)))
  let Y ← sent (redo 1 1 0); want (c.sg.memo ⊆ Y.1.sg.memo); block [Y.1] [(1, 0)]
  fails (.give a (.inr (c.sg, 0))); took a (.inr (Y.1.sg, Y.1.sg.memo.idxOf (← enc x a.2 0))) 7 2
theorem cells_run : ∀ m ∈ [cells, early], ∀ b, run true m b ∧ (@playT (dial true) P 3 b false m.adv).run ω := by decide +kernel
def S : Scheme G := @scheme (dial true) P 3
/-- wallets that lose: cells in the order of the outputs; no fillers; Take forgets what it took; Take tries all keys -/
def shows (f : Tab → Tab) : Scheme G :=
  { S with hand := fun Y B => ({ Y.1 with sg := { Y.1.sg with memo := (f Y.2).map (·.1) } }, B) }
def mutants : List (Scheme G × (Ad → Ad → Scr Unit)) := [
  (shows id, fun a _ => do
    let Y ← sent (pay 1 (side 2 [.opn a 0, .sealed (.inl a) 0]) (side 2 [.sealed (.inl a) 0, .opn a 0]) 0 0 (bij [(1, [1, 0])]))
    let c ← enc (← opening Y.2) a.2 0
    want (Y.1.sg.memo.idxOf c = 0 ∧ ¬ Y.1.sg.memo.Pairwise (· ≤ ·))),
  (shows (·.filter (·.2 ≠ [])), fun a _ => do
    let (c, _) ← own 0 2 a.1 1 3 (fun N => return [← enc (N, 0) a.2 0]); block [c] []; took a (.inr (c.sg, 0)) 1 1
    want ((← sent (pay 1 (side 2 [.inp (.given 3)]) (side 2 [.sealed (.inl a) 0]) 1 0)).1.sg.memo = [])),
  ({ S with take := fun x ω t L ws => S.take x ω t L (ws.map (·.1, [])) }, fun a a' => do
    let Y ← sent (pay 1 (side 2 [.sealed (.inl a) 0] 0 1) (side 2 [.sealed (.inl a') 0] 0 1) 0 0)
    block [Y.1] [(1, 0)]; took a (.inr (Y.1.sg, 0)) 0 1),
  ({ S with take := fun x ω t L ws B => S.take x ω t L ws (B.1, B.2.map fun z => (z.1, z.2.map fun v =>
      if ws.any fun w => (List.range (w.1.n + 1)).any fun k => (@adv (dial true) 3 ω w.1.a k).2 = v then x.1.2 else v)) }, fun a a' => do
    let (c, _) ← own 0 2 a.1 1 3 (fun N => return [← enc (N, 0) a'.2 0]); block [c] []; took a (.inr (c.sg, 0)) 1 1)]
theorem mutants_lose : ∀ m ∈ mutants, ∀ b, let A : Scr Unit := do m.2 (← addr 0 0) (← addr 0 1)
    play P.E P.M m.1 (fun _ q => inBand q) ω b A.adv = !b ∧ run true A b = false := by decide +kernel
/-! ### The challenger with the parts d of its clauses deleted -/
section
variable {G : Sig} (E vmax : Nat) (d : List Nat)
def cut (k x : Nat) : Nat := if k ∈ d then 0 else x
abbrev WW (K : Book G) (p : Side G) (tip r f : Nat) : Prop :=
  ((1 ∈ d ∨ r ≤ tip) ∧ (2 ∈ d ∨ p.ins.Nodup) ∧ ∀ h ∈ p.ins, (3 ∈ d ∨ h ∉ K.spent) ∧ ∃ x ∈ K.notes.lookup h, 4 ∈ d ∨ x.birth ≤ r) ∧
  (5 ∈ d ∨ ∀ o ∈ p.outs, o.2.1 → o.2.2.2 ≤ vmax) ∧ (6 ∈ d ∨ 0 ≤ p.rest K f) ∧ (7 ∈ d ∨ p.rest K f + f ≤ vmax)
def okW (K : Book G) (tip : Nat) (i : Ins G) : Bool := match i with
  | .pay u p r f => (K.pays.lookup u).isNone ∧ (∀ o ∈ p.outs, o.2.1 → (K.adr.lookup o.2.2.1).isSome) ∧ WW vmax d K p tip r f
  | .redo u r f => 8 ∈ d ∧ (K.pays.lookup u).isNone ∨ ∃ p ∈ K.pays.lookup u, WW vmax d K p tip r f
  | .ask lo hi _ => lo < hi ∧ (9 ∈ d ∨ K.who i ≠ []) | _ => true
def comW : Ins G → List Nat
  | .pay u _ r f => [2, cut d 11 u, cut d 12 r, cut d 13 f] | .redo u r f => [3, cut d 11 u, cut d 12 r, cut d 13 f]
  | .ask a b _ => [4, cut d 14 a, cut d 14 b] | i => i.common
def PW (C : Pub G) (q : Query G) : Bool :=
  (∀ y ∈ C.vers false q, ∃ p ∈ (C.add E q).pays.lookup y.u, (15 ∈ d ∨ (p false).slots.length = (p true).slots.length) ∧
    (16 ∈ d ∨ (p false).v = (p true).v) ∧ (17 ∈ d ∨ (p false).info = (p true).info) ∧
    (18 ∈ d ∨ (p false).memo = (p true).memo)) && match q with
  | .seen i _ => 10 ∈ d ∧ (i false).common.head? ≠ (i true).common.head? ∨ comW d (i false) = comW d (i true)
  | .build k x _ => let f := fun y : Ver => Frm.mk (cut d 20 y.u) (cut d 21 (y.r / E)) (cut d 22 y.f)
    (19 ∈ d ∨ ((x false).filterMap (·.getLeft?)).Perm ((x true).filterMap (·.getLeft?))) ∧ if k = .none
      then 23 ∈ d ∨ ((C.vers false q).map (·.u)).Perm ((C.vers true q).map (·.u))
      else ((C.vers false q).map f).Perm ((C.vers true q).map f)
  | _ => true
abbrev JW (H : Hist G) (β : Bij) : Prop := (24 ∈ d ∨ J0 H β) ∧ (∀ p ∈ H.pays, ∀ j < (p.2 false).slots.length,
  (25 ∈ d ∨ (p.2 false).opn j = (p.2 true).opn (β p.1 j)) ∧
  (29 ∈ d ∨ (((p.2 false).opn j).isSome → (p.2 false).txt j = (p.2 true).txt (β p.1 j)))) ∧ (26 ∈ d ∨ J2 H β) ∧ (27 ∈ d ∨ J3 H β)
def allowsW (C : Pub G) (q : Query G) : Bool := (30 ∈ d || inBand q) && PW E d C q && match q with
  | .seen i β => (∀ b, okW vmax d (C.K b) C.L.length (i b)) ∧ ((i false).common.length = 1 ∨ JW d (C.add E q) β)
  | .unseen b i => okW vmax d (C.K b) C.L.length i
  | .build _ x β => (28 ∈ d ∨ ∀ b, ∀ s ∈ (x b).filterMap (·.getRight?), s ∈ (C.K b).vers.map (·.s)) ∧ JW d (C.add E q) β
  | .hear s _ => ∀ b, ((C.K b).seen.lookup s).isSome | .give a _ => ∀ b, ((C.K b).adr.lookup (.inl a)).isSome | _ => true
def gameW (S : Scheme G) (ω : G.ι → Nat) (b : Bool) : Adv G → Pub G → Priv G → Bool
  | .out b', _, _ => b' | .call c k, C, σ => let r := S.call c ω C.L σ.box; gameW S ω b (k r.1) C { σ with box := r.2 }
  | .query q k, C, σ => let r := if allowsW E vmax d C q then answer E S ω b C σ q else (.refused, σ)
    gameW S ω b (k r.1) (C.after E q r.1) r.2
/-- with nothing deleted it is the challenger of the game -/
theorem gameW_nil (S : Scheme G) (ω b A) : gameW E vmax [] S ω b A = game E vmax S (fun _ q => inBand q) ω b A := by
  have o : ∀ K t (i : Ins G), okW vmax [] K t i = K.ok vmax t i := fun K t i => by
    cases i <;> simp only [okW, Book.ok, WW, W1, W2, List.not_mem_nil, false_or, false_and]
  have c : ∀ i : Ins G, comW [] i = i.common := fun i => by cases i <;> rfl
  have a : ∀ (C : Pub G) q, allowsW E vmax [] C q = C.allows E vmax (fun _ q => inBand q) q := fun C q => by
    cases q <;> simp only [allowsW, Pub.allows, PW, Pub.P, JW, J, J1, decide_false, Bool.false_or, o, c, cut, Side.common, Ver.form, List.not_mem_nil, false_or,
      false_and, Prod.mk.injEq, Bool.true_and, if_false]
    congr
  induction A <;> funext C σ <;> simp only [gameW, game, *]
end
/-- notes 0, 1, 2 (30 each) and the rest (9) of wallet 0, born at height 1; queries 0-2 -/
def start (k : Ad → Scr Unit) : Scr Unit := do
  let a ← addr 0 0
  let p := side 0 [.sealed (.inl a) 30, .sealed (.inl a) 30, .sealed (.inl a) 30] (-100)
  block [(← sent (pay 1 p p 0 1)).1] [(1, 1)]
  k a
def n (j : Nat) : Slot G := .inp (.slot 1 j)
def h (j : Nat) : Thing G := .note (.slot 1 j)
def p0 := side 0 [n 0]
def p1 := side 0 [n 1]
def ok (q : Query G) : Scr Unit := ask q fun | .sent .. => some () | _ => none
def see (q : Query G) (f : Body → Bool) : Scr Unit := do want (f (← sent q).1)
def un (b : Bool) (i : Ins G) : Scr Unit := quiet (.unseen b i)
def bld (k : Kind) (s s' : List Nat) : Query G := .build k (two (s.map .inr) (s'.map .inr)) (bij [])
/-- the witnesses: the parts deleted, and a play that then outputs true on side 0 alone -/
def witnesses : List (List Nat × (Ad → Scr Unit)) := [
  ([1], fun _ => do                                                                     -- r ≤ tip
    ok (pay 2 p0 p0 1 0); un true (.redo 2 2 0); wait 1; un false (.redo 2 2 0); ok (bld .block [6] [4])),
  ([2], fun a => do                                                                     -- distinct
    un false (.pay 2 (side 0 [n 0, n 1, .opn a 1]) 1 0); un true (.pay 2 (side 0 [n 0, n 0, .opn a 1]) 1 0)
    ok (bld .none [3] [4])),
  ([3], fun _ => do block [(← sent (pay 2 p0 p0 1 0)).1] [(2, 0)]; wait 2; ok (pay 3 p1 p0 4 0)),    -- unspent
  ([4], fun a => ok (pay 2 (side 0 [.sealed (.inl a) 0]) p0 0 0)),                      -- born
  ([5], fun a => ok (pay 2 (side 0 [n 0, .sealed (.inl a) 100] (-80)) (side 0 [n 0, .sealed (.inl a) 101] (-80)) 1 0)),
  ([6], fun a => ok (pay 2 (side 0 [n 0, .sealed (.inl a) 30]) (side 0 [n 0, .sealed (.inl a) 31]) 1 0)),  -- rest
  ([6], fun _ => do ok (pay 2 p0 (side 0 [.inp (.rest 1)]) 1 0); ok (redo 2 1 10)),
  ([7], fun a => ok (pay 2 (side 0 [n 0, .sealed (.inl a) 0] (-50)) (side 0 [n 0, n 1] (-50)) 1 0)),  -- rest + f
  ([8], fun _ => do                                                                     -- Redo needs Pd
    un true (.redo 2 1 0); un true (.pay 2 p0 1 0); un false (.pay 2 p0 1 0); ok (bld .block [5] [3])),
  ([9], fun _ => ok (asks 0 1 (h 0) (.note (.rest 2)))),                                -- Ask names a note
  ([10], fun _ => do let _ ← listed (.seen (two (.ask 0 1 (h 0)) (.pay 2 p0 1 0)) (bij []))),  -- type
  ([11], fun _ => do                                                                    -- session
    let Y ← sent (pay 2 p0 p0 1 0); ok (pay 3 p1 p1 1 0)
    see (.seen (two (.redo 2 1 0) (.redo 3 1 0)) (bij [])) (·.sg = Y.1.sg)),
  ([12], fun _ => do wait 2; see (.seen (two (.pay 2 p0 2 0) (.pay 2 p0 3 0)) (bij [])) (·.r = 2)),
  ([13], fun _ => see (.seen (two (.pay 2 p0 1 0) (.pay 2 p0 1 1)) (bij [])) (·.f = 0)),
  ([14], fun _ => do want ((← listed (.seen (two (.ask 2 3 (h 0)) (.ask 2 4 (h 0))) (bij []))).length = 1)),
  ([15, 24], fun _ => see (pay 2 p0 (side 0 [n 0, n 1]) 1 0) (·.pairs.length = 1)),     -- n (no bijection then)
  ([16], fun _ => see (pay 2 p0 { p0 with v := 1 } 1 0) (·.sg.v = 0)),
  ([17], fun _ => see (pay 2 p0 { p0 with info := [1] } 1 0) (·.sg.info = [])),
  ([18], fun _ => see (pay 2 p0 { p0 with memo := [] } 1 0) (·.sg.memo.length = 4)),
  ([19], fun _ => do                                                                    -- strings
    let Y ← sent (pay 2 p0 p0 1 0); want ((← built (.build .block (two [.inl Y.1] []) (bij []))).1.card = 1)),
  ([20], fun _ => do                                                                    -- forms: u, e, f; names
    let Y ← sent (pay 2 p0 p0 1 0); ok (pay 3 p1 p1 1 0); want (Y.1 ∈ (← built (bld .block [3] [4])).1)),
  ([21], fun _ => do
    wait 1; un false (.pay 2 p0 1 0); un true (.pay 2 p0 2 0); want ((← built (bld .block [4] [5])).1.map (·.r) = {1})),
  ([22], fun _ => do un false (.pay 2 p0 1 0); un true (.pay 2 p0 1 1); want ((← built (bld .block [3] [4])).1.map (·.f) = {0})),
  ([23], fun a => do
    ok (pay 2 (side 0 [.opn a 0]) (side 0 [.opn a 0]) 1 0); want ((← built (bld .none [3] [])).2.card = 1)),
  ([24], fun a => do                                                                    -- bijection
    want ((← sent (pay 2 (side 0 [n 0, n 1]) (side 0 [n 0, .opn a 1]) 1 0 (bij [(2, [0, 2])]))).2.card = 0)),
  ([25], fun a => do want ((← sent (pay 2 (side 0 [n 0, .opn a 1]) (side 0 [n 0, .sealed (.inl a) 1]) 1 0)).2.card = 1)),  -- the pairing
  ([25], fun a => do want ((← sent (pay 2 (side 0 [n 0, .opn a 1]) (side 0 [n 0, .opn a 2]) 1 0)).2.map (·.2.1.2) = {1})),
  ([25], fun _ => do want ((← sent (pay 2 (side 0 [n 0, .opn (5, 1) 1]) (side 0 [n 0, .opn (6, 1) 1]) 1 0)).2.map (·.2.1.1.1) = {5})),
  ([29], fun a => do                                                                    -- the pairing, text
    let Y ← sent (pay 2 (side 0 [.opn a 0] 0 1 [1]) (side 0 [.opn a 0] 0 1 [2]) 1 0)
    want (Y.1.sg.memo = [← enc (← opening Y.2) a.2 1])),
  ([30], fun a => ok (pay 2 (side 0 [n 0, n 1] 0 0) (side 0 [n 0, .sealed (.inl a) 1] 0 0) 1 0)),  -- room on one side
  ([26], fun _ => do let Y ← sent (pay 2 p0 p0 1 0); see (pay 3 p0 p1 1 0) (·.pairs = Y.1.pairs)),    -- the pairing, same epoch
  ([26], fun _ => do                                                                    -- next epoch
    let Y ← sent (pay 2 p0 p0 1 0); wait 1; see (pay 3 p0 p1 2 0) (·.pairs.map (·.1) = Y.1.pairs.map (·.2))),
  ([26], fun _ => do let l ← listed (asks 5 7 (h 0) (h 0)); want (l = (← listed (asks 5 7 (h 0) (h 1))))),  -- Ask, Ask
  ([26], fun _ => do let l ← listed (asks 1 2 (h 0) (h 0)); see (pay 2 p0 p1 1 0) (·.pairs.map (·.2) = l.map (·.2))),
  ([26], fun _ => do                                                                    -- by slot
    let Y ← sent (pay 2 (side 0 [n 0, n 1]) (side 0 [n 0, n 1]) 1 0)
    let l ← listed (asks 0 1 (h 0) (h 0)); let l' ← listed (asks 1 2 (h 0) (h 1))
    want ((l.map (·.2)).zip (l'.map (·.2)) ⊆ Y.1.pairs)),
  ([27], fun a => do
    let Y ← sent (pay 2 (side 0 [n 0, n 1]) (side 0 [n 0, .sealed (.inl a) 1]) 1 0); wait 3
    see (redo 2 4 0) (·.pairs.all (· ∉ Y.1.pairs))),
  ([28], fun _ => ok (bld .block [] [7]))]                                              -- Build names booked versions
/-- each witness tells b once its part is deleted, and outputs false on both sides in the game -/
theorem needed : ∀ w ∈ witnesses, ∀ b, gameW P.E P.M w.1 (@scheme (dial true) P 3) ω b (start w.2).adv .init ⟨fun _ => none, (0, []), [], [], []⟩ = !b ∧
    run true (start w.2) b = false := by decide +kernel
/-- with the call free A holds honest roots one by one, yet a stray fee root, a new memo and a mix of two epochs get no word;
two far forms of u repeat only names; a body with its pairs turned lands; the cap bites -/
def loose : Scr Unit := start fun _ => do
  let Y ← sent (pay 2 p0 p1 1 1)
  want (⟨.wd, 1, {.f Y.1.sg.fw 1 Y.1.chg 0 0 Y.1.sg}⟩ ∈ (← call (.step (.free 1 {.f Y.1.sg.fw 1 Y.1.chg 0 0 Y.1.sg}) [])).2)
  let no (Z : Body) : Scr Unit := do let _ ← call (.step (.free Z.r (recs P Z)) []); fails (.block [Z])
  no ⟨⟨[], Y.1.sg.fw, 0, [], []⟩, 1, [], 1, Y.1.chg⟩; no { Y.1 with sg.memo := [] }; wait 3
  let Y' ← sent (redo 2 4 2); fails (bld .block [3, 9] [9, 3]); no { Y'.1 with pairs := Y.1.pairs }
  block [{ Y'.1 with pairs := Y'.1.pairs.map Prod.swap }] [(2, 2)]; ok (pay 3 p1 (side 0 [.inp (.rest 2)]) 5 0)
theorem loose_run : ∀ b, play P.E P.M (@scheme (dial true) { P with loose := true } 3) (fun _ q => inBand q) ω b loose.adv ∧
    (@playT (dial true) { P with loose := true } 3 b false loose.adv).run ω ∧ run true loose b = false := by decide +kernel
/-- an input-free plan, mined again two epochs on (the toy node lets it): Give on its sealed cell -/
def again : Scr Unit := do
  let a ← addr 0 0; let a' ← addr 0 1
  let Y ← sent (pay 1 (side 2 [.sealed (.inl a) 3] (-4) 1) (side 2 [.sealed (.inl a') 3] (-4) 1) 0 0); block [Y.1] [(1, 0)]
  wait 3; block [(← sent (redo 1 4 0)).1] []; took a (.inr (Y.1.sg, 0)) 3 1
/-- a wallet that credits a note again once its cm is on L twice -/
def later : Scheme G := { S with take := fun x ω t L ws B => S.take x ω t L (ws.map fun w => (w.1, w.2.filter fun y =>
  (note (Ho ω) B.2 y).all fun N => (vals L.flatten).count (hn (Ho ω) .cm N) < 2)) B }
/-- crediting later filings loses in band where the node does not bar the second mining -/
theorem later_loses : ∀ b, play P.E P.M later (fun _ q => inBand q) ω b again.adv = !b ∧ run true again b = false := by decide +kernel
def reads (m pk : Nat) (d : Ad → Nat) : Scr Unit := start fun a => do
  let z : Ad := (pk, ← lit (← call (.ask (.ek, [7]))).1)
  let Y ← sent (pay 2 (side 0 [.opn z 0, .inp (.rest 1)] 0 2) (side 0 [.opn z 0, .sealed (.inl a) 0] 0 2) 1 0)
  let l ← Y.1.sg.memo.mapM fun c => do return (← call (.dec (d a) c)).1
  let e ← enc (⟨1, 1, 2, 3⟩, 0) z.2 0
  want ((l.filter (· ≠ 0)).length = m ∧ (← call (.dec 7 e)).1 ≠ 0 ∧ (← call (.dec 8 e)).1 = 0)
def held : Scr Unit := start fun _ => do let _ ← sent (pay 2 (side 0 [.inp (.rest 1)]) (side 0 [.inp (.slot 1 0)]) 1 0)
def rekey (f : Nat → Nat) : Scheme G := { S with hand := fun Y B => S.hand (Y.1, Y.2.map fun z =>
  (z.1, if z.2 = [] then [0, 0, 0, 0, f 0, 0] else z.2.set 4 (f (z.2.getD 4 0)))) B }
def key (d : Nat) := ToySizeRuns.H .ek [d]
theorem dec_run : ∀ m ∈ [reads 1 5 7, reads 1 0 7, reads 0 5 0, reads 0 5 (·.2), held], ∀ b,
    run true m b ∧ (@playT (dial true) P 3 b false m.adv).run ω := by decide +kernel
theorem rekey_loses : ∀ m ∈ [(fun k => if k = 0 then 0 else key 7, reads 1 5 7), (fun k => if k = 0 then 0 else 7, held),
    (fun k => if k = 0 then 0 else key k, reads 0 5 (·.2)), (fun k => if k = 0 then key 7 else k, reads 2 5 7),
    (fun k => if k = 0 then key 0 else k, reads 1 5 0)], ∀ b, play P.E P.M (rekey m.1) (fun _ q => inBand q) ω b m.2.adv = !b := by decide +kernel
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
/-! ### The hidden bound, one index past the first anchor's -/
def PL : Par := { P with last := fun _ => some 1 }
def lasts : List (Scr Unit) := [
  do wait 1; un false (.pay 2 p0 1 0); un true (.pay 2 p0 2 0); wait 2; fails (redo 2 4 0),
  do wait 1; un false (.pay 2 p0 1 0); un true (.pay 2 p0 2 0); wait 2; un false (.redo 2 4 0); un true (.redo 2 4 0); fails (bld .none [8] [9])]
theorem last_needed : ∀ w ∈ lasts, ∀ b, play 2 100 (@scheme (dial true) PL 3) (@X (dial true) P 3) ω b (start fun _ => w).adv = !b ∧
    play 2 100 (@scheme (dial true) PL 3) (@X (dial true) PL 3) ω b (start fun _ => w).adv = false ∧ run true (start fun _ => w) b = false := by decide +kernel
/-- within both bounds the first anchors may differ -/
def within : Scr Unit := start fun _ => do
  wait 1; un false (.pay 2 p0 1 0); un true (.pay 2 p0 2 0); wait 1; block [(← sent (redo 2 3 0)).1] [(2, 0)]
theorem last_run : ∀ b, play 2 100 (@scheme (dial true) PL 3) (@X (dial true) PL 3) ω b within.adv ∧
    ∀ t, (@playT (dial true) PL 3 b t within.adv).run ω := by decide +kernel
#print axioms last_needed
#print axioms last_run
#print axioms take_dec
#print axioms long_play
#print axioms needed
end PrivacyGame.PrimeInBand.Run
