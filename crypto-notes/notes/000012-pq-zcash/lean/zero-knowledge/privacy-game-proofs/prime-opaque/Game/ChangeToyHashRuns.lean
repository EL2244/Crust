import Game.ChangeSymbolicPlay
import Ledger.SimulationTheorem
/-! Kernel runs on the toy hash: scripts, A's own spend, what the types do not enforce, Last epoch. -/
namespace PrivacyGame.PrimeChange.Run
open PrunedLedger Hide
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
def ω : K Tag Nat → Nat | .atom i => 1000 + i | .call t a => ToySizeRuns.H t a
/-- E = 2; an answer is accepted if it lists the words of the request and none is on L -/
def P : Par := ⟨2, 0, 0, 100, 5, 24, (·.headD 0), fun _ => none, fun Y => Y.sg.names.Pairwise (· < ·) ∧ (Y.sg.names = [] → Y.sg.v = 0), fun _ => true,
  fun q y L => y = q.map (·.2) ∧ ∀ v ∈ y, v ∉ vals L.flatten, fun p _ s => s = [p.2.2], false⟩
@[reducible] def dial (ep : Bool) (m : Mode := .joint) : Dial :=   -- info is expiry :: ids; id i < 3 is signed by account i
  ⟨ep, fun a => (1, 1, 70 + a), m, fun l => l.tail.map fun i => (i, if i < 3 then some i else none)⟩
abbrev G := sig 3
deriving instance DecidableEq for Opn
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
  return ⟨⟨← lits Y.sg.names, ← lit Y.sg.fw, Y.sg.v, Y.sg.info, Y.sg.memo⟩, ← lit Y.r,
    (← lits (Y.pairs.map (·.1))).zip (← lits (Y.pairs.map (·.2))), ← lit Y.f, ← lit Y.chg⟩
def got' {α} (x : Option α) : Scr α := fun k => x.elim (.out false) k
def addr (w w' : Fin 3) : Scr Nat := do
  lit (← ask (.seen (two (.addr w) (.addr w')) (bij [])) fun | .addr a => a | _ => none)
def quiet (q : Query G) (c : Bool := false) : Scr Unit :=
  ask q fun | .sent [] none o c' => if o.card = 0 ∧ c = c' then some () else none | _ => none
def sent (q : Query G) : Scr (Body × Multiset (Nat × (Nat × Nat) × Opn)) := do
  let x ← ask q fun | .sent [] (some (.inl Y)) o false => some (Y, o) | _ => none
  return (← litF x.1, x.2)
def built (q : Query G) : Scr (Multiset Body × Multiset (Nat × (Nat × Nat) × Opn)) :=
  ask q fun | .sent [] (some (.inr Y)) o false => some (Y, o) | .sent [] none o false => some (0, o) | _ => none
def listed (q : Query G) : Scr (List (Nat × Nat)) := ask q fun | .sent [l] none _ false => l | _ => none
def block (b : List Body) (l : List (Nat × Nat)) : Scr Unit := do
  ask (.block (← b.mapM litF)) fun | .joined l' => if l = l' then some () else none | _ => none
def took (a : Nat) (x : Opn) (v t : Nat) : Scr Unit :=
  ask (.give a x) fun | .took v' t' => if v = v' ∧ t = t' then some () else none | _ => none
def fails (q : Query G) : Scr Unit := ask q fun | .fail => some () | _ => none
def refused (q : Query G) : Scr Unit := ask q fun | .refused => some () | _ => none
def side (w : Fin 3) (l : List (Slot G)) (v : Int := 0) : Side G := ⟨w, v, [], [9], l⟩
def pay (u : Nat) (p p' : Side G) (r f : Nat) (β : Bij := bij []) : Query G := .seen (two (.pay u p r f) (.pay u p' r f)) β
def redo (u r f : Nat) (β : Bij := bij []) : Query G := .seen (fun _ => .redo u r f) β
def asks (lo hi : Nat) (x x' : Thing G) (β : Bij := bij []) : Query G := .seen (two (.ask lo hi x) (.ask lo hi x')) β
def wait : Nat → Scr Unit | 0 => pure () | k + 1 => do block [] []; wait k
/-- A's calls, logged -/
abbrev Log := StateT (List Call) Scr
def hq (t : Tag) (a : List Nat) : Log Nat := fun D => do return (← lit (← call (.ask (t, a))).1, (t, a) :: D)
/-- a step, which must grant o (c = true) or not -/
def does (w : Wit) (o : Obj) (c : Bool := true) : Log Unit := fun D => do want (decide (o ∈ (← call (.step w D)).2) = c); return ((), D)
/-- fee join, approval under A's policy (au = H_ak(avk, 3)), authorization join, close, for one action (alpha, pair) with net = v -/
def finish (r s al : Nat) (p : Nat → Log (Nat × Nat)) (v : Int) (w : Nat → Sg → Wit) : Log Body := do
  let av ← hq .pol [1, 1, 5, 6]; let au ← hq .ak [av, 3]; let rk ← hq .rk [al, au]
  let fm ← hq .fm [0, ← hq .fb [1, s], 0, 0]; let fw ← hq .fcw [fm, au]; let m : Sg := ⟨[rk], fw, v, [], []⟩
  let t ← hq .tx m.ser; let p ← p t; let chg ← hq .cm [← hq .cg [s, r / 2], 1, 0, t]
  let Y : Body := ⟨⟨[rk], fw, v, [], []⟩, r, [p], 0, chg⟩; let on ← hq .on [av, ← hq .tx Y.sg.ser]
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
def own (r θ pk v rcm : Nat) : Scr (Body × Note Nat) := do
  let Y ← (do
    finish r (θ + r) (← hq .out [θ, rcm, pk, v]) (fun k => return (← hq .cm [rcm, pk, v, k], ← hq .pad [θ])) (-v)
      (.out rcm pk v [θ] θ · r ·) : Log Body) []
  return (Y.1, ⟨pk, v, (← call (.ask (.tx, Y.1.sg.ser))).1, rcm⟩)
abbrev run (ep : Bool) (m : Scr Unit) (b : Bool) := play P.E P.M (@scheme (dial ep) P 3) (fun _ _ => true) ω b m.adv
def start (k : Nat → Scr Unit) : Scr Unit := do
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
/-- A spends its own note by the steps; not twice -/
def spends : Scr Unit := do
  let pk ← Prod.fst <$> (do hq .pk [← hq .ak [← hq .pol [1, 1, 5, 6], 3], 2] : Log Nat) []
  let x ← own 0 70 pk 5 8
  let sp (h r : Nat) (c : Bool) : Scr Unit := Prod.fst <$> (do
    let ak ← hq .ak [← hq .pol [1, 1, 5, 6], 3]; let cm ← hq .cm [8, ← hq .pk [ak, 2], 5, x.2.ψ]
    let m ← hq .mk [8, 2, cm]; let nf ← (List.range 6).mapM fun e => hq .nf [m, e]
    let p := (nf.getD (r / 2) 0, nf.getD (r / 2 + 1) 0); let al ← hq .sp [r, cm]
    if c then let Y ← finish r r al (fun _ => pure p) 5 (.spend 5 x.2.ψ 8 · 2 h r r ·); block [Y] []
    else does (.spend 5 x.2.ψ 8 ak 2 h r r x.1.sg) ⟨.act 5, r, {.d (← hq .rk [al, ak]) (srt p) x.1.sg}⟩ false : Log Unit) []
  sp 1 1 false; block [x.1] []; wait 1; sp 2 2 false; sp 1 2 true; wait 1; sp 1 4 false
theorem spends_run : ∀ b, run true spends b := by decide +kernel
/-! ### What the types of the game do not enforce holds of this scheme -/
section
variable [Dial] {U} (P : Par)
def Blind {α} (m : Alg (sig U) α) : Prop := ∀ ω t L ws B B', m ω t L ws B = ((m ω t L ws B').1, (m ω t L ws B').2.1, B)
/-- wallets neither read nor change the box -/
theorem blind : let s : Scheme (sig U) := scheme P
    Blind s.addr ∧ Blind s.wake ∧ (∀ y p, Blind (s.pay y p)) ∧ (∀ y, Blind (s.redo y)) ∧ (∀ x, Blind (s.take x)) ∧
    (∀ x a b, Blind (s.ask x a b)) ∧ ∀ x y, Blind (s.hear x y) := by
  refine ⟨?_, ?_, fun y p ω t L ws B B' => ?_, ?_, ?_, fun _ _ _ _ _ _ ws _ _ => by cases ws <;> rfl, ?_⟩ <;>
    try (intros; intro _ _ _ _ _ _; rfl)
  cases ws; rfl
  simp only [scheme, List.head?_cons, Option.elim]; split <;> rfl
/-- the keyless parts read calls of H only, no seed and no coin -/
theorem keyless {ω ω' : K Tag Nat → Nat} (h : ∀ t a, ω (.call t a) = ω' (.call t a)) :
    let s : Scheme (sig U) := scheme P
    (∀ x, s.serve x ω = s.serve x ω') ∧ (∀ k l, s.build k l ω = s.build k l ω') ∧ (∀ b, s.valid b ω = s.valid b ω') ∧
    (∀ b x, s.has b x ω = s.has b x ω') ∧ ∀ c, s.call c ω = s.call c ω' := by
  have : Ho ω = Ho ω' := by funext t a; exact h t a
  simp only [scheme, this, implies_true, and_self]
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
end PrivacyGame.PrimeChange.Run
