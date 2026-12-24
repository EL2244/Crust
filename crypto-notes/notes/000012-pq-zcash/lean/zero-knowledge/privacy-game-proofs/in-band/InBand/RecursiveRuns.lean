import InBand.RecursivePadding
import Ledger.SimulationTheorem
/-! Kernel runs on the toy hash: the game is played, the clauses bite, the premises of the theorem can be met. -/
namespace PrivacyGame.Recursive.Run
open PrunedLedger Hide
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
def ω : K Tag Nat → Nat | .atom i => 1000 + i | .call t a => ToySizeRuns.H t a
/-- Hear accepts the requested words with a hash over them, if none is on L -/
def R : Pubr := ⟨fun _ _ _ => true, fun _ _ => true, fun _ _ _ _ => true,
  fun H r _ => ([(.pub, r.map (·.2))], H .pub (r.map (·.2)) :: r.map (·.2)),
  fun r y vs L => y = vs ++ r.map (·.2) ∧ ∀ x ∈ r, x.2 ∉ words L.flatten, fun _ => none, none⟩
abbrev G := sig 3
/-- C = 2, E = 2, lag 1, K = 4, at most 8 actions -/
def P : Params := ⟨2, 100, 8, 2, 1, 16, 4, 6, 5⟩
theorem P_ok : P.Ok ∧ P.L + 1 < 2 ^ P.d' := ⟨by constructor <;> decide, by decide⟩
abbrev sch : Scheme G := padded P ToySizeRuns.S R
/-- A outputs true iff every answer is of the kind that the script expects -/
def Scr (α : Type) := (α → Adv G) → Adv G
instance : Monad Scr where
  pure a k := k a
  bind m f k := m fun a => f a k
def Scr.adv (m : Scr Unit) : Adv G := m fun _ => .out true
def want (c : Bool) : Scr Unit := fun k => if c then k () else .out false
def ask {α} (q : Query G) (f : Ans G → Option α) : Scr α := fun k => .query q fun a => (f a).elim (.out false) k
def call (c : Own) : Scr (Nat × MBox) := Adv.call (G := G) c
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
def litF (Y : Form) : Scr Form := do
  return ⟨⟨← lit Y.eff.n, (← lit Y.eff.vb.toNat : Nat) - (← lit (-Y.eff.vb).toNat : Nat), ← lit Y.eff.id, ← lits Y.eff.ext,
    ← lits Y.eff.memo, ← lits Y.eff.A⟩, ← lit Y.ℓ, ← lit Y.e, (← lits (Y.pairs.map (·.1))).zip (← lits (Y.pairs.map (·.2))),
    ← lit Y.fee, ← lit Y.cms⟩
def got' {α} (x : Option α) : Scr α := fun k => x.elim (.out false) k
def addr (w w' : Fin 3) : Scr Nat := do
  lit (← ask (.seen (two (.addr w) (.addr w')) (bij [])) fun | .addr a => a | _ => none)
def quiet (q : Query G) (c : Bool := false) : Scr Unit :=
  ask q fun | .sent [] none o c' => if o.card = 0 ∧ c = c' then some () else none | _ => none
def sent (q : Query G) : Scr (Form × Multiset (Nat × (Nat × Nat) × Opn)) := do
  let x ← ask q fun | .sent [] (some (.inl Y)) o false => some (Y, o) | _ => none
  return (← litF x.1, x.2)
def built (q : Query G) : Scr (Multiset Form × Multiset (Nat × (Nat × Nat) × Opn)) :=
  ask q fun | .sent [] (some (.inr Y)) o false => some (Y, o) | .sent [] none o false => some (0, o) | _ => none
def listed (q : Query G) : Scr (List (Nat × Nat)) := ask q fun | .sent [l] none _ false => l | _ => none
def block (b : List Form) (l : List (Nat × Nat)) : Scr Unit := do
  ask (.block (← b.mapM litF)) fun | .joined l' => if l = l' then some () else none | _ => none
def took (a c : Nat) (v t : Nat) : Scr Unit :=
  ask (.give a (none, c)) fun | .took v' t' => if v = v' ∧ t = t' then some () else none | _ => none
def fails (q : Query G) : Scr Unit := ask q fun | .fail => some () | _ => none
def refused (q : Query G) : Scr Unit := ask q fun | .refused => some () | _ => none
def side (w : Fin 3) (k : Nat) (l : List (Slot G)) (v : ℤ := 0) (id : Nat := 0) (x : List Nat := []) : Side G :=
  ⟨w, v, (id, []), .replicate k 1, l, (x.getD · 0)⟩
def pay (u : Nat) (p p' : Side G) (r f : Nat) (β : Bij) : Query G := .seen (two (.pay u p r f) (.pay u p' r f)) β
def redo (u r f : Nat) (β : Bij) : Query G := .seen (fun _ => .redo u r f) β
def asks (lo hi : Nat) (x x' : Thing G) (β : Bij) : Query G := .seen (two (.ask lo hi x) (.ask lo hi x')) β
/-- A mints a note for a; its memo holds a cell under the key ek, and the words m -/
def mint (L : Chain) (a ek v id : Nat) (m : List Nat) : Scr (Form × Nat) := do
  let ψ ← call (.ask (.pub, [id])); let κ ← call (.ask (.own, [5, pkOf a])); let cm ← call (.ask (.cm, [κ.1, ψ.1, v]))
  let A ← call (.ask (.cell, [id])); let c ← call (.ask (.cm, [id])); let e ← call (.enc ek id ⟨pkOf a, v, ψ.1, 5⟩ 3)
  let Y : Form := ⟨⟨1, -v, id, [], e.1 :: m, [A.1]⟩, (fullChain P L).length, L.length / 2, [(cm.1, ψ.1)], 0, c.1⟩
  let tx ← call (.ask (.tx, Y.eff.args))
  let _ ← call (.free (Y.inst P (anchor P ToySizeRuns.H (fullChain P L)) 0) [(0, tx.1), (sgn Y).2]
    [(.pub, [id]), (.cm, [κ.1, ψ.1, v]), (.cell, [id]), (.cm, [id])])
  return (Y, e.1)
/-- Every move, answered on both sides; the comment is the number of the query -/
def long : Scr Unit := do
  let β := bij [(10, [1, 2, 0]), (20, [1, 0]), (30, [1, 0])]
  let a ← addr 0 1; let a' ← addr 0 1; let a2 ← addr 1 2                                         -- 0-2
  quiet (.unseen false (.addr 2)); quiet (.unseen true (.addr 0))                                -- 3, 4
  let Y ← sent (pay 10 (side 0 3 [.sealed (.inl a) 30, .sealed (.inr 3) 20, .opn a 7] (-90) 77 [1, 2, 9])
    (side 2 3 [.opn a 7, .sealed (.inl a2) 12, .sealed (.inl a') 25] (-90) 77 [9, 5, 6]) 0 1 β)  -- 5
  let x ← got' (the Y.2); let c ← lit x.2.2.2
  want (Y.1.eff.n = 6 ∧ Y.1.eff.memo.length = 3 ∧ c ∈ Y.1.eff.memo ∧ x.2.2.1.map (·.2) = some 9)
  let m ← mint [] a' (ekOf a') 11 55 Y.1.eff.memo                                                -- A's cell, and copies of all cells of Y
  block [m.1] []; fails (.give a (none, m.2)); took a' m.2 11 1; fails (.give a' (none, m.2))    -- 6-9
  for y in Y.1.eff.memo do for z in [a, a', a2] do fails (.give z (none, y))                     -- 10-18: not on L
  fails (.block [{ Y.1 with eff := { Y.1.eff with memo := [] } }]); block [Y.1] [(10, 1)]        -- 19, 20
  fails (.give a x.2.2); took a c 7 2                                                            -- 21, 22
  for y in Y.1.eff.memo do for z in [a, a', a2] do fails (.give z (none, y))                     -- 23-31: taken or foreign
  let m' ← mint [[m.1], [Y.1]] a (ekOf a + 1) 4 56 []; block [m'.1] []; fails (.give a (none, m'.2))  -- 32, 33: other key
  let r ← listed (asks 1 2 (.note (.slot 10 1)) (.decoy 2 5) β); quiet (.hear 34 (R.serve ToySizeRuns.H r [])) true  -- 34, 35
  let Z ← sent (pay 20 (side 0 1 [.inp (.slot 10 0), .inp (.given 22)])                          -- 36: fillers
    (side 1 1 [.sealed (.inr 4) 3, .inp (.slot 10 2)]) 3 2 β)
  let Z' ← sent (redo 20 3 3 β); want (Z'.1.eff = Z.1.eff ∧ Z.1.eff.memo.length = 2)             -- 37
  block [Z'.1] [(20, 3)]; for y in Z.1.eff.memo do fails (.give a (none, y))                     -- 38-40
  quiet (.unseen false (.pay 30 (side 0 1 [.inp (.given 8), .opn a2 3] 0 0 [0, 4]) 4 1))         -- 41
  quiet (.unseen true (.pay 30 (side 0 1 [.opn a2 3, .inp (.slot 20 0)] 0 0 [4]) 4 0)); quiet (.unseen true (.wake 1))
  quiet (.unseen false (.redo 30 4 0))                                                           -- 42-44
  fails (.build .merged (two [.inr 44, .inr 44] [.inr 42, .inr 42]) β)
  let o ← built (.build .none (two [.inr 41] [.inr 42]) β); let b ← built (.build .block (two [.inr 44] [.inr 42]) β)
  want (o.2 = b.2); block [← got' (the b.1)] [(30, 0)]; took a2 (← got' (the o.2)).2.2.2 3 5
  let T ← sent (pay 50 (side 0 0 [.inp (.rest 30), .inp (.rest 20)]) (side 1 0 [.inp (.given 22), .inp (.rest 20)]) 5 0 β)
  block [T.1] [(50, 0)]
abbrev run (S : Scheme G) (X : Pub G → Query G → Bool) (m : Scr Unit) (b : Bool) := play P.E P.M S X ω b m.adv
theorem long_run : ∀ b, run sch (XW P) long b := by decide +kernel
/-- the play on terms never stops on it -/
theorem long_play : ∀ s t, (playT P ToySizeRuns.S R s t (padA P long.adv .init)).run ω := by decide +kernel
/-! ### Each clause is needed: dropped, A tells the sides apart; kept, the query is refused -/
def less (c : List (Fin 3)) (k ib : Bool) (C : Pub G) (q : Query G) : Bool := Xs P c C q && (!k || shared C q) && (!ib || inBand q)
def start (k : Nat → Scr Unit) : Scr Unit := do
  let a ← addr 0 0
  let p := side 0 2 [.sealed (.inl a) 30, .sealed (.inl a) 30] (-100) 77
  block [(← sent (pay 1 p p 0 1 (bij []))).1] [(1, 1)]
  k a
def n (j : Nat) : Slot G := .inp (.slot 1 j)
def answered (q : Query G) : Scr Unit := do let _ ← sent q
def wait : Nat → Scr Unit | 0 => pure () | k + 1 => do block [] []; wait k
def own : Query G := pay 2 (side 0 0 [n 0]) (side 1 0 [n 0]) 1 0 (bij [])
def ground (a : Nat) : Query G := pay 2 (side 0 1 [n 0]) (side 0 1 [.sealed (.inl a) 0]) 1 0 (bij [])
def age : Query G := pay 2 (side 0 0 [.inp (.rest 3)]) (side 0 0 [n 0]) 12 0 (bij [])
def young : Scr Unit := do wait 5; block [(← sent (pay 3 (side 0 0 [n 1]) (side 0 0 [n 1]) 6 0 (bij []))).1] [(3, 0)]; wait 5
/-- nine addresses: one wallet repeats a key, three wallets in turn do so less -/
def keys : Scr Unit := do
  let l ← (List.finRange 3).mapM fun w => do return [← addr 0 w, ← addr 0 w, ← addr 0 w].map ekOf
  want (∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ ∃ k ∈ x, k ∈ y)
/-- k too small on side 1: the third sealed note has no cell and is not taken -/
def room (a : Nat) : Query G := pay 2 (side 0 1 [n 0, n 1, .sealed (.inl a) 1] (-5) 5)
  (side 0 1 [.sealed (.inl a) 1, .sealed (.inl a) 1, .sealed (.inl a) 1] (-5) 5) 1 0 (bij [])
theorem drop_own : ∀ b, run sch (less [1, 2] true true) (start fun _ => answered own) b = !b := by decide +kernel
theorem drop_ground : ∀ b, run sch (less [0, 2] true true) (start fun a => answered (ground a)) b = !b := by decide +kernel
theorem drop_age : ∀ b, run sch (less [0, 1] true true) (start fun _ => do young; answered age) b = !b := by decide +kernel
theorem drop_shared : ∀ b, run sch (less [0, 1, 2] false true) keys b = !b := by decide +kernel
theorem drop_room : ∀ b, run sch (less [0, 1, 2] true false) (start fun a => do
    block [(← sent (room a)).1] [(2, 0)]; let _ ← listed (asks 3 4 (.note (.slot 2 2)) (.note (.slot 2 2)) (bij []))) b = !b := by
  decide +kernel
theorem kept : ∀ b, run sch (XW P) (start fun a => do
    refused own; refused (ground a); refused (room a); refused (.seen (two (.addr 0) (.addr 1)) (bij []))
    refused (pay 2 (side 0 1 [n 0, .opn a 1] 0 0 [0, 1]) (side 0 1 [n 0, .opn a 1] 0 0 [0, 2]) 1 0 (bij []))  -- text
    refused (pay 2 (side 0 1 [n 0, .opn 0 1]) (side 0 1 [n 0, .opn 0 1]) 1 0 (bij [])); young; refused age) b := by
  decide +kernel
/-- nodes that do not bind memo to the ring lose: A strips the cells, the form stays valid and nothing lands -/
def loose : Scheme G := { sch with
  valid := fun b ω L B => let H := (envR (U := 3) ToySizeRuns.S ω).H; let ch := fullChain P (L ++ [b])
    Rules P ch ∧ ∀ x ∈ forms ch, ∀ j < x.2.eff.c, x.2.inst P (anchor P H (ch.take x.2.ℓ)) j ∈ B.1.1 }
theorem no_bind : ∀ b, run loose (XW P) (start fun a => do
    let Y ← sent (pay 2 (side 0 1 [n 0]) (side 0 1 [n 1]) 1 0 (bij [])); block [{ Y.1 with eff := { Y.1.eff with memo := [] } }] []
    wait 4; answered (pay 3 (side 0 1 [n 1]) (side 0 1 [n 1]) 6 0 (bij []))) b = !b := by decide +kernel
/-- what C hands to Take at landing for a sealed output is a cell, no note -/
theorem places {U P S ω e y L x m} (h : release (U := U) P S ω e y L = some x) (g : x.made = some m) : ∀ o ∈ m.plc, o.1 = none := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; cases g; exact List.forall_mem_map.2 fun _ _ => rfl
/-- what A is shown by a call other than dec does not depend on the table -/
theorem hidden {U P S R c ω L B T T'} (n : ∀ d x, c ≠ .dec d x) : ((padded (U := U) P S R).call c ω L (B, T)).1 = ((padded (U := U) P S R).call c ω L (B, T')).1 := by
  cases c <;> first | rfl | exact absurd rfl (n _ _)
#print axioms long_play
#print axioms drop_shared
end PrivacyGame.Recursive.Run
