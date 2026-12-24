import Game.RecursivePlay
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
abbrev sch : Scheme G := scheme ToySizeRuns.P ToySizeRuns.S R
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
def sent (q : Query G) : Scr (Form × Multiset (Nat × (Nat × Nat) × Note Nat)) := do
  let x ← ask q fun | .sent [] (some (.inl Y)) o false => some (Y, o) | _ => none
  return (← litF x.1, x.2)
def built (q : Query G) : Scr (Multiset Form × Multiset (Nat × (Nat × Nat) × Note Nat)) :=
  ask q fun | .sent [] (some (.inr Y)) o false => some (Y, o) | .sent [] none o false => some (0, o) | _ => none
def listed (q : Query G) : Scr (List (Nat × Nat)) := ask q fun | .sent [l] none _ false => l | _ => none
def block (b : List Form) (l : List (Nat × Nat)) : Scr Unit := do
  ask (.block (← b.mapM litF)) fun | .joined l' => if l = l' then some () else none | _ => none
def took (a : Nat) (x : Note Nat) (v t : Nat) : Scr Unit :=
  ask (.give a x) fun | .took v' t' => if v = v' ∧ t = t' then some () else none | _ => none
def fails (q : Query G) : Scr Unit := ask q fun | .fail => some () | _ => none
def refused (q : Query G) : Scr Unit := ask q fun | .refused => some () | _ => none
def side (w : Fin 3) (l : List (Slot G)) (v : Int := 0) (id : Nat := 0) : Side G := ⟨w, v, (id, []), [9], l⟩
def pay (u : Nat) (p p' : Side G) (r f : Nat) (β : Bij) : Query G := .seen (two (.pay u p r f) (.pay u p' r f)) β
def redo (u r f : Nat) (β : Bij) : Query G := .seen (fun _ => .redo u r f) β
def asks (lo hi : Nat) (x x' : Thing G) (β : Bij) : Query G := .seen (two (.ask lo hi x) (.ask lo hi x')) β
/-- a note that A mints with its free call, at the tip of L -/
def mint (L : Chain) (pk v id : Nat) : Scr (Form × Note Nat) := do
  let ψ ← call (.ask (.pub, [id])); let κ ← call (.ask (.own, [5, pk])); let cm ← call (.ask (.cm, [κ.1, ψ.1, v]))
  let A ← call (.ask (.cell, [id])); let c ← call (.ask (.cm, [id]))
  let Y : Form := ⟨⟨1, -v, id, [], [], [A.1]⟩, (fullChain ToySizeRuns.P L).length, L.length / 2, [(cm.1, ψ.1)], 0, c.1⟩
  let tx ← call (.ask (.tx, Y.eff.args))
  let _ ← call (.free (Y.inst ToySizeRuns.P (anchor ToySizeRuns.P ToySizeRuns.H (fullChain ToySizeRuns.P L)) 0) tx.1
    [(.pub, [id]), (.cm, [κ.1, ψ.1, v]), (.cell, [id]), (.cm, [id])])
  return (Y, ⟨pk, v, ψ.1, 5⟩)

/-- Every move, answered on both sides; the comment is the number of the query. E = 2, lag 1, C = 2, K = 4. -/
def long : Scr Unit := do
  let β := bij [(10, [1, 2, 3, 0])]
  let γ := bij [(10, [1, 2, 3, 0]), (20, [1, 0]), (21, [1, 0]), (30, [1, 0]), (40, [1, 0])]
  let a ← addr 0 1; let a' ← addr 0 0                                                            -- 0, 1
  quiet (.unseen false (.addr 2)); quiet (.unseen true (.addr 2))                                -- 2, 3
  quiet (.seen (two (.wake 0) (.wake 2)) β); quiet (.hear 4 ([], [1])); quiet (.unseen false (.wake 1))  -- 4-6
  let Y ← sent (pay 10 (side 0 [.sealed (.inl a) 30, .sealed (.inl a') 20, .sealed (.inr 2) 10, .opn a 7] (-90) 77)
    (side 1 [.opn a 7, .sealed (.inl a) 12, .sealed (.inr 3) 25, .sealed (.inl a) 9] (-90) 77) 0 1 β)  -- 7
  let x ← got' (the Y.2)
  block [Y.1] [(10, 1)]; took a x.2.2 7 1; fails (.give a x.2.2)                                 -- 8-10
  let m ← mint [[Y.1]] a' 11 55
  block [m.1] []; took a' m.2 11 2                                                               -- 11, 12
  let r ← listed (asks 1 2 (.note (.slot 10 0)) (.decoy 2 5) β)                                  -- 13
  quiet (.hear 13 (R.serve ToySizeRuns.H r [])) true; quiet (.unseen true (.ask 0 3 (.note (.slot 10 1))))  -- 14, 15
  let Z ← sent (pay 20 (side 2 [.inp (.slot 10 1), .inp (.given 9)])                             -- 16: payer ≠ owner
    (side 1 [.inp (.slot 10 1), .inp (.slot 10 3)]) 2 2 β)
  refused (asks 2 3 (.note (.slot 10 1)) (.note (.slot 10 3)) β)                                 -- 17: β no longer fits
  let l ← listed (asks 2 3 (.note (.slot 10 1)) (.note (.slot 10 3)) γ)                          -- 18: matched late
  want (l.map (·.2) ⊆ Z.1.pairs.map (·.2))
  let Z' ← sent (redo 20 2 3 γ)                                                                  -- 19
  want (Z'.1.pairs = Z.1.pairs ∧ Z'.1.cms ≠ Z.1.cms)
  let V ← sent (pay 21 (side 0 [.inp (.slot 10 1), .sealed (.inl a) 4])                          -- 20: a repeat, other splits
    (side 1 [.inp (.rest 10), .inp (.slot 10 3)]) 2 1 γ)
  want ((V.1.pairs.filter (· ∈ Z.1.pairs)).length = 1)
  block [] []; fails (.block [{ V.1 with ℓ := 5 }])                                              -- 21, 22
  let _ ← call (.lift (V.1.inst ToySizeRuns.P (anchor ToySizeRuns.P ToySizeRuns.H (fullChain ToySizeRuns.P [[Y.1], [m.1]])) 0) 4 5)
  block [{ V.1 with ℓ := 5 }] [(21, 1)]                                                          -- 23
  quiet (.unseen false (.pay 30 (side 0 [.inp (.slot 10 0), .opn 999 3]) 4 1))                   -- 24
  quiet (.unseen true (.pay 31 (side 2 [.inp (.slot 10 2)]) 4 2)); block [] []                   -- 25, 26
  quiet (.unseen true (.pay 30 (side 0 [.opn 999 3, .inp (.given 12)]) 3 4))                     -- 27
  quiet (.unseen true (.redo 30 5 1)); quiet (.unseen false (.pay 31 (side 2 [.inp (.slot 10 2)]) 5 2))  -- 28, 29
  let o ← built (.build .none (two [.inr 24] [.inr 27]) γ)                                       -- 30
  let g ← built (.build .merged (two [.inr 24, .inr 29] [.inr 25, .inr 28]) γ)                   -- 31
  let b ← built (.build .block (two [.inl Z.1, .inr 29, .inr 24] [.inr 28, .inl Z.1, .inr 25]) γ)  -- 32
  want (o.1 = 0 ∧ o.2.card = 1 ∧ o.2 = b.2 ∧ b.1 = { Z.1 with ℓ := 7 } ::ₘ g.1)
  block [← got' (the (g.1.filter (·.fee = 2))), ← got' (the (g.1.filter (·.fee = 1)))] [(30, 1), (31, 2)]  -- 33
  let W ← sent (pay 40 (side 0 [.inp (.given 9), .sealed (.inl a') 2])                           -- 34: next epoch
    (side 1 [.sealed (.inl a) 5, .inp (.slot 10 1)]) 5 1 γ)
  want ((W.1.pairs.filter (·.1 ∈ Z.1.pairs.map (·.2))).length = 1)
  let W' ← sent (redo 40 6 1 γ)                                                                  -- 35: second epoch
  block [W'.1] [(40, 1)]                                                                         -- 36
  let T ← sent (pay 50 (side 1 [.inp (.rest 30), .inp (.slot 40 1)]) (side 0 [.inp (.rest 31), .sealed (.inr 3) 1]) 7 0 γ)
  block [T.1] [(50, 0)]
abbrev run (S : Scheme G) (X : Pub G → Query G → Bool) (m : Scr Unit) (b : Bool) := play ToySizeRuns.P.E ToySizeRuns.P.M S X ω b m.adv
theorem long_run : ∀ b, run sch (X ToySizeRuns.P R) long b := by decide +kernel
/-- the play on terms never stops on it: with either stop bit the output is true -/
theorem long_play : ∀ s t, (playT ToySizeRuns.P ToySizeRuns.S R s t long.adv).run ω := by decide +kernel
/-- notes 0, 1 (30 each, wallet 0 on both sides), 2 (30; wallet 0 | wallet 1); the rest is 9; queries 0-3, tip 1 -/
def start (k : Nat → Scr Unit) : Scr Unit := do
  let a ← addr 0 0; let a' ← addr 0 1
  let p := side 0 [.sealed (.inl a) 30, .sealed (.inl a) 30, .sealed (.inl a') 30] (-100) 77
  block [(← sent (pay 1 p p 0 1 (bij []))).1] [(1, 1)]
  k a
def n (j : Nat) : Slot G := .inp (.slot 1 j)
def answered (q : Query G) : Scr Unit := do let _ ← sent q
/-! ### Each further clause is needed: dropped, side 0 is answered and side 1 fails; kept, both are refused -/
def owner : Query G := pay 2 (side 0 [n 0, n 2]) (side 0 [n 0, n 2]) 1 0 (bij [])
def ground (a : Nat) : Query G := pay 2 (side 0 [n 0]) (side 0 [.sealed (.inl a) 0]) 1 0 (bij [])
def age (a : Nat) : Query G := pay 2 (side 0 [n 0, .sealed (.inl a) 1]) (side 0 [n 0, n 1]) 8 0 (bij [])
def wait : Nat → Scr Unit | 0 => pure () | k + 1 => do block [] []; wait k
theorem drop_owner : ∀ b, run sch (Xs ToySizeRuns.P [1, 2]) (start fun _ => answered owner) b = !b := by decide +kernel
theorem drop_ground : ∀ b, run sch (Xs ToySizeRuns.P [0, 2]) (start fun a => answered (ground a)) b = !b := by decide +kernel
theorem drop_age : ∀ b, run sch (Xs ToySizeRuns.P [0, 1]) (start fun a => do wait 7; answered (age a)) b = !b := by decide +kernel
theorem kept : ∀ b, run sch (X ToySizeRuns.P R) (start fun a => do refused owner; refused (ground a); wait 7; refused (age a)) b := by
  decide +kernel
/-! ### A Build that does not lift loses; so do a last epoch and a grid without their clauses -/
def noLift : Scheme G := { sch with build := fun _ l _ _ _ _ B =>
  (some (l.map (·.elim id (·.1)) : List Form), [], (l.map (·.elim 0 (mb ·.2))).sum + B) }
def R' : Pubr := { R with last := fun _ => some 2, grid := some 2 }
abbrev host : Scheme G := scheme ToySizeRuns.P ToySizeRuns.S R'
def readR : Scr Unit := start fun _ => do
  wait 2; quiet (.unseen false (.pay 2 (side 0 [n 0]) 2 0)); quiet (.unseen true (.pay 2 (side 0 [n 0]) 3 0))
  want ((← built (.build .block (two [.inr 6] [.inr 7]) (bij []))).1.map (·.ℓ) = {5})
def lateRedo : Scr Unit := start fun _ => do
  quiet (.unseen false (.pay 2 (side 0 [n 0]) 1 0)); wait 7; quiet (.unseen true (.pay 2 (side 0 [n 0]) 8 0))
  answered (redo 2 8 0 (bij []))
theorem no_lift : ∀ b, run noLift (X ToySizeRuns.P R) readR b = b ∧ run sch (X ToySizeRuns.P R) readR b := by decide +kernel
theorem last_epoch : ∀ b, run host (X ToySizeRuns.P R) lateRedo b = b ∧ run sch (X ToySizeRuns.P R) lateRedo b ∧
    !run host (X ToySizeRuns.P R') lateRedo b := by decide +kernel
def onGrid (r : Nat) : Scr Unit := start fun _ => do
  wait 4; quiet (.unseen false (.pay 2 (side 0 [n 0]) 4 0)); quiet (.unseen true (.pay 2 (side 0 [n 0]) r 0))
  want ((← built (.build .block (two [.inr 8] [.inr 9]) (bij []))).1.map (·.ℓ) = {6}); wait 2; answered (redo 2 7 0 (bij []))
theorem grid : ∀ b, run host (X ToySizeRuns.P R) (onGrid 5) b = !b ∧ !run host (X ToySizeRuns.P R') (onGrid 5) b ∧
    run host (X ToySizeRuns.P R') (onGrid 4) b := by decide +kernel
/-- Build fails alike on both sides, and books nothing: rival versions, a rival string, a spent input, a string without
proofs, a copy of an opened cm -/
def clash : Scr Unit := start fun a => do
  let β := bij [(2, [1, 0]), (3, [1, 0])]
  quiet (.unseen false (.pay 2 (side 0 [n 0, .opn a 1]) 1 0)); quiet (.unseen true (.pay 2 (side 0 [.opn a 1, n 1]) 1 0))
  quiet (.unseen false (.pay 3 (side 0 [n 0, n 1]) 1 0)); quiet (.unseen true (.pay 3 (side 2 [.sealed (.inl a) 2, n 1]) 1 0))
  fails (.build .merged (two [.inr 4, .inr 6] [.inr 7, .inr 5]) β); fails (.build .block (two [.inr 4, .inr 4] [.inr 5, .inr 5]) β)
  let Y ← got' (the (← built (.build .block (two [.inr 6] [.inr 7]) β)).1)
  fails (.build .merged (two [.inr 4, .inl Y] [.inl Y, .inr 5]) β)
  fails (.build .merged (fun _ => [.inl { Y with fee := 1 }]) β)
  let o ← got' (the (← built (.build .none (two [.inr 4] [.inr 5]) β)).2)
  let κ ← call (.ask (.own, [o.2.2.rcm, a])); let D := [(.cm, [κ.1, o.2.2.ψ, 1]), (.pub, [1]), (.pub, [2]), (.pub, [3])]
  let Z : Form := ⟨⟨1, 0, 5, [], [], [ToySizeRuns.H .pub [1]]⟩, 0, 0, [(ToySizeRuns.H .cm [κ.1, o.2.2.ψ, 1], ToySizeRuns.H .pub [2])], 0, ToySizeRuns.H .pub [3]⟩
  let _ ← call (.free (Z.inst ToySizeRuns.P (anchor ToySizeRuns.P ToySizeRuns.H []) 0) (Z.eff.tx ToySizeRuns.H) D)
  let _ ← built (.build .merged (fun _ => [.inl Z]) β); fails (.build .merged (two [.inr 4, .inl Z] [.inr 5, .inl Z]) β)
  block [Y] [(3, 0)]; fails (.build .block (two [.inr 4] [.inr 5]) β)
  let _ ← built (.build .merged (two [.inr 4] [.inr 5]) β)
/-- Build's own test reads the tx of an upload not yet shown: one of two Builds fails -/
def Rtx : Pubr := { R with build := fun _ _ _ ys => ∀ y ∈ ys, y.2 % 2 = y.1.fee % 2 }
def coin : Scr Unit := start fun _ => do
  for d in [false, true] do quiet (.unseen d (.pay 2 (side 0 [n 0, n 1]) 1 0)); quiet (.unseen d (.redo 2 1 1))
  let x ← ask (.build .block (two [.inr 4] [.inr 6]) (bij [])) fun | .fail => some true | .sent .. => some false | _ => none
  let y ← ask (.build .block (two [.inr 5] [.inr 7]) (bij [(2, [1, 0])])) fun | .fail => some true | .sent .. => some false | _ => none
  want (x ≠ y)
theorem coin_run : ∀ b, run (scheme ToySizeRuns.P ToySizeRuns.S Rtx) (X ToySizeRuns.P Rtx) coin b ∧ (playT ToySizeRuns.P ToySizeRuns.S Rtx b false coin.adv).run ω := by
  decide +kernel
theorem clash_run : ∀ b, run sch (X ToySizeRuns.P R) clash b ∧ (playT ToySizeRuns.P ToySizeRuns.S R b false clash.adv).run ω := by decide +kernel
/-! ### Each form and clause of the game refuses a query (no further clause is on) -/
def refusals : Scr Unit := start fun a => do
  let β := bij []; let p := side 0 [n 0]; let o := fun x => side 0 [n 0, x]
  refused (.seen (two (.addr 0) (.wake 0)) β)                                                    -- type
  refused (.seen (two (.pay 2 p 1 0) (.pay 3 p 1 0)) β); refused (.seen (two (.pay 2 p 1 0) (.pay 2 p 1 1)) β)  -- u, f
  refused (.seen (two (.pay 2 (side 0 [] 0 5) 0 0) (.pay 2 (side 0 [] 0 5) 1 0)) β)              -- r
  refused (.seen (two (.ask 0 1 (.decoy 0 1)) (.ask 0 2 (.decoy 0 1))) β)
  refused (pay 2 p (o (n 1)) 1 0 β); refused (pay 2 p { p with v := 1 } 1 0 β)                   -- n, v
  refused (pay 2 p { p with info := (1, []) } 1 0 β); refused (pay 2 p { p with memo := [] } 1 0 β)  -- info, memo
  refused (pay 2 p p 2 0 β); refused (pay 2 (o (n 0)) (o (n 0)) 1 0 β); refused (pay 2 p p 0 0 β)   -- tip, distinct, born
  refused (pay 2 p (side 0 [.inp (.given 0)]) 1 0 β)                                             -- not in the book
  refused (pay 2 (side 0 [.sealed (.inl a) 101] (-101) 5) (side 0 [.sealed (.inl a) 100] (-101) 5) 1 0 β)  -- range
  refused (pay 2 p (side 0 [.inp (.rest 1)]) 1 10 β); refused (pay 2 { p with v := -71 } { p with v := -71 } 1 0 β)
  refused (pay 1 p p 1 0 β); refused (redo 2 1 0 β); refused (pay 2 (o (.sealed (.inl 5) 1)) (o (n 1)) 1 0 β)  -- forms
  refused (asks 1 1 (.decoy 0 1) (.decoy 0 1) β); refused (asks 0 1 (.note (.given 0)) (.decoy 0 1) β)
  refused (.hear 0 ([], [])); refused (.give 5 ⟨5, 0, 0, 0⟩); refused (.build .block (fun _ => [.inr 0]) β)
  refused (pay 2 (o (n 1)) (o (n 1)) 1 0 (bij [(2, [0, 0])]))                                    -- no bijection
  refused (pay 2 (o (.opn a 1)) (o (.sealed (.inl a) 1)) 1 0 β)                                  -- J1
  refused (pay 2 (o (.opn a 1)) (o (.opn a 2)) 1 0 β); refused (pay 2 (o (.opn a 1)) (o (.opn 5 1)) 1 0 β)
  let Y ← sent (pay 2 (o (n 1)) (o (.sealed (.inl a) 1)) 1 0 β)                                  -- query 32
  refused (pay 3 p (side 1 [n 2]) 1 0 β); refused (asks 1 2 (.note (.slot 1 0)) (.decoy 0 1) β)  -- J2: Pay, Ask
  let _ ← listed (asks 2 3 (.note (.slot 1 0)) (.decoy 0 1) β)
  refused (asks 2 4 (.note (.slot 1 2)) (.decoy 0 1) β)
  refused (.build .block (two [.inl Y.1] []) β); refused (.build .block (two [.inr 32] [.inr 2]) β)  -- strings, forms
  refused (.build .none (two [.inr 32] [.inr 2]) β)
  wait 5; refused (redo 2 6 0 β); quiet (.unseen false (.redo 2 6 0))
  let Z ← sent (pay 3 p (side 1 [n 2]) 6 0 β)                                                    -- windows miss
  block [Z.1] [(3, 0)]; refused (.unseen false (.redo 2 6 0)); quiet (.unseen true (.redo 2 6 0))  -- spent
theorem refusals_run : ∀ b, run sch (fun _ _ => true) refusals b := by decide +kernel
/-- A proves a payment of its own in the box, mines it and gives the note; without the proofs the block is refused -/
def own : Scr Unit := do
  let a ← addr 0 1
  let q : Req Nat := ⟨[], [(a, 30)], 8, 5, 3, -35, 66, [], 9, [9]⟩
  let Y := ToySizeRuns.pf 5 q 1 [[], []] 2 1; let x := Y.inst ToySizeRuns.P (anchor ToySizeRuns.P ToySizeRuns.H [[], []]) 0
  let _ ← call (.boxV x (Y.v 0) ((.pub, [66]) :: (Y.v 0).calls ToySizeRuns.P ToySizeRuns.H x)); fails (.block [Y.toForm])
  let _ ← call (.boxS (x.A, 0, Y.eff.tx ToySizeRuns.H) (Y.s 0) ((Y.s 0).calls ToySizeRuns.H (Y.eff.tx ToySizeRuns.H)))
  block [Y.toForm] []; took a (ToySizeRuns.outOf (ToySizeRuns.rn 5 q 1) 30) 30 1
theorem own_run : ∀ b, run sch (X ToySizeRuns.P R) own b ∧ (playT ToySizeRuns.P ToySizeRuns.S R b false own.adv).run ω := by decide +kernel
/-! ### What the types of the game do not enforce holds of this scheme -/
section
variable {U} (P : Params) (S : PrunedLedger.Scheme Nat) (R : Pubr)
def Blind {α} (m : Alg (sig U) α) : Prop := ∀ ω t L ws B B', m ω t L ws B = ((m ω t L ws B').1, (m ω t L ws B').2.1, B)
/-- wallets neither read nor change the box -/
theorem blind : let s : Scheme (sig U) := scheme P S R
    Blind s.addr ∧ Blind s.wake ∧ (∀ y p, Blind (s.pay y p)) ∧ (∀ y, Blind (s.redo y)) ∧ (∀ x, Blind (s.take x)) ∧
    (∀ x a b, Blind (s.ask x a b)) ∧ ∀ x y, Blind (s.hear x y) := by
  refine ⟨?_, ?_, fun y p ω t L ws B B' => ?_, ?_, ?_, fun _ _ _ _ _ _ ws _ _ => by cases ws <;> rfl, ?_⟩ <;>
    try (intros; intro _ _ _ _ _ _; rfl)
  cases ws; rfl
  simp only [scheme, List.head?_cons, Option.elim]; split <;> rfl
/-- the keyless parts read calls of H only, no seed and no coin -/
theorem keyless {ω ω' : K Tag Nat → Nat} (h : ∀ t a, ω (.call t a) = ω' (.call t a)) :
    let s : Scheme (sig U) := scheme P S R
    (∀ x, s.serve x ω = s.serve x ω') ∧ (∀ k l, s.build k l ω = s.build k l ω') ∧ (∀ b, s.valid b ω = s.valid b ω') ∧
    (∀ b x, s.has b x ω = s.has b x ω') ∧ ∀ c, s.call c ω = s.call c ω' := by
  have : (envR (U := U) S ω).H = (envR (U := U) S ω').H := by funext t a; exact h t a
  simp only [scheme, this, implies_true, and_self]
end
/-! ### The premises Bounded and Counted hold with one Q = Z for every N -/
theorem sm_mono : ∀ {p : Play Tag} {c c'}, c ≤ c' → Small p c → Small p c'
  | .ret _, _, _, _, h => h
  | .ask .., _, _, l, h | .shw .., _, _, l, h | .dec .., _, _, l, h | .test .., _, _, l, h =>
    ⟨h.1.trans l, fun v => sm_mono (Nat.sub_le_sub_right l _) (h.2 v)⟩
theorem sm_ask {t a k} (c) (g : ∀ v, Small (k v) c) : Small (τ := Tag) (.ask t a k) (c + (a.length + 2)) :=
  ⟨by omega, fun v => by simpa using g v⟩
theorem sm_shw {x k} (c n) (h : Tm.szs [x] ≤ n) (g : ∀ v, Small (k v) c) : Small (τ := Tag) (.shw x k) (c + n) :=
  ⟨by simp [Tm.szs] at h; omega, fun v => sm_mono (by simp [Tm.szs] at h; omega) (g v)⟩
theorem sm_test {x y k} (c n) (h : Tm.szs [x, y] ≤ n) (g : ∀ v, Small (k v) c) : Small (τ := Tag) (.test x y k) (c + n) :=
  ⟨by simp [Tm.szs] at h; omega, fun v => sm_mono (by simp [Tm.szs] at h; omega) (g v)⟩
theorem sz_h {t a l m n} (h : Tm.szs a ≤ m) (g : Tm.szs l ≤ n) : Tm.szs (τ := Tag) (.h t a :: l) ≤ m + n + 4 := by
  simp [Tm.szs, Tm.sz]; omega
theorem sz_w {v l n} (g : Tm.szs l ≤ n) : Tm.szs (τ := Tag) (.w v :: l) ≤ n + 4 := by simp [Tm.szs, Tm.sz]; omega
theorem sz_a {v l n} (g : Tm.szs l ≤ n) : Tm.szs (τ := Tag) (.atom v :: l) ≤ n + 4 := by simp [Tm.szs, Tm.sz]; omega
theorem dec_eq (p : Prop) (a b : Decidable p) : a = b := Subsingleton.elim a b
theorem not_true (a : Bool) (h : false = a) : ¬ a = true := by simp [← h]
section
open Lean Meta
def kw (e : Expr) : MetaM Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
/-- the outermost bit on which e waits: its context, the bit, its type -/
partial def stuck (e : Expr) : MetaM ((Expr → Expr) × Expr × Expr) := do
  let a := e.getAppArgs
  match e.getAppFn with
  | .proj s i x => let r ← stuck (← kw x); return (fun y => mkAppN (.proj s i (r.1 y)) a, r.2)
  | f@(.const c _) =>
    let i ← match ← getConstInfo c with | .recInfo r => pure r.getMajorIdx | .quotInfo _ => pure 5 | _ => throwError "stuck"
    let t ← kw (← inferType a[i]!)
    if t.isConstOf ``Bool || t.isAppOf ``Decidable then return (fun y => mkAppN f (a.set! i y), a[i]!, t)
    let r ← stuck (← kw a[i]!); return (fun y => mkAppN f (a.set! i (r.1 y)), r.2)
  | _ => throwError "stuck"
/-- the value v of a bit m that only compares words with themselves or with words known to differ, and a proof of v = m -/
partial def known (m t : Expr) : MetaM (Expr × Expr) := do
  if t.isConstOf ``Bool then
    let w ← kw m
    if w.isConst then return (w, ← mkEqRefl w)
    let (k, m', t') ← stuck w; let (v', h') ← known m' t'; let (v, h) ← known (k v') t
    let mot ← withLocalDeclD `b t' fun b => do mkLambdaFVars #[b] (← mkEq v (k b))
    return (v, mkApp6 (mkConst ``Eq.ndrec [0, 1]) t' v' mot h m' h')
  let p ← kw t.appArg!
  let done (v : Expr) := (v, mkApp3 (mkConst ``dec_eq) t.appArg! v m)
  if let some (ty, a, b) := p.eq? then
    let ty ← kw ty
    if ty.isConstOf ``Nat then
      let a' ← kw a; let b' ← kw b
      if a' == b' then return done (mkApp2 (mkConst ``isTrue) t.appArg! (← mkEqRefl a))
      for d in ← getLCtx do                                 -- a hypothesis that the two words differ
        if let some (_, x, y) := d.type.ne? then
          if x == a' && y == b' then return done (mkApp2 (mkConst ``isFalse) t.appArg! d.toExpr)
          if x == b' && y == a' then
            return done (mkApp2 (mkConst ``isFalse) t.appArg! (mkApp4 (mkConst ``Ne.symm [1]) ty x y d.toExpr))
      throwError "unknown"
    if ty.isConstOf ``Bool && b.isConstOf ``true then
      let (v, h) ← known a ty
      return done (if v.isConstOf ``true then mkApp2 (mkConst ``isTrue) t.appArg! (mkApp4 (mkConst ``Eq.symm [1]) ty v a h)
        else mkApp2 (mkConst ``isFalse) t.appArg! (mkApp2 (mkConst ``not_true) a h))
  let w ← kw m
  if w.isAppOf ``isTrue || w.isAppOf ``isFalse then return done w
  let (k, m', t') ← stuck w
  if t'.isConstOf ``Bool then throwError "unknown"
  return done (← known (k (← known m' t').1) t).1
def viaBit (e : Expr) (mot : Expr → Expr) (go : Expr → MetaM Expr) : MetaM Expr := do
  let (k, m, t) ← stuck e
  let mot ← withLocalDeclD `b t fun b => mkLambdaFVars #[b] (mot (k b))
  if let some (v, h) ← (try pure (some (← known m t)) catch _ => pure none) then
    return mkApp6 (mkConst ``Eq.ndrec [0, 1]) t v mot (← go (k v)) m h
  if t.isConstOf ``Bool then
    return mkApp4 (mkConst ``Bool.rec [0]) mot (← go (k (mkConst ``false))) (← go (k (mkConst ``true))) m
  let br (n : Name) (h : Expr) := withLocalDeclD `h h fun h => do
    mkLambdaFVars #[h] (← go (k (mkApp2 (mkConst n) t.appArg! h)))
  return mkApp5 (mkConst ``Decidable.rec [0]) t.appArg! mot (← br ``isFalse (mkNot t.appArg!)) (← br ``isTrue t.appArg!) m
/-- n and a proof of szs l ≤ n -/
partial def size (l : Expr) : MetaM (Nat × Expr) := do
  let szs := mkApp2 (mkConst ``Tm.szs) (mkConst ``Tag)
  if let some n := (← kw (szs l)).rawNatLit? then return (n, mkApp (mkConst ``Nat.le_refl) (mkRawNatLit n))
  let via (e : Expr) (c : Expr → Expr) : MetaM (Nat × Expr) := do
    let (k, m, t) ← stuck e; let (v, h) ← known m t; let (n, g) ← size (c (k v))
    let mot ← withLocalDeclD `b t fun b => mkLambdaFVars #[b] (mkNatLE (szs (c (k b))) (mkRawNatLit n))
    return (n, mkApp6 (mkConst ``Eq.ndrec [0, 1]) t v mot g m h)
  let l ← kw l
  unless l.isAppOf ``List.cons do return ← via l id
  let x ← kw l.appFn!.appArg!; let r := l.appArg!
  unless x.isAppOf ``Tm.h || x.isAppOf ``Tm.w || x.isAppOf ``Tm.atom do return ← via x (mkApp2 l.appFn!.appFn! · r)
  let (n, g) ← size r
  if x.isAppOf ``Tm.h then
    let (m, h) ← size x.appArg!
    return (m + n + 4, mkAppN (mkConst ``sz_h) #[x.appFn!.appArg!, x.appArg!, r, mkRawNatLit m, mkRawNatLit n, h, g])
  return (n + 4, mkApp4 (mkConst (if x.isAppOf ``Tm.w then ``sz_w else ``sz_a)) x.appArg! r (mkRawNatLit n) g)
/-- a list written out, and a proof that it is l -/
partial def spell (l : Expr) : MetaM (Expr × Expr) := do
  let w ← kw l
  if w.isAppOf ``List.nil then return (w, ← mkEqRefl w)
  if w.isAppOf ``List.cons then
    let (r, h) ← spell w.appArg!; let ty ← inferType w
    return (mkApp w.appFn! r, mkApp6 (mkConst ``congrArg [1, 1]) ty ty r w.appArg! w.appFn! h)
  let (k, m, t) ← stuck w; let (v, h) ← known m t; let (r, g) ← spell (k v)
  return (r, mkApp6 (mkConst ``Eq.ndrec [0, 1]) t v (← withLocalDeclD `b t fun b => do mkLambdaFVars #[b] (← mkEq r (k b))) g m h)
/-- builds a proof of Small p c, splitting on every unknown bit; the kernel checks it at the end -/
partial def small (p : Expr) (c : Nat) : MetaM Expr := do
  let p ← kw p; let a := p.getAppArgs
  let rest (n : Nat) (ty : Name) : MetaM Expr :=
    withLocalDeclD `v (mkConst ty) fun v => do mkLambdaFVars #[v] (← small (mkApp a.back! v) (c - n))
  if p.isAppOf ``Play.ret then return mkConst ``True.intro
  if p.isAppOf ``Play.ask then
    if let some e := p.find? fun e => e.isAppOfArity ``Prod.fst 3 && (e.getArg! 0).isAppOf ``Hon && !e.hasLooseBVars then
      let w ← kw e; let (l, h) ← spell w.appArg!; let ty ← inferType l   -- the notes of the wallets, written out
      let k (x : Expr) := p.replace fun y => if y == e then mkApp w.appFn! x else none
      let mot ← withLocalDeclD `l ty fun x => mkLambdaFVars #[x] (mkApp3 (mkConst ``Small) (mkConst ``Tag) (k x) (mkRawNatLit c))
      return mkApp6 (mkConst ``Eq.ndrec [0, 1]) ty l mot (← small (k l) c) w.appArg! h
    let n := (← kw (mkApp2 (mkConst ``List.length [0]) (mkConst ``Nat) a[2]!)).rawNatLit?.get! + 2
    return mkAppN (mkConst ``sm_ask) (a.extract 1 ++ #[mkRawNatLit (c - n), ← rest n ``Nat])
  if p.isAppOf ``Play.shw || p.isAppOf ``Play.dec || p.isAppOf ``Play.test then
    let (n, h) ← size (← mkListLit (mkConst ``T) (a.extract 1 (a.size - 1)).toList)
    let (l, ty) := if a.size = 3 then (``sm_shw, ``Nat) else (``sm_test, ``Bool)
    return mkAppN (mkConst l) (a.extract 1 ++ #[mkRawNatLit (c - n), mkRawNatLit n, h, ← rest n ty])
  viaBit p (mkApp3 (mkConst ``Small) (mkConst ``Tag) · (mkRawNatLit c)) (small · c)
end
open Lean Elab Tactic in
elab "ksmall" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  (← getMainGoal).assign (← small t.appFn!.appArg! t.appArg!.nat?.get!)
/-- Addr, Pay, Block, Give, Ask, then the given note against an output -/
def short : Scr Unit := do
  let a ← ask (.seen (two (.addr 0) (.addr 1)) (bij [])) fun | .addr a => a | _ => none
  let Y ← ask (pay 1 (side 0 [.opn a 7] (-9) 77) (side 2 [.opn a 7] (-9) 77) 0 1 (bij []))
    fun | .sent _ (some (.inl Y)) o _ => (the o).map (Y, ·) | _ => none
  ask (.block [Y.1]) fun | .joined _ => some () | _ => none
  ask (.give a Y.2.2.2) fun | .took .. => some () | _ => none
  ask (asks 3 4 (.note (.rest 1)) (.decoy 0 0) (bij [])) fun | .sent .. => some () | _ => none
  let _ ← call (.ask (.pub, []))
  ask (pay 2 (side 1 [.inp (.given 3)] (-1) 5) (side 0 [.sealed (.inl a) 1] (-1) 5) 1 0 (bij []))
    fun | .sent .. => some () | _ => none
theorem short_run : ∀ b, run sch (X ToySizeRuns.P R) short b := by decide +kernel
theorem short0 (t) : Small (playT ToySizeRuns.P ToySizeRuns.S R false t short.adv) 99999 := by ksmall
theorem short1 (t) : Small (playT ToySizeRuns.P ToySizeRuns.S R true t short.adv) 99999 := by ksmall
theorem premises (N s t) : Bounded N 100000 100000 (ideal (playT ToySizeRuns.P ToySizeRuns.S R s t short.adv) .init) (fun _ => none) ∧
    Counted N 100000 (ideal (playT ToySizeRuns.P ToySizeRuns.S R s t short.adv) .init) fun _ => none :=
  small_bounded _ _ (by cases s; exacts [short0 t, short1 t])
#print axioms premises
#print axioms long_play
#print axioms drop_age
end PrivacyGame.Recursive.Run
