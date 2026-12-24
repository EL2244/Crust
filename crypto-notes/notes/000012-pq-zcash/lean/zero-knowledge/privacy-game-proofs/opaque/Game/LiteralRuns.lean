import Game.LiteralWallet
import Game.RecursiveRuns
/-! Kernel runs: the finder is silent on a sound play; the literal wallet loses to the free call. -/
namespace PrivacyGame.Recursive.Run
open PrunedLedger Hide
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
/-- A strips its free calls: it makes a call to H in their place -/
def strip : Adv G → Adv G
  | .out b => .out b | .query q k => .query q fun a => strip (k a)
  | .call c k => .call (match c with | .free .. => .ask (.pub, []) | c => c) fun r => strip (k r)
theorem strip_sound (A : Adv G) : Sound (strip A) := by
  induction A with
  | out => trivial
  | call c k ih => exact ⟨by cases c <;> nofun, ih⟩
  | query q k ih => exact ih
/-- honest payments, a lift, a Build, a payment that A proves itself, Gives new, repeated and spent -/
def sound : Scr Unit := do
  let a ← addr 0 1; let β := bij [(2, [1, 0])]
  let p := side 2 [.opn a 7, .sealed (.inl a) 20] (-30) 77
  let Y ← sent (pay 1 p p 0 1 β); let x ← got' (the Y.2)
  let q : Req Nat := ⟨[], [(a, 30)], 8, 5, 3, -35, 66, [], 9, [9]⟩
  let Z := ToySizeRuns.pf 5 q 1 [[], []] 2 1; let z := Z.inst ToySizeRuns.P (anchor ToySizeRuns.P ToySizeRuns.H [[], []]) 0
  let _ ← call (.boxV z (Z.v 0) ((.pub, [66]) :: (Z.v 0).calls ToySizeRuns.P ToySizeRuns.H z))
  let _ ← call (.boxS (z.A, 0, Z.eff.tx ToySizeRuns.H) (Z.s 0) ((Z.s 0).calls ToySizeRuns.H (Z.eff.tx ToySizeRuns.H)))
  block [Y.1] [(1, 1)]; let _ ← call (.lift z 2 3); block [{ Z.toForm with ℓ := 3 }] []          -- 2, 3
  took a x.2.2 7 1; fails (.give a x.2.2); took a (ToySizeRuns.outOf (ToySizeRuns.rn 5 q 1) 30) 30 2              -- 4-6
  quiet (.unseen false (.pay 2 (side 0 [.inp (.given 4), .inp (.given 6)]) 2 0))
  quiet (.unseen true (.pay 2 (side 0 [.inp (.slot 1 1), .inp (.given 4)]) 2 0))
  block [← got' (the (← built (.build .block (two [.inr 7] [.inr 8]) β)).1)] [(2, 0)]
  fails (.give a x.2.2); fails (.give a { x.2.2 with v := 8 })
theorem sound_run : ∀ b held, play ToySizeRuns.P.E ToySizeRuns.P.M (Recursive.lit ToySizeRuns.P ToySizeRuns.S R held) (X ToySizeRuns.P R) ω b (strip sound.adv) := by
  decide +kernel
theorem clean_of {H D} (h : (0 :: (List.dedup D).map (Call.val H)).Nodup) : finder H D = none :=
  finder_none.2 ⟨fun _ a _ b => List.inj_on_of_nodup_map (List.nodup_cons.1 h).2 (List.mem_dedup.2 a) (List.mem_dedup.2 b),
    fun _ a e => (List.nodup_cons.1 h).1 (List.mem_map.2 ⟨_, List.mem_dedup.2 a, e⟩)⟩
/-- the finder searches several hundred calls and finds nothing -/
theorem silent (b) : finder ToySizeRuns.H (found ToySizeRuns.P ToySizeRuns.S R (X ToySizeRuns.P R) ω b (strip sound.adv)) = none ∧
    500 < (found ToySizeRuns.P ToySizeRuns.S R (X ToySizeRuns.P R) ω b (strip sound.adv)).length :=
  ⟨clean_of (by revert b; decide +kernel), by revert b; decide +kernel⟩
/-- one leaf of value v, made by a free call; twins calls it twice for two leaves with one rcm and ψ and two values -/
def twin (pk v id : Nat) : Scr Form := do
  let D : List Call := [(.cm, [ToySizeRuns.H .own [5, pk], 6, v]), (.pub, [id]), (.cell, [id]), (.cm, [id])]
  let Y : Form := ⟨⟨1, -v, id, [], [], [ToySizeRuns.H .cell [id]]⟩, 2, 0, [(ToySizeRuns.H .cm [ToySizeRuns.H .own [5, pk], 6, v], ToySizeRuns.H .pub [id])], 0,
    ToySizeRuns.H .cm [id]⟩
  let _ ← call (.free (Y.inst ToySizeRuns.P (anchor ToySizeRuns.P ToySizeRuns.H [[], []]) 0) (Y.eff.tx ToySizeRuns.H) D)
  return Y
def twins : Scr Unit := do
  let a ← addr 0 0
  block [← twin a 1 7, ← twin a 2 8] []; took a ⟨a, 1, 6, 5⟩ 1 1; took a ⟨a, 2, 6, 5⟩ 2 1
  let l ← listed (asks 0 1 (.note (.given 2)) (.note (.given 2)) (bij []))
  want (l = (← listed (asks 0 1 (.note (.given 3)) (.decoy 0 0) (bij []))))
theorem free_wins : ∀ b held, run (Recursive.lit ToySizeRuns.P ToySizeRuns.S R held) (X ToySizeRuns.P R) twins b = !b ∧ !run sch (X ToySizeRuns.P R) twins b := by
  decide +kernel
theorem sound_ask {α q f} {k : α → Adv G} (h : ∀ a, Sound (k a)) : Sound (ask q f k) := fun a => by
  show Sound ((f a).elim _ k); cases f a; exacts [trivial, h _]
/-- the play that meets Bounded and Counted (premises) is sound too -/
theorem short_sound : Sound short.adv :=
  sound_ask fun _ => sound_ask fun _ => sound_ask fun _ => sound_ask fun _ => sound_ask fun _ =>
    ⟨nofun, fun _ => sound_ask fun _ => trivial⟩
#print axioms silent
#print axioms free_wins
end PrivacyGame.Recursive.Run
