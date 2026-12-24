import InBand.LoggedRuns
import InBand.RecursiveRuns
/-! # The call dec: what a key opens. rekey f tables each honest cell under f of its key (0: no key, a filler).
reads m pk d: A holds the key H(7) of an open output to pk, beside a filler | a sealed output; d opens m cells.
held: the rest | a sealed note is spent. -/
open PrunedLedger Hide
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
namespace PrivacyGame.Logged.Run
def reads (m pk : Nat) (d : Ad → Nat) : Scr Unit := start fun a => do
  let z : Ad := ⟨pk, ← lit (← call (.ask (.rk, [7])))⟩
  let Y ← sent (pay 2 (side 0 [.opn z 1, .inp (.rest 1)] (-5) 2) (side 0 [.opn z 1, .sealed (.inl a) 1] (-5) 2) 1 1 (bij []))
  let l ← Y.1.pts.mapM fun c => call (.dec (d a) c)
  let e ← enc 3 z 1
  want ((l.filter (· ≠ 0)).length = m ∧ (← call (.dec 7 e)) ≠ 0 ∧ (← call (.dec 8 e)) = 0)
def held : Scr Unit := start fun _ => do let _ ← sent (pay 2 (side 0 [.inp (.rest 1)]) (side 0 [.inp (.slot 1 0)]) 1 1 (bij []))
def rekey (f : Nat → Nat) : Scheme G := { scheme P with
  hand := fun Y B => (scheme P).hand (Y.1, Y.2.map fun z => (z.1, z.2.set 1 (f (z.2.getD 1 0)))) B }
def key (d : Nat) := ToySizeRuns.H .rk [d]
theorem dec_run : ∀ m ∈ [reads 1 5 7, reads 1 0 7, reads 0 5 0, reads 0 5 (·.ek), held], ∀ b,
    run P plainSet m b ∧ (playT P 2 b false (Xs P plainSet 2) m.adv).run ω := by decide +kernel
theorem rekey_loses : ∀ m ∈ [(fun k => if k = 0 then 0 else key 7, reads 1 5 7), (fun k => if k = 0 then 0 else 7, held),
    (fun k => if k = 0 then 0 else key k, reads 0 5 (·.ek)), (fun k => if k = 0 then key 7 else k, reads 2 5 7),
    (fun k => if k = 0 then key 0 else k, reads 1 5 0)], ∀ b, play 2 P.M (rekey m.1) (Xs P plainSet 2) ω b m.2.adv = !b := by decide +kernel
theorem take_dec {U P a x ω t L w ws B r} (h : ((scheme (U := U) P).take (a, x) ω t L (w :: ws) B).1 = some r) (n : w.1.idx ω a ≠ 0)
    (z : a.ek ≠ 0) : ∃ y i, cellAt L x = some y ∧
      ((scheme (U := U) P).call (.dec (Ho ω .key [ω (.atom (2 * w.1.a)), 3, i]) y.2) ω L B).1.1 ≠ 0 := by
  simp only [scheme, noteAt, if_neg n, List.head?_cons, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h ⊢
  obtain ⟨N, ⟨y, e, l, f, g⟩, ⟨i, -⟩, -⟩ := h
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 (List.idxOf_lt_length_iff.1 ((Nat.lt_succ_of_le i).trans_eq (by simp)))
  obtain ⟨⟨g1, g2, -⟩, -⟩ := Option.ite_none_right_eq_some.1 g
  refine ⟨y, _, e, by rw [f, rd, Option.filter_some, if_pos (decide_eq_true ⟨?_, z⟩)]; nofun⟩
  rw [List.getElem?_eq_getElem (by omega), ← getD_lt (d := 0)]; exact congrArg (some ·.ek) g2
#print axioms dec_run
#print axioms rekey_loses
#print axioms take_dec
end PrivacyGame.Logged.Run
namespace PrivacyGame.Recursive.Run
def reads (m pk : Nat) (d : Nat → Nat) : Scr Unit := start fun a => do
  let k ← lit (← call (.ask (.key, [7, 5]))).1
  let Y ← sent (pay 2 (side 0 2 [.opn (adr pk k) 1, .inp (.rest 1)] (-5) 5) (side 0 2 [.opn (adr pk k) 1, .sealed (.inl a) 1] (-5) 5) 1 0 (bij []))
  let l ← Y.1.eff.memo.mapM fun c => do return (← call (.dec (d a) c)).1
  let e ← call (.enc k 1 ⟨1, 1, 1, 1⟩ 1)
  want ((l.filter (· ≠ 0)).length = m ∧ (← call (.dec 7 e.1)).1 ≠ 0 ∧ (← call (.dec 8 e.1)).1 = 0)
def held : Scr Unit := start fun _ => answered (pay 2 (side 0 0 [.inp (.rest 1)]) (side 0 0 [n 0]) 1 0 (bij []))
def rekey (f : Nat → Nat) : Scheme G := { sch with
  pay := fun y p ω t L ws B => let r := sch.pay y p ω t L ws B
    (r.1, r.2.1, B.1, B.2.1, B.2.2 ++ (r.2.2.2.2.drop B.2.2.length).map fun z => { z with ek := f z.ek }) }
def key (d : Nat) := ToySizeRuns.H .key [d, 5]
/-- an address with pk = 0 is a void: its cell has no key -/
theorem dec_run : ∀ m ∈ [reads 1 5 7, reads 0 0 7, reads 0 5 0, reads 0 5 ekOf, held], ∀ b,
    run sch (XW P) m b ∧ (playT P ToySizeRuns.S R b false (padA P m.adv .init)).run ω := by decide +kernel
theorem rekey_loses : ∀ m ∈ [(fun k => if k = 0 then 0 else key 7, reads 1 5 7), (fun k => if k = 0 then 0 else 7, held),
    (fun k => if k = 0 then 0 else key k, reads 0 5 ekOf), (fun k => if k = 0 then key 7 else k, reads 2 5 7),
    (fun k => if k = 0 then key 0 else k, reads 1 5 0), (fun k => if k = 0 then key 7 else k, reads 2 0 7)], ∀ b,
    run (rekey m.1) (XW P) m.2 b = !b := by decide +kernel
theorem take_dec {U P S R pk v i c ω t L w ws B r} (h : ((padded (U := U) P S R).take (adr pk (name U ω 1 v i), none, c) ω t L (w :: ws) B).1 = some r)
    (n : pk ≠ 0) (z : name U ω 1 v i ≠ 0) : ((padded (U := U) P S R).call (.dec (ω (.atom (2 * seed U 1 v i))) c) ω L B).1.1 ≠ 0 := by
  simp only [padded, scheme, List.head?_cons, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h ⊢
  obtain ⟨N, e, ⟨⟨-, g⟩, -⟩, -⟩ := h
  obtain ⟨y, e, -⟩ := Option.map_eq_some_iff.1 e
  rw [show B.2.dec c = _ from e, rd, Option.filter_some, if_pos (decide_eq_true ⟨(g y e).trans (by
    rw [ekOf, pk_adr, if_neg n]; simp [adr]; rfl), z⟩)]; nofun
#print axioms dec_run
#print axioms rekey_loses
#print axioms take_dec
end PrivacyGame.Recursive.Run
