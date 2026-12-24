import Game.CappedModeExpiry
/-! The test feePaid, the epoch flag off, uncredited or dust fee change. Kernel runs on the toy hash. -/
namespace PrivacyGame.PrimeOpaque.Run
set_option maxRecDepth 1000000
/-- the test feePaid on shown data (info = expiry :: ids) -/
def feePaid (n : Nat) (v : Int) (info : List Nat) (f : Nat) : Bool := n = 0 ∨ info.tail ≠ [] ∨ 0 < v + f
def PC : Par := { PL with parse := fun Y => P.parse Y && (Y.sg.v = -100 || feePaid Y.sg.names.length Y.sg.v Y.sg.info Y.f) }   -- but for start's funding
/-- a wallet or device that tests feePaid at Pay; one that does not credit the fee change; one that adds a change output only when the rest passes the cap -/
def tests (s : Scheme G) : Scheme G := { s with pay := fun y p ω t L ws B =>
  (if p.v = -100 ∨ feePaid (p.ins.length + p.outs.length) p.v p.info y.f then s.pay y p ω t L ws B else (none, [], B)) }
def drops (s : Scheme G) : Scheme G := { s with take := fun x ω t L ws B =>
  (if ws.all (fun w => @Wal.idx (dial true) 3 ω w.1 x.1 = 0) then (none, [], B) else s.take x ω t L ws B) }
def adds (s : Scheme G) : Scheme G := { s with pay := fun y p ω t L ws B =>
  (let g := (p.ins.map (·.2.N.v)).sum - (p.outs.map (·.2)).sum - 10
   s.pay y (if g = 0 then p else { p with outs := p.outs ++ [(5, g)] }) ω t L ws B) }
def big (a : Nat) := pay 2 (side 0 [n 0, .sealed (.inl a) 1]) (side 0 [n 0, .sealed (.inl a) 25]) 1 1
def hosts : List ((Scheme G → Scheme G) × (Nat → Scr Unit)) := [
  (tests, fun _ => do un false (.pay 2 p0 1 0); un true (.pay 2 p0 1 1); fails (redo 2 1 1)),
  (drops, fun _ => fails (pay 2 (side 0 [.inp (.rest 1)]) p0 1 1)),
  (adds, fun a => see (big a) (·.pairs.length = 3))]
theorem hosts_lose : ∀ w ∈ hosts, ∀ ep b, play 2 100 (w.1 (@scheme (dial ep .whole) PC 3)) (@X (dial ep .whole) PC 3) ω b (start w.2).adv = !b ∧
    play 2 100 (@scheme (dial ep .whole) PC 3) (@X (dial ep .whole) PC 3) ω b (start w.2).adv = false := by decide +kernel
/-- the default plan: change is a slot, the fee note is at most 10. The clause is needed, far and dated, in modes joint and whole; Last epoch and One owner are needed in mode whole, dated -/
@[reducible] def dflt (md : Mode) : Dial := { dial true md with top := fun _ => some 10 }
def s0 (a : Nat) := side 0 [n 0, .sealed (.inl a) 25]
theorem top_needed : ∀ md ∈ [Mode.joint, .whole], ∀ p ∈ [P, PC], ∀ b,
    play 2 100 (@scheme (dflt md) p 3) (@X (dial true md) p 3) ω b (start (fails <| big ·)).adv = !b ∧
    play 2 100 (@scheme (dflt md) p 3) (@X (dflt md) p 3) ω b (start (fails <| big ·)).adv = false := by decide +kernel
theorem top_three : ∀ b, play 2 100 (@scheme (dflt .whole) PC 3) (@X (dflt .whole) P 3) ω b (start fun a => do
      wait 1; un false (.pay 2 (s0 a) 1 1); un true (.pay 2 (s0 a) 2 1); wait 2; fails (redo 2 4 1)).adv = !b ∧
    play 2 100 (@scheme (dflt .whole) PC 3) (@X (dflt .joint) PC 3) ω b (start fun a => do
      let q := s0 (← addr 1 0); block [(← sent (pay 2 q q 1 1)).1] [(2, 1)]
      let r := side 0 [n 1, m, .sealed (.inl a) 50]; fails (pay 3 r r 2 1)).adv = !b ∧
    play 2 100 (@scheme (dflt .whole) PC 3) (@X (dflt .whole) PC 3) ω b (start fun a => do
      ok (pay 2 (s0 a) (side 1 [.sealed (.inl a) 21, n 1]) 1 1); block [(← sent (redo 2 1 5)).1] [(2, 5)]
      ok (pay 3 (side 0 [.inp (.rest 2)] (-1)) (side 0 [.inp (.rest 1)] (-1)) 2 1)).adv := by decide +kernel
#print axioms top_needed
#print axioms top_three
/-- feePaid at the node only: fee 0 is served and does not land, alike; an opening carries t; outputs keep their cm over fee and epoch;
the change moves with the epoch iff the epoch flag is on; a mix of epoch and fee gets no word, also with the call free; the change is spent -/
def changeRun (ep : Bool) : Scr Unit := start fun a => do
  let Y ← sent (pay 2 (side 0 [n 0, .opn a 3]) (side 1 [n 1, .opn a 3]) 1 0); fails (.block [Y.1])            -- 3, 4
  let x ← got' (the Y.2); want (x.2.2.N.ψ = (← call (.ask (.tx, Y.1.sg.ser))).1)
  let Y1 ← sent (redo 2 1 1); wait 1; let Y2 ← sent (redo 2 2 2); let Y3 ← sent (redo 2 2 0)                  -- 5-8
  want (decide (Y3.1.chg = Y.1.chg) = !ep ∧ (Y2.1.pairs.filter (· ∈ Y.1.pairs)).length = 1)
  let Z := { Y2.1 with f := 1, chg := Y1.1.chg }; let _ ← call (.step (.free 2 (recs P Z)) []); fails (.block [Z])
  fails (bld .block [3, 8] [8, 3]); un false (.redo 2 1 2); block [Y2.1] [(2, 2)]; took a x.2.2 3 3; fails (.give a x.2.2)
  un false (.pay 3 (side 2 [.inp (.rest 2), .opn 9 1]) 3 1); un true (.pay 3 (side 2 [n 2, .opn 9 1]) 2 2); ok (bld .none [15] [16])
  block [(← sent (redo 3 3 1)).1] [(3, 1)]
theorem change_run : ∀ ep b, play 2 100 (@scheme (dial ep .whole) { PC with loose := true } 3) (@X (dial ep .whole) PC 3) ω b (changeRun ep).adv ∧
    (@playT (dial ep .whole) { PC with loose := true } 3 b false (changeRun ep).adv).run ω := by decide +kernel
#print axioms hosts_lose
#print axioms change_run
end PrivacyGame.PrimeOpaque.Run
