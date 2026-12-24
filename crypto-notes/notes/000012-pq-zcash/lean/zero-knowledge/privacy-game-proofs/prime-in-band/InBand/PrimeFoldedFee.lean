import InBand.PrimeModeRuns
/-! The folded fee: kernel runs on the toy hash. -/
namespace PrivacyGame.PrimeInBand.Run
set_option maxRecDepth 1000000
@[reducible] def capd (ep : Bool) (md : Mode) (g : Nat → Nat) : Dial := { dial ep md with cap := fun _ => some g }
/-- caps: first fee + 1, or the constant 2 -/
def caps : List ((Nat → Nat) × Scr Unit) := [
  ((· + 1), do un false (.pay 2 p0 1 0); un true (.pay 2 p0 1 3); fails (redo 2 1 3)),                    -- shows the first fee
  (fun _ => 2, do un false (.pay 2 p0 1 3); un true (.pay 2 p0 1 0); fails (redo 2 1 0)),
  (fun _ => 2, fails (pay 2 p0 (side 2 [n 0]) 1 3)),                                                      -- shows payer = signer
  ((· + 1), do ok (pay 2 p0 (side 2 [n 0]) 1 0); fails (redo 2 1 3)),
  (fun _ => 2, do ok (pay 2 p0 p0 1 0); un false (.redo 2 1 3); fails (bld .none [4] [3]))]
theorem cap_needed : ∀ w ∈ caps, ∀ md ∈ [Mode.joint, .whole], ∀ p ∈ [P, PL], ∀ b,
    play 2 100 (@scheme (capd true md w.1) p 3) (@X (dial true md) p 3) ω b (start fun _ => w.2).adv = !b ∧
    play 2 100 (@scheme (capd true md w.1) p 3) (@X (capd true md w.1) p 3) ω b (start fun _ => w.2).adv = false ∧
    play 2 100 (@scheme (dial true md) p 3) (@X (dial true md) p 3) ω b (start fun _ => w.2).adv = false := by decide +kernel
/-- default device, dated, capped: One owner and Last epoch are each needed -/
theorem three : ∀ b, (∀ w ∈ splits.take 2, play 2 100 (@scheme (capd true .whole (· + 1)) PL 3) (@X (capd true .joint (· + 1)) PL 3) ω b (co w.2).adv = !b) ∧
    ∀ w ∈ lasts, play 2 100 (@scheme (capd true .whole (· + 1)) PL 3) (@X (capd true .whole (· + 1)) P 3) ω b (start fun _ => w).adv = !b := by decide +kernel
/-- a host that caps where the change is not the signer's is refused by the device: it loses under X -/
def strict (s : Scheme G) : Scheme G := { s with pay := fun y p ω t L ws B =>
  (if ws.tail.all (fun w => ws.head?.all fun v => w.1.a = v.1.a) then s.pay y p ω t L ws B else (none, [], B)) }
theorem strict_loses : ∀ b, play 2 100 (strict (@scheme (capd true .whole (· + 1)) PL 3)) (@X (capd true .whole (· + 1)) PL 3) ω b
    (start fun _ => fails (pay 2 (side 2 [n 0]) p0 1 0)).adv = !b := by decide +kernel
/-- within the cap: bump, land, spend the folded change; zero outputs against spends -/
def folded : Scr Unit := start fun a => do
  let o : Slot G := .sealed (.inl a) 0
  un false (.pay 2 p0 1 1); un true (.pay 2 (side 2 [n 0]) 1 2); block [(← sent (redo 2 1 2)).1] [(2, 2)]
  let q (l) : Side G := { side 1 l with memo := [1, 1, 1, 1] }
  block [(← sent (pay 3 (q [.inp (.rest 2), o, o, o]) (q [o, n 1, o, n 2]) 2 3)).1] [(3, 3)]
  ok (pay 4 (side 1 [.inp (.rest 3)]) (side 0 [.inp (.slot 3 2)]) 3 0)
theorem fold_run : ∀ b, play 2 100 (@scheme (capd true .whole (· + 1)) PL 3) (@X (capd true .whole (· + 1)) PL 3) ω b folded.adv ∧
    (@playT (capd true .whole (· + 1)) PL 3 b false folded.adv).run ω := by decide +kernel
#print axioms cap_needed
#print axioms three
#print axioms strict_loses
#print axioms fold_run
end PrivacyGame.PrimeInBand.Run
