import InBand.PrimeRuns
/-! Device modes, the epoch flag, expiry, lag, shared keys: kernel runs on the toy hash. -/
namespace PrivacyGame.PrimeInBand.Run
set_option maxRecDepth 1000000
/-- wallet 1 gets note (2, 1); queries 3-5 -/
def co (k : Scr Unit) : Scr Unit := start fun _ => do
  let q := side 0 [n 0, .sealed (.inl (← addr 1 1)) 9]
  block [(← sent (pay 2 q q 1 0)).1] [(2, 0)]; k
def m : Slot G := .inp (.slot 2 1)
def tr (i : Nat) (p : Side G) : Side G := { p with info := [0, i] }    -- a transparent input: of account i < 3, or A's
/-- plays, with the modes in which each tells b without X -/
def splits : List (List Mode × Scr Unit) := [
  ([.whole, .owned], fails (pay 3 (side 0 [n 1, m]) (side 0 [n 1, n 2]) 2 0)),                            -- One owner
  ([.whole, .owned], do un false (.pay 3 (side 0 [n 1, m]) 2 0); un true (.pay 3 (side 0 [n 1, n 2]) 2 0); fails (bld .none [6] [7])),
  ([.owned], do fails (pay 3 (tr 5 p1) (tr 5 (side 0 [.sealed (.inl (← addr 2 2)) 0])) 2 0)),             -- Funding
  ([.joint, .whole, .owned], fails (pay 3 (tr 0 (side 1 [.opn (9, 9) 0])) (tr 0 (side 0 [.opn (9, 9) 0])) 2 0)),  -- Funder
  ([.whole, .owned], fails (pay 3 (tr 0 (side 0 [m])) (tr 0 p1) 2 0))]                                    -- funder and owner
theorem modes_need : ∀ w ∈ splits, ∀ md ∈ [Mode.joint, .whole, .owned], ∀ b,
    play P.E P.M (@scheme (dial true md) P 3) (fun _ q => inBand q) ω b (co w.2).adv = (!b && md ∈ w.1) ∧
    play P.E P.M (@scheme (dial true md) P 3) (@X (dial true md) P 3) ω b (co w.2).adv = false := by decide +kernel
/-- X lets through, in each mode: a payer that is no owner; a funder that is payer, or owner; A's input with no spend;
plans that fail on both sides -/
def served : Scr Unit := co do
  let Y ← sent (pay 3 (side 2 [m]) (side 0 [n 1]) 2 1); block [Y.1] [(3, 1)]
  ok (pay 4 (tr 0 (side 0 [n 2])) (tr 0 (side 1 [n 2])) 3 0); ok (pay 5 (tr 5 (side 2 [.opn (9, 9) 0])) (tr 5 (side 1 [.opn (9, 9) 0])) 3 0)
  fails (pay 6 (tr 2 (side 0 [.opn (9, 9) 0])) (tr 2 (side 1 [.opn (9, 9) 0])) 3 0)
theorem modes_run : ∀ md ∈ [Mode.joint, .whole, .owned], ∀ b, play P.E P.M (@scheme (dial true md) P 3) (@X (dial true md) P 3) ω b served.adv ∧
    ∀ t, (@playT (dial true md) P 3 b t served.adv).run ω := by decide +kernel
/-- epoch flag on: the change follows the anchor's epoch; a value-free plan is mined in two forms; (fcw, fee) stops Build;
the change of either epoch is spent; an expired body is refused -/
def epochs : Scr Unit := start fun _ => do
  let O ← sent (pay 2 (side 0 []) (side 1 []) 1 0); let Y ← sent (pay 3 p0 p1 1 1); wait 1         -- 3-5
  let O' ← sent (redo 2 2 0); let Y' ← sent (redo 3 2 1); want (O.1.chg ≠ O'.1.chg ∧ Y.1.chg ≠ Y'.1.chg)  -- 6, 7
  fails (bld .block [3, 6] [6, 3]); fails (.build .block (two [.inl O.1, .inr 6] [.inr 6, .inl O.1]) (bij []))
  fails (.block [{ Y'.1 with chg := Y.1.chg }]); block [O.1, Y'.1] [(2, 0), (3, 1)]; block [O'.1] []
  let p (w : Fin 3) (u : Nat) : Side G := { side w [.inp (.rest u)] with info := [5] }
  let Z ← sent (pay 4 (p 0 2) (p 0 3) 4 0); wait 1; fails (.block [Z.1]); ok (redo 4 5 0)
theorem epochs_run : ∀ b, run true epochs b ∧ ∀ t, (@playT (dial true) P 3 b t epochs.adv).run ω := by decide +kernel
/-- a public expiry set from the tip gives away that tip, a known property of expiry heights; here it shows when an unseen plan was made -/
def dated (s : Scheme G) : Scheme G := { s with pay := fun y p ω t L => s.pay y { p with info := (L.length + 40) :: p.info.tail } ω t L }
def late : Scr Unit := start fun _ => do
  wait 1; un false (.pay 2 p0 2 0); wait 1; un true (.pay 2 p0 2 0); want ((← built (bld .block [4] [6])).1.map (·.sg.info) = {[42]})
theorem dated_loses : ∀ b, play P.E P.M (dated (@scheme (dial true) P 3)) (fun _ q => inBand q) ω b late.adv = !b ∧
    run true late b = false := by decide +kernel
/-! ### With E = 2 and lag 1: on the chain's clock (d = 1) heights 2 and 3 share an epoch and not an index -/
def PLag (off d : Nat) : Par := { P with off := off, d := d }
def lags : List (Ad → Scr Unit) := [
  fun _ => do wait 2; let Y ← sent (pay 2 p0 p0 1 0); wait 1; see (pay 3 p0 p1 4 0) (·.pairs.map (·.1) = Y.1.pairs.map (·.2)),
  fun _ => do let l ← listed (asks 0 1 (h 0) (h 0)); wait 1; see (pay 2 p0 p1 2 0) (·.pairs.map (·.1) = l.map (·.2)),          -- Ask
  fun a => do wait 2; let Y ← sent (pay 2 p0 (side 0 [.sealed (.inl a) 0]) 2 0); see (redo 2 3 0) (·.pairs ≠ Y.1.pairs),
  fun _ => do wait 2; un false (.pay 2 p0 2 0); un true (.pay 2 p0 3 0); want ((← built (bld .block [5] [6])).1.map (·.r) = {2})]
/-- each tells b on the fixed clock without Lag; none under Lag, none on the shifted clock -/
theorem lag_needed : ∀ w ∈ lags, ∀ b, play 2 100 (@scheme (dial true) (PLag 0 1) 3) (fun _ q => inBand q) ω b (start w).adv = !b ∧
    play 2 100 (@scheme (dial true) (PLag 0 1) 3) (@X (dial true) (PLag 0 1) 3) ω b (start w).adv = false ∧
    play 2 100 (@scheme (dial true) (PLag 1 0) 3) (fun _ q => inBand q) ω b (start w).adv = false := by decide +kernel
/-- on both clocks: a note filed above the anchor's index is spent at once; Redo, Build over an index, old against young -/
def lagged : Scr Unit := start fun a => do
  let q (x) := side 0 [x, .sealed (.inl a) 5]
  block [(← sent (pay 2 (q (n 0)) (q (n 1)) 1 0)).1] [(2, 0)]; wait 1                              -- 3-5
  let Y ← sent (pay 3 (q (.inp (.slot 2 1))) (q (n 2)) 3 0); block [Y.1] [(3, 0)]                  -- 6, 7
  un false (.pay 4 (side 1 [.inp (.slot 3 1)]) 4 1); un true (.pay 4 p0 4 1); wait 1; ok (redo 4 5 1)   -- 8-11
  ok (bld .merged [8] [9]); block [← got' (the (← built (bld .block [11] [11])).1)] [(4, 1)]
theorem lag_run : ∀ p ∈ [PLag 0 1, PLag 1 0], ∀ b, play 2 100 (@scheme (dial true) p 3) (@X (dial true) p 3) ω b lagged.adv ∧
    ∀ t, (@playT (dial true) p 3 b t lagged.adv).run ω := by decide +kernel
/-! ### Shared keys: one key a wallet, or two by turns -/
def keys : List ((Nat → Nat) × Scr Unit) := [(fun _ => 0, do let a ← addr 0 0; want (a.2 = (← addr 0 1).2)),
  ((· % 2), do let a ← addr 0 0; un false (.addr 0); want (a.2 = (← addr 0 0).2))]
theorem keys_needed : ∀ w ∈ keys, ∀ b, play 2 100 (@scheme (dial true .joint w.1) P 3) (fun _ q => inBand q) ω b w.2.adv = !b ∧
    play 2 100 (@scheme (dial true .joint w.1) P 3) (@X (dial true .joint w.1) P 3) ω b w.2.adv = false ∧ run true w.2 b = false := by decide +kernel
def oneKey : Scr Unit := do
  let a ← addr 0 1; let a' ← addr 0 1; let c ← addr 2 0; want (a.2 = a'.2 ∧ a.2 ≠ c.2)
  let Y ← sent (pay 1 (side 2 [.sealed (.inl a) 3] (-4) 2) (side 2 [.sealed (.inl c) 2] (-4) 2) 0 0); block [Y.1] [(1, 0)]
  fails (.give a' (.inr (Y.1.sg, 0))); fails (.give a' (.inr (Y.1.sg, 1))); ok (pay 2 (side 1 [n 0]) (side 1 [n 0]) 1 0)
theorem keys_run : ∀ b, play 2 100 (@scheme (dial true .joint fun _ => 0) P 3) (@X (dial true .joint fun _ => 0) P 3) ω b oneKey.adv ∧
    ∀ t, (@playT (dial true .joint fun _ => 0) P 3 b t oneKey.adv).run ω := by decide +kernel
#print axioms keys_needed
#print axioms keys_run
#print axioms lag_needed
#print axioms lag_run
#print axioms modes_need
#print axioms modes_run
#print axioms epochs_run
#print axioms dated_loses
#print axioms cells_run
#print axioms mutants_lose
#print axioms later_loses
#print axioms dec_run
#print axioms rekey_loses
#print axioms take_dec
#print axioms loose_run
#print axioms long_run
end PrivacyGame.PrimeInBand.Run
