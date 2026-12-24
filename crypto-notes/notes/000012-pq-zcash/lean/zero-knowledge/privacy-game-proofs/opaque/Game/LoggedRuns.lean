import Game.LoggedServed
import Game.RecursiveRuns
/-! Kernel runs on the toy hash for the logged design: a long play, one win for each clause dropped, the premises. -/
namespace PrivacyGame.Logged.Run
open PrunedLedger Hide
open Recursive.Run (ω two bij the)
open scoped Recursive.Run
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
/-- epoch 4, lag 1, life 3, floor₁ 2, types up to r = 11, fee floor 1; the plain wallet -/
def P : Par := ⟨4, 1, 3, 100, fun i o => max (i + o + 1) 2, fun _ _ _ w => w, fun _ _ _ => 2, fun _ => 99,
  fun N _ _ _ => N ≤ 6, (· < 12), fun _ b => ∀ Y ∈ b, 1 ≤ Y.f⟩
/-- size max(i, o + 1, 2), cap 3, last anchor 4⌊r/4⌋ + 4 -/
def P' : Par := { P with size := fun i o => max (max i (o + 1)) 2, cap := fun _ _ _ _ => 3, lmax := fun r => r / 4 * 4 + 4 }
theorem P_plain : P.Plain ∧ 0 < P.E ∧ P.g + P.A ≤ P.E := ⟨⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun r _ h => by
  simp [P] at h ⊢; omega⟩, by decide⟩
theorem P'_ok : P'.Ok := fun i o => by simp only [P']; omega
abbrev G := sig 3
def Scr (α : Type) := (α → Adv G) → Adv G
instance : Monad Scr where
  pure a k := k a
  bind m f k := m fun a => f a k
def Scr.adv (m : Scr Unit) : Adv G := m fun _ => .out true
def want (c : Bool) : Scr Unit := fun k => if c then k () else .out false
def ask {α} (q : Query G) (f : Ans G → Option α) : Scr α := fun k => .query q fun a => (f a).elim (.out false) k
def call (c : Own) : Scr Nat := fun k => Adv.call (G := G) c (k ·.1)
def lit : Nat → Scr Nat | 0, k => k 0 | n + 1, k => k (n + 1)
def lits : List Nat → Scr (List Nat) | [] => pure [] | x :: l => do return (← lit x) :: (← lits l)
def litB (Y : Bun) : Scr Bun := do
  return ⟨← lit Y.N, (← lit Y.v.toNat : Nat) - (← lit (-Y.v).toNat : Nat), ← lits Y.info, ← lits Y.memo, ← lit Y.r, ← lit Y.f,
    ← lit Y.chg, ← lits Y.bs, ← lits Y.cms, ← lits Y.rks, ← lits Y.xs, ← Y.nfs.mapM lits⟩
def got' {α} (x : Option α) : Scr α := fun k => x.elim (.out false) k
def addr (w w' : Fin 3) : Scr Nat := do
  lit (← ask (.seen (two (.addr w) (.addr w')) (bij [])) fun | .addr a => a | _ => none)
def quiet (q : Query G) : Scr Unit := ask q fun | .sent [] none o false => if o.card = 0 then some () else none | _ => none
def sent (q : Query G) : Scr (Bun × Multiset (Nat × (Nat × Nat) × Note Nat)) := do
  let x ← ask q fun | .sent [] (some (.inl Y)) o false => some (Y, o) | _ => none
  return (← litB x.1, x.2)
def built (q : Query G) : Scr (Multiset Bun × Multiset (Nat × (Nat × Nat) × Note Nat)) :=
  ask q fun | .sent [] (some (.inr Y)) o false => some (Y, o) | .sent [] none o false => some (0, o) | _ => none
def block (b : List Bun) (l : List (Nat × Nat)) : Scr Unit := do
  ask (.block (← b.mapM litB)) fun | .joined l' => if l = l' then some () else none | _ => none
def took (a : Nat) (x : Note Nat) (v t : Nat) : Scr Unit :=
  ask (.give a x) fun | .took v' t' => if v = v' ∧ t = t' then some () else none | _ => none
def fails (q : Query G) : Scr Unit := ask q fun | .fail => some () | _ => none
def refused (q : Query G) : Scr Unit := ask q fun | .refused => some () | _ => none
def side (w : Fin 3) (l : List (Slot G)) (v : ℤ := 0) : Side G := ⟨w, v, [], [9], l⟩
def pay (u : Nat) (p p' : Side G) (r f : Nat) (β : Bij) : Query G := .seen (two (.pay u p r f) (.pay u p' r f)) β
def redo (u r f : Nat) (β : Bij) : Query G := .seen (fun _ => .redo u r f) β
def shared (Y Z : Bun) : Nat := (Y.nfs.flatten.filter (· ∈ Z.nfs.flatten)).length
/-- A's own bundle at r, with one note -/
def mint (r pk v : Nat) : Scr (Bun × Note Nat) := do
  let κ ← call (.ask (.own, [5, pk])); let D : List Call := (.cm, [κ, 8, v]) :: (List.range 6).map fun i => (.pub, [i])
  let w ← D.mapM fun c => call (.ask c)
  let Y : Bun := ⟨2, -v, [], [], r, 1, w.getD 1 0, [w.getD 2 0], [w.getD 0 0], [], [], [[w.getD 3 0, w.getD 4 0], [w.getD 5 0, w.getD 6 0]]⟩
  fails (.block [Y]); let _ ← call (.free Y 0 D)
  return (Y, ⟨pk, v, 8, 5⟩)
/-- Every move, answered alike on both sides; the comment is the number of the query. The epoch of the game is 2. -/
def long : Scr Unit := do
  let β := bij [(10, [1, 2, 3, 0])]
  let γ := bij [(10, [1, 2, 3, 0]), (20, [1, 0]), (21, [1, 0]), (30, [1, 0])]
  let a ← addr 0 1; let a' ← addr 0 0                                                            -- 0, 1
  quiet (.unseen false (.addr 2)); quiet (.unseen true (.addr 2))                                -- 2, 3
  quiet (.seen (two (.wake 0) (.wake 2)) β); quiet (.hear 4 ()); quiet (.unseen false (.wake 1))  -- 4-6
  let Y ← sent (pay 10 (side 0 [.sealed (.inl a) 30, .sealed (.inl a') 20, .sealed (.inr 2) 10, .opn a 7] (-90))
    (side 1 [.opn a 7, .sealed (.inl a) 12, .sealed (.inr 3) 25, .sealed (.inl a) 9] (-90)) 0 1 β)  -- 7
  let x ← got' (the Y.2)
  block [Y.1] [(10, 1)]; took a x.2.2 7 1; fails (.give a x.2.2)                                 -- 8-10
  let m ← mint 1 a' 11                                                                           -- 11
  block [m.1] []; took a' m.2 11 2                                                               -- 12, 13
  fails (.seen (two (.ask 1 2 (.note (.slot 10 0))) (.ask 1 2 (.decoy 2 5))) β)                  -- 14: not offered
  quiet (.unseen true (.ask 0 3 (.note (.slot 10 1))))                                           -- 15
  let Z ← sent (pay 20 (side 0 [.inp (.slot 10 1), .inp (.given 9)])                             -- 16
    (side 1 [.inp (.slot 10 1), .inp (.slot 10 3)]) 2 2 β)
  let Z' ← sent (redo 20 2 3 β); let Z'' ← sent (redo 20 2 2 β)                                  -- 17, 18
  want (Z'.1.nfs = Z.1.nfs ∧ Z'.1.chg ≠ Z.1.chg ∧ Z'.1.xs ≠ Z.1.xs ∧ Z''.1 = Z.1)
  let q := pay 21 (side 0 [.inp (.slot 10 1), .sealed (.inl a) 4]) (side 1 [.inp (.rest 10), .inp (.slot 10 3)]) 2 1
  refused (q β); let V ← sent (q γ)                                                              -- 19, 20: matched late
  want (shared V.1 Z.1 = 2)
  fails (.block [V.1, Z.1]); fails (.block [{ V.1 with r := 1 }]); block [] []; block [V.1] [(21, 1)]  -- 21-24
  quiet (.unseen false (.pay 30 (side 0 [.inp (.slot 10 0), .opn 999 3]) 4 1))                   -- 25
  quiet (.unseen true (.pay 31 (side 2 [.inp (.slot 10 2)]) 4 2)); block [] []                   -- 26, 27
  quiet (.unseen true (.pay 30 (side 0 [.opn 999 3, .inp (.given 13)]) 5 3))                     -- 28
  quiet (.unseen true (.redo 30 4 1)); quiet (.unseen false (.pay 31 (side 2 [.inp (.slot 10 2)]) 4 2))  -- 29, 30
  let o ← built (.build .none (two [.inr 25] [.inr 28]) γ)                                       -- 31
  fails (.build .merged (two [.inr 25, .inr 30] [.inr 26, .inr 29]) γ)                           -- 32: not offered
  fails (.build .block (two [.inl Z.1, .inr 30] [.inr 26, .inl Z.1]) γ)                          -- 33: a dead string
  fails (.build .block (two [.inr 30, .inr 30] [.inr 26, .inr 26]) γ)                            -- 34: a repeat
  let b ← built (.build .block (two [.inr 30] [.inr 26]) γ); let U ← got' (the b.1)              -- 35
  fails (.build .block (two [.inl U, .inr 30] [.inr 26, .inl U]) γ)                              -- 36
  let b ← built (.build .block (two [.inl U, .inr 25] [.inr 29, .inl U]) γ)                      -- 37
  want (o.1 = 0 ∧ o.2.card = 1 ∧ o.2 = b.2 ∧ b.1.card = 2)
  block [U, ← got' (the (b.1.filter (·.f = 1)))] [(30, 1), (31, 2)]                              -- 38
  fails (.build .block (two [.inr 25] [.inr 29]) γ)                                              -- 39: booked on L
  block [] []; block [] []                                                                       -- 40, 41
  let W ← sent (pay 40 (side 0 [.inp (.given 9), .sealed (.inl a') 2])                           -- 42: windows miss
    (side 1 [.inp (.given 9), .inp (.rest 21)]) 8 1 γ)
  want (shared W.1 Z.1 = 0)
  block [W.1] [(40, 1)]                                                                          -- 43
  let T ← sent (pay 50 (side 0 [.inp (.rest 30), .inp (.slot 40 1)]) (side 2 [.inp (.rest 31), .sealed (.inr 3) 1]) 9 1 γ)
  block [T.1] [(50, 1)]
abbrev run (P : Par) (c : List Nat) (m : Scr Unit) (b : Bool) (E := 2) := play E P.M (scheme P) (Xs P c E) ω b m.adv
abbrev five := [0, 1, 4, 5, 6]
theorem long_run : ∀ b, run P five long b ∧ run P' allShown long b := by decide +kernel
/-- the play on terms never stops on it: with either stop bit the output is true -/
theorem long_play : ∀ s t, (playT P 2 s t (Xs P five 2) long.adv).run ω := by decide +kernel
/-- notes 0, 1 (30 each, wallet 0 on both sides), 2 (30; wallet 0 | wallet 1); the rest is 9; queries 0-3, tip 1 -/
def start (k : Nat → Scr Unit) : Scr Unit := do
  let a ← addr 0 0; let a' ← addr 0 1
  let p := side 0 [.sealed (.inl a) 30, .sealed (.inl a) 30, .sealed (.inl a') 30] (-100)
  block [(← sent (pay 1 p p 0 1 (bij []))).1] [(1, 1)]
  k a
def n (j : Nat) : Slot G := .inp (.slot 1 j)
def wait : Nat → Scr Unit | 0 => pure () | k + 1 => do block [] []; wait k
def one := side 0 [n 0]
/-! ### Each clause is needed: with it dropped A outputs 1 on side 0 only; with it the last query is refused -/
def row (j : Nat) (last : Query G → (Multiset Bun → Bool) → Scr Unit) : Scr Unit := start fun a => match j with
  | 0 => last (pay 2 (side 0 [n 0, n 2]) (side 0 [n 0, n 2]) 1 1 (bij [])) fun _ => true           -- two owners
  | 1 => last (pay 2 (side 0 [n 0, .sealed (.inl a) 5]) (side 0 [n 0, .sealed (.inl a) 29]) 1 1 (bij [])) fun _ => true
  | 2 => do quiet (.unseen true (.pay 2 one 1 1)); wait 4; quiet (.unseen false (.pay 2 one 5 1))  -- last anchor
            last (redo 2 5 1 (bij [])) fun _ => true
  | 3 => last (pay 2 (side 0 [n 0, n 1, .inp (.rest 1)]) (side 0 [n 0, n 1, .sealed (.inl a) 1]) 1 1 (bij [])) (·.map (·.N) = {3})
  | 4 => do wait 2; quiet (.unseen false (.pay 2 one 2 1)); quiet (.unseen true (.pay 2 one 3 1))
            last (.build .block (two [.inr 6] [.inr 7]) (bij [])) (·.map (·.r) = {2})
  | 5 => do let Y ← sent (pay 2 one one 1 1 (bij [])); wait 3
            last (pay 3 one (side 0 [n 1]) 4 1 (bij [])) (·.map (shared · Y.1) = {1})
  | _ => do wait 11; quiet (.unseen false (.pay 2 one 11 1)); quiet (.unseen true (.pay 2 one 12 1))
            last (.build .none (two [.inr 15] [.inr 16]) (bij [])) fun _ => true
def look (q : Query G) (f : Multiset Bun → Bool) : Scr Unit := do
  want (f (← ask q fun | .sent _ x .. => some (x.elim 0 (·.elim ({·}) id)) | _ => none))
theorem plain_rows : ∀ j ∈ five, ∀ b, run P (five.erase j) (row j look) b = !b ∧ run P five (row j fun q _ => refused q) b := by
  decide +kernel
theorem host_rows : ∀ j ∈ allShown, ∀ b, run P' (allShown.erase j) (row j look) b = !b ∧ run P' allShown (row j fun q _ => refused q) b := by
  decide +kernel
/-- fails on both sides are played, not refused; a plan outlives a failed Release; spans that miss are free -/
def both : Scr Unit := start fun a => do
  fails (pay 2 (side 1 [n 0]) (side 0 [n 2]) 1 1 (bij []))
  fails (pay 2 (side 0 [n 0, .sealed (.inl a) 29]) (side 0 [n 1, .sealed (.inl a) 29]) 1 1 (bij []))
  quiet (.unseen false (.pay 3 (side 1 [n 0]) 1 1)); quiet (.unseen true (.pay 3 (side 2 [n 0]) 1 1))   -- 6, 7
  fails (redo 3 1 1 (bij [])); fails (.build .none (two [.inr 6] [.inr 7]) (bij []))
  wait 3; let Y ← sent (pay 4 one one 4 1 (bij [])); wait 4
  want (shared (← sent (pay 5 one (side 0 [n 1]) 8 1 (bij []))).1 Y.1 = 0)
  wait 4; fails (pay 6 (side 0 [.inp (.rest 1)]) (side 1 [n 2]) 12 1 (bij []))
  quiet (.unseen false (.pay 6 (side 0 [n 2]) 12 1)); quiet (.unseen true (.pay 6 (side 0 [.inp (.rest 1)]) 11 1))
  block [(← sent (redo 6 11 1 (bij []))).1] [(6, 1)]
theorem both_run : ∀ b, run P five both b ∧ (playT P 2 b false (Xs P five 2) both.adv).run ω := by decide +kernel
/-- at the scheme's own epoch J2 refuses the play for Long window -/
theorem own_row : ∀ b, run P [0, 1, 4, 6] (row 5 fun q _ => refused q) b 4 := by decide +kernel
/-! ### The premises Bounded and Counted hold with one Q = Z for every N -/
def short : Scr Unit := do
  let a ← ask (.seen (two (.addr 0) (.addr 1)) (bij [])) fun | .addr a => a | _ => none
  let Y ← ask (pay 1 (side 0 [.opn a 7] (-12)) (side 2 [.opn a 7] (-12)) 0 1 (bij []))
    fun | .sent _ (some (.inl Y)) o _ => (the o).map (Y, ·) | _ => none
  ask (.block [Y.1]) fun | .joined _ => some () | _ => none
  ask (.give a Y.2.2.2) fun | .took .. => some () | _ => none
/-- two unseen Pays by other payers, with other splits of value, then Build -/
def short' : Scr Unit := do
  quiet (.unseen false (.addr 1)); quiet (.unseen true (.addr 2))
  quiet (.unseen false (.pay 1 (side 0 [.sealed (.inr 0) 7] (-12)) 0 1)); quiet (.unseen true (.pay 1 (side 2 [.sealed (.inr 1) 3] (-12)) 0 1))
  ask (.build .block (two [.inr 2] [.inr 3]) (bij [])) fun | .sent .. => some () | _ => none
theorem build_small : (∀ b, run P five short' b) ∧ ∀ t, Small (playT P 2 false t (Xs P five 2) short'.adv) 99999 ∧
    Small (playT P 2 true t (Xs P five 2) short'.adv) 99999 := ⟨by decide +kernel, fun t => ⟨by ksmall, by ksmall⟩⟩
theorem short_run : ∀ b, run P five short b := by decide +kernel
theorem short0 (t) : Small (playT P 2 false t (Xs P five 2) short.adv) 99999 := by ksmall
theorem short1 (t) : Small (playT P 2 true t (Xs P five 2) short.adv) 99999 := by ksmall
theorem premises (N s t) : Bounded N 100000 100000 (ideal (playT P 2 s t (Xs P five 2) short.adv) .init) (fun _ => none) ∧
    Counted N 100000 (ideal (playT P 2 s t (Xs P five 2) short.adv) .init) fun _ => none :=
  small_bounded _ _ (by cases s; exacts [short0 t, short1 t])
/-- the premises of served -/
theorem watch_small (t) : Small (playT P 2 false t (Xs P five 2) (watch 2 (unserved P 2 false) short.adv .init)) 99999 ∧
    Small (playT P 2 true t (Xs P five 2) (watch 2 (unserved P 2 false) short.adv .init)) 99999 := ⟨by ksmall, by ksmall⟩
/-- Long window: a triple booked unseen on both sides counts once its form is shown -/
theorem wider : ∀ b, run P five (start fun _ => do
    wait 3; let _ ← sent (pay 4 one one 4 1 (bij [])); wait 4
    quiet (.unseen false (.redo 4 5 1)); quiet (.unseen true (.redo 4 5 1))
    refused (pay 5 one (side 0 [n 1]) 8 1 (bij []))) b := by decide +kernel
/-! ### What the types of the game do not enforce: wallets ignore the box, keyless parts read calls of H only -/
def Blind {U α} (m : Alg (sig U) α) : Prop := ∀ ω t L ws B B', m ω t L ws B = ((m ω t L ws B').1, (m ω t L ws B').2.1, B)
theorem blind {U} (P : Par) : let s : Scheme (sig U) := scheme P
    Blind s.addr ∧ Blind s.wake ∧ (∀ y p, Blind (s.pay y p)) ∧ (∀ y, Blind (s.redo y)) ∧ (∀ x, Blind (s.take x)) ∧
    (∀ x a b, Blind (s.ask x a b)) ∧ ∀ x y, Blind (s.hear x y) := by
  refine ⟨?_, ?_, fun y p ω t L ws B B' => ?_, ?_, ?_, ?_, ?_⟩ <;> try (intros; intro _ _ _ _ _ _; rfl)
  cases ws; rfl
  simp only [scheme, List.head?_cons, Option.elim]; split <;> rfl
theorem keyless {U} (P : Par) {ω ω'} (h : Ho ω = Ho ω') : let s : Scheme (sig U) := scheme P
    (∀ k l, s.build k l ω = s.build k l ω') ∧ (∀ b, s.valid b ω = s.valid b ω') ∧ (∀ b x, s.has b x ω = s.has b x ω') ∧
    ∀ c, s.call c ω = s.call c ω' := by simp only [scheme, h, implies_true, and_self]
#print axioms premises
#print axioms plain_rows
end PrivacyGame.Logged.Run
