import FeeChannel.TagScenes
/-! Runs: the list reader against the block reader; mutants; random liars. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
def mark (y : PK Nat × Note Nat) := ({ y.1 with hk := ChainCircuits.key O (vr 1) 3 1 }, y.2)
def mu (n : Nat) (w : String) (x : Option (Sc × FeePay.Ask Nat × Zs)) (t := 0) : String := Option.getD (do
  let (s, r, zs) ← x; let p ← evO s r (if t = 0 then 143 else 0) id fun m => { m with p := m.p ^^^ t }
  let u ← s.run r p 1; let ck (i : Nat) := (fo.chkO O (Po i) r.2 (au 1) (vr 1) p.q).isSome
  let wk (i : Nat) := (fo.chk O kF.P r.2 (au 1) (vr 1) p.q).isSome && fo.tagd O (Po i) (au 1) (vr 1) (zs ++ evs r.2) p.q
  pure s!"{n} chkO off {ck n} on {ck 0}, chk + tagd off {wk n} on {wk 0}, mined {bareOk kF u.toScn}, blocks {(vals (heldO u)).mergeSort}, lists {(lite u).2}: {w}") s!"{n} NO RUN"
def zB (e : ChainCircuits.Ev Nat) : Zs := [(fB.pk, dg O fB, e)]
def long := (do let s ← sendO taleO (bare ((leadO taleO 1).2 ++ bigO taleO)); payO (← sendO s (bare (bigO s) 1)) 2 2).getD {}
/-- a copy of the first thin bundle in a fake block, its print hidden; then the true list; then the fork -/
def copyO (n sd : Nat) := let bs := rows taleO.ch; let fake2 := bs.take 3 ++ ((bs.drop 2).take 1).map fun b => (3, b.2); let u := ixO 4 fake2.reverse
  (lite taleO sd 3 (seO n sd (ixO 4 fake2) (seO n sd { ixO 4 fake2 with lst := fun w => ((ixO 4 fake2).lst w).map fun y => (y.1, if w = 2 then [] else y.2), cel := u.cel, own := u.own } {})) n).2
def rn (s i m : Nat) := mix 500 [s, i] % m
def fuzO (n sd s : Nat) : Bool := let bs := rows long.ch; let f := rn s 0 7 + 1
  let fake2 := bs.take f ++ (range 3).filterMap fun i => bs[rn s (i + 1) 8]?.map fun b => (f + rn s (i + 4) 2, if rn s (i + 7) 3 = 0 then { b.2 with pairs := b.2.pairs.take 1 } else b.2)
  let ses (j : Nat) : SrvH Nat := let v := ixO 9 fake2; let u := ixO 9 (if rn s (j + 10) 2 = 0 then fake2 else fake2.reverse)
    let l (w : Nat) : Lst := let y := fo.lists O kF.P 1 fake2 w; (if rn s (30 * j + w + 20) 4 = 0 then [] else y.1, if rn s (30 * j + w + 30) 4 = 0 then [] else y.2)
    { v with dig := fun w => dgM (l w), lst := fun w => some (l w), cel := u.cel, own := u.own, at0 := fun w i => if rn s (30 * j + w + 40) 6 = 0 then none else v.at0 w i }
  (lite long sd f ((range 3).foldl (fun a j => seO n sd (ses j) a) {}) n).2 == some (vals (heldO long sd)).mergeSort
#eval [tell "tale" taleO, tell "tale, close, public output, fat" long, tell "gift-funded fat" (gifted false), tell "then thin" (gifted true), swapO o0 0, swapO o1 1, swapO o1 1 4, swapO o1 2, swapO o0 3,
  tell "aged batons alone, thin" (aged true), tell "aged batons alone, no payee" (aged false),
  tell "thin with id" (let y := leadO o1 20; sendO o1 ⟨y.2, [y.1], -40, 4, 20, { coin := 3 }, 0, 96⟩),
  mu 0 "option: an untagged close on evidence (tagd allows it, chkO does not)" (some (o1, bare ((leadO o1 1).2 ++ bigO o1), zOf o1)), mu 0 "tau' mauled" (some (o0, mk (bigO o0) (py fB 30 9) 5 78, [])) 1,
  mu 143 "public output with no tag" (some (o1, bare (bigO o1) 1, [])),
  mu 144 "close on a baton planted as M's fee note" (do let (s, p) ← byO o0 (mDeposit [] 0) (feeTo (b0 0 0).2); pure (s, bare (b0 (p.q.hd.A O) 9 :: bigO s), zB (ev0 p))),
  mu 145 "close with n = 2" (some (o1, bare (leadO o1 1).2, zOf o1)),
  mu 146 "close on an inner fee note" (do
    let r := mk (bigO o0) (py fM 30 0) 5 78; let p ← evO o0 r; let s ← o0.run r p 1; pure (s, bare (((heldO s).filter (·.2.v == 4)).map mark ++ bigO s), zB (ev0 p))),
  mu 147 "close on a baton planted as an output" (do
    let (s, p) ← byO o0 (mDeposit [py fM 9 0] 9) (outTo fun n => (b0 n.psi 9).2); let n ← (p.q.acts false).find? (·.v == 9)
    pure (s, bare (b0 n.psi 9 :: bigO s), zB { ev0 p with os := [owOf (val O) (au 1) (ev0 p).bl] })),
  s!"134 off {copyO 134 1} {copyO 134 2}, on {copyO 0 1} {copyO 0 2}: a copy in a fake block retires the watch",
  s!"random liars, wrong ends of 2 x 100 with slot 0, 136 off: {[0, 136].map fun n => ([1, 2].map fun sd => ((range 100).filter (!fuzO n sd ·)).length)}"].forM IO.println
end LedgerRules.Safe.Demo
