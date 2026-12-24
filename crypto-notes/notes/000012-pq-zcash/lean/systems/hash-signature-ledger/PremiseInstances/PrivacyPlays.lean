import PrunedLedger.HidingCorollary
/-! What the privacy games allow: plays on the toy hash that use each move, the box, and each clause of the rule
that stops the paired game. -/
namespace PrunedLedger.CheckInstances
open PrunedLedger ToySizeRuns
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000
def ω : Hide.K Tag Nat → Nat | .atom i => 1000 + i | .call t a => H t a
abbrev run {U} (A : Adv U) : Bool := gameR P S (envR S ω) A ⟨[], [], []⟩ ⟨[], []⟩
def deposit (a : Fin 2) (v : Nat) (z : Nat) : Fin 2 × Ask 2 × ZName :=
  (a, ⟨[], [(.addr a 0, v), (.addr a 1, 40 - v)], .addr a 2, 0, 0, -40, 77, [], 9, []⟩, .fresh z)
def spend (a : Fin 2) (k : Nat) (N : NoteName) (v : Nat) : Fin 2 × Ask 2 × ZName :=
  (a, ⟨[(k, N)], [], .addr a 3, v, 0, 0, 0, [], 9, []⟩, .fresh 9)
/-- List shows the nullifier that the spend shows. Job shows the words that make it, and JobS the signing key and
a signature. Steal is refused before Corrupt, which shows the seed, and then shows the blind of the change. -/
def shown : Adv 2 := let d := deposit 0 30 0; let s := spend 0 0 (.out 0 0) 30
  .move (.plan d.1 d.2.1 d.2.2) fun _ => .move (.release 0 [] 0 0) fun
  | .form X _ => .move (.plan s.1 s.2.1 s.2.2) fun _ => .move (.release 1 [[X]] 1 0) fun
    | .form Y _ => .move (.list 0 0 (.out 0 0) 1) fun l => .move (.job 1 0) fun j => .move (.jobS 1 0) fun t =>
      .move (.steal 1) fun x => .move (.corrupt 0) fun c => .move (.steal 1) fun y => match l, j, t, x, c, y with
      | .words [_, nf], .words j, .words (r :: avk :: t), .refuse, .words [r', sk], .words y =>
        let mk := H .mk [j.getD 20 0, j.getD 19 0, j.getD 22 0, j.getD 21 0]
        .out (Y.pairs = [(H .nf [mk, 0], nf)] ∧ nf = H .nf [mk, 1] ∧ avk = S.pub r ∧ r' = r ∧ r = sigKey H sk ∧
          S.ver avk (msg H (Y.eff.tx H) 0 1) (t.getLastD 0) ∧
          ∃ rcm ∈ y, ∃ pk ∈ y, Y.cms = Tri.cm H ⟨H .own [rcm, pk], Y.eff.a 0, 30⟩)
      | _, _, _, _, _, _ => .out false
    | _ => .out false
  | _ => .out false
theorem moves_show : run shown := by decide +kernel

/-- The adversary pays a shown address from a deposit of its own. If it hands in the witnesses, the wallets credit
the note and spend it, on both sides. If not, the game stops. -/
def stranger (proved : Bool) : Adv2 2 := .move (.address fun s => if s then (1, 7) else (0, 0)) fun
  | .words [pk] =>
    let q : Req Nat := ⟨[], [(pk, 30)], 5, 0, 0, -30, 3, [], 9, [9]⟩; let W := pf 7 q 1 [] 0 0; let N := outOf (rn 7 q 1) 30
    let k : Adv2 2 := .move (.credit fun s => if s then (1, 7, .plain N, [[W.toForm]]) else (0, 0, .plain N, [[W.toForm]])) fun
      | .words [1] => .move (.plan fun s => if s then spend 1 7 (.plain N) 30 else spend 0 0 (.plain N) 30) fun _ =>
        .move (.release 0 [[W.toForm]] 1 0) fun | .form .. => .out true | _ => .out false
      | _ => .out false
    if proved then .boxV (W.inst P (anchor P H []) 0) (W.v 0) (W.callsV P H) k else k
  | _ => .out false
theorem stranger_pays : ∀ s, run ((stranger true).side P s) ∧ ¬ run ((stranger false).side P s) := by decide +kernel

/-- side s with no rule -/
def free (s : Bool) : Adv2 2 → Adv 2
  | .out b => .out b | .ask c k => .ask c fun v => free s (k v) | .boxV x w D k => .boxV x w D (free s k)
  | .boxS x w D k => .boxS x w D (free s k) | .look k => .look fun B => free s (k B)
  | .move m k => .move (m.move s) fun r => free s (k r)
/-- both sides deposit into two notes -/
def start (v : Bool → Nat) (k : Form → Adv2 2) : Adv2 2 := .move (.plan fun s => deposit 0 (v s) 0) fun _ =>
  .move (.release 0 [] 0 0) fun | .form X _ => k X | _ => .out false
/-- each breaks one clause of the rule -/
def unfair : List (Adv2 2) := [
  -- an address is new on one side only
  .move (.address fun _ => (0, 0)) fun a => .move (.address fun s => (0, (!s).toNat)) fun b =>
    match a, b with | .words a, .words b => .out (a = b) | _, _ => .out false,
  -- the numbers of actions differ
  .move (.plan fun s => let d := deposit 0 40 0; if s then (0, { d.2.1 with outs := d.2.1.outs.take 1 }, d.2.2) else d) fun _ =>
    .move (.release 0 [] 0 0) fun | .form X _ => .out (X.pairs.length = 1) | _ => .out false,
  -- a plan is repeated
  start (fun _ => 30) fun X => .move (.plan fun s => deposit 0 30 (!s).toNat) fun _ =>
    .move (.release 1 [] 0 0) fun | .form Y _ => .out (Y.eff.A = X.eff.A) | _ => .out false,
  -- opened values differ
  start (fun s => 30 + s.toNat) fun _ => .move (.opn 0 (some fun _ => 0) 0) fun
    | .words l => .out (l.getD 1 0 = 31) | _ => .out false,
  -- verdicts differ
  start (fun _ => 30) fun X => .move (.credit fun s => (0, 0, .out 0 0, if s then [[X]] else [])) fun
    | .words [1] => .out true | _ => .out false,
  -- a nullifier is listed after it was shown
  start (fun _ => 30) fun X => .move (.plan fun _ => spend 0 0 (.out 0 0) 30) fun _ => .move (.release 1 [[X]] 1 0) fun
    | .form Y _ => .move (.list (fun s => if s then (0, 0, .out 0 0) else (0, 1, .out 0 1)) 0) fun
      | .words l => .out (l.getD 1 0 ∈ Y.shows) | _ => .out false
    | _ => .out false,
  -- releases at two epochs with different numbers of spends
  start (fun _ => 30) fun X => .move (.plan fun s => if s then (0, ⟨[(0, .out 0 0), (1, .out 0 1)], [], .addr 0 3, 40, 0, 0, 0, [], 9, []⟩, .fresh 9)
      else (0, ⟨[(0, .out 0 0)], [(.addr 0 4, 0)], .addr 0 3, 30, 0, 0, 0, [], 9, []⟩, .fresh 9)) fun _ =>
    .move (.release 1 [[X]] 1 0) fun a => .move (.release 1 [[X], [], [], []] 4 0) fun b => match a, b with
      | .form Y _, .form Z _ => .out (∀ p ∈ Y.pairs, p ∉ Z.pairs) | _, _ => .out false,
  -- an input is too old for the cap on one side
  start (fun _ => 20) fun X => .move (.plan fun s => if s then (0, ⟨[(0, .out 0 0)], [(.addr 0 4, 0)], .addr 0 3, 20, 0, 0, 0, [], 9, []⟩, .fresh 9)
      else (0, ⟨[(0, .out 0 0), (1, .out 0 1)], [], .addr 0 3, 40, 0, 0, 0, [], 9, []⟩, .fresh 9)) fun _ =>
    .move (.release 1 ([X] :: List.replicate 7 []) 8 0) fun | .form .. => .out true | _ => .out false]
/-- With no rule each of these tells the sides apart, and the rule stops each. -/
theorem rule_needed : ∀ A ∈ unfair, ∀ s, run (free s A) = s ∧ ¬ run (A.side P s) := by decide +kernel
end PrunedLedger.CheckInstances
