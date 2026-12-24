import Game.RecursiveScheme
/-! # The wallet with the literal tests, and the finder
lit is the recursive scheme with Take and Pay testing cm. The finder runs the game, keeps the witnesses of A's calls to
the box and of honest releases, and lists the calls of H that check the chain and the notes at each Give and Block. -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable (P : Params) (S : PrunedLedger.Scheme Nat) (R : Pubr) {U : Nat}
def cmOf (H : Hash Nat) (x : Note Nat) : Nat := (x.tri H).cm H
/-- Take: a is an own address, Accept holds, cm is not that of a note taken (if held: taken and still unspent on L).
Pay: Req.Ok in full. -/
def lit (held : Bool) : Scheme (sig U) := { scheme P S R with
  take := fun x ω _ L ws B => (ws.head?.bind fun w => let E : Env U Nat := envR S ω
    let ok (y : Nat × Note Nat) := Accept P E.H (E.K w.1.a) (fullChain P L) (w.1.idx E y.1) y.2
    if w.1.idx E x.1 ≤ w.1.n ∧ ok x ∧ ∀ y ∈ w.2, (held → ok y) → cmOf E.H y.2 ≠ cmOf E.H x.2
    then some (x.2.v, born (fullChain P L) (cmOf E.H x.2) - P.L) else none, [], B)
  pay := fun y p ω t L ws B => if (p.ins.map (cmOf (envR (U := U) S ω).H ·.2)).Nodup
    then (scheme P S R).pay y p ω t L ws B else (none, [], B) }
/-- A makes no free call -/
def Sound : Adv (sig U) → Prop
  | .out _ => True | .call c k => (∀ x t D, c ≠ .free x t D) ∧ ∀ r, Sound (k r) | .query _ k => ∀ a, Sound (k a)
/-- each form gets the first witnesses in ws that pass at an anchor below its block -/
def dress (H : Hash Nat) (ws : List Wit) (ch : Chain) : WChain := ch.zipIdx.map fun b => b.1.map fun Y =>
  ⟨Y, (List.range Y.eff.c).map fun j =>
    (ws.find? fun w => ∃ ℓ ≤ b.2, V P H (Y.inst P (anchor P H (ch.take ℓ)) j) w).getD default, []⟩
variable (X : Pub (sig U) → Query (sig U) → Bool) (ω : K Tag Nat → Nat) (b : Bool)
/-- the witnesses that Prove builds for the version y -/
def proved (σ : Priv (sig U)) (L : Chain) (y : Ver) : List Wit := (List.finRange U).flatMap fun w =>
  (((σ.wal w).toList.flatMap (·.plans)).filter (·.1 = y.u)).flatMap fun e =>
    (build P (envR (U := U) S ω).H (e.2.plan P (envR S ω)) 0 ((fullChain P L).take (P.L + 1 + y.r)) 0).vw
def verOf (t : Nat) : Query (sig U) → Option Ver | .seen i _ => (i b).ver t | .unseen _ i => i.ver t | _ => none
/-- the notes taken and those that q may hand to Take -/
def notes (σ : Priv (sig U)) : Query (sig U) → Option (List (Note Nat))
  | .give _ x => x :: σ.took.map (·.2.2.2)
  | .block _ => σ.ups.flatMap (fun m => m.2.rest.2 :: m.2.ops) ++ σ.took.map (·.2.2.2) | _ => none
def trace : Adv (sig U) → Pub (sig U) → Priv (sig U) → List Wit → List Call
  | .out _, _, _, _ => []
  | .call c k, C, σ, ws => let r := (scheme (U := U) P S R).call c ω C.L σ.box
    trace (k r.1) C { σ with box := r.2 } (ws ++ match c with | .boxV _ w _ => [w] | _ => [])
  | .query q k, C, σ, ws => let H := (envR (U := U) S ω).H
    let r := if C.allows P.E P.M X q then answer P.E (scheme P S R) ω b C σ q else (.refused, σ)
    ((notes σ q).toList.flatMap fun l =>
      callsV P H (dress P H ws (fullChain P (C.after P.E q r.1).L)) ++ l.flatMap (·.calls H)) ++
    trace (k r.1) (C.after P.E q r.1) r.2 (ws ++ (verOf b C.t q).toList.flatMap (proved P S ω r.2 C.L))
/-- the calls that the finder searches -/
def found (A : Adv (sig U)) : List Call := trace P S R X ω b A .init ⟨fun _ => none, 0, [], [], []⟩ []
end PrivacyGame.Recursive
