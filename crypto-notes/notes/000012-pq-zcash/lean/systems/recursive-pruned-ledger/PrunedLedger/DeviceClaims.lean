import PrunedLedger.AuthorityFiles
import Ledger.RingOnlyClaims
/-! The device, lost places, and the claims. The tag and the memo check only refuse and are left out. -/
namespace PrunedLedger.M
set_option synthInstance.maxSize 8000
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens)
def Table.byBr (br : Nat) : Row := (T.rows.find? (·.br = br)).getD default
abbrev Table.Lists (br : Nat) : Prop := ∃ r ∈ T.rows, r.br = br
/-- the row and the parameters that effecting data name -/
def Table.rowOf (x : Eff Nat) : Row := T.byBr x.br
def Table.parOf (x : Eff Nat) : Params := T.par (T.rowOf x)
/-- a run of the device that holds the pair key; m is the cell of its token -/
structure Press extends Run Nat where (thr root vr : Nat) (key : Nat × Nat) (m : Nat) deriving DecidableEq
namespace Press
variable (R : Press)
def pol : Pol := ⟨R.thr, R.root, H .hv [R.vr]⟩
abbrev D2' : Prop := R.lo = 0 ∧ R.hi = R.eff.c ∧ R.eff.n = (T.rowOf R.eff).C * R.eff.c ∧ R.acts.length = R.eff.n ∧
  R.lastFee.isSome ∧ R.net = R.eff.vb
abbrev D3 : Prop := R.eff.ex ≠ 0 ∨ ∃ c ∈ R.cells, c.eb < 2 ^ 64 - 1
abbrev D4 : Prop := R.thr ≤ (T.rowOf R.eff).tmax ∧ R.thr ≤ (T.rowOf R.eff).lam * R.eff.c
abbrev Ok : Prop := T.Lists R.eff.br ∧ R.avk = (R.pol H).avk H ∧ R.D1 (T.parOf R.eff) H ∧ R.D2' T ∧ R.D3 ∧ R.D4 T ∧
  R.m < R.eff.c
def nameArgs : List (List Nat) := (if R.eff.id ≠ 0 then [[R.eff.id]] else []) ++
  (R.acts.filter (·.spend)).map fun a => [0, (a.N.tri H).cm H]
def names : List Nat := (R.nameArgs H).map (H .nm)
def calls : List Call := (.hv, [R.vr]) :: (.is, [R.eff.a R.m, R.eff.tx H, R.m, R.eff.prev R.m]) ::
  (R.pol H).calls ++ R.toRun.calls (T.parOf R.eff) H
/-- what the run signs: under Eo (true) a token on 𝗌_m, else msg -/
def gives : Bool × Nat := if (T.rowOf R.eff).file = .Eo then (true, R.eff.s H R.m) else (false, R.msg H)
end Press
/-- the key of a pair that file f reads -/
def File.reads (f : File) (k : Nat × Nat) : Nat := if f = .Eo then k.2 else k.1
/-- no pair of A that is not lost backs a cell on what its key never signed -/
def NoForg (runs : List Press) (lost : Nat × Nat → Prop) (A : Roster) (x : Eff Nat) (e : Ev) : Prop :=
  let f := (T.rowOf x).file
  ∀ k ∈ A.pairs, ¬ lost k → ∀ j m i, BacksAt H S G f x e k j m i → ∃ R ∈ runs, f.reads R.key = f.reads k ∧
    R.gives T H = if f = .Eo then (true, x.s H m) else (false, (e.a m).msg H (x.tx H))
/-- N1 and the checks of RingOnly.Ring under the row of br -/
abbrev RingB (Y : WForm) : Prop := T.Lists Y.eff.br ∧ RingOnly.Ring (T.parOf Y.eff) H 0 Y
abbrev Files (x : Eff Nat) (e : Ev) : Prop := Pass (T.parOf x) H S G (T.rowOf x).file (T.rowOf x).lam x e
def evCalls (x : Eff Nat) (e : Ev) : List Call := e.calls H (T.rowOf x).file (T.rowOf x).lam x
def AuthorityBacks (Y : WForm) (e : Ev) (runs : List Press) (lost : Nat × Nat → Prop) (A : Roster) (β : Nat) (N : Full Nat)
    (f f' j : Nat) : Prop :=
  RingB T H Y → Files T H S G Y.eff e → (∀ R ∈ runs, R.Ok T H) → NoForg T H S G runs lost A Y.eff e → j < Y.eff.c →
  ((N.Of H (A.avk H) β ∧ ∃ N' ∈ (Y.v j).ins, N'.pk H = N.pk H ∨ N'.cm H = N.cm H ∨ N'.nf H f' = N.nf H f) ∨
    ∃ R ∈ runs, R.avk = A.avk H ∧ ∃ c ∈ R.cells, (R.opening (T.parOf R.eff) H c).desc H = Y.eff.a j) →
  A.Has (max 1 A.thr) fun _ k => lost k ∨ ∃ R ∈ runs, (T.rowOf Y.eff).file.reads R.key = (T.rowOf Y.eff).file.reads k ∧
    R.eff = Y.eff ∧ R.avk = A.avk H
/-- the display is true and whole, all runs on tx have one avk, and N7 keeps Y in its row -/
def AuthorityDisplay (Y : WForm) (R R' : Press) : Prop := RingB T H Y → R.Ok T H → R.eff.tx H = Y.eff.tx H →
  (Truth H R.toRun Y ∧ Obeys (T.parOf Y.eff) H R.toRun Y ∧ R.lo = 0 ∧ R.hi = Y.eff.c) ∧
  (R'.Ok T H → R'.eff.tx H = Y.eff.tx H → R'.avk = R.avk) ∧
  ∀ h, N7 T h Y.toForm → T.row h = T.rowOf R.eff ∧ (R.eff.ex ≠ 0 → h ≤ R.eff.ex)
def AuthorityTxEq (X Y : WForm) : Prop := RingB T H X → RingB T H Y → X.eff.tx H = Y.eff.tx H →
  X.eff = Y.eff ∧ X.acts = Y.acts ∧ X.ins = Y.ins ∧ X.outs H = Y.outs H ∧
  (∀ (i : Nat) a, X.acts[i]? = some a → ¬ a.isSpend → X.pairs[i]? = Y.pairs[i]?) ∧
  (X.last.κs = Y.last.κs ∧ X.last.w = Y.last.w ∧ X.last.cap = Y.last.cap) ∧ ∀ j < X.eff.c, (X.v j).eb = (Y.v j).eb
def AuthorityRoster (Y : WForm) (R : Press) (A : Roster) (β : Nat) (N : Full Nat) : Prop := RingB T H Y → R.Ok T H →
  R.eff.tx H = Y.eff.tx H → N ∈ Y.ins → N.Of H (A.avk H) β → R.vr = A.vr ∧ R.thr = A.thr

/-! Accounts. kid gives the children of a seed, prf is the PRF under s2; kind 0 is single, 1 shared. -/
def pairOf (seed kind lab : Nat) : Nat × Nat := (S.pub (sigKey H (H .acc [H .kid [seed, 1], kind, lab])),
  H .tk [H .prf [H .kid [seed, 2], kind, lab]])
structure Shared extends Roster where (lab lz : Nat) (parts : List Nat)
/-- the device enrols A at place π -/
def Enrols (seed : Nat) (A : Shared) (π : Nat) : Prop := A.vr = H .vr (A.lab :: A.lz :: A.parts) ∧
  2 ≤ A.thr ∧ A.thr ≤ A.pairs.length ∧ A.pairs.length ≤ 16 ∧ (∀ r ∈ T.rows, A.thr ≤ r.tmax) ∧
  (A.pairs.map (·.1)).Nodup ∧ (A.pairs.map (·.2)).Nodup ∧ A.pairs[π]? = some (pairOf H S seed 1 A.lab) ∧
  A.parts[π]? = some (H .acc (H .kid [seed, 1] :: 2 :: A.lab :: A.lz :: A.thr :: A.leaves H))
def Shared.calls (A : Shared) : List Call := (.vr, A.lab :: A.lz :: A.parts) :: A.toRoster.calls H
/-- good: pairs of uncorrupted devices; cutR, cutA: pairs whose r, ask was stripped -/
structure World where (good cutR cutA : List (Nat × Nat))
def World.Lost (w : World) (f : File) (k : Nat × Nat) : Prop := k ∉ w.good ∨ k ∈ if f = .Eo then w.cutA else w.cutR
def Roster.Safe (A : Roster) (lost : Nat × Nat → Prop) : Prop := ¬ A.Has (max 1 A.thr) fun _ k => lost k
end PrunedLedger.M
