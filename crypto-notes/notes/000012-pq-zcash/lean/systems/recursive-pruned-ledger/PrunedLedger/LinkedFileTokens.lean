import PrunedLedger.DeviceClaims
/-! The Eo file with one ot a form: tokens on s_0, all cells on the range (0, c). -/
namespace PrunedLedger.M.LinkedMode
set_option synthInstance.maxSize 8000
variable (P : Params) (H : Hash Nat) (G : Tokens)
def cc (ot s c cid : Nat) : Nat := H .cc [ot, s, c, cid]
/-- a link: data and slots (sig holds the token), the opening of cc, the number of the linked slot -/
structure Lk where (a : Au) (ot s c : Nat) (li : Nat) deriving DecidableEq, Inhabited
abbrev Lk.Ok (k : Lk) (cid A w : Nat) : Prop := w = cc H k.ot k.s k.c cid ∧ k.a.S1 P H A ∧ k.a.γ = H .rng [k.a.ζ, 0, k.c] ∧
  k.a.slots.length = max 1 k.a.pol.thr ∧ (k.a.slots.map (·.place)).Nodup ∧ ∀ x ∈ k.a.slots.zipIdx, x.1.Seated H k.a.pol.root ∧
    if x.2 = k.li then x.1.ot H = k.ot else G.ver (x.1.ot H) k.s x.1.sig = true
def Lk.calls (k : Lk) (cid : Nat) : List Call := (.cc, [k.ot, k.s, k.c, cid]) :: (.rng, [k.a.ζ, 0, k.c]) :: k.a.calls1 H ++
  k.a.slots.flatMap fun s => (.ot, [s.η, s.tk]) :: s.calls H
/-- the stamp's ot, the links, the token of H_dr -/
structure Ev where (ot : Nat) (lk : List Lk) (tok : Nat)
def Ev.k (e : Ev) (j : Nat) : Lk := e.lk.getD j default
variable (cid : Nat) (x : Eff Nat) (e : Ev)
abbrev Pass : Prop := G.ver e.ot (x.s H 0) e.tok = true ∧ ∀ j < x.c, (e.k j).Ok P H G cid (x.a j) (cc H e.ot (x.s H 0) x.c cid)
def sCalls : List Call := [(.tx, x.args), (.is, [x.a 0, x.tx H, 0, x.prev 0])]
def Ev.calls : List Call := (.cc, [e.ot, x.s H 0, x.c, cid]) :: sCalls H x ++ (List.range x.c).flatMap fun j => (e.k j).calls H cid
/-- the witnesses hold η and a token on s_0 under the token key of the pair k -/
def Backs (j : Nat) (k : Nat × Nat) : Prop :=
  ∃ s ∈ (e.k j).a.slots, (s.vk, s.tk) = k ∧ ∃ t ∈ [s.sig, e.tok], G.ver (s.ot H) (x.s H 0) t = true
variable (T : Table)
def AuthorityBacks (Y : WForm) (runs : List Press) (lost : Nat × Nat → Prop) (A : Roster) (β : Nat) (N : Full Nat) (f f' j : Nat) : Prop :=
  RingB T H Y → Pass (T.parOf Y.eff) H G cid Y.eff e → (∀ R ∈ runs, R.Ok T H) →
  (∀ k ∈ A.pairs, ¬ lost k → Backs H G Y.eff e j k → ∃ R ∈ runs, R.key.2 = k.2 ∧ R.eff.s H R.m = Y.eff.s H 0) → j < Y.eff.c →
  ((N.Of H (A.avk H) β ∧ ∃ N' ∈ (Y.v j).ins, N'.pk H = N.pk H ∨ N'.cm H = N.cm H ∨ N'.nf H f' = N.nf H f) ∨
    ∃ R ∈ runs, R.avk = A.avk H ∧ ∃ c ∈ R.cells, (R.opening (T.parOf R.eff) H c).desc H = Y.eff.a j) →
  A.Has (max 1 A.thr) fun _ k => lost k ∨ ∃ R ∈ runs, R.key.2 = k.2 ∧ R.eff = Y.eff ∧ R.avk = A.avk H
end PrunedLedger.M.LinkedMode
