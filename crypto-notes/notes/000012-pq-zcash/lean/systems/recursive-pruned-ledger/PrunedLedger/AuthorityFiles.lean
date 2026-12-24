import PrunedLedger.RecursiveDesign
/-! Rosters and the four modes of counting signers (the type `File`): Q (quorum in one cell), Sp (spread over cells),
Cy (a tally across steps) and Eo (either order; here with tokens for each cell, and in LinkedFileTokens.lean with one linked token). -/
namespace PrunedLedger.M
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 400000
/-- tokens: sign η ask label; ver ot label token -/
structure Tokens where (sign : Nat → Nat → Nat → Nat) (ver : Nat → Nat → Nat → Bool)
variable (P : Params) (H : Hash Nat) (S : Scheme Nat) (G : Tokens)
structure Pol where (thr root hv : Nat) deriving DecidableEq, Inhabited
def Pol.avk (p : Pol) : Nat := H .pol [p.thr, p.root, p.hv]
structure Roster where (thr : Nat) (pairs : List (Nat × Nat)) (vr : Nat) deriving DecidableEq
def Roster.leaves (R : Roster) : List Nat := R.pairs.map fun x => H .lf [x.1, x.2]
def Roster.pol (R : Roster) : Pol := ⟨R.thr, tree (H .mem) 4 (R.leaves H), H .hv [R.vr]⟩
def Roster.avk (R : Roster) : Nat := (R.pol H).avk H
/-- a slot: a signing key vk and a token key tk, with their path in the roster. The modes Q, Sp and Cy read the signature sig, and Eo reads the blind η. -/
structure Slot where (vk tk : Nat) (π : Path) (sig η : Nat) deriving DecidableEq
def Slot.place (s : Slot) : Nat := spell s.π
abbrev Slot.Seated (s : Slot) (root : Nat) : Prop := s.π.length = 4 ∧ climb (H .mem) (H .lf [s.vk, s.tk]) s.π = root
abbrev Slot.Signed (s : Slot) (root m : Nat) : Prop := s.Seated H root ∧ S.ver s.vk m s.sig = true
def Slot.ot (s : Slot) : Nat := H .ot [s.η, s.tk]
abbrev Rise (l : List Slot) : Prop := l.Pairwise fun a b => a.place < b.place
/-- the evidence of one cell; primed fields open A_{j-1} -/
structure Au where
  (pol : Pol) (γ rest : Nat) (β : List Nat) (lo hi : Nat) (slots : List Slot)
  (z bd ζ z' bd' ζ' β' : Nat) (aks' : List Nat) (rest' : Nat) deriving DecidableEq, Inhabited
namespace Au
variable (a : Au) (lam A Ap j tx : Nat)
def avk : Nat := a.pol.avk H
def msg : Nat := PrunedLedger.msg H tx a.lo a.hi
abbrev S1 : Prop := a.β.length = P.C ∧ A = H .cell [H .rk (rkArgs H a.γ (a.avk H) a.β), a.rest]
abbrev SRange : Prop := a.S1 P H A ∧ a.lo ≤ j ∧ j < a.hi
def rk' (γ' : Nat) : List Nat := γ' :: H .ak [a.avk H, a.β'] :: a.aks'
abbrev Prev (γ' : Nat) : Prop := Ap = H .cell [H .rk (a.rk' H γ'), a.rest']
def Γ (z j bd : Nat) : Nat := H .rng [H .spr [z, j, bd, lam], a.lo, a.hi]
def pred : Nat := if j = 0 then a.hi - 1 else j - 1
/-- the slots numbered below thr -/
def live : List Slot := a.slots.take (a.pol.thr - lam * j)
/-- the cell conditions -/
abbrev W : Prop := (a.γ = a.Γ H lam a.z j a.bd ∧ a.Prev H Ap (a.Γ H lam a.z' (a.pred j) a.bd')) ∧
  a.pol.thr ≤ lam * a.hi ∧ Rise (a.live lam j) ∧ (0 < j → ∀ s ∈ (a.live lam j).head?, a.bd' < s.place) ∧
  (lam * j + lam < a.pol.thr → ∀ s ∈ (a.live lam j).getLast?, s.place ≤ a.bd)
abbrev AllSign : Prop := ∀ s ∈ a.slots, s.Signed H S a.pol.root (a.msg H tx)
abbrev Narrow : Prop := a.pol.thr ≤ lam ∧ Rise (a.slots.take a.pol.thr)
abbrev Q : Prop := a.SRange P H A j ∧ a.slots.length = lam ∧ a.AllSign H S tx ∧ a.Narrow lam
abbrev Sp : Prop := a.SRange P H A j ∧ a.slots.length = lam ∧ a.AllSign H S tx ∧
  (a.Narrow lam ∨ lam < a.pol.thr ∧ a.W H lam Ap j)
/-- the property of 𝗌 under Cy -/
abbrev Cy : Prop := a.SRange P H A j ∧ 1 ≤ a.pol.thr ∧ a.slots.length = a.pol.thr ∧ a.AllSign H S tx ∧
  (a.slots.map (·.place)).Nodup
/-- a link on (𝗀_j, cc) -/
abbrev Link (cc : Nat) : Prop := a.S1 P H A ∧ a.γ = H .rng [a.ζ, a.lo, a.hi] ∧ j < a.hi ∧ a.slots.length = lam ∧
  cc = H .cc (a.slots.map (·.ot H)) ∧
  (j = a.lo ∧ (∀ s ∈ a.slots.take (max 1 a.pol.thr), s.Seated H a.pol.root) ∧ Rise (a.slots.take (max 1 a.pol.thr)) ∨
    a.lo < j ∧ a.Prev H Ap (H .rng [a.ζ', a.lo, a.hi])) ∧
  (lam < a.pol.thr → a.W H lam Ap j ∧ ∀ s ∈ a.live lam j, s.Seated H a.pol.root)
end Au
/-- the word ok -/
def okW (need : Nat) (set : List Nat) (m avk : Nat) : Nat := H .ok (need :: m :: avk :: set)
/-- the rule of Cy: slots take (need, set) to (need', set') -/
def Adds (root m : Nat) : List Slot → Nat → List Nat → Nat → List Nat → Prop
  | [], n, t, n', t' => n' = n ∧ t' = t
  | s :: l, n, t, n', t' => s.Signed H S root m ∧ s.place ∉ t ∧ 1 ≤ n ∧ Adds root m l (n - 1) (s.place :: t) n' t'
def sItem (A tx j Ap : Nat) : Nat := H .is [A, tx, j, Ap]
def gItem (A j Ap : Nat) : Nat := H .g [A, j, Ap]
def label (s cc rw i : Nat) : Nat := H .lb [s, cc, rw, i]
/-- the opening of cc, each ot with its token -/
structure Tok where (rw : Nat) (l : List (Nat × Nat)) deriving DecidableEq, Inhabited
/-- the property of H_dr(s, cc) -/
abbrev Tok.Ok (t : Tok) (s cc : Nat) : Prop := cc = H .cc (t.l.map (·.1)) ∧
  ∀ x ∈ t.l.zipIdx, G.ver x.1.1 (label H s cc t.rw x.2) x.1.2 = true
def _root_.PrunedLedger.Eff.prev (x : Eff Nat) (j : Nat) : Nat := x.a ((j + x.c - 1) % x.c)
def _root_.PrunedLedger.Eff.cc (x : Eff Nat) (j : Nat) : Nat := x.memo.getD (x.memo.length - x.c + j) 0
def _root_.PrunedLedger.Eff.s (x : Eff Nat) (j : Nat) : Nat := sItem H (x.a j) (x.tx H) j (x.prev j)
/-- the evidence of a form -/
structure Ev where (au : List Au) (tk : List Tok) deriving DecidableEq, Inhabited
def Ev.a (e : Ev) (j : Nat) : Au := e.au.getD j default
def Ev.t (e : Ev) (j : Nat) : Tok := e.tk.getD j default
variable (f : File) (lam : Nat) (x : Eff Nat) (e : Ev)
def CellOk (j : Nat) : Prop := match f with
  | .Q => (e.a j).Q P H S lam (x.a j) j (x.tx H)
  | .Sp => (e.a j).Sp P H S lam (x.a j) (x.prev j) j (x.tx H)
  | .Cy => (e.a j).Cy P H S (x.a j) j (x.tx H)
  | .Eo => x.c ≤ x.memo.length ∧ (e.a j).Link P H lam (x.a j) (x.prev j) j (x.cc j) ∧ (e.t j).Ok H G (x.s H j) (x.cc j)
instance (j) : Decidable (CellOk P H S G f lam x e j) := by cases f <;> unfold CellOk <;> infer_instance
/-- all cells pass one file with one lam -/
abbrev Pass : Prop := ∀ j < x.c, CellOk P H S G f lam x e j
/-- the pair k backs cell j through slot i of cell m -/
def BacksAt (k : Nat × Nat) (j m i : Nat) : Prop := m < x.c ∧ ∃ s ∈ (e.a m).slots[i]?, (s.vk, s.tk) = k ∧
  (e.a m).pol = (e.a j).pol ∧ (e.a m).lo = (e.a j).lo ∧ (e.a m).hi = (e.a j).hi ∧
  if f = .Eo then ∃ t ∈ (e.t m).l[i]?, G.ver (s.ot H) (label H (x.s H m) (x.cc m) (e.t m).rw i) t.2 = true
  else S.ver s.vk ((e.a m).msg H (x.tx H)) s.sig = true
/-- at least n distinct places of R have property p of their pair -/
def Roster.Has (R : Roster) (n : Nat) (p : Nat → Nat × Nat → Prop) : Prop :=
  ∃ l : List Nat, l.Nodup ∧ n ≤ l.length ∧ ∀ π ∈ l, ∃ k ∈ R.pairs[π]?, p π k

/-! Lists of calls -/
def Pol.calls (p : Pol) : List Call := [(.pol, [p.thr, p.root, p.hv])]
def Roster.calls (R : Roster) : List Call := (R.pol H).calls ++ (.hv, [R.vr]) ::
  R.pairs.map (fun x => (.lf, [x.1, x.2])) ++ treeCalls H .mem 4 (R.leaves H)
def Slot.calls (s : Slot) : List Call := (.lf, [s.vk, s.tk]) :: climbCalls H .mem (H .lf [s.vk, s.tk]) s.π
def Au.calls1 (a : Au) : List Call := a.pol.calls ++ rkCalls H a.γ (a.avk H) a.β ++
  [(.cell, [H .rk (rkArgs H a.γ (a.avk H) a.β), a.rest])]
def Au.callsP (a : Au) (ζ' : Nat) : List Call := let γ' := H .rng [ζ', a.lo, a.hi]
  [(.rng, [ζ', a.lo, a.hi]), (.ak, [a.avk H, a.β']), (.rk, a.rk' H γ'), (.cell, [H .rk (a.rk' H γ'), a.rest'])]
def Au.callsW (a : Au) (lam j : Nat) : List Call := if lam < a.pol.thr then
  [(.spr, [a.z, j, a.bd, lam]), (.rng, [H .spr [a.z, j, a.bd, lam], a.lo, a.hi]), (.spr, [a.z', a.pred j, a.bd', lam])] ++
    a.callsP H (H .spr [a.z', a.pred j, a.bd', lam]) else []
def Au.callsL (a : Au) (j : Nat) : List Call := (.rng, [a.ζ, a.lo, a.hi]) :: (.cc, a.slots.map (·.ot H)) ::
  a.slots.map (fun s => (.ot, [s.η, s.tk])) ++ if a.lo < j then a.callsP H a.ζ' else []
def Tok.calls (t : Tok) (s cc : Nat) : List Call :=
  (.cc, t.l.map (·.1)) :: (List.range t.l.length).map fun i => (.lb, [s, cc, t.rw, i])
def Ev.calls : List Call := (.tx, x.args) :: (List.range x.c).flatMap fun j =>
  (e.a j).calls1 H ++ (e.a j).slots.flatMap (·.calls H) ++
  (if f = .Sp ∨ f = .Eo then (e.a j).callsW H lam j else []) ++
  if f = .Eo then (.is, [x.a j, x.tx H, j, x.prev j]) :: (e.a j).callsL H j ++ (e.t j).calls (x.s H j) (x.cc j)
  else [(.msg, [x.tx H, (e.a j).lo, (e.a j).hi])]
end PrunedLedger.M
