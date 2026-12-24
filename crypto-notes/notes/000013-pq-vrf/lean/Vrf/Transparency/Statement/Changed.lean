import Vrf.Transparency.Statement.Known
/-! # The carry check with both changes: updates left out, and any test on the rows (proofs.md, section 3)

Entries, trees, the anchor check and the breaks are those of Theorem 3. Three things are new. The server may leave updates out of
the carry check. A carried anchor may hold a public mark, which makes it a record. And a row is checked by any relation between
the challenge, the row's links and its unmasked share. -/
noncomputable section
namespace Vrf.Transparency.Anchored.Changed
open Classical Common Vrf.Nizk Vrf.Core Alternating

/-- What a row checks under a challenge: a relation between its one or two links and its share without the masks. -/
abbrev Test (Ch F Sh : Type) := Ch → List (Link F) → Sh → Prop
/-- What is proved. Only the carry check is new. -/
inductive Says (S F Sh Ch : Type) [Field F]
  | direct (p : Pub S F) (l : List (F × F)) | anchors (p : Pub S F) (l : List (AnchorRow F))
  | carry (p p' : Pub S F) (γ : Ch) (l : List (CarryRow F Sh))
/-- How to read the public mark from an entry's commitment field, which the digest hashes, and which labels are left out from the
rest of what the challenge hashes. -/
structure Rule (F C A : Type) where (mark : C → Bool) (out : A → F → Bool)

variable {X Key S F Sh Ch C Sd A P : Type} [Field F] [AddCommGroup Sh] {n : ℕ}
namespace Test
variable (t : Test Ch F Sh)
/-- Some link occurs an odd number of times, and yet the rows accept shares that sum to zero. -/
def Fooled (rows : List (List (Link F))) (γ : Ch) : Prop :=
  (∃ z, Odd (rows.flatten.count z)) ∧ ∃ s, List.Forall₂ (t γ) rows s ∧ s.sum = 0
/-- On any rows with at most `n` links, fixed before the challenge, that has a chance of at most `ε`. -/
def Sound [Fintype Ch] [Nonempty Ch] (n : ℕ) (ε : ℝ) : Prop :=
  ∀ rows : List (List (Link F)), rows.flatten.length ≤ n → mass (unif Ch) {γ | t.Fooled rows γ} ≤ ε
/-- The share is the sum of `G` on the row's links, for any function `G` of the challenge. -/
def ofSum (G : Ch → Link F → Sh) : Test Ch F Sh := fun γ l s => s = (l.map (G γ)).sum
end Test
/-- The statement without its carry rows, as the audit of Theorem 3 reads it. -/
def Says.plain : Says S F Sh Ch → Anchored.Says S F Sh
  | .direct p l => .direct p l | .anchors p l => .anchors p l | .carry p p' _ _ => .carry p p' 0 []
variable (c : Cipher Key F Sh) (t : Test Ch F Sh) (H : Hash X S F C Sd) (ρ : Rule F C A)
def links (k : Key) (a : CarryRow F Sh) : List (Link F) := (if a.gives then [c.given k a] else []) ++ if a.takes then [c.taken k a] else []
def carryOk (γ : Ch) (k k' : Key) (a : CarryRow F Sh) : Prop :=
  c.E (c.r k (a.h 0)) (a.h 1) = a.t ∧ t γ (links c k a) (a.share + c.short (c.E k' a.m₀ + c.E k' a.m₁))
def rel (s : Says S F Sh Ch) (w : Key × Key) : Prop :=
  c.rel s.plain w ∧ ∀ p p' γ l, s = .carry p p' γ l → ∀ a ∈ l, carryOk c t γ w.1 w.2 a

/-! ## The audit -/
/-- A marked anchor, and a record: a registration, an update or a marked anchor. -/
abbrev Rule.Marked (a : Entry F C) : Prop := a.kind = .carried ∧ ρ.mark a.com
abbrev Rule.Record (a : Entry F C) : Prop := a.kind ≠ .carried ∨ ρ.mark a.com
/-- The entries left in: all anchors, and the updates at the other labels. -/
def Rule.kept (l : List (F × Entry F C)) (rest : A) : List (F × Entry F C) := l.filter fun a => a.2.kind ≠ .update ∨ ¬ ρ.out rest a.1
/-- The old generation as the carry check into `g'` reads it. -/
def Rule.left (g g' : Gen S F Sh C A) : Gen S F Sh C A := { g with entries := ρ.kept g.entries g'.rest }
def carryRow (g g' : Gen S F Sh C A) (s : Sd) (old : Bool) (i : ℕ) (a : F × Entry F C) : CarryRow F Sh :=
  { H.carryRow (ρ.left g g') g' s old i a with record := ρ.Record a.2 }
/-- The carry check. Closing labels are distinct from one another and from the updates left in. A new anchor is marked exactly if
its closing label is not vacant in the whole old tree. -/
structure Carried (shown : List (Says S F Sh Ch)) (g g' : Gen S F Sh C A) (γ : Ch × Sd) : Prop where
  count : g'.carried.length = g.anchors.length
  distinct : (g'.carried.map fun a => g'.closing a.1).Nodup
  apart : ∀ a ∈ g'.carried, ∀ b ∈ (ρ.left g g').entries, b.2.kind = .update → g'.closing a.1 ≠ b.1
  marks : ∀ a ∈ g'.carried, ρ.Marked a.2 ↔ g'.closing a.1 ∈ g.entries.map (·.1)
  sum : ∑ i ∈ Finset.range ((ρ.left g g').entries.length + g'.carried.length), g'.share i = 0
  old : ∀ a ∈ (ρ.left g g').entries.zipIdx,
    ∃ l, .carry (H.pub g.pk) (H.pub g'.pk) γ.1 l ∈ shown ∧ carryRow H ρ g g' γ.2 true a.2 a.1 ∈ l
  new : ∀ a ∈ g'.carried.zipIdx (ρ.left g g').entries.length,
    ∃ l, .carry (H.pub g'.pk) (H.pub g'.pk) γ.1 l ∈ shown ∧ carryRow H ρ g g' γ.2 false a.2 a.1 ∈ l
/-- The audits of generations `0` to `n` pass up to epoch `e`. -/
structure Passes (shown : List (Says S F Sh Ch)) (g : Fin (n + 1) → Gen S F Sh C A) (γ : Fin n → Ch × Sd) (e : ℕ) : Prop where
  first : (g 0).carried = []
  last : H.Audited (shown.map (·.plain)) (g (.last n)) (e + 1)
  closed : ∀ j : Fin n, (g j.castSucc).start < (g j.succ).start ∧ H.Audited (shown.map (·.plain)) (g j.castSucc) (g j.succ).start ∧
    Carried H ρ shown (g j.castSucc) (g j.succ) (γ j)

/-! ## Lookups, as in Theorem 3 with marked anchors among the records -/
def follow (x : X) (p : Pk S F) : F → F → List (Opening Key C) → List (Placed S F C × Key) × F
  | y, _, [] => ([], y)
  | y, d, o :: l =>
    let a := rebuild c H x p y d o
    let r := follow x p (c.E o.r (H.points p y 4)) (if ρ.Record a.2.2 then H.digest a else d) l
    ((a, o.r) :: r.1, r.2)
def Back (part : Bool) (x : X) : F → List (Pk S F × F × F × Opening Key C) → Prop
  | _, [] => part
  | d, a :: l => let b := rebuild c H x a.1 a.2.1 a.2.2.1 a.2.2.2
    H.digest b = d ∧ ρ.Record b.2.2 ∧ if b.2.2.kind = .registered then l = [] else Back part x a.2.2.1 l
def rebuilt (x : X) (p : Pk S F) : Answer Key S F C → List (Placed S F C × Key)
  | .absent _ => []
  | .present y d chain past =>
    (past.reverse.map fun a => (rebuild c H x a.1 a.2.1 a.2.2.1 a.2.2.2, a.2.2.2.r)) ++ (follow c H ρ x p y d chain).1
def history (x : X) (p : Pk S F) (a : Answer Key S F C) : List (Placed S F C) :=
  ((rebuilt c H ρ x p a).map (·.1)).filter (ρ.Record ·.2.2)
def Reads (part : Bool) (shown : List (Says S F Sh Ch)) (p : Pk S F) (look : F → Option F → Prop) (x : X) (a : Answer Key S F C) : Prop :=
  ((history c H ρ x p a).map (·.2.2.epoch)).Pairwise (· < ·) ∧ match a with
  | .absent y => (∃ l, .direct (H.pub p) l ∈ shown ∧ (H.name x, y) ∈ l) ∧ look y none
  | .present y d chain past => history c H ρ x p a ≠ [] ∧ ∃ o l, chain = o :: l ∧ o.kind ≠ .update ∧ (∀ o' ∈ l, o'.kind = .update) ∧
      (if o.kind = .carried then Back c H ρ part x d past else past = []) ∧
      (∀ b ∈ (follow c H ρ x p y d chain).1, look b.1.2.1 (some (H.digest b.1))) ∧ look (follow c H ρ x p y d chain).2 none
def Accepts (part : Bool) (shown : List (Says S F Sh Ch)) (g : Gen S F Sh C A) (e : ℕ) (x : X) (a : Answer Key S F C) : Prop :=
  g.start ≤ e ∧ Reads c H ρ part shown g.pk (fun y v => (g.at e y).map (fun a => H.digest (g.pk, y, a)) = v) x a
end Vrf.Transparency.Anchored.Changed
