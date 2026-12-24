import Vrf.Transparency.Statement.Rotatable
/-! # The anchored directory: entries, audits and lookups (README.md, section 4)

Labels, hashed names and digests lie in one field `F` of characteristic 2. The hashes of names, keys, points and records are
any fixed functions, and a failure of one shows as a `Break` that a named program prints. A tree is read at its labels. -/
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Alternating

/-- The keyed permutation, its first bits as a key, the permutation `P` under `G`, and the first bits that make a share. -/
structure Cipher (Key F Sh : Type) [Field F] [AddCommGroup Sh] where
  (E : Key → Equiv.Perm F) (cut : F → Key) (P : F → F) (short : F →+ Sh)
/-- A label, a hashed name and a digest. -/
abbrev Link (F : Type) := F × F × F
/-- A row of the anchor check, and a row of the carry check, as in circuits.py. -/
structure AnchorRow (F : Type) where (y t c h₀ h₁ h₂ : F)
structure CarryRow (F Sh : Type) where
  (label t c e D : F) (h : Fin 5 → F) (m₀ m₁ : F) (share : Sh) (gives takes record : Bool)
/-- What is proved. A carry check names the key of its rows' entries and the new key. -/
inductive Says (S F Sh : Type) [Field F]
  | direct (p : Pub S F) (l : List (F × F)) | anchors (p : Pub S F) (l : List (AnchorRow F))
  | carry (p p' : Pub S F) (γ : Fin 4 → F) (l : List (CarryRow F Sh))

variable {X Key S F Sh C Sd : Type} [Field F] [AddCommGroup Sh]
namespace Cipher
variable (c : Cipher Key F Sh)
def G (γ : Fin 4 → F) (l : Link F) : Sh := c.short (c.P (γ 0 * l.1 + γ 1 * l.2.1 + γ 2 * l.2.2 + γ 3))
def opens (p : Pub S F) (k : Key) : Prop := c.E k p.h = p.c
/-- The key of the entry whose first point is `h₀`. -/
def r (k : Key) (h₀ : F) : Key := c.cut (c.E k h₀)
def anchorOk (p : Pub S F) (k : Key) (a : AnchorRow F) : Prop :=
  c.E (c.r k a.h₀) a.h₁ = a.t ∧ c.E k (p.α * (a.c + c.E (c.r k a.h₀) a.h₂) + p.β) = a.y
/-- The links that a row gives and takes under the key `k`. -/
def given (k : Key) (a : CarryRow F Sh) : Link F :=
  let r := c.r k (a.h 0); (c.E r (a.h 4), a.c + c.E r (a.h 2), if a.record then a.D else a.e + c.E r (a.h 3))
def taken (k : Key) (a : CarryRow F Sh) : Link F :=
  let r := c.r k (a.h 0); (a.label, a.c + c.E r (a.h 2), a.e + c.E r (a.h 3))
def carryOk (γ : Fin 4 → F) (k k' : Key) (a : CarryRow F Sh) : Prop := c.E (c.r k (a.h 0)) (a.h 1) = a.t ∧
  a.share = (if a.gives then c.G γ (c.given k a) else 0) + (if a.takes then c.G γ (c.taken k a) else 0) +
    c.short (c.E k' a.m₀ + c.E k' a.m₁)
def rel : Says S F Sh → Key × Key → Prop
  | .direct p l, w => c.opens p w.1 ∧ w.2 = w.1 ∧ ∀ a ∈ l, label c.E ⟨p.odd, w.1, p.α, p.β⟩ a.1 = a.2
  | .anchors p l, w => c.opens p w.1 ∧ w.2 = w.1 ∧ ∀ a ∈ l, c.anchorOk p w.1 a
  | .carry p p' γ l, w => c.opens p w.1 ∧ c.opens p' w.2 ∧ ∀ a ∈ l, c.carryOk γ w.1 w.2 a
/-- The assumption on sums, for sets of at most `n` links. -/
def Sums [Fintype F] (n : ℕ) (ε : ℝ) : Prop := ∀ T : Finset (Link F), T.Nonempty → T.card ≤ n →
  mass (unif (Fin 4 → F)) {γ | ∑ l ∈ T, c.G γ l = 0} ≤ ε
/-- At most `m` keys open any public key. -/
def Few (m : ℕ) : Prop := ∀ h y, {k | c.E k h = y}.encard ≤ m
end Cipher

/-! ## Entries and the audit -/
structure Pk (S F : Type) where (odd : Bool) (seed : S) (c : F)
inductive Kind | carried | registered | update deriving DecidableEq
structure Entry (F C : Type) where (t c e : F) (kind : Kind) (com : C) (epoch : ℕ)
/-- An entry with its generation's public key and its label. -/
abbrev Placed (S F C : Type) := Pk S F × F × Entry F C
structure Hash (X S F C Sd : Type) [Field F] where
  (name : X → F) (seed : Bool × S → F) (mask : Pk S F → Fˣ × F) (points : Pk S F → F → Fin 5 → F)
  (digest : Placed S F C → F) (pad : Sd → ℕ → F)
/-- What auditors hold of a generation: its key, first epoch and entries, and for the rotation into it the closing label of
each carried anchor, the shares, and the rest of what the challenge hashes (the proofs of knowledge of the keys). -/
structure Gen (S F Sh C A : Type) where
  (pk : Pk S F) (start : ℕ) (entries : List (F × Entry F C)) (closing : F → F) (share : ℕ → Sh) (rest : A)
/-- What the challenge of a rotation hashes: both keys, the old entries, the new anchors with their closing labels, the rest. -/
abbrev Closing (S F C A : Type) := Pk S F × Pk S F × List (F × Entry F C) × List (F × Entry F C × F) × A
variable {A : Type}
def Gen.carried (g : Gen S F Sh C A) : List (F × Entry F C) := g.entries.filter (·.2.kind = .carried)
def Gen.anchors (g : Gen S F Sh C A) : List (F × Entry F C) := g.entries.filter (·.2.kind ≠ .update)
def closing (g g' : Gen S F Sh C A) : Closing S F C A :=
  (g.pk, g'.pk, g.entries, g'.carried.map fun a => (a.1, a.2, g'.closing a.1), g'.rest)
/-- The tree at epoch `e`. Trees only grow, and each entry carries its true epoch. -/
def Gen.at (g : Gen S F Sh C A) (e : ℕ) (y : F) : Option (Entry F C) :=
  (g.entries.find? fun a => a.1 = y ∧ a.2.epoch ≤ e).map (·.2)
namespace Hash
variable (H : Hash X S F C Sd)
def pub (p : Pk S F) : Pub S F := ⟨p.odd, p.seed, p.c, H.seed (p.odd, p.seed), (H.mask p).1, (H.mask p).2⟩
def anchorRow (p : Pk S F) (a : F × Entry F C) : AnchorRow F :=
  ⟨a.1, a.2.t, a.2.c, H.points p a.1 0, H.points p a.1 1, H.points p a.1 2⟩
/-- The row of entry number `i` in the cycle of the old entries and the new anchors. -/
def carryRow (g g' : Gen S F Sh C A) (s : Sd) (old : Bool) (i : ℕ) (a : F × Entry F C) : CarryRow F Sh :=
  let p := if old then g.pk else g'.pk
  ⟨if old then a.1 else g'.closing a.1, a.2.t, a.2.c, a.2.e, H.digest (p, a), H.points p a.1, H.pad s i,
    H.pad s ((i + 1) % (g.entries.length + g'.carried.length)), g'.share i, old, !old || a.2.kind = .update,
    a.2.kind ≠ .carried⟩
/-- The checks on one generation, which ends before epoch `stop`. `shown` lists the statements whose proofs were accepted, and
the rows may be cut into shards in any way. -/
structure Audited (shown : List (Says S F Sh)) (g : Gen S F Sh C A) (stop : ℕ) : Prop where
  even : g.pk.odd = false
  distinct : (g.entries.map (·.1)).Nodup
  epochs : ∀ a ∈ g.entries, g.start ≤ a.2.epoch ∧ a.2.epoch < stop
  atStart : ∀ a ∈ g.carried, a.2.epoch = g.start
  anchors : ∀ a ∈ g.anchors, ∃ l, .anchors (H.pub g.pk) l ∈ shown ∧ H.anchorRow g.pk a ∈ l
/-- The carry check, under the challenge `γ`. -/
structure Carried (shown : List (Says S F Sh)) (g g' : Gen S F Sh C A) (γ : (Fin 4 → F) × Sd) : Prop where
  count : g'.carried.length = g.anchors.length
  distinct : (g'.carried.map fun a => g'.closing a.1).Nodup
  vacant : ∀ a ∈ g'.carried, g'.closing a.1 ∉ g.entries.map (·.1)
  sum : ∑ i ∈ Finset.range (g.entries.length + g'.carried.length), g'.share i = 0
  old : ∀ a ∈ g.entries.zipIdx, ∃ l, .carry (H.pub g.pk) (H.pub g'.pk) γ.1 l ∈ shown ∧ H.carryRow g g' γ.2 true a.2 a.1 ∈ l
  new : ∀ a ∈ g'.carried.zipIdx g.entries.length,
    ∃ l, .carry (H.pub g'.pk) (H.pub g'.pk) γ.1 l ∈ shown ∧ H.carryRow g g' γ.2 false a.2 a.1 ∈ l
/-- The audits of generations `0` to `n` pass up to epoch `e`. -/
structure Passes {n : ℕ} (shown : List (Says S F Sh)) (g : Fin (n + 1) → Gen S F Sh C A) (γ : Fin n → (Fin 4 → F) × Sd)
    (e : ℕ) : Prop where
  first : (g 0).carried = []
  last : H.Audited shown (g (.last n)) (e + 1)
  closed : ∀ j : Fin n, (g j.castSucc).start < (g j.succ).start ∧ H.Audited shown (g j.castSucc) (g j.succ).start ∧
    H.Carried shown (g j.castSucc) (g j.succ) (γ j)
end Hash

/-! ## Lookups -/
/-- What the server sends for an entry: its key, kind, commitment and epoch. -/
structure Opening (Key C : Type) where (r : Key) (kind : Kind) (com : C) (epoch : ℕ)
/-- An absent name takes its label, which a direct proof shows. A present name takes the anchor's label and `d`, this
generation's entries, and the older records from the newest on, each with its public key, label and `d`. -/
inductive Answer (Key S F C : Type)
  | absent (y : F)
  | present (y d : F) (chain : List (Opening Key C)) (past : List (Pk S F × F × F × Opening Key C))
variable (c : Cipher Key F Sh) (H : Hash X S F C Sd)
/-- The entry that the client rebuilds for the name `x`. -/
def rebuild (x : X) (p : Pk S F) (y d : F) (o : Opening Key C) : Placed S F C :=
  (p, y, ⟨c.E o.r (H.points p y 1), H.name x + c.E o.r (H.points p y 2), d + c.E o.r (H.points p y 3), o.kind, o.com, o.epoch⟩)
/-- The entries of the chain from the label `y` on, each with its key, and the last pointer. -/
def follow (x : X) (p : Pk S F) : F → F → List (Opening Key C) → List (Placed S F C × Key) × F
  | y, _, [] => ([], y)
  | y, d, o :: l =>
    let a := rebuild c H x p y d o
    let r := follow x p (c.E o.r (H.points p y 4)) (if o.kind = .carried then d else H.digest a) l
    ((a, o.r) :: r.1, r.2)
/-- The older records lead from the digest `d` back to a registration. With `part` they may stop early, as for a client that
wants the current key alone. -/
def Back (part : Bool) (x : X) : F → List (Pk S F × F × F × Opening Key C) → Prop
  | _, [] => part
  | d, a :: l => H.digest (rebuild c H x a.1 a.2.1 a.2.2.1 a.2.2.2) = d ∧ a.2.2.2.kind ≠ .carried ∧
      if a.2.2.2.kind = .update then Back part x a.2.2.1 l else l = []
/-- All entries that the client rebuilds, the oldest first, each with its key. -/
def Answer.rebuilt (x : X) (p : Pk S F) : Answer Key S F C → List (Placed S F C × Key)
  | .absent _ => []
  | .present y d chain past =>
    (past.reverse.map fun a => (rebuild c H x a.1 a.2.1 a.2.2.1 a.2.2.2, a.2.2.2.r)) ++ (follow c H x p y d chain).1
/-- The history: the records among them. -/
def Answer.history (x : X) (p : Pk S F) (a : Answer Key S F C) : List (Placed S F C) :=
  ((a.rebuilt c H x p).map (·.1)).filter (·.2.2.kind ≠ .carried)
/-- The label at which a lookup starts. -/
def Answer.label : Answer Key S F C → F | .absent y | .present y .. => y
/-- The client's checks under the public key `p`. `look y v` says that the tree shows the leaf `v` at `y`, or none. A present
name shows at least one record. -/
def Reads (part : Bool) (shown : List (Says S F Sh)) (p : Pk S F) (look : F → Option F → Prop) (x : X) (a : Answer Key S F C) : Prop :=
  ((a.history c H x p).map (·.2.2.epoch)).Pairwise (· < ·) ∧ match a with
  | .absent y => (∃ l, .direct (H.pub p) l ∈ shown ∧ (H.name x, y) ∈ l) ∧ look y none
  | .present y d chain past => a.history c H x p ≠ [] ∧ ∃ o l, chain = o :: l ∧ o.kind ≠ .update ∧ (∀ o' ∈ l, o'.kind = .update) ∧
      (if o.kind = .carried then Back c H part x d past else past = []) ∧
      (∀ b ∈ (follow c H x p y d chain).1, look b.1.2.1 (some (H.digest b.1))) ∧ look (follow c H x p y d chain).2 none
/-- The client accepts at epoch `e` of the generation `g`. A leaf holds the digest of its entry. -/
def Accepts (part : Bool) (shown : List (Says S F Sh)) (g : Gen S F Sh C A) (e : ℕ) (x : X) (a : Answer Key S F C) : Prop :=
  g.start ≤ e ∧ Reads c H part shown g.pk (fun y v => (g.at e y).map (fun a => H.digest (g.pk, y, a)) = v) x a

/-! ## Breaks -/
/-- Two keys that agree at the hash of a seed or at the second point of a label, or two entries with one digest. -/
inductive Break (Key S F C : Type)
  | key (s : Bool × S) (k k' : Key) | seal (p : Pk S F) (y : F) (r r' : Key) | digest (a b : Placed S F C)
def Break.Holds : Break Key S F C → Prop
  | .key s k k' => k ≠ k' ∧ c.E k (H.seed s) = c.E k' (H.seed s)
  | .seal p y r r' => r ≠ r' ∧ c.E r (H.points p y 1) = c.E r' (H.points p y 1)
  | .digest a b => a ≠ b ∧ H.digest a = H.digest b
/-- The breaks to try, given keys `ks`, the audited generations and the entries `seen` that clients rebuilt: each pair of keys at
each public key, each client's key of an entry against another client's and against those that follow from `ks`, and each
client's entry against all entries. -/
def suspects {n : ℕ} (ks : List Key) (g : Fin (n + 1) → Gen S F Sh C A) (seen : List (Placed S F C × Key)) :
    List (Break Key S F C) :=
  ((List.finRange (n + 1)).flatMap fun j => (ks ×ˢ ks).map fun k => .key ((g j).pk.odd, (g j).pk.seed) k.1 k.2) ++
  (seen.flatMap fun a => (seen.map (·.2) ++ ks.map fun k => c.r k (H.points a.1.1 a.1.2.1 0)).map (.seal a.1.1 a.1.2.1 a.2)) ++
  seen.flatMap fun a => (seen.map (·.1) ++ (List.finRange (n + 1)).flatMap fun j =>
    (g j).entries.map ((g j).pk, ·)).map (.digest a.1)
end Vrf.Transparency.Anchored
