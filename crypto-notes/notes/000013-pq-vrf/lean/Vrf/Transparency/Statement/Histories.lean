import Vrf.Transparency.Statement.Anchored
import Vrf.Transparency.Statement.Finder
/-! # Histories only grow (Lemmas 3 and 4, Theorem 3) -/
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Alternating
variable {X Key S F Sh C Sd A : Type} [Field F] [AddCommGroup Sh] (c : Cipher Key F Sh) (H : Hash X S F C Sd)

/-- The link that an entry gives under its generation's key, and the link that it takes at the label `y`. -/
def gives (k : Key) (a : Placed S F C) : Link F :=
  c.given k ⟨0, a.2.2.t, a.2.2.c, a.2.2.e, H.digest a, H.points a.1 a.2.1, 0, 0, 0, true, true, a.2.2.kind ≠ .carried⟩
def takes (k : Key) (y : F) (a : Placed S F C) : Link F :=
  c.taken k ⟨y, a.2.2.t, a.2.2.c, a.2.2.e, H.digest a, H.points a.1 a.2.1, 0, 0, 0, true, true, a.2.2.kind ≠ .carried⟩
/-- The links that occur an odd number of times in a rotation, under the keys `k` and `k'`. -/
def oddLinks (k k' : Key) (x : Closing S F C A) : Finset (Link F) :=
  let l := x.2.2.1.map (fun a => gives c H k (x.1, a)) ++ (x.2.2.1.filter (·.2.kind = .update)).map
    (fun a => takes c H k a.1 (x.1, a)) ++ x.2.2.2.1.map fun a => takes c H k' a.2.2 (x.2.1, a.1, a.2.1)
  l.toFinset.filter fun z => Odd (l.count z)
/-- The challenge is bad: under some keys that open the two public keys, there are such links and `G` sums to zero on them. -/
def Cancels (x : Closing S F C A) (γ : Fin 4 → F) : Prop := ∃ k k', c.opens (H.pub x.1) k ∧ c.opens (H.pub x.2.1) k' ∧
  (oddLinks c H k k' x).Nonempty ∧ ∑ l ∈ oddLinks c H k k' x, c.G γ l = 0
/-- Following the pointers from `a` leads through the updates `l` of the generation to an entry that gives the link `z`. Each
update sits at its predecessor's pointer, and holds the same hashed name and the digest that its predecessor gives. -/
def Leads (k : Key) (g : Gen S F Sh C A) : F × Entry F C → List (F × Entry F C) → Link F → Prop
  | a, [], z => gives c H k (g.pk, a) = z
  | a, b :: l, z => b ∈ g.entries ∧ b.2.kind = .update ∧ gives c H k (g.pk, a) = takes c H k b.1 (g.pk, b) ∧ Leads k g b l z

/-- Statements with witnesses, as an extractor gives them. -/
abbrev Proved (c : Cipher Key F Sh) (S : Type) := List {x : Says S F Sh × Key × Key // c.rel x.1 x.2}
def Proved.shown (w : Proved c S) : List (Says S F Sh) := w.map (·.1.1)
def Proved.keys (w : Proved c S) : List Key := w.flatMap fun x => [x.1.2.1, x.1.2.2]
/-- Epoch `e` lies in generation `j`. -/
def During {n : ℕ} (g : Fin (n + 1) → Gen S F Sh C A) (j : Fin (n + 1)) (e : ℕ) : Prop :=
  (g j).start ≤ e ∧ ∀ i, j < i → e < (g i).start

/-- The objects of the claims below: characteristic 2 in labels and shares. -/
def Setting (F Sh : Type) [Field F] [AddCommGroup Sh] : Prop := CharP F 2 ∧ ∀ s : Sh, s + s = 0
/-- **Lemma 3.** In an audited generation an accepted lookup of `x` starts at the label of its hash, under each extracted key
that opens the public key, unless a listed break holds. -/
def Lemma3 : Prop := ∀ (X Key S F Sh C Sd A : Type) [Field F] [AddCommGroup Sh] (c : Cipher Key F Sh) (H : Hash X S F C Sd)
    (w : Proved c S) (g : Gen S F Sh C A) (stop e : ℕ) (x : X) (a : Answer Key S F C) (part : Bool), Setting F Sh →
  H.Audited w.shown g stop → Accepts c H part w.shown g e x a →
  (∀ b ∈ suspects c H w.keys (fun _ : Fin 1 => g) (a.rebuilt c H x g.pk), ¬ b.Holds c H) →
  (∃ k ∈ w.keys, c.opens (H.pub g.pk) k) ∧
    ∀ k ∈ w.keys, c.opens (H.pub g.pk) k → a.label = c.E k ((H.mask g.pk).1 * H.name x + (H.mask g.pk).2)
/-- **Lemma 4.** An accepted rotation pairs the old anchors with the new, and a walk through updates leads from each old anchor
to the link that its new anchor takes at its closing label, unless the challenge is bad or two extracted keys break binding. -/
def Lemma4 : Prop := ∀ (X Key S F Sh C Sd A : Type) [Field F] [AddCommGroup Sh] (c : Cipher Key F Sh) (H : Hash X S F C Sd)
    (w : Proved c S) (g g' : Gen S F Sh C A) (stop stop' : ℕ) (γ : (Fin 4 → F) × Sd) (k k' : Key), Setting F Sh →
  H.Audited w.shown g stop → H.Audited w.shown g' stop' → H.Carried w.shown g g' γ → ¬ Cancels c H (closing g g') γ.1 →
  (∀ b ∈ suspects c H w.keys ![g, g'] [], ¬ b.Holds c H) →
  k ∈ w.keys → c.opens (H.pub g.pk) k → k' ∈ w.keys → c.opens (H.pub g'.pk) k' →
  ∃ σ : {a // a ∈ g.anchors} ≃ {a // a ∈ g'.carried},
    ∀ a, ∃ l, Leads c H k g a.1 l (takes c H k' (g'.closing (σ a).1.1) (g'.pk, (σ a).1))

/-- A server's output: the audited generations up to epoch `top`, all proofs, and two lookups of one name. `part`: the first
client may stop before the registration. -/
structure Fork (X Key S F Sh C A P : Type) [Field F] (n : ℕ) where
  (g : Fin (n + 1) → Gen S F Sh C A) (top : ℕ) (proofs : List (Says S F Sh × P))
  (x : X) (j j' : Fin (n + 1)) (e e' : ℕ) (a a' : Answer Key S F C) (part : Bool)
variable {P K Z G : Type} {n : ℕ} {V : Z → Type} {R : G → Type}
namespace Fork
variable (o : Fork X Key S F Sh C A P n)
/-- The audits pass and both lookups are accepted, at epochs `e ≤ e' ≤ top`. -/
def Passes (shown : List (Says S F Sh)) (γ : Fin n → (Fin 4 → F) × Sd) : Prop :=
  H.Passes shown o.g γ o.top ∧ o.e ≤ o.e' ∧ o.e' ≤ o.top ∧ During o.g o.j o.e ∧ During o.g o.j' o.e' ∧
  Accepts c H o.part shown (o.g o.j) o.e o.x o.a ∧ Accepts c H false shown (o.g o.j') o.e' o.x o.a'
/-- The first history is exactly the part of the second up to epoch `e`, or an end of that part if the client may stop early. -/
def Agrees : Prop :=
  let h := o.a.history c H o.x (o.g o.j).pk
  let h' := (o.a'.history c H o.x (o.g o.j').pk).filter (·.2.2.epoch ≤ o.e)
  if o.part then h <:+ h' else h = h'
def suspects (ks : List Key) : List (Break Key S F C) :=
  Anchored.suspects c H ks o.g (o.a.rebuilt c H o.x (o.g o.j).pk ++ o.a'.rebuilt c H o.x (o.g o.j').pk)
def closing (i : Fin n) : Closing S F C A := Anchored.closing (o.g i.castSucc) (o.g i.succ)
/-- The entries of a rotation give and take at most `m` links. -/
def Small (m : ℕ) : Prop := ∀ i, 2 * (o.g i).entries.length ≤ m
end Fork
/-- **Theorem 3,** given the extracted keys. -/
def Grows : Prop := ∀ (X Key S F Sh C Sd A P : Type) [Field F] [AddCommGroup Sh] (c : Cipher Key F Sh) (H : Hash X S F C Sd) (n : ℕ)
    (o : Fork X Key S F Sh C A P n) (w : Proved c S) (γ : Fin n → (Fin 4 → F) × Sd), Setting F Sh →
  o.Passes c H w.shown γ → (∀ i, ¬ Cancels c H (o.closing i) (γ i).1) → (∀ b ∈ o.suspects c H w.keys, ¬ b.Holds c H) →
  o.Agrees c H

/-- A lookup of the current key alone opens a record, and its last record is the last of the history up to its epoch. An answer
that the name is absent also passes for a client that reads the whole history. -/
def Current : Prop := ∀ (X Key S F Sh C Sd A P : Type) [Field F] [AddCommGroup Sh] (c : Cipher Key F Sh) (H : Hash X S F C Sd) (n : ℕ)
    (o : Fork X Key S F Sh C A P n) shown γ, o.Passes c H shown γ → match o.a with
  | .absent _ => { o with part := false }.Passes c H shown γ
  | .present .. => o.Agrees c H → ∃ r ∈ (o.a.history c H o.x (o.g o.j).pk).getLast?,
      r ∈ ((o.a'.history c H o.x (o.g o.j').pk).filter (·.2.2.epoch ≤ o.e)).getLast?

/-! ## The game -/
/-- The oracles beside those of the proofs: any, and the hash that gives the challenge of a rotation. -/
abbrev Others (R : G → Type) (S F C A Sd : Type) : G ⊕ Closing S F C A → Type := Two R fun _ => (Fin 4 → F) × Sd
/-- The server, and then the challenges of its rotations. `f` reads the generations from its output. -/
def challenged {O : Type} (f : O → Fork X Key S F Sh C A P n) (B : World (Others R S F C A Sd) V O) :
    World (Others R S F C A Sd) V (O × (Fin n → (Fin 4 → F) × Sd)) := do
  let o ← B
  (o, ·) <$> each n fun i => call (Sum.inl (Sum.inr ((f o).closing i)))
variable (Γ : System (c.rel (S := S)) V P K) (E : Env ((G ⊕ Closing S F C A) ⊕ Z) (Two (Others R S F C A Sd) V))
  (B : World (Others R S F C A Sd) V (Fork X Key S F Sh C A P n))
/-- The server wins if all its proofs verify, the audits pass, both lookups are accepted, and the histories disagree. -/
def forks (m : ℕ) : ℝ := wins Γ E (challenged id B) (·.1.proofs) fun r =>
  r.1.Small m ∧ r.1.Passes c H (r.1.proofs.map (·.1)) r.2 ∧ ¬ r.1.Agrees c H
/-- The finder runs the server once, extracts a witness from each proof, and prints the first listed break that holds. -/
def finder : World (Others R S F C A Sd) V (Option (Break Key S F C)) :=
  Transparency.finder Γ (challenged id B) (·.1.proofs) (fun r w => r.1.suspects c H (keys w)) (·.Holds c H)
/-- **Theorem 3.** With `q'` queries for challenges, the server wins with at most the error of extraction from its proofs, `m²` times
the error on sums for each challenge, and the finder's chance. -/
def Theorem3 : Prop := ∀ (X Key S F Sh C Sd A P K Z G : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Sd] [Nonempty Sd]
    (V : Z → Type) (R : G → Type) (c : Cipher Key F Sh) (H : Hash X S F C Sd) (Γ : System (c.rel (S := S)) V P K) (E : Env G R)
    (ν : (z : Z) → PMF (V z)) (εs : ℝ) (n links m q' : ℕ) (B : World (Others R S F C A Sd) V (Fork X Key S F Sh C A P n)),
  let W := rom (beside E (.random fun _ => unif _)) ν
  let X : Trier _ V _ _ P K _ := extractor (challenged id B) (·.1.proofs)
  (Setting F Sh → (∀ z, Γ.set Γ.start z = none) → 0 ≤ εs → c.Sums links εs → c.Few m → Law.Calls (· matches .inl (.inr _)) B q' →
    forks c H Γ W B links ≤ Γ.simExt W X + (q' + n) * m ^ 2 * εs + W.Pr ((·.isSome) <$> finder c H Γ B)) ∧
  FinderCosts Γ B (·.proofs.length) 0 X (finder c H Γ B) n
end Vrf.Transparency.Anchored
