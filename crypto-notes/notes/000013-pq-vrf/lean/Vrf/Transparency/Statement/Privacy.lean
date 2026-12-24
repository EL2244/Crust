import Vrf.Nizk.Statement
import Vrf.Core.Statement.Work
/-! # Privacy under rotation: the game of Theorem 2, for any labelling and any proof system

The directory is split in two. The front keeps the lists, refuses what the game bars and holds the bit. The back holds the keys
and makes the proofs. The trees, their roots and paths are functions of the labels and of commitments to values, which do not
depend on the bit, so the attacker gets the labels themselves, each as it is made. -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core

/-- A way to label inputs. `Pub` is a public key with its hashes, `U` an input after hashing or padding, and `G` the oracles
of key generation. In an ideal generation the public key is `fake`, and a new label is drawn from `next`, which reads the
public key and the labels in use, and not the input. `fits j` is what an auditor checks of the public key of generation `j`. -/
structure Labelling {G : Type} (R : G → Type) (U Y Key Pub : Type) where
  keygen : ℕ → Prog G R (Key × Pub)
  opens : Pub → Key → Prop
  label : Key → Pub → U → Y
  fits : ℕ → Pub → Prop
  honest : ∀ j, Leaves (fun x => opens x.2 x.1 ∧ fits j x.2) (keygen j)
  fake : ℕ → Prog G R Pub
  next : Pub → List Y → PMF Y

/-- What is proved: labels of listed inputs (with none, knowledge of the key), or pairs of labels of a rotation. -/
inductive Says (U Y Pub : Type) | direct (p : Pub) (l : List (U × Y)) | rotate (p p' : Pub) (l : List (Y × Y))

variable {G X U Y Key Pub Z P K S α : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
def Labelling.rel (L : Labelling R U Y Key Pub) : Says U Y Pub → Key × Key → Prop
  | .direct p l, w => L.opens p w.1 ∧ w.2 = w.1 ∧ ∀ r ∈ l, L.label w.1 p r.1 = r.2
  | .rotate p p' l, w => L.opens p w.1 ∧ L.opens p' w.2 ∧ (∃ j, L.fits j p ∧ L.fits (j + 1) p') ∧
      ∀ r ∈ l, ∃ u, L.label w.1 p u = r.1 ∧ L.label w.2 p' u = r.2
/-- The public keys that a statement names. -/
def Says.pubs : Says U Y Pub → List Pub | .direct p _ => [p] | .rotate p p' _ => [p, p']

/-- The public oracles of the labelling: those of key generation, and the map from inputs to `U`. -/
abbrev Pubs (R : G → Type) (X U : Type) : G ⊕ X → Type := Two R fun _ => U
/-- All public oracles, with those of the proof system. -/
abbrev Hashes (R : G → Type) (X U : Type) (V : Z → Type) : (G ⊕ X) ⊕ Z → Type := Two (Pubs R X U) V
/-- Any environment for key generation, a table drawn from `νX` for the inputs, and random oracles for the proofs. -/
def world (E : Env G R) (νX : X → PMF U) (ν : (z : Z) → PMF (V z)) : Env ((G ⊕ X) ⊕ Z) (Hashes R X U V) :=
  rom (beside E (.random νX)) ν

/-! ## One generation -/
/-- A distinguisher calls the public oracles, and asks for the public key and for labels of inputs that it names. -/
inductive Tell (H X : Type) | pass (c : H) | pub | label (x : X)
abbrev Tell.Reply {H : Type} (A : H → Type) (Y Pub : Type) : Tell H X → Type | .pass c => A c | .pub => Pub | .label _ => Y
abbrev Teller (R : G → Type) (X U Y Pub : Type) (V : Z → Type) :=
  Prog (Tell ((G ⊕ X) ⊕ Z) X) (Tell.Reply (Hashes R X U V) Y Pub)
namespace Labelling
variable (L : Labelling R U Y Key Pub)
/-- The key of generation `j`, made at its first use and kept in `s`; and likewise an ideal public key. -/
def key (j : ℕ) (s : Option (Key × Pub)) : Prog G R (Key × Pub) := s.elim (L.keygen j) pure
def keyless (j : ℕ) (s : Option Pub) : Prog G R Pub := s.elim (L.fake j) pure
/-- The label of `x` in an ideal generation whose table is `T`. -/
def draw {Q : Type} {A : Q → Type} (p : Pub) (x : X) (T : List (X × Y)) : Prog Q A (Y × List (X × Y)) :=
  match T.find? (·.1 = x) with
  | some r => pure (r.2, T)
  | none => (fun y => (y, (x, y) :: T)) <$> sample (L.next p (T.map (·.2)))
/-- Tell generation `j` from an ideal one. -/
def fresh (E : Env ((G ⊕ X) ⊕ Z) (Hashes R X U V)) (j : ℕ) (D : Teller R X U Y Pub V Prop) : ℝ :=
  E.Pr (Prod.fst <$> D.serve (fun
    | .pass c, s => (·, s) <$> call c
    | .pub, s => (fun k => (k.2, some k)) <$> left (left (L.key j s))
    | .label x, s => do
      let k ← left (left (L.key j s)); let u : U ← call (Sum.inl (Sum.inr x)); pure (L.label k.1 k.2 u, some k)) none) -
  E.Pr (Prod.fst <$> D.serve (fun
    | .pass c, s => (·, s) <$> call c
    | .pub, s => (fun p => (p, some p, s.2)) <$> left (left (L.keyless j s.1))
    | .label x, s => do
      let p ← left (left (L.keyless j s.1)); (fun r => (r.1, some p, r.2)) <$> L.draw p x s.2) (none, []))
/-- Some key opens the public key of an ideal generation with a chance of at most `ε`, on any answers of the oracles so far. -/
def Stray (ε : ℝ) : Prop := ∀ (σ : Type) (h : (c : G) → σ → PMF (R c × σ)) (s : σ) (j : ℕ),
  mass (lawWith h (L.fake j) s) {r | ∃ k, L.opens r.1 k} ≤ ε
end Labelling

/-! ## The front -/
/-- The attacker's calls. A lookup names any number of inputs, and gets their labels under one proof. -/
inductive Call (H X : Type) (N : ℕ)
  | pass (c : H) | insert (x : X) | lookup (xs : List X) | rotate | steal (j : Fin N) | challenge (x₀ x₁ : X)
abbrev Call.Reply {H : Type} (A : H → Type) (Y Key Pub P : Type) : Call H X N → Type
  | .pass c => A c | .insert _ | .challenge .. => Option Y | .lookup _ => Option (Pub × List Y × Option P)
  | .rotate => Option (Pub × List (Y × Y) × List (Option P)) | .steal _ => Option Key
abbrev Attacker (R : G → Type) (X U Y Key Pub : Type) (V : Z → Type) (P : Type) (N : ℕ) :=
  Prog (Call ((G ⊕ X) ⊕ Z) X N) (Call.Reply (Hashes R X U V) Y Key Pub P) Prop
/-- The front's calls to the back. `late` says that the generation began after the first challenge. A proof names the
generations of its two keys. -/
inductive Back (H X S : Type) (N : ℕ)
  | pass (c : H) | pub (j : Fin N) (late : Bool) | label (j : Fin N) (late : Bool) (x : X) | key (j : Fin N)
  | prove (s : S) (j j' : Fin N) (late : Bool)
abbrev Back.Reply {H S : Type} (A : H → Type) (Y Key Pub P : Type) : Back H X S N → Type
  | .pass c => A c | .pub .. => Pub | .label .. => Y | .key _ => Option Key | .prove .. => Option P
abbrev Front (R : G → Type) (X U Y Key Pub : Type) (V : Z → Type) (P S : Type) (N : ℕ) :=
  Prog (Back ((G ⊕ X) ⊕ Z) X S N) (Back.Reply (Hashes R X U V) Y Key Pub P)
/-- `entries`: the inputs in the order of insertion, with their labels in this generation. `looked`: the inputs looked up in
this generation. `barred`: both inputs of each challenge. `first`: the generation of the first challenge. -/
structure Books (X Y Pub : Type) (N : ℕ) where
  (gen : Fin N) (late : Bool) (pub : Pub) (entries : List (X × Y)) (looked barred : List X) (stolen : List (Fin N))
  (first : Option (Fin N))
/-- The front with the bit `b`. `cut` cuts the rows of a rotation into shards. Every refusal is `none`. -/
def front (cut : List (Y × Y) → List (List (Y × Y))) (b : Bool) : (c : Call ((G ⊕ X) ⊕ Z) X N) → Books X Y Pub N →
    Front R X U Y Key Pub V P (Says U Y Pub) N (c.Reply (Hashes R X U V) Y Key Pub P × Books X Y Pub N)
  | .pass c, t => (·, t) <$> call (Back.pass c)
  | .insert x, t => if x ∈ t.barred ∨ x ∈ t.entries.map (·.1) then pure (none, t) else
      (fun y => (some y, { t with entries := t.entries ++ [(x, y)] })) <$> call (Back.label t.gen t.late x)
  | .lookup xs, t => if ∃ x ∈ xs, x ∈ t.barred then pure (none, t) else do
      let l ← xs.mapM fun x => do
        let u : U ← call (Back.pass (Sum.inl (Sum.inr x))); let y : Y ← call (Back.label t.gen t.late x); pure (u, y)
      let π ← call (Back.prove (.direct t.pub l) t.gen t.gen t.late)
      pure (some (t.pub, l.map (·.2), π), { t with looked := xs ++ t.looked })
  | .rotate, t => if h : t.gen.val + 1 < N then do
      let j : Fin N := ⟨_, h⟩
      let late := t.first.isSome
      let p : Pub ← call (Back.pub j late)
      let l ← t.entries.mapM fun e => do let y : Y ← call (Back.label j late e.1); pure (e.1, e.2, y)
      let πs ← (cut (l.map (·.2))).mapM fun rows => call (Back.prove (.rotate t.pub p rows) t.gen j late)
      pure (some (p, l.map (·.2), πs),
        { t with gen := j, late := late, pub := p, entries := l.map fun e => (e.1, e.2.2), looked := [] })
      else pure (none, t)
  | .steal j, t => if j ≤ t.gen ∧ ∀ g ∈ t.first, j < g then
      (·, { t with stolen := j :: t.stolen }) <$> call (Back.key j) else pure (none, t)
  | .challenge x₀ x₁, t =>
      if t.gen ∈ t.stolen ∨ ∃ x ∈ [x₀, x₁], x ∈ t.barred ∨ x ∈ t.looked ∨ x ∈ t.entries.map (·.1) then pure (none, t) else
      (fun y => (some y, { t with entries := t.entries ++ [(if b then x₁ else x₀, y)], barred := x₀ :: x₁ :: t.barred,
                                  first := t.first.or (some t.gen) })) <$>
        call (Back.label t.gen t.late (if b then x₁ else x₀))
/-- The attacker's verdict, and the generation of its first challenge. -/
def run [NeZero N] (cut : List (Y × Y) → List (List (Y × Y))) (b : Bool) (A : Attacker R X U Y Key Pub V P N) :
    Front R X U Y Key Pub V P (Says U Y Pub) N (Prop × Option (Fin N)) := do
  let p : Pub ← call (Back.pub 0 false)
  (fun r => (r.1, r.2.first)) <$> A.serve (front cut b) ⟨0, false, p, [], [], [], [], none⟩

/-! ## The real back, and the reductions, for any statements `S` on two keys -/
namespace Labelling
variable (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} (Γ : System rel V P K)
/-- The real back makes each key when its generation begins. -/
def realBack : (c : Back ((G ⊕ X) ⊕ Z) X S N) → (Fin N → Option (Key × Pub)) →
    World (Pubs R X U) V (c.Reply (Hashes R X U V) Y Key Pub P × (Fin N → Option (Key × Pub)))
  | .pass c, s => (·, s) <$> call c
  | .pub j _, s => (fun k => (k.2, Function.update s j (some k))) <$> left (left (L.key j (s j)))
  | .label j _ x, s => do
      let k ← left (left (L.key j (s j))); let u : U ← call (Sum.inl (Sum.inr x)); pure (L.label k.1 k.2 u, s)
  | .key j, s => pure ((s j).map (·.1), s)
  | .prove σ j j' _, s => match s j, s j' with
    | some k, some k' => (·, s) <$> own (Γ.prove σ (k.1, k'.1))
    | _, _ => pure (none, s)
def real (F : Front R X U Y Key Pub V P S N α) : World (Pubs R X U) V α := Prod.fst <$> F.serve (L.realBack Γ) fun _ => none

/-- Where a generation's public key and labels come from. -/
inductive Source | real | ideal | oracle
/-- In the first round of steps the late generations become ideal one after another, and `t` is next. In the second round
(`two`) they all are ideal, and `t` is the guess at the generation of the first challenge. -/
def source (two : Bool) (t : ℕ) (j : Fin N) (late : Bool) : Source :=
  if two then (if late then .ideal else if j = t then .oracle else .real)
  else if late ∧ j < t then .ideal else if late ∧ j = t then .oracle else .real
/-- Calls that pass both simulators: those to the labelling's oracles and to the generation under test. -/
abbrev Outer (R : G → Type) (X U Y Pub : Type) : Tell (G ⊕ X) X → Type := Tell.Reply (Pubs R X U) Y Pub
/-- Calls that pass the inner simulator: these, and requests to the outer one. -/
abbrev Inner (R : G → Type) (X U Y Pub P S : Type) : Tell (G ⊕ X) X ⊕ S → Type :=
  Two (Outer R X U Y Pub) fun _ => Option P
/-- Real keys, ideal public keys with their tables, and the public keys against which guesses are tested. -/
structure Held (X Y Key Pub : Type) (N : ℕ) where
  (keys : Fin N → Option (Key × Pub)) (fakes : Fin N → Option Pub) (tables : Fin N → List (X × Y)) (marked : List Pub)
/-- Code of key generation, under both simulators. -/
def under (p : Prog G R α) : Trier (Inner R X U Y Pub P S) V S (Key × Key) P K α :=
  p.via fun g => call (Try.other (Sum.inl (Tell.pass (Sum.inl g))))
/-- The back of a reduction. A proof is simulated if one of its keys may be missing, and made as in the real back if not. In
the second round the key of `t` is never given out. -/
def back (two : Bool) (t : ℕ) : (c : Back ((G ⊕ X) ⊕ Z) X S N) → Held X Y Key Pub N →
    Trier (Inner R X U Y Pub P S) V S (Key × Key) P K
      (c.Reply (Hashes R X U V) Y Key Pub P × Held X Y Key Pub N)
  | .pass (.inl c), s => (·, s) <$> call (Try.other (Sum.inl (Tell.pass c)))
  | .pass (.inr z), s => (·, s) <$> call (Try.hash z)
  | .pub j late, s => do
      let r : Pub × Held X Y Key Pub N ← match source two t j late with
        | .real => (fun k => (k.2, { s with keys := Function.update s.keys j (some k) })) <$> under (L.key j (s.keys j))
        | .ideal => (fun p => (p, { s with fakes := Function.update s.fakes j (some p) })) <$> under (L.keyless j (s.fakes j))
        | .oracle => (·, s) <$> call (Try.other (Sum.inl Tell.pub))
      pure (r.1, if (if two then j = t ∧ !late else late) then { r.2 with marked := r.1 :: r.2.marked } else r.2)
  | .label j late x, s => match source two t j late with
    | .real => do
      let k ← under (L.key j (s.keys j)); let u : U ← call (Try.other (Sum.inl (Tell.pass (Sum.inr x))))
      pure (L.label k.1 k.2 u, s)
    | .ideal => do
      let p ← under (L.keyless j (s.fakes j))
      (fun r => (r.1, { s with tables := Function.update s.tables j r.2 })) <$> L.draw p x (s.tables j)
    | .oracle => (·, s) <$> call (Try.other (Sum.inl (Tell.label x)))
  | .key j, s => pure (if two ∧ j = t then none else (s.keys j).map (·.1), s)
  | .prove σ j j' late, s => (·, s) <$>
      if two ∧ late then call (Try.simulate σ)
      else if late ∨ two ∧ (j = t ∨ j' = t) then call (Try.other (Sum.inr σ))
      else match s.keys j, s.keys j' with
        | some k, some k' => (Γ.prove σ (k.1, k'.1)).via fun z => call (Try.hash z)
        | _, _ => pure none
/-- One run of the front under both simulators. It returns the verdict, the marked public keys, and the guesses at witnesses
that the queries stand for. -/
def trial (two : Bool) (t : ℕ) (F : Front R X U Y Key Pub V P S N Prop) : Teller R X U Y Pub V (Prop × List Pub × List (S × K)) :=
  let inner : Trier (Outer R X U Y Pub) V S (Key × Key) P K (Prop × Held X Y Key Pub N) :=
    (Prod.fst <$> Γ.ideal false (F.serve (L.back Γ two t) ⟨fun _ => none, fun _ => none, fun _ => [], []⟩)).via fun
      | .inl (.inl c) => call (Try.other c) | .inl (.inr s) => call (Try.simulate s) | .inr z => call (Try.hash z)
  let outer : Trier (Outer R X U Y Pub) V S (Key × Key) P K (Prop × List Pub × List (S × K)) := do
    let r ← inner
    let l ← call Try.guesses
    pure (r.1, r.2.marked, l)
  (Prod.fst <$> Γ.ideal true outer).via fun
    | .inl (.pass c) => call (Tell.pass (Sum.inl c)) | .inl .pub => call Tell.pub | .inl (.label x) => call (Tell.label x)
    | .inr z => call (Tell.pass (Sum.inr z))
/-- The distinguisher for generation `t`. It runs the attacker once. With `test` it accepts if a guess at a witness, read
from the queries, holds a key that opens the public key of a late generation (first round) or of `t` (second round). It tries
the two keys of a guess only on the public keys `pubs` that the statement of the guess names. Without `test` it passes the
verdict on. -/
def teller (read : K → Key × Key) (pubs : S → List Pub) (two test : Bool) (t : ℕ) (F : Front R X U Y Key Pub V P S N Prop) :
    Teller R X U Y Pub V Prop :=
  (fun r => if test then ∃ x ∈ r.2.2, ∃ p ∈ pubs x.1, p ∈ r.2.1 ∧ (L.opens p (read x.2).1 ∨ L.opens p (read x.2).2) else r.1) <$>
    L.trial Γ two t F
end Labelling

/-- The attacker makes at most `q` queries to the oracles of the proofs, and the directory makes at most `n` proofs. -/
def Front.Fits (F : Front R X U Y Key Pub V P S N α) (q n : ℕ) : Prop :=
  Law.Calls (· matches .pass (.inr _)) F q ∧ Law.Calls (· matches .prove ..) F n

/-- Theorem 2 for any labelling and any proof system with fresh coins that hides up to a guess holding both keys. With `N`
generations the advantage is at most 2(N + 1) errors of hiding, 8N advantages against one generation and 4N stray keys.
In the second round a verdict counts only if the first challenge fell in `t`. -/
def Privacy : Prop := ∀ (G X U Y Key Pub Z P K : Type) (R : G → Type) (V : Z → Type) (N : ℕ) [NeZero N]
    (L : Labelling R U Y Key Pub) (Γ : System L.rel V P K) (read : K → Key × Key) (cut : List (Y × Y) → List (List (Y × Y)))
    (E : Env G R) (νX : X → PMF U) (ν : (z : Z) → PMF (V z)) (εzk : ℕ → ℕ → ℝ) (εs : ℝ) (g np nv ns q n : ℕ)
    (A : Attacker R X U Y Key Pub V P N),
  ¬ Γ.once → Γ.Lawful g np nv ns → Γ.Hides ν εzk → (∀ w, read (Γ.secret w) = w) →
  (∀ l, ∀ s ∈ cut l, s ⊆ l) → L.Stray εs → (∀ b, (run cut b A).Fits q n) →
  |(world E νX ν).Pr (L.real Γ (Prod.fst <$> run cut false A)) - (world E νX ν).Pr (L.real Γ (Prod.fst <$> run cut true A))| ≤
    2 * (N + 1) * εzk (q + n * max np ns) n + 4 * N * εs +
    ∑ b, ∑ two, ∑ test, ∑ t : Fin N, |L.fresh (world E νX ν) t
      (L.teller Γ read Says.pubs two test t ((fun r => r.1 ∧ (two → r.2 = some t)) <$> run cut b A))|
end Vrf.Transparency
