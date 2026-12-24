import EvaluationWithoutOT.Learner.OneSession
import EvaluationWithoutOT.Definitions.Model

/-!
# The eavesdropper

After each message Eve *marks* a few items, and after each mark she looks at everything that her marks entitle her to
see. Which items she marks is laid down in a `Plan`, which is chosen later.
-/

noncomputable section
namespace EvaluationWithoutOT

inductive Item
  /-- A secret key that a party may have used. -/
  | key (k : Key)
  /-- A word that a party may have presented. -/
  | noted (H : Header) (w : Word)
  /-- A public key whose secret key a party is likely to have. -/
  | held (p : PublicKey)
  /-- A word that a party is likely to have reached. -/
  | opened (H : Header) (w : Word)

/-- The public keys that get an owner when the item is marked. -/
def Item.Names : Item → PublicKey → Prop
  | .held p', p => p' = p
  | .opened H _, p => H.key p.role = p
  | _, _ => False

/-- The security parameter is at most `s`, and the word has length at most `t`. -/
def Item.Small (s t : ℕ) : Item → Prop
  | .key k => k.κ ≤ s
  | .held p => p.κ ≤ s
  | .noted H w | .opened H w => H.κ ≤ s ∧ w.length ≤ t

/-- An item, with Eve's belief as to which party has the key of each role. -/
structure Mark where
  item : Item
  owner : Role → Party

/-! A list of marks has the latest first. -/

def Marked (M : List Mark) (x : Item) : Prop := ∃ m ∈ M, m.item = x

open Classical in
/-- The owner of a public key is fixed by the first mark that names it. -/
def owner : List Mark → PublicKey → Option Party
  | [], _ => none
  | m :: M, p => (owner M p).or (if m.item.Names p then some (m.owner p.role) else none)

/-- Opening a word also opens its prefixes. -/
def openedWords (M : List Mark) (H : Header) : Set Word := {w | ∃ w', Marked M (.opened H w') ∧ w <+: w'}

/-- Eve has marked some word with the header `H`. -/
def Touched (M : List Mark) (H : Header) : Prop := ∃ w, Marked M (.noted H w) ∨ Marked M (.opened H w)

/-- What Eve sees: public keys, whether public keys have secret keys, and her observations of sessions. -/
@[ext] structure Sight (Obs : Type) where
  gen : Key → Option ℕ
  found : PublicKey → Prop
  session : Header → Option Obs

section
variable {Addr Req Ans Obs : Type} (S : ℕ → Service Addr Req Ans) (known : Finset Key)

/-- Eve knows the keys in `known` from the start. -/
def knownKeys (M : List Mark) : Set Key := {k | k ∈ known ∨ Marked M (.key k)}

/-- The secret keys of a header, for somebody who has the keys in `has`. A public key without an owner counts only if
its secret key is among them. -/
def resolveWith (M : List Mark) (has : Set Key) (O : Tables Addr) (H : Header) : Option (Role → ℕ) :=
  theOnly fun sk => ∀ j, IsKeyFor S O (H.key j) (sk j) ∧ (owner M (H.key j) = none → ⟨H.κ, j, sk j⟩ ∈ has)

/-- What the marks make public about the session of the header `H`, if its keys are `sk`. -/
def status (M : List Mark) (H : Header) (sk : Role → ℕ) : Status where
  known := {j | ⟨H.κ, j, sk j⟩ ∈ knownKeys known M}
  noted := {w | Marked M (.noted H w)}
  opened := openedWords M H
  split := ∃ p, owner M (H.key false) = some p ∧ owner M (H.key true) = some !p

open Classical in
/-- What Eve sees of the tables `O` when her marks are `M`. -/
def look (observe : Header → Status → (Addr → ℕ) → Obs) (O : Tables Addr) (M : List Mark) : Sight Obs where
  gen k := if k ∈ knownKeys known M then some (O (.gen k)) else none
  found p := owner M p ≠ none ∧ ∃ s, IsKeyFor S O p s
  session H := if Touched M H then
      (resolveWith S M (knownKeys known M) O H).map fun sk => observe H (status known M H sk) (session O H.κ sk)
    else none

end

/-- The paper's augmented transcript. -/
structure Record (Msg Obs : Type) where
  messages : List Msg
  marks : List Mark
  sights : List (Sight Obs)

/-- For each message, the rules by which Eve chooses her next marks. -/
abbrev Plan (Msg Obs : Type) := ℕ → List (Record Msg Obs → Mark)

variable {Msg Obs : Type}

/-- Eve makes at most `n` marks after each message, and they are small. -/
def Plan.Bounded (plan : Plan Msg Obs) (s t n : ℕ) : Prop :=
  ∀ i, (plan i).length ≤ n ∧ ∀ rule ∈ plan i, ∀ σ, (rule σ).item.Small s t

/-- Eve chooses a mark from her record, and looks. -/
def Record.mark (see : List Mark → Sight Obs) (σ : Record Msg Obs) (rule : Record Msg Obs → Mark) : Record Msg Obs :=
  ⟨σ.messages, rule σ :: σ.marks, see (rule σ :: σ.marks) :: σ.sights⟩

/-- She hears a message, and follows the plan's rules for it. -/
def Record.hear (plan : Plan Msg Obs) (see : List Mark → Sight Obs) (σ : Record Msg Obs) (m : Msg) : Record Msg Obs :=
  (plan σ.messages.length).foldl (Record.mark see) ⟨σ.messages ++ [m], σ.marks, σ.sights⟩

/-- Eve's record after the given messages, if `see M` is what she sees when her marks are `M`. -/
def record (plan : Plan Msg Obs) (see : List Mark → Sight Obs) (messages : List Msg) : Record Msg Obs :=
  messages.foldl (Record.hear plan see) ⟨[], [], [see []]⟩

/-! ## Eve keeps up with the parties -/

variable {Addr Req Ans : Type} (S : ℕ → Service Addr Req Ans) (A : ℕ → Analysis Addr Req Ans Obs) (known : Finset Key)

/-- One of these queries presents `w`, perhaps as a prefix, with the header `H`. -/
def Presents (asked : List (Query Req)) (H : Header) (w : Word) : Prop :=
  ∃ shown r, .ask H shown r ∈ asked ∧ w <+: (A H.κ).word r

/-- Eve is not behind: she has opened every word that both parties present. -/
def NotBehind (M : List Mark) (asked : Party → List (Query Req)) : Prop :=
  ∀ H w, (∀ p, Presents A (asked p) H w) → w ∈ openedWords M H

/-- Eve is not ahead. In a split session whose keys she does not know, each party has one role, and has itself reached
every opened word that ends with that role's tags. -/
def NotAhead (O : Tables Addr) (M : List Mark) (asked : Party → List (Query Req)) : Prop :=
  ∀ H sk, resolve S O H = some sk → (status known M H sk).split → (status known M H sk).known = ∅ →
    ∀ p, ∃ j, ∀ w ∈ openedWords M H, (A H.κ).stem w = w → (A H.κ).Authentic j w (session O H.κ sk) →
      ∃ shown r, .ask H shown r ∈ asked p ∧
        (w <+: (A H.κ).word r ∨ ∃ J ⊆ ({j} : Set Role), w <+: (A H.κ).obtained ((S H.κ).serve J r (session O H.κ sk)))

end EvaluationWithoutOT
