import SymmetricActions.Protocol.Lines

/-! # The gadget (Definition 8.6)

One gadget serves for all the rules. It has wires. Each wire multiplies a sum of shares, its *kind*, by any other sum of
shares, its *factor*, and the product comes out under the wire's claim. Bob can show the kind to Alice as a pair of cards
without knowing it. As in the selection lemma 8.8, Alice offers a secret for each value `γ` of the kind and each value `γ'`
of the factor, and only the commitments for the true kind are not hiding.

The rule "refine" is built in. Every commitment is repeated with a dot on each possible position of each of its two cards, and
Alice splits her secret among the positions of the second dot. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity

variable {n : ℕ} {I X : Type} [MulAction (Perm (Fin n)) X]

/-- A card of a request: which card of the deck Bob takes, or `none` for a public card, and how he recolors it. -/
abbrev Slot (n : ℕ) (I : Type) : Type := Option (Leaf n I × F2) × (Color n → Finset (Color n))

/-- A wire computes the product of two sums of shares. -/
structure Wire (n : ℕ) (I : Type) where
  kind : List (Leaf n I)
  factor : List (Leaf n I)
  /-- The shares that say whether the pair for the true kind lies the wrong way round. -/
  flip : List (Leaf n I)
  /-- The two cards for each value of the kind. -/
  slot : F2 → F2 → Slot n I

/-- A gadget takes Bob from one line to the next. It has a wire for each share of the next line. -/
structure Gadget (n : ℕ) (I : Type) where
  source : Line n I
  target : Line n I
  wire : I → Wire n I

/-- The painting of a slot, before any shuffle, when the shares are `c`. -/
def Line.painting (L : Line n I) (c : Leaf n I → F2) (slot : Slot n I) : Painting n :=
  recolor slot.2 (slot.1.elim (side Finset.univ 0) fun k => side (L.claim k.1) (c k.1 + k.2))

/-- The pair of cards for the true kind shows the two sides of `τ`, and the other pair shows one painting twice. -/
structure Wire.Carries (w : Wire n I) (L : Line n I) (c : Leaf n I → F2) (τ : Claim n) : Prop where
  selected : ∀ b, L.painting c (w.slot (total w.kind c) b) = side τ (total w.flip c + b)
  other : ∀ γ, γ ≠ total w.kind c → L.painting c (w.slot γ 0) = L.painting c (w.slot γ 1)

/-- The first card is public and shows side 0, so that Bob can put a dot on a point of his choice. -/
def Wire.IsPlain (w : Wire n I) : Prop := w.flip = [] ∧ ∀ γ, (w.slot γ 0).1 = none

/-- A commitment belongs to a wire or a part of it, a value of the kind, and a value of the factor. -/
abbrev Commitment (n : ℕ) (I : Type) : Type := Leaf n I × F2 × F2

/-- A request or a reply has two cards for each commitment. -/
abbrev Pairs (n : ℕ) (I X : Type) : Type := Commitment n I × F2 → Card n X

/-- Bob's coins: those that refresh his deck, and a shuffle for each card that he sends. -/
abbrev RequestCoins (n : ℕ) (I : Type) : Type :=
  (Leaf n I → F2) × (Leaf n I × F2 → Perm (Fin n)) × (Commitment n I × F2 → Perm (Fin n))

/-- Alice's seeds, for a sharing of 0 in the source, one in the target, and the splitting of her secrets. -/
abbrev Seeds (n : ℕ) (I : Type) : Type := (Leaf n I → F2) × (Leaf n I → F2) × (I × F2 × F2 → Color n → F2)

/-- Alice's coins: her seeds, and a shuffle for each card that she sends. -/
abbrev ReplyCoins (n : ℕ) (I : Type) : Type := Seeds n I × (Commitment n I × F2 → Perm (Fin n))

instance [Finite I] : Finite (RequestCoins n I) := inferInstance
instance [Finite I] : Finite (ReplyCoins n I) := inferInstance
instance : Nonempty (RequestCoins n I) := ⟨0, 1, 1⟩
instance : Nonempty (ReplyCoins n I) := ⟨(0, 0, 0), 1⟩

/-- The bit `s`, and for each point a splitting of `s`, which is uniform if `r` is. -/
def split (s : F2) (r : Color n → F2) (o : Option (Color n)) : F2 :=
  o.elim s fun l => r l + if l.2 = l.1 then s + ∑ p, r (l.1, p) else 0

theorem sum_split (s : F2) (r : Color n → F2) (v : Fin n) : ∑ p, split s r (some (v, p)) = s := by
  simpa [split, Finset.sum_add_distrib] using (by decide : ∀ s t : F2, t + (s + t) = s) s (∑ p, r (v, p))

namespace Gadget
variable (G : Gadget n I)

/-- The value of a wire. -/
def value (c : Leaf n I → F2) (z : I) : F2 := total (G.wire z).kind c * total (G.wire z).factor c

/-- The wires have the claims of the target, and turn a sharing for the source into a sharing of the same bit for the
target, however their values are split. A part has the empty claim unless its wire is plain. -/
structure Valid : Prop where
  carries : ∀ s c, G.source.IsSharing s c → ∀ z, (G.wire z).Carries G.source c (G.target.claim (z, none))
  parts : ∀ z l, G.target.claim (z, some l) = ∅ ∨
    (G.wire z).IsPlain ∧ G.target.claim (z, some l) = insert l (G.target.claim (z, none))
  maps : ∀ s c d, G.source.IsSharing s c → Splits d → (∀ z, d (z, none) = G.value c z) → G.target.IsSharing s d

theorem Valid.exists_image {G : Gadget n I} (h : G.Valid) {s : F2} {c : Leaf n I → F2} (hc : G.source.IsSharing s c) :
    ∃ d, G.target.IsSharing s d ∧ ∀ z, d (z, none) = G.value c z :=
  ⟨fun e => split (G.value c e.1) 0 e.2,
    h.maps s c (fun e => split (G.value c e.1) 0 e.2) hc (fun z => sum_split (G.value c z) 0) fun _ => rfl, fun _ => rfl⟩

/-- The cards of a request, made from a deck, before they are shuffled for sending. -/
def lay (x : X) (deck : Deck n I X) : Pairs n I X := fun k =>
  let slot := (G.wire k.1.1.1).slot k.1.2.1 k.2
  let card := slot.1.elim (face x Finset.univ 0) deck
  (card.1, recolor slot.2 card.2.1, k.1.1.2.elim ∅ fun l => {endpoint l k.2})

/-- Alice's secret for a wire, if the kind is `γ` and the factor is `γ'`. Here `μ` and `ρ` are her sharings of 0. -/
def offer (s : F2) (μ ρ : Leaf n I → F2) (z : I) (γ γ' : F2) : F2 :=
  ρ (z, none) + γ * total (G.wire z).factor μ + γ' * total (G.wire z).kind μ + γ * γ' * s

variable [Fintype I] [DecidableEq I] [Coded I]

/-- Bob's request from the deck that he holds. This is the paper's Relay. -/
def relay (x : X) (deck : Deck n I X) (β : RequestCoins n I) : Pairs n I X :=
  fun k => shuffle (β.2.2 k) (G.lay x (G.source.refresh deck β.1 β.2.1) k)

/-- A real (`u = 1`) or empty (`u = 0`) request, for which he deals the deck himself. -/
def request (x : X) (u : F2) : RequestCoins n I → Pairs n I X := G.relay x (G.source.deal x (G.source.sharing u))

/-- Alice's bit in each commitment, when her secret is `s`. -/
def bits (s : F2) (seeds : Seeds n I) (k : Commitment n I) : F2 :=
  split (G.offer s (G.source.blind seeds.1) (G.target.blind seeds.2.1) k.1.1 k.2.1 k.2.2) (seeds.2.2 (k.1.1, k.2)) k.1.2

/-- Alice swaps the pairs in which her bit is 1, and shuffles every card. -/
def reply (s : F2) (request : Pairs n I X) (α : ReplyCoins n I) : Pairs n I X :=
  fun k => shuffle (α.2 k) (request (k.1, G.bits s α.1 k.1 + k.2))

/-- **The property (relay).** A request from any deck that holds the source with the value `u` is distributed exactly as
a request of kind `u`. -/
theorem ex_relay (one : ∃ c, G.source.IsSharing 1 c) {x : X} {u : F2} {deck : Deck n I X} (h : G.source.Holds x u deck)
    (φ : Pairs n I X → ℝ) :
    ((unif _).ex fun β => φ (G.relay x deck β)) = (unif _).ex fun β => φ (G.request x u β) := by
  simp only [ex_unif_pair]
  exact G.source.ex_refresh_congr h ⟨_, G.source.isSharing_sharing one u, fun _ => .refl _⟩ fun deck =>
    (unif (_ → Perm (Fin n))).ex fun π => φ fun k => shuffle (π k) (G.lay x deck k)

/-- It does not matter how the cards of the deck were shuffled before. -/
theorem ex_relay_alike (x : X) {deck deck' : Deck n I X} (h : ∀ k, Alike (deck k) (deck' k)) (φ : Pairs n I X → ℝ) :
    ((unif _).ex fun β => φ (G.relay x deck β)) = (unif _).ex fun β => φ (G.relay x deck' β) := by
  simp only [ex_unif_pair]
  exact Law.ex_congr _ fun r => ex_shuffle_congr (fun k : _ × F2 => h (k.1, G.source.blind r k.1 + k.2)) fun deck =>
    (unif (_ → Perm (Fin n))).ex fun π => φ fun k => shuffle (π k) (G.lay x deck k)

/-! ## What Bob knows of a request that he has dealt himself -/

/-- The shares of his refreshed deck. -/
def shares (u : F2) (β : RequestCoins n I) : Leaf n I → F2 := G.source.sharing u + G.source.blind β.1

theorem isSharing_shares (one : ∃ c, G.source.IsSharing 1 c) (u : F2) (β : RequestCoins n I) :
    G.source.IsSharing u (G.shares u β) := by
  simpa [shares] using (G.source.isSharing_sharing one u).add (G.source.isSharing_blind β.1)

/-- The shuffle that a card had undergone when he put the dot on it. -/
def turn (β : RequestCoins n I) (z : I) (γ b : F2) : Perm (Fin n) := ((G.wire z).slot γ b).1.elim 1 β.2.1

theorem alike_request (x : X) (u : F2) (β : RequestCoins n I) (z : I) (o : Option (Color n)) (γ γ' b : F2) :
    Alike (G.request x u β (((z, o), γ, γ'), b))
      (x, G.source.painting (G.shares u β) ((G.wire z).slot γ b), o.elim ∅ fun l => {(G.turn β z γ b)⁻¹ (endpoint l b)}) := by
  refine (alike_shuffle ..).trans (alike_iff.2 ⟨G.turn β z γ b, ?_⟩)
  simp only [lay, turn, Line.painting]
  cases ((G.wire z).slot γ b).1 with
  | none => simp [face]
  | some k =>
    simp only [Option.elim_some, Line.refresh, Line.deal_swap]
    refine Prod.ext rfl (Prod.ext (funext fun l => ?_) (by cases o <;> simp [shuffle_def]))
    ext p
    simp only [shuffle_def, recolor, Line.deal, face, shares, Finset.mem_biUnion, Finset.mem_image]
    grind

end Gadget
end SymmetricActions.Cards
