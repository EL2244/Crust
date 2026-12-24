import ConcreteGap.Protocol.Order

/-!
# The protocol

Alice publishes a string `t` and a first seed. In each stage the parties visit the buckets of one class, as in
`Conversation.lean`, and add masks from the current seed to everything that they say. They hash the common symbols that
they find to the next seed, and the last seed is the key.

This file defines the transcript and the key in terms of the coins and the conversation, and then says when a circuit
implements the protocol. Bob's order is in `Order.lean`, and the code, the masks and the hash function are in
`Extraction/Defs.lean`. All of these are formulas in the `Parameters`; none is merely shown to exist.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset Classical

/-- A function on a finite set, continued by a fixed value. -/
def continued {α β : Type} {s : Finset α} (f : s → β) (other : β) (x : α) : β := if h : x ∈ s then f ⟨x, h⟩ else other

/-! ## The secrets -/

namespace Layout
variable (L : Layout)

/-- All pairs of a stage and one of its buckets. -/
def visits : Finset (ℕ × ℕ) := {v ∈ range L.K ×ˢ range L.columns | v.2 < L.buckets v.1}

/-- The classes. -/
def classes : Finset (List F2) := (range L.K).image L.word

/-- The lists of decisions after which there is another switch. -/
def forks : Finset (List F2) := (range L.K).biUnion fun j => (range (L.depth j)).image fun n => (L.word j).drop (n + 1)

/-- All buckets of all classes. -/
def allBuckets : Finset (List F2 × ℕ) := {b ∈ L.classes ×ˢ range L.columns | b.2 < L.columns / 2 ^ b.1.length}

/-- The switches of one tile. -/
def switches : Finset (List F2 × ℕ) := {s ∈ L.forks ×ˢ range L.columns | s.2 < L.columns / 2 ^ (s.1.length + 1)}

/-- All bits that are sent in the stages. -/
abbrev Messages : Type := ∀ v : L.visits, Fin (L.talkLength v.1.1) → F2

/-- The private random choices of the parties, where Bob's orders are described by the type `O`. -/
abbrev Choices (O : Type) : Type :=
  -- Alice's positions.
  (L.visits → Point L.a) ×
  -- Bob's orders, and his spare tiles.
  ((L.allBuckets → O) × (L.visits → Point L.a)) ×
  -- Alice's labels, two affine forms for each bucket, and her spare bits.
  ((L.allBuckets × Fin 2 → Point L.a × F2) × ((Σ v : L.visits, Fin (L.label v.1.1).length) → F2)) ×
  -- Each party's settings of the switches, and its spare bits.
  (Party → (L.switches × Point L.a → F2) × ((Σ v : L.visits, Fin (L.depth v.1.1)) → F2))

set_option synthInstance.maxSize 512 in
instance {O : Type} [Finite O] : Finite (L.Choices O) := inferInstance

/-- The secrets that these choices give. -/
def secrets {O : Type} (order : O → Point L.a ≃ Point L.a) (r : L.Choices O) : Secrets L.a :=
  let (positions, (orders, spareTiles), (forms, spareLabels), switching) := r
  { position j β := continued positions 0 (j, β)
    order y β := continued (fun b => order (orders b)) (.refl _) (y, β)
    spareTile j β := continued spareTiles 0 (j, β)
    label y β x := continued (fun b => pad fun l => (forms (b, l)).1 ⬝ᵥ x + (forms (b, l)).2) 0 (y, β)
    spareLabel j β := continued (fun v => pad fun l => spareLabels ⟨v, l⟩) 0 (j, β)
    setting X s := continued (fun w => (switching X).1 (w, s.2)) 0 s.1
    spareTurn X j β := continued (fun v => pad fun n => (switching X).2 ⟨v, n⟩) 0 (j, β) }

end Layout

/-! ## The parameters -/

/-- The parameters of a stage. Its masks are `θ`-wise independent values in `maskField`. It packs the symbols from each
window of `μ 2^κ` buckets into `2^κ` entries of an array, and hashes the array. -/
structure StageParameters where
  maskField : Modulus
  (θ μ κ : ℕ)
  hash : Hash

/-- All parameters of the protocol. A row has `lam` blocks, and Bob draws his orders to within `2 ^ -W`. -/
structure Parameters extends Layout where
  code : BaseCode
  (lam W : ℕ)
  stage : ℕ → StageParameters

/-! ## One stage -/

/-- The entry of the array to which the symbol of the bucket `β` is added. Each window of `μ 2^κ` buckets has `2^κ`
entries, which the successful buckets take in rotation. -/
def entry (μ κ : ℕ) (successful : ℕ → Prop) (β : ℕ) : ℕ :=
  β / (μ * 2 ^ κ) * 2 ^ κ + #{β' ∈ range β | successful β'} % 2 ^ κ

/-- The symbols of the successful buckets among the first `N`, packed into an array with entries of `lam` bits. -/
def compact (N μ κ lam : ℕ) (successful : ℕ → Prop) (symbol : ℕ → ℕ → F2) (i : ℕ) : F2 :=
  ∑ β ∈ range N, if successful β ∧ entry μ κ successful β = i / lam then symbol β (i % lam) else 0

namespace Parameters
variable (p : Parameters)

/-- The bits of the public string: a row, a block in the row, and a place in the block. -/
abbrev Bit : Type := (Fin p.columns × Point p.a) × (Fin p.lam × Fin p.code.blockLength)

/-- The length of the public string. -/
def q : ℕ := p.columns * 2 ^ p.a * (p.lam * p.code.blockLength)

/-- The symbol at the position `z` of the row in the column `ρ` and the tile `x`. -/
def symbolAt (t : p.Bit → F2) (ρ : ℕ) (x z : Point p.a) : ℕ → F2 :=
  if h : ρ < p.columns then pad (p.code.symbol (fun i => t ((⟨ρ, h⟩, x), i)) z) else 0

/-- The length of the sampler seed of stage `j`. After the last stage its place is taken by the key. -/
def samplerLength (j : ℕ) : ℕ :=
  if j < p.K then p.talkLength j + ((p.stage j).θ - 1) * (p.stage j).maskField.degree else if j = p.K then 128 else 0

/-- The length of the hash seed of stage `j`. -/
def hashLength (j : ℕ) : ℕ := if j < p.K then (p.stage j).hash.seedLength else 0

/-- The length of the whole seed of stage `j`. -/
def seedLength (j : ℕ) : ℕ := p.samplerLength j + (p.hashLength j + p.samplerLength (j + 1))

/-- The seed of stage `j` consists of a sampler seed, a hash seed, and an offset for the next sampler seed. -/
protected abbrev Seed (j : ℕ) : Type :=
  (Fin (p.samplerLength j) → F2) × (Fin (p.hashLength j) → F2) × (Fin (p.samplerLength (j + 1)) → F2)

/-- A string, cut into the three parts of a seed. -/
def toSeed (j : ℕ) (x : ℕ → F2) : p.Seed j :=
  (fun i => x i, fun i => x (p.samplerLength j + i), fun i => x (p.samplerLength j + (p.hashLength j + i)))

/-- The masks that the sampler seed `π` gives to the buckets of stage `j`. -/
def masks (j : ℕ) (π : Fin (p.samplerLength j) → F2) : ℕ → Talk :=
  mask (p.stage j).maskField (p.stage j).θ (p.talkLength j) (pad π)

/-- The number of windows of stage `j`. -/
def windows (j : ℕ) : ℕ := p.buckets j / ((p.stage j).μ * 2 ^ (p.stage j).κ) + 1

/-- The number of field elements that hold the array of stage `j`. -/
def arrayLength (j : ℕ) : ℕ := p.windows j * 2 ^ (p.stage j).κ * p.lam / (p.stage j).hash.F.degree + 1

/-- The array of stage `j`, if `v β` is said about the bucket `β` after the conversation `c`. -/
def array (c : Conversation) (j : ℕ) (v : ℕ → Talk) (t : p.Bit → F2) : ℕ → F2 :=
  compact (p.buckets j) (p.stage j).μ (p.stage j).κ p.lam (fun β => p.Successful c j β (v β))
    fun β => p.symbolAt t (p.column j β (v β)) (p.tile (v β)) (p.position (v β))

/-- The hash of the array `Y` of stage `j`, under the hash seed `h`. -/
def digest (j : ℕ) (h : Fin (p.hashLength j) → F2) (Y : ℕ → F2) : p.Seed (j + 1) :=
  p.toSeed (j + 1) ((p.stage j).hash.apply (p.arrayLength j) (pad h) Y)

/-! ## The transcript and the key

In a run, `σ` is the first seed, `t` is the public string and `c` is the conversation. -/

/-- Each seed is the hash of the common symbols of the stage before, with the offset added to its first part. -/
def seed (σ : p.Seed 0) (t : p.Bit → F2) (c : Conversation) : ∀ j, p.Seed j
  | 0 => σ
  | j + 1 =>
    let (_, h, offset) := seed σ t c j
    let (π, rest) := p.digest j h (p.array c j (c j) t)
    (π + offset, rest)

/-- The key is the last seed. -/
def key (σ : p.Seed 0) (t : p.Bit → F2) (c : Conversation) : Fin 128 → F2 := fun i => pad (p.seed σ t c p.K).1 i

/-- What is said in stage `j` is sent under the masks from seed `j`. -/
def masked (σ : p.Seed 0) (t : p.Bit → F2) (c : Conversation) : p.Messages :=
  fun ⟨(j, β), _⟩ i => c j β i + p.masks j (p.seed σ t c j).1 β i

/-- The whole transcript: the first seed, the public string and the messages. -/
abbrev Transcript : Type := p.Seed 0 × (p.Bit → F2) × p.Messages

/-- All coins: the first seed, the public string and the private choices. -/
abbrev Coins : Type := p.Seed 0 × (p.Bit → F2) × p.Choices (OrderCoins p.a p.W)

/-- The secrets for the coins `r`. -/
def secretsOf (r : p.Coins) : Secrets p.a := p.secrets (fun o => (drawOrder o).toEquiv) r.2.2

/-- The circuit `P` implements the protocol. Its inputs give uniform coins, each of its public nodes carries a constant or a
fixed bit of the transcript, and both parties output the key. (There always is a conversation: see `exists_conversation`.) -/
def ImplementedBy (P : Protocol 128) : Prop :=
  ∃ (coins : (Fin P.coins → F2) → p.Coins) (shown : p.Transcript → P.PublicNode → F2),
    law coins = unif _ ∧ HasCirc shown 0 ∧ ∀ x c, p.IsConversationOf c (p.secretsOf (coins x)) →
      let σ := (coins x).1
      let t := (coins x).2.1
      P.transcript x = shown (σ, t, p.masked σ t c) ∧ ∀ X, P.key X x = p.key σ t c

end Parameters
end ConcreteGap
