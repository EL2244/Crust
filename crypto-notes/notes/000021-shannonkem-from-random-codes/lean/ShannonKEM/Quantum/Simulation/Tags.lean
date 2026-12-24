import ShannonKEM.Hashing.Dependence
/-!
# The message in the tag

The solver chooses a hash function in which `m` bits of every tag are the message, under a pad that
it computes from the salt and the other bits of the same block. It can then decapsulate without the
secret key and without a search (`ReadingTags.lean`), and the attacker does not notice the change
(`HiddenTags.lean`).
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Params

-- `split` says which bits of the second block of the tag carry the message.
variable {P : Params} {u : ℕ} (split : Fin u ⊕ Fin P.m ≃ Fin 1088) (seed : Seed)

/-- The pad for each salt and each rest of a block. -/
abbrev Pads (P : Params) (u : ℕ) : Type := Bits (Fin 256 ⊕ Fin u) → Bits (Fin P.m)

/-- The sum of a chain has only 208 bits. -/
def IsShort (link : Bits (Fin 256)) : Prop := ∀ i : Fin 256, 208 ≤ i.1 → link i = 0

/-- The inputs that may ask for the second block of a tag. -/
def IsSecond (q : Bits P.HashInput) : Prop :=
  hashInput 5 1 seed (linkOf q) (pointOf q) = q ∧ IsShort (linkOf q)

/-- The bits of a block that do not carry the message. -/
def restOf (block : Bits (Fin 1088)) : Bits (Fin u) := fun i => block (split (inl i))

/-- The block with the given rest that carries the message of `x`. -/
def carrier (G : Pads P u) (x : P.Point) (rest : Bits (Fin u)) : Bits (Fin 1088) :=
  fun o => (rest ⧺ x ∘ inr + G (x ∘ inl ⧺ rest)) (split.symm o)

/-- **The change of the tags.** -/
def changeTags (H : P.Hash) (G : Pads P u) : P.Hash := fun q =>
  if IsSecond seed q then carrier split G (pointOf q) (restOf split (H q)) else H q

/-- The second block of the tag of a ciphertext. -/
def tagEnd (ct : P.Ciphertext) : Bits (Fin 1088) := fun o => tagOf ct ⟨768 + o, by omega⟩

/-- The message that the tag of a ciphertext carries. -/
def messageOf (G : Pads P u) (ct : P.Ciphertext) : Bits (Fin P.m) :=
  (fun j => tagEnd ct (split (inr j))) + G (saltOf ct ⧺ restOf split (tagEnd ct))

end ShannonKEM.KEM.Simulation
