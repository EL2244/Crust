import ShannonKEM.Bridge.Streams
import ShannonKEM.Correctness.Noise
import ShannonKEM.GeneralForm.Bounds
/-!
# The two descriptions encrypt alike

The general theorem concerns a transform that is applied to an encryption scheme. For the scheme of
ShannonKEM it gives the public keys and ciphertexts of `Definitions/KEM.lean`, with the positions of
the tag named differently.
-/
noncomputable section
namespace ShannonKEM.KEM.Bridge
open Sum Params Correctness
open Scheme (Coding)
variable {P : Params} (H : P.Hash)

/-- The positions of a ciphertext in the general theorem, where the tag comes in two parts. -/
abbrev Layout (P : Params) : Type :=
  (Fin 256 ⊕ Fin 768) ⊕ Fin 1088 ⊕ (Fin P.ℓB × (Fin P.k ⊕ Fin P.ℓA) ⊕ Fin P.fill) ⊕ Fin 0

def position : Layout P → P.CiphertextPosition
  | inl (inl i) => inl i
  | inl (inr i) => inr (inl ⟨i, by omega⟩)
  | inr (inl i) => inr (inl ⟨768 + i, by omega⟩)
  | inr (inr (inl i)) => inr (inr i)
  | inr (inr (inr i)) => i.elim0

def layout : P.CiphertextPosition → Layout P
  | inl i => inl (inl i)
  | inr (inl i) => if h : i.1 < 768 then inl (inr ⟨i, h⟩) else inr (inl ⟨i - 768, by omega⟩)
  | inr (inr i) => inr (inr (inl i))

theorem comp_position_layout (ct : P.Ciphertext) : (ct ∘ position) ∘ layout = ct := by
  refine funext fun p => congrArg ct ?_
  rcases p with i | i | i
  · rfl
  · rw [layout]
    split
    · rfl
    · exact congrArg (fun i => inr (inl i)) (Fin.ext (by show 768 + (i.1 - 768) = i.1; omega))
  · rfl

theorem comp_position_inj {ct ct' : P.Ciphertext} : ct ∘ position = ct' ∘ position ↔ ct = ct' :=
  ⟨fun h => by rw [← comp_position_layout ct, h, comp_position_layout], congrArg (· ∘ position)⟩

/-- The blocks that are hashed from a tag. -/
def maskBlocks (tag : Bits (Fin 768)) : Fin (P.slots + P.code.n) → Bits (Fin 1088) :=
  Transform.hashStream H 2 _ (fun i => tag ⟨i, by omega⟩)
    (Transform.zeroPad fun i => tag ⟨320 + i, by omega⟩)

theorem streams_eq {short : Bits (Fin 768)} {tag : Bits (Fin 1856)} (h : ∀ i, short i =
    tag ⟨i, by omega⟩) : Scheme.streams P.code (maskBlocks H short) = masks H tag := by
  have inside (s i : ℕ) (hs : s < P.slots + P.code.n) (hi : i < 128) :
      ((if s < P.slots then Scheme.maskAt s else s * 1088) + i) / 1088 < P.slots + P.code.n := by
    generalize P.slots = slots at hs ⊢
    unfold Scheme.maskAt
    split <;> omega
  refine congrArg P.code.read (funext fun s => funext fun i => ?_)
  exact flat_hashStream H 2 (bitAt tag) (fun _ => (h _).trans (bitAt_of_lt _ _).symm)
    (fun _ => (h _).trans (bitAt_of_lt _ _).symm) (inside s i s.2 i.2)

/-- The blocks of the sender's randomness. -/
def coinBlocks (seed : Seed) (x : P.Point) (j : Fin (P.ℓB * P.t / 17 + 1 + 1 + 1)) :
    Bits (Fin 1088) :=
  H (hashInput 5 j seed (chainSum H seed x) x)

theorem flat_coinBlocks (seed : Seed) (x : P.Point) {p : ℕ} (h : p < 2176 + 64 * (P.ℓB * P.t) + 8) :
    flat (coinBlocks H seed x) p = coins H seed x p :=
  flat_blocks (fun j => H (hashInput 5 j seed (chainSum H seed x) x)) (by omega)

variable [Coding]

/-- The encryption scheme to which the general theorem applies. -/
abbrev general (P : Params) : Transform.Encryption P.m :=
  (Scheme.pad (dimensions P).encryption 0).withLongTag

/-- The sender uses the specified message code, and the sampler and the masks have room. -/
structure SameCode (P : Params) : Prop where
  slot : ∀ g μ j, Coding.slot (dimensions P) ((dimensions P).codeBlocks g) μ j =
    P.code.selectedSlot (Scheme.streams P.code g) μ j
  weight : 8 ≤ P.t
  vectors : P.ℓA ≤ 128

theorem coins_eq (seed : Seed) (x : P.Point) : (general P).coins H seed x = coinBlocks H seed x :=
  funext fun j => congrArg (fun s => H (hashInput 5 j.1 seed s x)) (chainSum_eq H seed x)

theorem preKey_eq (pk : P.PublicKey) (x : P.Point) :
    Transform.first40 ((general P).coins H (pk ∘ inl) x 0) = preKey H pk x :=
  funext fun i => (congrFun (congrFun (coins_eq H _ x) 0) _).trans <|
  (flat_first (coinBlocks H (pk ∘ inl) x) _).trans <|
  (flat_coinBlocks H _ x (by omega)).trans (congrArg _ (Nat.zero_add _).symm)

theorem encode_eq (same : SameCode P) (seed : Seed) {g : Fin (P.slots + P.code.n) → Bits (Fin 1088)}
    {tag : Bits (Fin 1856)} (hg : Scheme.streams P.code g = masks H tag)
    (μ : Bits (Fin P.m)) (j : Fin P.ℓB) : (dimensions P).encode (rowBlocks H seed) g μ j =
    row H seed (P.k + P.code.selectedSlot (masks H tag) μ j) + mask H tag
    (P.code.selectedSlot (masks H tag) μ j) := by
  have selected := (same.slot g μ j).trans (congrArg (P.code.selectedSlot · μ j) hg)
  have lt := selectedSlot_lt (masks H tag) μ j
  funext r
  rw [Scheme.Parameters.encode, selected]
  generalize P.code.selectedSlot (masks H tag) μ j = s at lt
  refine congr (congrArg HAdd.hAdd (congrFun (slotString_eq H seed lt) r)) ?_
  cases r with
  | inl r => rfl
  | inr i =>
    show flat g (Scheme.maskAt s + i) = masks H tag s (0 + i)
    rw [← hg, Nat.zero_add]
    have entry := flat_entry (fun (s : Fin (P.slots + P.code.n)) (i : Fin 128) =>
      flat g ((if s.1 < P.slots then Scheme.maskAt s else s.1 * 1088) + i))
      ⟨s, Nat.lt_add_right _ lt⟩ ⟨i, i.2.trans_le same.vectors⟩
    simp only [ite_eq_left lt] at entry
    exact entry.symm

theorem component_eq (same : SameCode P) (pk : P.PublicKey) (x : P.Point) (c : ℕ → Bit) {g : Fin
    (P.slots + P.code.n) → Bits (Fin 1088)} {blocks : Fin (P.ℓB * P.t / 17 + 1) → Bits (Fin 1088)}
    (hg : Scheme.streams P.code g = masks H (slice c 320)) (hc : ∀ p < 64 * (P.ℓB * P.t),
    flat blocks p = c (2176 + p)) (j : Fin P.ℓB) (r : Fin P.k ⊕ Fin P.ℓA) :
    (dimensions P).encryption.encrypt (rowBlocks H (pk ∘ inl)) (pk ∘ inr) g blocks (x ∘ inr)
    (inl (j, r)) = component (encryptWith H pk x c) j r := by
  let value (f : P.SecretVector) (encoded : Bits (Fin P.k ⊕ Fin P.ℓA))
      (A : Table (Fin P.k) (Fin P.k)) : Bit := Sum.elim (f ∘ inl) (fun _ => 0) r + encoded r + dotProduct
    (Sum.elim A (fun i c => pk (inr (i, c))) r) (f ∘ inr)
  have vectors : (dimensions P).senderVectors blocks = P.sample c 2176 :=
    sample_eq same.weight _ _ _ hc
  refine (congr (congr (congrArg value (congrFun vectors j))
    (encode_eq H same (pk ∘ inl) hg (x ∘ inr) j)) (matrix_eq H (pk ∘ inl))).trans ?_
  rw [component_encryptWith]
  exact (by decide : ∀ a b c : Bit, a + b + c = a + c + b) _ _ _

theorem encrypt_eq (same : SameCode P) (pk : P.PublicKey) (x : P.Point) :
    (general P).encryptWith H (pk ∘ inl) (pk ∘ inr) ((general P).coins H (pk ∘ inl) x) x =
      encrypt H pk x ∘ position := by
  refine (congrArg ((general P).encryptWith H (pk ∘ inl) (pk ∘ inr) · x) (coins_eq H _ x)).trans ?_
  have bits (p) := flat_coinBlocks H (pk ∘ inl) x (p := p)
  unfold encrypt
  generalize coinBlocks H (pk ∘ inl) x = z at bits
  generalize coins H (pk ∘ inl) x = c at bits
  have tag (i : Fin 768) : Transform.tag (z 0) i = c (320 + i) :=
    (flat_first z _).trans (bits _ (by omega))
  have rest (p : ℕ) (h : p < 64 * (P.ℓB * P.t) + 8) :
      flat (fun j : Fin (P.ℓB * P.t / 17 + 1) => z j.succ.succ) p = c (2176 + p) := by
    rw [flat_succ fun j => z j.succ, flat_succ z, bits _ (by omega), ← Nat.add_assoc]
  refine funext fun p : Layout P => ?_
  rcases p with (i | i) | i | (⟨j, r⟩ | i) | i
  · rfl
  · exact tag i
  · refine (flat_first (fun j : Fin (P.ℓB * P.t / 17 + 1 + 1) => z j.succ) i.2).trans ?_
    exact (flat_succ z _).trans ((bits _ (by omega)).trans (congrArg c (Nat.add_assoc 320 768 i)))
  · exact component_eq H same pk x c (streams_eq H (short := Transform.tag (z 0)) tag)
      (fun p h => rest p (by omega)) j r
  · have small : P.fill < 8 := Nat.mod_lt _ (by decide)
    refine (rest (64 * (P.ℓB * P.t) + (8 - P.fill) + i) (by have := i.2; omega)).trans
      (congrArg c ?_)
    simp only [Nat.add_assoc]
  · exact i.elim0

end ShannonKEM.KEM.Bridge
