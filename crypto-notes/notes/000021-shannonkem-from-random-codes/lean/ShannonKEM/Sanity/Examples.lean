import ShannonKEM.Hashing.Fields
import ShannonKEM.Sanity.Shake
/-!
# The scheme on the examples of the specification

The sampler, the overlap test and the tree hash are evaluated as they stand. For rows, masks and the
chain, SHAKE256 takes the place of the random oracle, on the inputs that the specification gives it.
-/
namespace ShannonKEM.KEM.Sanity
open Sum Params Keccak

/-- The bytes 0, 1, 2, ... -/
def counting (p : ℕ) : Bit := digit (p / 8) (p % 8)

/-- The specification's ranks for ShannonKEM-1, and a test vector for the longer last group of
ShannonKEM-3. -/
theorem sampler_examples :
    [0, 1, 8, 9].map (Slots.rank (2 * 63744) 248 counting) = [31495, 9522, 63488, 10037] ∧
    [320, 327, 328, 331].map (Slots.rank (2 * 108288) 332 counting) = [80562, 205025, 748, 111489] ∧
    (Scheme.vectorOfRanks (fun j => [1, 1, 2].getD j 0) 3 : Fin 3 ⊕ Fin 3 → Bit) =
      ![0, 1, 1] ⧺ ![0, 1, 0] := by
  decide +kernel

/-- Two vectors pass the overlap test at their exact values, and each bound can reject them. Six vectors
with a common one are always rejected. -/
theorem overlap_test_rejects :
    let e : Table (Fin 2) (Fin 4) := ![![1, 1, 1, 0], ![0, 1, 1, 0]]
    Slots.PassesOverlapTest ⟨11, 2, 2⟩ e ∧ ¬ Slots.PassesOverlapTest ⟨10, 2, 2⟩ e ∧
    ¬ Slots.PassesOverlapTest ⟨11, 1, 2⟩ e ∧ ¬ Slots.PassesOverlapTest ⟨11, 2, 1⟩ e ∧
    ∀ K, ¬ Slots.PassesOverlapTest K (1 : Table (Fin 6) (Fin 1)) := by
  refine ⟨?_, ?_, ?_, ?_, fun K h => absurd (h.1 0) (by decide +kernel)⟩ <;>
    unfold Slots.PassesOverlapTest <;> decide +kernel

/-- `shake256` on numbers. -/
def shakeOn (n : ℕ) (s : ℕ → Bit) : ℕ :=
  let blocks := (n + 5) / 1088 + 1
  blocks.rec 0 (absorbBlock (concat n s fun p => if p < 5 ∨ n + p + 1 = 1088 * blocks then 1 else 0))

/-- `tree` on numbers, with the leaves in one number. -/
def treeOn (domain id m : ℕ) (p : ℕ → Bit) (n : ℕ) (s : ℕ → Bit) : ℕ :=
  let header (node : ℕ) := concat 64 (digit (domain + 2 ^ 8 * id + 2 ^ 16 * node))
  let leaf (l : ℕ) := shakeOn (64 + 64 * ((n + 511) / 512)) <|
    header (l + 1) fun i => s (512 * (i / 64) + 64 * l + i % 64)
  first (pack 512 leaf 8) fun leaves => shakeOn (64 + m + 8 * 512) <|
    header 0 <| concat m p fun i => digit leaves (512 * (i / 512 % 8) + i % 512)

theorem tree_eq (domain id m p n s) :
    tree domain id m p n s = (ofNumber (treeOn domain id m p n s)).output := by
  have leaves (leaf : ℕ → ℕ) (i : ℕ) : digit (pack 512 leaf 8) (512 * (i / 512 % 8) + i % 512) =
      (ofNumber (leaf (i / 512 % 8))).output (i % 512) := by
    have position : 64 * (5 * (i % 512 / 320 % 5) + i % 512 / 64 % 5) + i % 512 % 64 = i % 512 := by omega
    simp only [State.output, State.bit, ofNumber, Vector.getElem_ofFn, position]
    rw [digit, digit, testBit_pack _ _ (Nat.mod_lt i (by decide)), decide_eq_true (by omega), Bool.true_and]
  have number (n s) : shake256 n s = ofNumber (shakeOn n s) := absorb_eq _ _
  simp only [tree, treeOn, first_eq, leaves, number]
  rfl

/-- The tree hash of the 200 bytes 00 01 02 ..., as for a public key, and after 64 such bytes, as for a
digest. -/
theorem tree_examples : ∀ p < 64,
    tree 19 0xb7 0 0 1600 (concat 1600 counting 0) p = digit 0xf4290f008fd8a93a p ∧
    tree 24 0xb7 512 counting 1600 (concat 1600 counting 0) p = digit 0x433cf3b5abc84a8d p := by
  intro p hp
  rw [tree_eq, tree_eq]
  conv => enter [1, 1, 2]; rw [← Nat.zero_add p]
  conv => enter [2, 1, 2]; rw [← Nat.zero_add p]
  exact ⟨output_ofNumber 0 (by decide +kernel) (by decide) p hp,
    output_ofNumber 0 (by decide +kernel) (by decide) p hp⟩

/-- The length and the bits of the specified input of SHAKE256 that a hash input of ShannonKEM-1 names,
and the number of the block of output: for a row, a mask, and otherwise a link of the chain. -/
def specifiedInput (q : Bits shannonKEM1.HashInput) : ℕ × (ℕ → Bit) × ℕ :=
  let start (domain : ℕ) (s : ℕ → Bit) := concat 16 (digit (domain + 256 * 0xb7)) (concat 320 (bitAt (seedOf q)) s)
  let salt := concat 256 (bitAt (pointOf q ∘ inl))
  let message := bitAt (pointOf q ∘ inr)
  if useOf q = 1 then (368, start 26 (digit (blockOf q)), blockOf q / 2 ^ 32)
  else if useOf q = 2 then (688, start 18 (salt (concat 64 message (digit (blockOf q)))), 0)
  else (960, start 30 (salt (concat 144 message (concat 16 (digit (blockOf q)) (bitAt (linkOf q))))), 0)

/-- That block. -/
def shake : shannonKEM1.Hash := fun q i =>
  (permute^[(specifiedInput q).2.2] (shake256 (specifiedInput q).1 (specifiedInput q).2.1)).output i

theorem iterate_permute (a : ℕ) : ∀ j, permute^[j] (ofNumber a) =
    ofNumber (j.rec a fun _ b => roundConstants.foldl roundOn b)
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply', iterate_permute a j, permute_ofNumber]

/-- 64 bits of a block, from a computation on numbers. -/
local macro "evaluate_block " start:term : tactic => `(tactic| (
  intro p hp
  rw [bitAt, dite_eq_left (by omega), shake, shake256, absorb_eq, iterate_permute]
  exact output_ofNumber $start (by decide +kernel) (by decide) p hp))

/-- The salt and the message of test vector 0, and its matrix seed. -/
def point₀ : shannonKEM1.Point :=
  slice (digit 0xeeed8a50174d019ce431ce7535db7a0dced59e46ecd0bf6ef2bd3f1e073de588) 0 ⧺
    slice (digit 0xa50bb077b6b82d15e3ead21c93ace27684a9) 0

@[inherit_doc point₀]
def seed₀ : Seed :=
  slice (digit 0x592f0d69c5620afd7678269580fa251d28a0f169851413e8250767ff537ee771527db459295ac712) 0

/-- Row 1 in its first and second block and the mask of slot 77, for the seed and the tag 00 01 02 ...,
and the first link and share of test vector 0. -/
theorem hashed_examples : ∀ p < 64,
    bitAt (row shake (slice counting 0) 1 ∘ inl) p = digit 0xf7d2166632ddd3fc p ∧
    bitAt (row shake (slice counting 0) 1 ∘ inl) (1088 + p) = digit 0x7c09da5ac142c4f3 p ∧
    bitAt (mask shake (slice counting 0) 77 ∘ inr) p = digit 0xc099eeb35ce69755 p ∧
    bitAt (link shake seed₀ point₀ 1) p = digit 0x6d19b6031abb4a4e p ∧
    bitAt (piece 208 (shake (hashInput 6 0 seed₀ 0 point₀))) p = digit 0xa35bef73651bf484 p := by
  let tag := bitAt (slice counting 0 : Bits (Fin 1856))
  let short := bitAt (slice tag 0 : Bits (Fin 640))
  have places (H : shannonKEM1.Hash) : ∀ p < 64,
      bitAt (row H (slice counting 0) 1 ∘ inl) p = bitAt (H (hashInput 1 1 (slice counting 0) 0 0)) (0 + p) ∧
      bitAt (row H (slice counting 0) 1 ∘ inl) (1088 + p) =
        bitAt (H (hashInput 1 (1 + 2 ^ 32) (slice counting 0) 0 0)) (0 + p) ∧
      bitAt (mask H (slice counting 0) 77 ∘ inr) p =
        bitAt (H (hashInput 2 13 (slice short 0) 0 (slice short 320 ⧺ slice short 576))) (128 + p) ∧
      bitAt (link H seed₀ point₀ 1) p = bitAt (H (hashInput 6 0 seed₀ 0 point₀)) (0 + p) ∧
      bitAt (piece 208 (H (hashInput 6 0 seed₀ 0 point₀))) p =
        bitAt (H (hashInput 6 0 seed₀ 0 point₀)) (208 + p) := by
    intro p hp
    interval_cases p <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  intro p hp
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := places shake p hp
  rw [h₁, h₂, h₃, h₄, h₅]
  clear h₁ h₂ h₃ h₄ h₅
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> revert p
  · evaluate_block 0
  · evaluate_block 0
  · evaluate_block 128
  · evaluate_block 0
  · evaluate_block 208

end ShannonKEM.KEM.Sanity
