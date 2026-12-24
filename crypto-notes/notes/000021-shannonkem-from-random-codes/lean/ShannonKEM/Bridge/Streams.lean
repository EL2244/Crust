import ShannonKEM.GeneralForm.Encryption
import ShannonKEM.Specification.Sampler.NearlyUniformVectors
import ShannonKEM.Hashing.KeyGeneration
/-!
# Blocks and streams

`GeneralForm/Encryption.lean` describes the scheme by finite lists of hash blocks, and
`Definitions/KEM.lean` by streams of bits. Both read the same matrix, slot strings, masks and
vectors.
-/
noncomputable section
namespace ShannonKEM.KEM.Bridge
open Sum Params
variable {P : Params} {n p : ℕ} (H : P.Hash)
attribute [local irreducible] Scheme.firstPassing

/-- The dimensions, in the form that the general theorem uses. -/
abbrev dimensions (P : Params) : Scheme.Parameters :=
  ⟨P.k, P.k, P.t, P.t, P.ℓA, P.ℓB, 99, P.m, P.slots + P.code.n, P.slots, P.κ, P.overlap⟩

theorem flat_blocks (f : ℕ → Bits (Fin 1088)) (h : p / 1088 < n) :
    flat (fun j : Fin n => f j) p = bitAt (f (p / 1088)) (p % 1088) := by
  have bit : p % 1088 < 1088 := by omega
  rw [flat, dite_eq_left ⟨h, bit⟩, bitAt_of_lt _ bit]

theorem flat_succ (c : Fin (n + 1) → Bits (Fin 1088)) (p : ℕ) :
    flat (fun j : Fin n => c j.succ) p = flat c (1088 + p) := by
  by_cases h : p / 1088 < n
  · rw [flat, flat, dite_eq_left (by omega), dite_eq_left (by omega)]
    exact congr (congrArg c (Fin.ext (by show p / 1088 + 1 = (1088 + p) / 1088; omega)))
      (Fin.ext (by show p % 1088 = (1088 + p) % 1088; omega))
  · rw [flat, flat, dite_eq_right (by omega), dite_eq_right (by omega)]

theorem flat_first (c : Fin (n + 1) → Bits (Fin 1088)) (h : p < 1088) : c 0 ⟨p, h⟩ = flat c p := by
  rw [flat, dite_eq_left (by omega)]
  exact congr (congrArg c (Fin.ext (by show 0 = p / 1088; omega)))
    (Fin.ext (by show p = p % 1088; omega))

/-! ## The rows -/

abbrev blocksPerRow (P : Params) : ℕ := (P.k + P.ℓA + 1087) / 1088

/-- All blocks of the matrix and the slot strings. -/
def rowBlocks (seed : Seed) (j : Fin ((P.k + P.slots) * blocksPerRow P)) : Bits (Fin 1088) :=
  H (hashInput 1 (j / blocksPerRow P + 2 ^ 32 * (j % blocksPerRow P)) seed 0 0)

theorem flat_rowBlocks (seed : Seed) {i : ℕ} (hi : i < P.k + P.slots) (hp : p < P.k + P.ℓA) :
    flat (rowBlocks H seed) (i * (blocksPerRow P * 1088) + p) =
      bitAt (H (hashInput 1 (i + 2 ^ 32 * (p / 1088)) seed 0 0)) (p % 1088) := by
  have inside : p / 1088 < blocksPerRow P := by unfold blocksPerRow; omega
  unfold rowBlocks
  generalize blocksPerRow P = J at inside ⊢
  have block : (i * (J * 1088) + p) / 1088 = p / 1088 + i * J := by rw [← Nat.mul_assoc]; omega
  have bit : (i * (J * 1088) + p) % 1088 = p % 1088 := by rw [← Nat.mul_assoc]; omega
  have rows : i * J + J ≤ (P.k + P.slots) * J := Nat.succ_mul i J ▸ Nat.mul_le_mul_right J hi
  rw [flat_blocks (fun j => H (hashInput 1 (j / J + 2 ^ 32 * (j % J)) seed 0 0)) (by omega), block,
    bit, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt inside,
    Nat.mod_eq_of_lt inside, Nat.zero_add]

theorem matrix_eq (seed : Seed) :
    (dimensions P).A (rowBlocks H seed) = fun r c => matrix H seed c r := by
  funext r c
  refine (flat_rowBlocks H seed (Nat.lt_add_right _ c.2) (Nat.lt_add_right _ r.2)).trans ?_
  simp only [matrix, Matrix.of_apply, row, Function.comp_apply, elim_inl, slice, Nat.zero_add]

theorem slotString_eq (seed : Seed) {s : ℕ} (hs : s < P.slots) :
    (dimensions P).slotString (rowBlocks H seed) s = row H seed (P.k + s) := by
  funext r
  cases r with
  | inl r =>
    refine (flat_rowBlocks H seed (Nat.add_lt_add_left hs _) (Nat.lt_add_right _ r.2)).trans ?_
    simp only [row, elim_inl, slice, Nat.zero_add]
  | inr r => exact flat_rowBlocks H seed (Nat.add_lt_add_left hs _) (Nat.add_lt_add_left r.2 _)

/-! ## The streams of a tag, of a key seed and of a point -/

theorem flat_hashStream (use : ℕ) (x : ℕ → Bit) {a b : Seed}
    (ha : ∀ i, a i = x i) (hb : ∀ i, b i = x (320 + i)) (hp : p / 1088 < n) : flat
    (Transform.hashStream H use n a (Transform.zeroPad b)) p = stream640 H use (slice x 0) p := by
  have first : a = slice (bitAt (slice x 0 : Bits (Fin 640))) 0 := funext fun i => by
    rw [ha, slice, bitAt_slice _ _ (by omega), Nat.zero_add, Nat.zero_add]
  have rest (i : ℕ) : bitAt b i = bitAt (slice x 0 : Bits (Fin 640)) (320 + i) := by
    by_cases h : i < 320
    · rw [bitAt_of_lt _ h, hb, bitAt_slice _ _ (by omega), Nat.zero_add]
    · rw [bitAt, bitAt, dite_eq_right h, dite_eq_right (by omega)]
  have second : (Transform.zeroPad b : P.Point) = (slice (bitAt
      (slice x 0 : Bits (Fin 640))) 320 ⧺ slice (bitAt (slice x 0 : Bits (Fin 640))) 576) := by
    funext i
    cases i with
    | inl i => exact rest i
    | inr i => exact (rest (256 + i)).trans (congrArg _ (by omega))
  rw [first, second]
  exact flat_blocks (fun j => H (hashInput use j _ 0 _)) hp

theorem link_eq (seed : Seed) (x : P.Point) : ∀ j, Transform.link H seed x j = link H seed x j
  | 0 => rfl
  | j + 1 => by rw [Transform.link, link_eq seed x j]; rfl

theorem chainSum_eq (seed : Seed) (x : P.Point) :
    Transform.chainSum H seed x P.κ = chainSum H seed x := by
  unfold chainSum
  induction P.κ with
  | zero => rfl
  | succ j ih => rw [Transform.chainSum, ih, link_eq, Finset.sum_range_succ]; rfl

/-! ## Keys -/

/-- The blocks to which the key seed is expanded. -/
def keyBlocks (master : Bits (Fin 1088)) : Fin ((dimensions P).keyBlocks + 1) → Bits (Fin 1088) :=
  Transform.hashStream H 4 _ (slice (bitAt master) 0) (Transform.zeroPad (slice (bitAt master) 320))

theorem flat_keyBlocks (master : Bits (Fin 1088)) (hp : p / 1088 < 100 * Scheme.blocksFor P.ℓA P.t +
    1) : flat (keyBlocks H master) p = stream640 H 4 (slice (bitAt master) 0) p :=
  flat_hashStream H 4 _ (fun _ => congrArg _ (Nat.zero_add _)) (fun _ => rfl) hp

theorem seed_eq (master : Bits (Fin 1088)) :
    Transform.first40 (keyBlocks H master 0) = (expand H master).seed := funext fun i => by
  refine (flat_first (keyBlocks H master) (show i.1 < 1088 by omega)).trans ?_
  rw [flat_keyBlocks H master (by omega)]
  exact congrArg (stream640 H 4 (slice (bitAt master) 0)) (Nat.zero_add _).symm

/-- The sampler reads only `64 t` bits for each vector. -/
theorem sample_eq (ht : 8 ≤ P.t) {ℓ : ℕ} (x y : ℕ → Bit) (start : ℕ)
    (h : ∀ p < 64 * (ℓ * P.t), x p = y (start + p)) :
    (fun i : Fin ℓ =>
      Scheme.vectorOfRanks (Slots.rank (P.k + P.k) P.t fun p => x (64 * (i * P.t) + p)) P.t) =
      P.sample y start := by
  refine funext fun i => Scheme.pick_congr _ fun j _ => Slots.rank_congr fun c hc => ?_
  have := Slots.reads ht hc
  have : i * P.t + P.t ≤ ℓ * P.t := Nat.succ_mul i P.t ▸ Nat.mul_le_mul_right P.t i.2
  rw [bitAt_slice _ _ (by omega), h _ (by omega)]

theorem keyVectors_eq (ht : 8 ≤ P.t) (master : Bits (Fin 1088)) :
    (dimensions P).keyVectors (fun j : Fin (dimensions P).keyBlocks => keyBlocks H master j.succ) =
      (expand H master).vectors := by
  simp only [Scheme.Parameters.keyVectors, expand, Slots.sampleKey]
  refine congrArg (Scheme.firstPassing (r := 99) (Slots.PassesOverlapTest P.overlap))
    (funext fun r => ?_)
  refine sample_eq ht (fun p => flat (fun j : Fin (dimensions P).keyBlocks =>
    keyBlocks H master j.succ) (1088 * Scheme.blocksFor P.ℓA P.t * r + p)) _ _ fun p hp => ?_
  have room : 64 * (P.ℓA * P.t) ≤ 1088 * Scheme.blocksFor P.ℓA P.t := by
    unfold Scheme.blocksFor; omega
  have draws := Nat.mul_le_mul_right (Scheme.blocksFor P.ℓA P.t) (Nat.le_of_lt_succ r.2)
  have : p < 64 * (P.ℓA * P.t) := hp
  rw [flat_succ, Nat.mul_assoc, Nat.mul_comm _ r.1, flat_keyBlocks H master (by omega)]
  exact congrArg _ (by omega)

end ShannonKEM.KEM.Bridge
