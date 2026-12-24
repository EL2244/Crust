import ShannonKEM.Quantum.Simulation.Freezing
import ShannonKEM.Quantum.Simulation.HashQuery.Fingerprint
/-!
# The address of a query in the table

The frozen blocks lie in three streams: the rows, and the randomness and the masks of one challenge. An
input from one of these streams is known by its use and its block number. Any other input is sent to the
fingerprint of its point or pre-key, and the last bit of its address is 1.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.HashQuery
open Classical Sum Function Params
variable {Ω : Type} {P : Params} {R : Ω → RandomFunction} {K : Set (Item Ω)}
  (seed : Seed) (x₀ : P.Point) (H₀ : P.Hash)

/-- The whole answer to this input is frozen. -/
def IsBlock (q : Bits P.HashInput) : Prop := IsRowInput seed q ∨ IsStreamInput seed x₀ H₀ q

/-- The inputs differ at most in the number of the block. -/
def SameStream (q q' : Bits P.HashInput) : Prop :=
  useOf q = useOf q' ∧ seedOf q = seedOf q' ∧ linkOf q = linkOf q' ∧ pointOf q = pointOf q'

/-- The input lies in one of the three streams, and its block number fits into an address. -/
def InStreams (q : Bits P.HashInput) : Prop :=
  (blockOf q % 2 ^ 32 < 2 ^ 19 ∧ blockOf q < 2 ^ 47) ∧ (SameStream q (hashInput 1 0 seed 0 0) ∨
    SameStream q (coinsInput seed H₀ x₀ 0) ∨ SameStream q (masksInput P (tagStart seed H₀ x₀) 0))

/-- The number of the row, the block in that row, and the use. -/
def blockAddress (q : Bits P.HashInput) : ℕ :=
  blockOf q % 2 ^ 32 + 2 ^ 19 * (blockOf q / 2 ^ 32) + 2 ^ 34 * useOf q

def printAddress (print : Bits (Fin 42)) : Bits (Fin 43) :=
  fun i => (print ⧺ fun _ : Fin 1 => 1) (finSumFinEquiv.symm i)

def addressOf (print : P.Point ⊕ Seed → Bits (Fin 42)) (q : Bits P.HashInput) : Bits (Fin 43) :=
  if InStreams seed x₀ H₀ q then digits (blockAddress q) else printAddress (print (subjectOf q))

theorem printAddress_last (print) : printAddress print 42 = 1 := rfl

theorem printAddress_injective : Injective printAddress := fun _ _ h => funext fun i => by
  simpa only [printAddress, Equiv.symm_apply_apply, Sum.elim_inl] using
    congrFun h (finSumFinEquiv (inl i : Fin 42 ⊕ Fin 1))

variable {seed x₀ H₀} {q q' : Bits P.HashInput}

theorem IsBlock.inStreams (sizes : Sizes P) (h : IsBlock seed x₀ H₀ q) : InStreams seed x₀ H₀ q := by
  obtain ⟨-, -, -, rows, columns⟩ := sizes
  have same (use block seed link) (x : P.Point) :
      SameStream (hashInput use block seed link x) (hashInput use 0 seed link x) :=
    ⟨by simp, rfl, rfl, rfl⟩
  rcases h with ⟨fields, _⟩ | ⟨block, _, ⟨-, rfl⟩ | rfl⟩
  · exact ⟨by omega, .inl ⟨by simpa using fields.1, fields.2⟩⟩
  · exact ⟨by rw [coinsInput, blockOf_hashInput] <;> omega, .inr (.inl (same ..))⟩
  · exact ⟨by rw [masksInput, blockOf_hashInput] <;> omega, .inr (.inr (same ..))⟩

/-- The streams contain no query for which the run needs the entry of a point or a pre-key. -/
theorem InStreams.isBlock (h : InStreams seed x₀ H₀ q)
    (use : useOf q = 6 ∨ useOf q = 20 ∨ useOf q = 5 ∧ blockOf q = 0) : IsBlock seed x₀ H₀ q := by
  obtain ⟨-, h | h | h⟩ := h <;>
    simp only [SameStream, coinsInput, masksInput, useOf_hashInput, seedOf_hashInput, linkOf_hashInput,
      pointOf_hashInput] at h
  · omega
  · exact .inr ⟨0, by omega, .inl ⟨by omega, (eq_hashInput_iff (by omega)).2 ⟨h.1, by omega, h.2⟩⟩⟩
  · omega

theorem InStreams.ne_printAddress (h : InStreams seed x₀ H₀ q) (print) :
    digits (blockAddress q) ≠ printAddress print := fun same => by
  have last := (congrFun same 42).trans (printAddress_last print)
  have small : blockAddress q < 2 ^ 42 := by
    have := And.intro h.1 (prefix_lt q)
    unfold blockAddress
    omega
  exact absurd ((ite_eq_right (Bool.ne_true_of_eq_false (Nat.testBit_lt_two_pow small))).symm.trans last) (by decide)

theorem InStreams.eq_of_blockAddress (h : InStreams seed x₀ H₀ q) (h' : InStreams seed x₀ H₀ q')
    (same : (digits (blockAddress q) : Bits (Fin 43)) = digits (blockAddress q')) : q = q' := by
  have small := prefix_lt q'
  obtain ⟨use, block⟩ : useOf q = useOf q' ∧ blockOf q = blockOf q' := by
    have := And.intro (And.intro h.1 h'.1) (prefix_lt q)
    rw [digits_eq_iff, blockAddress, blockAddress, Nat.mod_eq_of_lt (b := 2 ^ 43) (by omega),
      Nat.mod_eq_of_lt (b := 2 ^ 43) (by omega)] at same
    omega
  refine ((eq_hashInput_iff small).2 ⟨use, block, ?_⟩).trans (hashInput_fields q')
  have agree {a b} (h : SameStream q a) (h' : SameStream q' b) (one : useOf a = useOf b → a = b) :
      seedOf q = seedOf q' ∧ linkOf q = linkOf q' ∧ pointOf q = pointOf q' := by
    obtain rfl := one (h.1.symm.trans (use.trans h'.1))
    simp only [h.2, h'.2, and_self]
  obtain ⟨-, h | h | h⟩ := h <;> obtain ⟨-, h' | h' | h'⟩ := h' <;>
    exact agree h h' (by simp [coinsInput, masksInput])

/-! ## The circuit -/

theorem decides_sameStream (sizes : Sizes P) (q' : Bits P.HashInput) :
    Decides R K 1111 70 (SameStream · q') := by
  have short := sizes.2.1
  let rest : (Fin 320 ⊕ Fin 256) ⊕ Fin 256 ⊕ Fin P.m → P.HashInput := Sum.map (Sum.map inr id) id
  refine ((decides_use _ (prefix_lt q').1).and (.equals 11 rest
    ((inr_injective.sumMap injective_id).sumMap injective_id) (fun i => q' (rest i))
    (by count_positions))).of_iff (by count_positions) fun q => and_congr_right' ?_
  rw [funext_iff, Sum.forall, Sum.forall, and_assoc]
  exact and_congr funext_iff.symm (and_congr funext_iff.symm funext_iff.symm)

theorem decides_inStreams (sizes : Sizes P) : Decides R K 3370 262 (InStreams seed x₀ H₀) :=
  have stream := decides_sameStream (R := R) (K := K) sizes
  (((decides_digits 4 27 13 0 (by omega)).and (decides_digits 4 55 9 0 (by omega))).and
    ((stream _).or ((stream _).or (stream _)))).of_iff (by omega)
    fun q => and_congr_left' (by have := prefix_lt q; omega)

/-- The digits of `blockAddress` are digits of the prefix. -/
theorem exists_places : ∃ place : Fin 43 → Fin 64, Injective place ∧ ∀ q : Bits P.HashInput,
    blockOf q % 2 ^ 32 < 2 ^ 19 ∧ blockOf q < 2 ^ 47 →
      ∀ i, q (inl (inl (inl (place i)))) = digits (blockAddress q) i := by
  refine ⟨fun i => ⟨if i.1 < 19 then 8 + i else if i.1 < 34 then 21 + i
    else if i.1 < 42 then i - 34 else 63, by split_ifs <;> omega⟩, fun i j h => Fin.ext ?_, fun q small i => ?_⟩
  · replace h := Fin.mk.inj h
    split_ifs at h <;> omega
  have use := (prefix_lt q).1
  obtain ⟨row, block, split, _, _⟩ : ∃ row block, blockOf q = row + 2 ^ 32 * block ∧ row < 2 ^ 19 ∧
      block < 2 ^ 15 := ⟨blockOf q % 2 ^ 32, blockOf q / 2 ^ 32, by omega⟩
  rw [prefix_eq q, blockAddress, show blockOf q % 2 ^ 32 = row by omega,
    show blockOf q / 2 ^ 32 = block by omega, split]
  clear small split
  dsimp only
  split_ifs
  · refine digits_eq_digits 8 0 19 ⟨by dsimp only; omega, Eq.trans (b := row) ?_ ?_⟩ <;> omega
  · refine digits_eq_digits 40 19 15 ⟨by dsimp only; omega, Eq.trans (b := block) ?_ ?_⟩ <;> omega
  · refine digits_eq_digits 0 34 8 ⟨by dsimp only; omega, Eq.trans (b := useOf q) ?_ ?_⟩ <;> omega
  · refine digits_eq_digits 63 42 1 ⟨by dsimp only; omega, Eq.trans (b := 0) ?_ ?_⟩ <;> omega

theorem makes_addressOf (sizes : Sizes P) (constants : HasConstants K) {print : _ → Bits (Fin 42)}
    (h : Makes R K 10600 860 fun _ (q : Bits P.HashInput) => print (subjectOf q)) :
    Makes R K 14200 1160 fun _ => addressOf seed x₀ H₀ print := by
  obtain ⟨place, distinct, spec⟩ := exists_places (P := P)
  refine ((decides_inStreams (seed := seed) (x₀ := x₀) (H₀ := H₀) sizes).ite
    (.field (fun i => inl (inl (inl (place i)))) fun _ _ h => distinct (by simpa using h))
    ((h.pair (.stored (constants.bits fun _ : Fin 1 => 1))).keep _
      (finSumFinEquiv (m := 42) (n := 1)).symm.injective) (by count_positions)).congr
    (by count_positions) fun _ q i => ?_
  rw [addressOf]
  split_ifs with inside
  exacts [spec q inside.1 i, rfl]

end ShannonKEM.KEM.Simulation.HashQuery
