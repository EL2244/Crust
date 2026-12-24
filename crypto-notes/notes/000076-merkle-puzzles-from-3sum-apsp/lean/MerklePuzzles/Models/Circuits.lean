import MerklePuzzles.Models.Circuits.Operations
import MerklePuzzles.Models.Realized
import Shared.Probability.Part

/-!
# Circuits are a model

The operations of a model have circuits of nearly linear size (`circuits`). This model measures the size in the
statements (`circuits_measures`): a routine on bits is a circuit, and conversely every circuit counts as a routine.

The paper wires the random choices of a reduction into its circuit. Here they come from fair coins among the inputs,
which makes the solver weaker and the theorems stronger.
-/

noncomputable section
namespace MerklePuzzles
open Circuits Complexity Cryptography Filter

namespace Circuits

/-! ## Strings of bits as arrays -/

theorem testBit_ofBits {m : ℕ} (x : BitString m) (i k : ℕ) :
    (Words.ofBits x i).testBit k = if h : i < m ∧ k = 0 then x ⟨i, h.1⟩ else false := by
  by_cases hi : i < m <;> by_cases hk : k = 0 <;> simp [Words.ofBits, Nat.testBit_bool_toNat, hi, hk, -Nat.testBit_zero]

theorem ofBits_le_one {m : ℕ} (x : BitString m) (i : ℕ) : Words.ofBits x i ≤ 1 := by
  unfold Words.ofBits
  split
  exacts [Bool.toNat_le _, Nat.zero_le _]

/-- Wires for the bits of a string hold it as an array. -/
theorem holds_ofBits {Γ : Type} {S : Set (Γ → F2)} {m : ℕ} {x : Γ → BitString m}
    (constants : ∀ b, wire (fun _ => b) ∈ S) (h : ∀ i, wire (x · i) ∈ S) :
    Holds S (allEntries fun γ => Words.ofBits (x γ)) := by
  refine ⟨constants, ?_⟩
  rintro _ ⟨i, rfl⟩ k
  simp only [testBit_ofBits]
  split
  exacts [h _, constants _]

/-- A coin is as good as an element of the field with two elements. -/
theorem law_coins (r : ℕ) : (law fun (coins : BitString r) i => F2.ofBool (coins i)) = unif (Str r) :=
  law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun c i => F2.toBool (c i), fun _ => by simp, fun _ => by simp⟩)

/-! ## A routine is a circuit -/

/-- The input and the coins of a circuit, as one array. -/
def inputArray {m r : ℕ} (γ : BitString m × Str r) : Words := .withCoins γ.1 fun i => F2.toBool (γ.2 i)

/-- The last digits of the first `l` entries. -/
def readOutput (l : ℕ) (y : Words) : BitString l := fun j => (y j).testBit 0

theorem readOutput_ofBits {l : ℕ} (y : BitString l) : readOutput l (.ofBits y) = y :=
  funext fun j => (testBit_ofBits y j 0).trans (dite_eq_left ⟨j.2, rfl⟩)

/-- Before its first gate, a circuit holds that array. -/
theorem holds_inputArray (m r : ℕ) : Holds (inputs (BitString m × Str r)) (allEntries inputArray) := by
  have constants (b : Bool) : wire (fun _ => b) ∈ inputs (BitString m × Str r) := .inr ⟨_, rfl⟩
  have even := holds_ofBits (x := Prod.fst) constants fun i => .inl ⟨.inl ⟨i, ()⟩, rfl⟩
  have odd := holds_ofBits (x := fun γ i => F2.toBool (γ.2 i)) constants
    fun i => .inl ⟨.inr ⟨i, ()⟩, funext fun γ => (F2.ofBool_toBool _).symm⟩
  refine ⟨constants, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only [inputArray, Words.withCoins]
  split
  exacts [even.2 _ ⟨i / 2, rfl⟩, odd.2 _ ⟨i / 2, rfl⟩]

theorem HasCircuits.hasCirc [Scale] {a : ℝ} {F : Routine} (h : HasCircuits a F) : ∃ s, Grows s a ∧
    ∀ N m r l, HasCirc (fun γ : BitString m × Str r => readOutput l (F N (inputArray γ))) (s N) := by
  obtain ⟨s, size, yields⟩ := h.gates _ (Grows.const 1).poly
  refine ⟨s, size, fun N m r l => ?_⟩
  have bits (γ : BitString m × Str r) (i : ℕ) : inputArray γ i ≤ 1 := by
    unfold inputArray Words.withCoins
    split <;> apply ofBits_le_one
  obtain ⟨n, le, T, gates, holds⟩ := yields N inputArray bits _ (holds_inputArray m r)
  exact ⟨n, le, T, gates, fun j => holds.2 _ ⟨j.1, rfl⟩ 0⟩

/-! ## A circuit is a routine -/

/-- Read the input from the even places and the coins from the odd places. -/
def readInput (m r : ℕ) (x : Words) : BitString m × Str r :=
  (fun i => (x (2 * i)).testBit 0, fun i => F2.ofBool ((x (2 * i + 1)).testBit 0))

/-- Spare coins are ignored. -/
theorem readInput_withCoins {m r t : ℕ} (le : r ≤ t) (x : BitString m) (coins : BitString t) :
    readInput m r (.withCoins x coins) = (x, fun i => F2.ofBool (coins (Fin.castLE le i))) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [readInput, Words.withCoins, testBit_ofBits, -Nat.testBit_zero]
  · simp [readInput, Words.withCoins, testBit_ofBits, -Nat.testBit_zero, show (2 * i.val + 1) / 2 = i by omega,
      i.2.trans_le le, Fin.castLE]

theorem HasCircuits.of_hasCirc [Scale] {m r l t : ℕ → ℕ} {a : ℝ}
    {g : ∀ N, BitString (m N) × Str (r N) → BitString (l N)} (hl : Grows l a) (ht : Grows t a)
    (h : ∀ N, HasCirc (g N) (t N)) : HasCircuits a fun N x => Words.ofBits (g N (readInput _ _ x)) where
  length := ⟨l, hl, fun N x i hi => dite_eq_right (by omega)⟩
  bounded _ _ := ⟨_, (Grows.const 1).poly, fun _ _ _ => ofBits_le_one _⟩
  gates _ _ := by
    refine ⟨t, ht, fun N Γ x _ S hS => ?_⟩
    -- Each input of the given circuit is a wire that is already there.
    obtain ⟨n, le, T, gates, outputs⟩ := hS.attach (h N) (fun γ => readInput _ _ (x γ)) <| by
      rintro (⟨i, _⟩ | ⟨i, _⟩)
      exacts [hS.2 _ ⟨2 * i, rfl⟩ 0, hS.2 _ ⟨2 * i + 1, rfl⟩ 0]
    exact ⟨n, le, T, gates, holds_ofBits (hS.mono gates.subset).1 fun i => outputs ⟨i, ()⟩⟩

end Circuits

/-- A constant output needs no gates. -/
theorem inSize_const {X Y : Type} [Written X] [Written Y] (y : Y) (S : ℝ) : InSize (fun _ : X => Law.pure y) S :=
  ⟨_, ⟨0, Nat.zero_le _, _, (IsProj.const (wires y)).hasCirc, fun _ => rfl⟩, fun _ => by simp [law]⟩

/-! ## The model -/

variable [Scale]

/-- Boolean circuits, with their size as the cost. -/
abbrev circuits : Model where
  Runs := HasCircuits
  mono := .mono
  comp := .comp
  const c := .single (Grows.const c).poly
  length := .single Grows.length.poly
  scale := .single Grows.scale.poly
  logScale := .single Grows.logScale.poly
  zip op _ _ _ := .zip op
  copy _ := .copy
  indices _ := .indices
  join _ := .join
  batch _ := .batch
  iterate _ := .iterate

attribute [local instance] circuits

section
variable {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] {A : ∀ N, X N → Law (Y N)} {a b : ℝ}

theorem Realized.inSize (h : Realized a A) (lt : a < b) : ∀ᶠ N in atTop, InSize (A N) ((scale N : ℝ) ^ b) := by
  obtain ⟨r, F, coins, runs, same⟩ := h
  obtain ⟨s, size, circuit⟩ := HasCircuits.hasCirc runs
  filter_upwards [same, size.le b lt, coins.grows.le b lt] with N same size coins
  refine ⟨_, ⟨r N, Nat.le_floor coins, _, (circuit N ..).mono (Nat.le_floor size), fun _ => rfl⟩, fun x => ?_⟩
  rw [law, ← law_coins]
  simpa only [law, Law.map_map, inputArray, F2.toBool_ofBool, readOutput_ofBits]
    using congrArg (Law.map · (readOutput (Written.length (Y N)))) (same x)

/-- The routine draws `t N` coins, since it cannot compute how many the circuit takes. -/
theorem Realized.of_inSize {T : ℕ → ℝ} {t : ℕ → ℕ} (output : Grows (fun N => Written.length (Y N)) a)
    (small : ∀ᶠ N in atTop, InSize (A N) (T N)) (clock : KnownLength t a) (le : ∀ᶠ N in atTop, T N ≤ t N) :
    Realized a A := by
  -- Choose a circuit for every length. At the small lengths any will do.
  have each (N : ℕ) : ∃ (r : ℕ) (_ : r ≤ t N)
      (g : BitString (Written.length (X N)) × Str r → BitString (Written.length (Y N))), HasCirc g (t N) ∧
      (InSize (A N) (T N) ∧ T N ≤ t N → ∀ x, (A N x).map wires = law fun ρ => g (wires x, ρ)) := by
    by_cases large : InSize (A N) (T N) ∧ T N ≤ t N
    · obtain ⟨⟨C, ⟨r, few, g, circuit, hg⟩, hC⟩, le⟩ := large
      have le := Nat.floor_le_of_le le
      exact ⟨r, few.trans le, g, circuit.mono le, fun _ x => (hC x).symm.trans (hg _)⟩
    · exact ⟨0, Nat.zero_le _, _, (IsProj.const fun _ => false).hasCirc, fun h => absurd h large⟩
  choose r few g circuit same using each
  refine ⟨t, _, clock, HasCircuits.of_hasCirc output clock.grows circuit, ?_⟩
  filter_upwards [small, le] with N small le x
  rw [← Law.map_map (A N x) wires Words.ofBits, same N ⟨small, le⟩, law, law, ← law_coins,
    law, ← law_restrict (Fin.castLE_injective (few N))]
  simp only [law, Law.map_map, readInput_withCoins (few N)]

end

/-- **The model `circuits` measures the size of circuits.** -/
theorem circuits_measures : Measures fun A S => ∀ᶠ N in atTop, InSize (A N) (S N) where
  cost _ _ := Realized.inSize
  realized _ output := .of_inSize output.grows

end MerklePuzzles
