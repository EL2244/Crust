import ShannonKEM.Quantum.Simulation.FrozenValues
import ShannonKEM.Quantum.Simulation.HiddenTags
/-!
# The runs of the solver

A run plays the game of a test, but with some values of the hash function taken from the constant `H₀`,
and with the messages hidden in the tags. On average over `H₀` this makes almost no difference.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Params
set_option exponentiation.threshold 600

section
variable {P : Params} {S u : ℕ} (split : Fin u ⊕ Fin P.m ≃ Fin 1088) (φ : P.Stage S → ℝ)

/-- A run with the public key `seed ⧺ y`, which adds `Δ` to the rows. -/
def frozenRun (seed : Seed) (y : Bits (Fin P.ℓA × Fin P.k)) (ζ : Seed) (xs : Fin S → P.Point)
    (x₀ : P.Point) (H₀ : P.Hash) (Δ : Changes P) : ℝ :=
  (unif P.Hash).ex fun R => (unif (Pads P u)).ex fun G =>
    φ (simulatedStage (addToRows (changeTags split seed (freeze seed xs x₀ H₀ R) G) seed Δ) (seed ⧺ y) ζ xs)

/-- The run for a key step. -/
def keyRun (seed ζ : Seed) (xs : Fin S → P.Point) (H₀ : P.Hash) (data : Bits P.KeyData) : ℝ :=
  frozenRun split φ seed (data ∘ inr) ζ xs 0 H₀ (matrixChanges H₀ seed fun c r => data (inl (c, r)))

/-- The run for a slot step. -/
def slotRun (n : Fin S) (seed ζ : Seed) (xs : Fin S → P.Point) (H₀ : P.Hash) (data : Bits P.SlotData) :
    ℝ :=
  frozenRun split φ seed (fun p => data (inl (inr p.1, p.2))) ζ xs (xs n) H₀
    (plantChanges H₀ seed (fun c r => data (inl (inl r, c))) (fun p => data (inl (inr p.1, p.2))) (xs n)
      fun s r => data (inr (s, r)))

end

variable {L : QuantumLevel} {S u : ℕ} {r : Resources} {f : L.Observer S} (hL : L.IsSpecified)
  (X : L.params.Implementation) (few : S ≤ 2 ^ 20) (hf : IsProgramWithin r f)
  (split : Fin u ⊕ Fin L.params.m ≃ Fin 1088) (focus : Focus S) (real : Bool) (seed ζ : Seed)
  (xs : Fin S → L.params.Point)
include hL few hf

/-- Freezing changes nothing on average, and the tags change very little. -/
theorem near_frozenRun (y x₀) (changes : L.params.Hash → Changes L.params)
    (blind : ∀ H H', SameOffTags seed H H' → changes H = changes H')
    (stored : ∀ H₀ R, changes (freeze seed xs x₀ H₀ R) = changes H₀) :
    Near (√(r.work / 2 ^ 339) + 1 / 2 ^ 160)
      ((unif L.params.Hash).ex fun H₀ =>
        frozenRun split (play X f focus real) seed y ζ xs x₀ H₀ (changes H₀))
      ((unif L.params.Hash).ex fun H =>
        play X f focus real (simulatedStage (addToRows H seed (changes H)) (seed ⧺ y) ζ xs)) := by
  have hidden := tags_are_hidden hL X few hf split focus real seed y ζ xs changes blind
  dsimp only at hidden
  rw [← ex_freeze (seed := seed) (xs := xs) (x₀ := x₀) (storable hL).chain] at hidden
  simpa only [stored, frozenRun] using hidden

/-- **The runs for a key step perform its test.** -/
theorem near_keyRun (data) : Near (√(r.work / 2 ^ 339) + 1 / 2 ^ 160)
    ((unif L.params.Hash).ex fun H₀ => keyRun split (play X f focus real) seed ζ xs H₀ data)
    (keyTest (play X f focus real) seed ζ xs data) := by
  simp only [keyRun, keyTest, withMatrix_eq]
  exact near_frozenRun hL X few hf split focus real seed ζ xs _ 0 (matrixChanges · seed _)
    (fun _ _ h => congrFun (matrixChanges_congr (storable hL) (h.alike 0).rows) _)
    fun _ _ => congrFun (matrixChanges_congr (storable hL) freeze_rows) _

/-- **The runs for a slot step perform its test.** -/
theorem near_slotRun (n data) : Near (√(r.work / 2 ^ 339) + 1 / 2 ^ 160)
    ((unif L.params.Hash).ex fun H₀ => slotRun split (play X f focus real) n seed ζ xs H₀ data)
    (slotTest (play X f focus real) n seed ζ xs data) := by
  simp only [slotRun, slotTest, plant_withMatrix]
  exact near_frozenRun hL X few hf split focus real seed ζ xs _ (xs n) (plantChanges · seed _ _ (xs n) _)
    (fun _ _ h => (h.alike _).plantChanges_eq (storable hL) ..)
    fun _ _ => (alike_freeze (storable hL).chain n).plantChanges_eq (storable hL) ..

end ShannonKEM.KEM.Simulation
