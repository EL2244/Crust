import Mathlib
import ThreeXors.IndependentFactors.QuadraticGenerator.PseudorandomnessFromHintProblem
import ThreeXors.IndependentFactors.QuadraticGenerator.SizesOfIndexSets
import ThreeXors.IndependentFactors.QuadraticGenerator.SpacesFromWindowLists
import ThreeXors.IndependentFactors.QuadraticGenerator.WindowsAgreeWithLabels
import ThreeXors.IndependentFactors.QuadraticGenerator.WindowsSatisfyInclusions
import ThreeXors.IndependentFactors.ShallowCircuit.FamiliesOfAffineForms
import ThreeXors.IndependentFactors.ShallowCircuit.MonotonicityOfCarrying
import ThreeXors.IndependentFactors.Share.FromPadsAndRows
import ThreeXors.ThinTables.Windows.RelabelingSetSystems
import ThreeXors.ThreeObjects.HintProblem.ReductionsBetweenHintProblems
import Foundations.Circuit.Bilinear
import Foundations.Math.Binomial
import Foundations.Math.BorderedDet
import Foundations.Math.Codes
import Foundations.Math.Hasse
import Foundations.Math.PolyFun
import Foundations.Math.ReedSolomon
import Foundations.Math.Triangular
import Foundations.Math.TwoPow
import Foundations.PolyTime.Bits.Linear
import Foundations.PolyTime.Bridge.FormulaProgram
import Foundations.PolyTime.Circuit.Advice
import Foundations.PolyTime.Circuit.LevelsClassW
import Foundations.PolyTime.Program.Small
import Foundations.PolyTime.Search.Interpolation
import Foundations.PolyTime.Search.Kernel
import Foundations.Prob.Hits
import Foundations.Prob.Sample
import Foundations.Prob.SharedCirc
import Foundations.Prob.Transpose

/-! # The quadratic generator is pseudorandom

Theorem 21.32(b) (`exists_law_holds`). The hypotheses are pads, secure row schemes, the selection of tables by hidden
bits and a hard hint problem (`Supply`). The first two make the four constituents secure. The setting is good by Lemma
21.31, so the reduction of Theorem 21.22 applies. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Filter Notions Pke.Keys

/-- The selection of tables stays possible with more gates, a larger size and weaker security. -/
theorem CarriesAll.mono {R V P X Car : Type} [Bits R] [Fintype V] [Bits P] [Finite P] [Nonempty P] [Fintype X]
    [Fintype Car] {φ : R × (V → F2) → V → P} {pair : Car → V × V} {g g' Z Z' s s' : ℕ} {ε ε' : ℝ}
    (h : CarriesAll φ X Car pair g Z s ε) (hg : g ≤ g') (hZ : Z ≤ Z') (hs : s' ≤ s) (hε : ε ≤ ε') :
    CarriesAll φ X Car pair g' Z' s' ε' := fun win =>
  let ⟨w, item, gates, h⟩ := h win
  ⟨w, item, gates.trans hg, h.mono hZ hs hε⟩

end Pke.IndependentFactors

namespace Pke.IndependentFactors.Quad

open Pke.Keys Classical

variable {Nd X R V P : Type} [Fintype Nd] [Fintype X] [DecidableEq X] [Bits R] [Fintype V] [Bits P] [Finite P]
  [Nonempty P]

/-- The skeleton is secure: (Skel-pads), (Skel-rows) and (Skel-hint) of Definition 21.27, for a tree whose pads have at
least one product. -/
structure Supply {C : Codes} (σ : System Nd C X) (J Jx : Type) [Fintype J] [Fintype Jx] (lam : ℕ)
    (φ : R × (V → F2) → V → P) (v₀ : V) (idx Z s : ℕ) (ε : ℝ) : Prop where
  inner : Nonempty (σ.padTree J σ.last lam).Node
  pad : ∃ idx' size, (σ.padTree J σ.last lam).Holds idx' size s ε
  rows : ∀ d ≤ σ.last, ∀ D Sg S, Disjoint D Sg → (rows (σ.padTree J d lam) V Jx D Sg S).Holds idx s ε
  carries : CarriesAll φ X (Item V ((σ.padTree J σ.last lam).Node × (σ.padTree J σ.last lam).Node)) (·.1)
    (Fintype.card Jx) Z s ε
  hard : ¬Solved φ v₀ s ε

/-- The hypotheses do not depend on the labels of the coordinates. -/
theorem Supply.relabel {C C₀ : Codes} {σ : System Nd C X} {J Jx : Type} [Fintype J] [Fintype Jx] {lam : ℕ}
    {φ : R × (V → F2) → V → P} {v₀ : V} {idx Z s : ℕ} {ε : ℝ} (h : Supply σ J Jx lam φ v₀ idx Z s ε)
    (f : X → C₀.Label) : Supply (relabel σ f) J Jx lam φ v₀ idx Z s ε :=
  ⟨h.inner, h.pad, h.rows, h.carries, h.hard⟩

/-- The generator of Theorem 21.32, with one component for each role and name. -/
noncomputable def Frame.law {J Jx : Type} [Fintype J] [Fintype Jx] {C : Codes} {b : ℕ} (Φ : Frame Nd J V Jx C b)
    (lam : ℕ) {σ : System Nd (template C b) X} (Λ : Levels σ) :
    Quadratic X (Ty b) (Option (Ty b × Fin 2) × (Fin Φ.len → C.Chunk)) :=
  ⟨Prod.fst, fun c => (Φ.lists lam Λ c.1).window c.2⟩

/-- A loss of at most `Z ^ k` hybrids, as a bound on the advantage. -/
private theorem mul_le_pow_mul {n Z k : ℕ} {ε : ℝ} (h : n ≤ Z ^ k) (hε : 0 ≤ ε) : n * ε ≤ Z ^ k * ε :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) hε

namespace Frame
variable {J Jx : Type} [Fintype J] [Fintype Jx] {C : Codes} {b : ℕ} {Φ : Frame Nd J V Jx C b} {lam : ℕ}
  {σ : System Nd (template C b) X} {Λ : Levels σ} {Z s : ℕ} {ε : ℝ}

/-- Security on the spaces of the setting gives security of the generator with named components. All windows are large,
so the space of Y₀ contains the other spaces and Lemma 21.20 applies. -/
theorem holdsOn_law (top : Λ.B = b + 1) (h : QuadraticOn (Φ.setting lam Λ).words s ε) :
    (Φ.law lam Λ).HoldsOn ∅ s ε := by
  have : Nonempty C.Chunk := ⟨Φ.tag false⟩
  have words := h.reindex ((Equiv.refl _).sumCongr (Φ.letterEquiv lam Λ))
  replace words := funext (Φ.words_eq lam Λ) ▸ words
  refine words.holdsOn_window fun o => (sup_le (iSup_le fun γ => Bl_le_span ?_) (Bl_le_span ?_)).trans
    (Φ.space_terms σ none).ge
  · exact (Φ.all_short lam Λ top o γ).mono le_top le_rfl subset_rfl subset_rfl
  · exact ⟨∅, .empty, Finset.subset_univ _⟩

variable {idx idx' size : ℕ} (hZ : Fintype.card C.Chunk ^ Φ.len ≤ Z) (pad : (Φ.tree lam Λ).Holds idx' size s ε)
  (hε : 0 ≤ ε)
include hZ pad hε

/-- Pads make the opening secure. -/
theorem opening_holds : (Φ.opening lam Λ).Holds s (Z ^ 6 * ε) := by
  have large := large hZ
  have steps := three_pow_le hZ
  have cm : Fintype.card ((Φ.tree lam Λ).Node × (Φ.tree lam Λ).Node) ≤ Z := card_summands_le hZ lam Λ
  have : 1 + 3 ^ Φ.M * (2 * Fintype.card ((Φ.tree lam Λ).Node × (Φ.tree lam Λ).Node)) ≤ Z ^ 6 := by
    monomial_bound large
  exact ((Φ.along lam Λ).holds pad _).mono le_rfl (le_of_eq_of_le (by push_cast; ring) (mul_le_pow_mul this hε))

/-- Pads make the copy of the unknown terms secure. -/
theorem joining_holds [Nonempty (Φ.tree lam Λ).Node] : (Φ.joining lam Λ).copy.Holds s (Z ^ 6 * ε) := by
  have large := large hZ
  have cm := card_summands_le hZ lam Λ
  have pairs := card_le hZ ((Φ.wordCm lam Λ).prod (Φ.wordCm lam Λ)) Φ.le_len
  have : 2 * Fintype.card (Φ.Cm lam Λ × Φ.Cm lam Λ) + 2 * Fintype.card (Φ.Cm lam Λ) ≤ Z ^ 6 := by monomial_bound large
  exact ((Φ.joining lam Λ).holds pad).mono le_rfl (le_of_eq_of_le (by push_cast; ring) (mul_le_pow_mul this hε))

/-- Pads make the copy of the shares secure. -/
theorem sides_holds : (Φ.sides lam Λ).copy.Holds s (Z ^ 6 * ε) := by
  have large := large hZ
  have products := card_input_shares_le hZ lam Λ
  have : 2 * Z ≤ Z ^ 6 := by monomial_bound large
  exact ((Φ.sides lam Λ).holds pad (fun _ => (Fintype.card_subtype_le _).trans products)
    fun _ => (Fintype.card_subtype_le _).trans products).mono le_rfl
    (le_of_eq_of_le (by push_cast; ring) (mul_le_pow_mul this hε))

/-- Pads and rows make the sharing secure. -/
theorem share_holds
    (law : ∀ d ≤ σ.last, ∀ D Sg S, Disjoint D Sg → (rows (σ.padTree J d lam) V Jx D Sg S).Holds idx s ε)
    (few : Fintype.card C.Chunk ^ (7 * Φ.m + 3) ≤ 2 ^ idx) :
    (Φ.share lam Λ).Holds (fun _ _ => True) s (Z ^ 6 * ε) := by
  have large := large hZ
  have stages := stages_le hZ
  have names := card_chunk_pow_le hZ (Φ.width_le_len lam Λ)
  have : 3 * b * (Fintype.card C.Chunk ^ (Φ.fall lam Λ).width b (Φ.m + Φ.m + 4 * Φ.m)) ^ 2 * 2 ≤ Z ^ 6 := by
    monomial_bound large
  refine ((Φ.fall lam Λ).holds_fall _ _ hε hε pad (fun b' _ => law _ (Λ.dep_le _)) fun b' _ => .trans ?_ few).mono
    (fun _ _ => id) le_rfl ?_
  · exact add_succ_le_pow Φ.two_le_card_chunk ((Φ.fall lam Λ).card_row_le b') (((Φ.fall lam Λ).card_col_le b').trans
      (Nat.pow_le_pow_right (two_pos.trans_le Φ.two_le_card_chunk) (by dsimp only; omega)))
  · exact le_of_eq_of_le (by push_cast; ring) (mul_le_pow_mul this hε)

end Frame

/-- **Theorem 21.32(b).** For any labels over the template, a secure skeleton gives a secure generator. The loss is a
fixed power of a bound `Z` on the numbers of points and of names. -/
theorem exists_law_holds : ∃ k : ℕ, ∀ {Nd J Jx X R V P : Type} [Fintype Nd] [Fintype J] [Fintype Jx] [Fintype X]
    [DecidableEq X] [Bits R] [Fintype V] [Bits P] [Finite P] [Nonempty P] {C : Codes} {b : ℕ}
    (Φ : Frame Nd J V Jx C b) (lam : ℕ) {σ : System Nd (template C b) X} (Λ : Levels σ) {φ : R × (V → F2) → V → P}
    {v₀ : V} {idx Z s s' : ℕ} {ε : ℝ}, Λ.B = b + 1 → Supply σ J Jx lam φ v₀ idx Z s ε →
    Fintype.card C.Chunk ^ (7 * Φ.m + 3) ≤ 2 ^ idx → 2 ^ Fintype.card X ≤ Z → Fintype.card C.Chunk ^ Φ.len ≤ Z →
    s' + Z ^ k ≤ s → (Φ.law lam Λ).HoldsOn ∅ s' (Z ^ k * ε) := by
  obtain ⟨k, law⟩ := good_setting_is_secure
  refine ⟨6 * k + 6, fun {Nd J Jx X R V P} _ _ _ _ _ _ _ _ _ _ C b Φ lam σ Λ φ v₀ idx Z s s' ε top
    ⟨inner, ⟨_, _, pad⟩, rows, carries, hard⟩ few points hZ hs => Frame.holdsOn_law top ?_⟩
  -- The advantage is not negative, since some pad achieves it.
  obtain ⟨u⟩ := pad.single (fun _ : Unit => ∅) fun _ _ => ∅
  have hε := (u.hides ()).nonneg
  have large := Frame.large hZ
  have count := Frame.count_le hZ lam Λ
  have loss : ε ≤ Z ^ 6 * ε := by simpa using mul_le_pow_mul (Nat.one_le_pow 6 Z (by omega)) hε
  -- Apply Theorem 21.22 to the chosen setting, with the bound Z⁶ and the advantage Z⁶ ε.
  have main := law (Φ.setting lam Λ) φ v₀ (Z := Z ^ 6) (s' := s') (Φ.good lam Λ top) (Frame.opening_holds hZ pad hε)
    (Frame.joining_holds hZ pad hε) (Frame.sides_holds hZ pad hε) (Frame.share_holds hZ pad hε rows few)
    (carries.mono le_rfl (by monomial_bound large) le_rfl loss) (fun h => hard (h.mono le_rfl loss))
    (by monomial_bound large)
    (le_trans (by rw [← pow_mul]; exact Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) (by omega)) _) hs)
  rwa [Nat.cast_pow, ← mul_assoc, ← pow_mul, ← pow_add] at main

end Pke.IndependentFactors.Quad
