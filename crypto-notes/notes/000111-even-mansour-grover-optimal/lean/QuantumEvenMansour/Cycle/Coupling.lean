import QuantumEvenMansour.Ties.Indicator
import QuantumEvenMansour.Majority.Query

/-! # Coupling the two worlds when the cipher is queried classically

Only the values of the cipher that have been asked for need to be made true, so there is one pair of paths (a, b) for each
classical query. The real world reports the plaintext and the ciphertext of `a`. The ideal world reports the plaintext of `a`
with the ciphertext of `b`. The majorities of the pairs turn the second transcript into the first.

The paper names a pair by two plaintexts or two ciphertexts. We name it by two labels, so that whether pairs are disjoint
does not depend on the permutations, and queries in both directions are treated alike. -/

noncomputable section
namespace QuantumEvenMansour.Cycle
open Finset Equiv Majority Ties
open Fintype (card)
open scoped BigOperators
variable {X : Type} [Fintype X] [DecidableEq X] {r : ℕ} {μ : Finset (X × X)} {e : X × X}

/-! ## Sets of disjoint pairs -/

open Classical in
/-- All the sets of disjoint pairs. -/
def pairings (X : Type) [Fintype X] [DecidableEq X] : Finset (Finset (X × X)) := {μ | DisjointPairs μ}

theorem mem_pairings : μ ∈ pairings X ↔ DisjointPairs μ := by simp [pairings]

theorem sum_pairings_comm (T : Finset (X × X) → X × X → ℝ) :
    ∑ μ ∈ pairings X, ∑ e ∈ μ, T μ e = ∑ e, ∑ μ ∈ pairings X with e ∈ μ, T μ e :=
  sum_comm' fun μ e => by simp

theorem sum_pairings_le {T : Finset (X × X) → X × X → ℝ} {B : ℝ} (nonneg : 0 ≤ B)
    (h : ∀ e : X × X, e.1 ≠ e.2 → ∑ μ ∈ pairings X with e ∈ μ, T μ e ≤ B) :
    ∑ μ ∈ pairings X, ∑ e ∈ μ, T μ e ≤ card X ^ 2 * B := by
  rw [sum_pairings_comm]
  refine (sum_le_card_nsmul _ _ B fun e _ => ?_).trans (by simp [sq])
  by_cases same : e.1 = e.2
  · rwa [filter_false_of_mem fun μ hμ he => (mem_pairings.1 hμ).ne e he same, sum_empty]
  · exact h e same

/-- A sum over distinct values is at most the sum over all values. -/
theorem sum_comp_le {α β : Type} [Fintype β] {S : Finset α} (f : α → β) (injective : Set.InjOn f S) (T : β → ℝ)
    (nonneg : ∀ b, 0 ≤ T b) : ∑ a ∈ S, T (f a) ≤ ∑ b, T b := by
  classical
  rw [← sum_image injective]
  exact sum_le_univ_sum_of_nonneg nonneg

theorem sum_erase_le (e : X × X) (T : Finset (X × X) → ℝ) (nonneg : ∀ μ, 0 ≤ T μ) :
    ∑ μ ∈ pairings X with e ∈ μ, T (μ.erase e) ≤ ∑ μ ∈ pairings X, T μ := by
  rw [← sum_image (s := {μ ∈ pairings X | e ∈ μ}) (f := T) ((erase_injOn' e).mono fun _ hμ => (mem_filter.1 hμ).2)]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun μ hμ =>
    mem_pairings.2 ((mem_pairings.1 (mem_filter.1 hμ).1).mono (erase_subset e μ))) fun μ _ _ => nonneg μ

/-- The squared length of a function of the pairs and the paths. -/
def total (Φ : Finset (X × X) → Layers r X → ℝ) : ℝ := ∑ μ ∈ pairings X, 𝔼 H : Layers r X, Φ μ H ^ 2

/-! ## The two transcripts -/

variable [AddCommGroup X] (k : ℕ → X) (R : Finset (Fin r))

/-- The entry of round 0 that has the plaintext of the path `e.1` and the ciphertext of the path `e.2`. -/
def ends (H : Layers r X) (e : X × X) : X × X := (H (Fin.last r) e.2 + k r, H 0 e.1)

def idealTranscript (μ : Finset (X × X)) (H : Layers r X) : Table X := μ.image (ends k H)

def realTranscript (μ : Finset (X × X)) (H : Layers r X) : Table X := μ.image fun e => ends k H (e.1, e.1)

/-- The ideal transcript determines the pairs. -/
theorem sum_idealTranscript_le (S : Finset (Finset (X × X))) (T : Table X → Layers r X → ℝ) (nonneg : ∀ τ H, 0 ≤ T τ H) :
    ∑ μ ∈ S, 𝔼 H : Layers r X, T (idealTranscript k μ H) H ≤ ∑ τ, 𝔼 H : Layers r X, T τ H := by
  rw [← expect_sum_comm, ← expect_sum_comm]
  refine expect_le_expect fun H _ => sum_comp_le (idealTranscript k · H) (image_injective ?_).injOn (T · H) (nonneg · H)
  intro e e' same
  simpa [ends, Prod.ext_iff, and_comm] using same

/-- The ideal state `G` after the lie has been made true. This is the paper's Γ applied to Ĝ. -/
def corrected (G : Table X → Layers r X → ℝ) (μ : Finset (X × X)) : Layers r X → ℝ :=
  majorities R μ fun H => G (idealTranscript k μ H) H

variable {k R}

/-- After the majorities, the transcript that the attacker holds is the real one. -/
theorem corrected_eq (h : DisjointPairs μ) (G : Table X → Layers r X → ℝ) (H : Layers r X) :
    corrected k R G μ H = majorities R μ (G (realTranscript k μ H)) H := by
  refine Eq.trans ?_ (majorities_ends (R := R) h (fun first last => G (μ.image fun e => (last e.1 + k r, first e.1))) H)
  refine congrArg (majorities R μ · H) (funext fun H' => congrArg (G · H') (image_congr fun e he => ?_))
  simp only [ends, Perm.mul_apply, exchange_fst h he]

theorem corrected_sub (G G' : Table X → Layers r X → ℝ) (H : Layers r X) :
    corrected k R (fun τ H => G τ H - G' τ H) μ H = corrected k R G μ H - corrected k R G' μ H :=
  congrFun (map_sub (majorities R μ) (fun H => G (idealTranscript k μ H) H) fun H => G' (idealTranscript k μ H) H) H

theorem corrected_sum {ι : Type} [Fintype ι] (h : DisjointPairs μ) (a : Table X → ι → ℝ)
    (G : ι → Table X → Layers r X → ℝ) (H : Layers r X) :
    corrected k R (fun τ H => ∑ i, a τ i * G i τ H) μ H = ∑ i, a (realTranscript k μ H) i * corrected k R (G i) μ H := by
  simp only [corrected_eq h]
  generalize realTranscript k μ H = τ
  have : (fun H => ∑ i, a τ i * G i τ H) = ∑ i, a τ i • G i τ := by funext H; simp [Finset.sum_apply]
  simp only [this, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem total_corrected_le (odd : #R % 2 = 1) (G : Table X → Layers r X → ℝ) :
    total (corrected k R G) ≤ ∑ τ, 𝔼 H : Layers r X, G τ H ^ 2 := by
  simp only [total, corrected, expect_majorities_sq odd]
  exact sum_idealTranscript_le k _ (fun τ H => G τ H ^ 2) fun _ _ => sq_nonneg _

end QuantumEvenMansour.Cycle
