import QuantumEvenMansour.Cycle.Coupling

/-! # The error of a permutation query (Lemma 13.4)

The error is a sum over the pairs, and each pair must be joined by an entry of the transcript. -/

noncomputable section
namespace QuantumEvenMansour.Cycle
open Finset Equiv Majority Ties
open Fintype (card)
open scoped BigOperators
variable {X : Type} [DecidableEq X] {r : ℕ} {R : Finset (Fin r)}

/-- A parameter on which all the swaps act alike can be held fixed. -/
theorem majority_apply_comp {β : Type} {e : X × X} {T T' : Layers r X → β}
    (h : ∀ c H, T (twist c (swap e.1 e.2) H) = T' H) (G : β → Layers r X → ℝ) (H : Layers r X) :
    majority R e (fun H => G (T H) H) H = majority R e (G (T' H)) H := by
  have restrict (f : Layers r X → ℝ) := congrFun (majority_mul (R := R) (e := e) (u := fun H' => ind (T H' = T' H))
    (u' := fun H' => ind (T' H' = T' H)) (fun c H' => by simp only [h]) f) H
  simp only [ind_true, one_mul] at restrict
  rw [← restrict, ← restrict (G _)]
  exact congrArg (majority R e · H) (funext fun H' => ind_mul_congr fun same => by rw [same])

variable [Fintype X] [AddCommGroup X]

/-- The commutator of the majorities with a query at `x`. -/
def queryError (k : ℕ → X) (R : Finset (Fin r)) (x : Point (Fin r) X) (φ : X → ℝ) (G : Table X → Layers r X → ℝ)
    (μ : Finset (X × X)) : Layers r X → ℝ :=
  commutatorWith (majorities R μ) (phase k x φ) fun H => G (idealTranscript k μ H) H

/-- Suppose that only the part `S e τ` of the state can upset the vote of the pair `e`. -/
theorem total_queryError_le (odd : #R % 2 = 1) {k : ℕ → X} {x : Point (Fin r) X} {φ : X → ℝ} (hφ : ∀ y, |φ y| ≤ 1)
    {G : Table X → Layers r X → ℝ} (S : X × X → Table X → Layers r X → ℝ) {B : ℝ} (nonneg : 0 ≤ B)
    (same : ∀ e τ, commutatorWith (majority R e) (phase k x φ) (G τ) = commutatorWith (majority R e) (phase k x φ) (S e τ))
    (small : ∀ e : X × X, e.1 ≠ e.2 → ∑ τ, 𝔼 H : Layers r X, (ind (ends k H e ∈ τ) * S e τ H) ^ 2 ≤ B) :
    total (queryError k R x φ G) ≤ card X ^ 2 * (4 * B) := by
  unfold total queryError
  rw [sum_congr rfl fun μ hμ => expect_commutator_majorities_sq k x φ odd (mem_pairings.1 hμ) _]
  refine sum_pairings_le (by positivity) fun e ne => ?_
  have each (μ : Finset (X × X)) (he : e ∈ μ) :
      𝔼 H : Layers r X, commutatorWith (majority R e) (phase k x φ) (fun H => G (idealTranscript k μ H) H) H ^ 2 ≤
        4 * 𝔼 H : Layers r X, (ind (ends k H e ∈ idealTranscript k μ H) * S e (idealTranscript k μ H) H) ^ 2 := by
    obtain ⟨T, swapped⟩ : ∃ T : Layers r X → Table X, ∀ c H, idealTranscript k μ (twist c (swap e.1 e.2) H) = T H :=
      ⟨fun H => μ.image fun d => ((H (Fin.last r) * swap e.1 e.2) d.2 + k r, H 0 d.1), fun c H =>
        image_congr fun d _ => by simp only [ends, twist_first, twist_last]⟩
    have fixed (G : Table X → Layers r X → ℝ) (H : Layers r X) :
        commutatorWith (majority R e) (phase k x φ) (fun H => G (idealTranscript k μ H) H) H =
          commutatorWith (majority R e) (phase k x φ) (G (T H)) H := by
      rw [commutatorWith_apply, commutatorWith_apply, majority_apply_comp swapped G,
        majority_apply_comp swapped fun τ H => phase k x φ H * G τ H]
    have joined (H : Layers r X) : ends k H e ∈ idealTranscript k μ H := mem_image_of_mem _ he
    simpa only [fixed, same, joined, ind_true, one_mul] using
      expect_commutatorWith_sq_le (u := phase k x φ) (expect_majority_sq odd e) (fun _ => hφ _)
        fun H => S e (idealTranscript k μ H) H
  refine (sum_le_sum fun μ hμ => each μ (mem_filter.1 hμ).2).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_idealTranscript_le k _ (fun τ H => (ind (ends k H e ∈ τ) * S e τ H) ^ 2)
    fun _ _ => sq_nonneg _).trans (small e ne)) (by norm_num)

end QuantumEvenMansour.Cycle
