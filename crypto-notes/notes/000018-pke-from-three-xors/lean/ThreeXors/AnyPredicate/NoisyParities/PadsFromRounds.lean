import ThreeXors.AnyPredicate.NoisyParities.SplittingAtOneNode
import ThreeXors.Pads.Splitting.SplittingAtTwoScales
import ThreeXors.ThinTables.Windows.DimensionByCountingTerms

/-! # Pads from tables in two parts

The invariant of the rounds (`NoisyTwoPart`) gives pads for every tree that fits (`padSt`). A pseudorandom array is
split at each inner node, and the advantages are summed over these nodes.

This belongs to step 5 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Pke.WeakPrfs Pke.WeakPrfs.Lin

/-- The three terms in the advantage against one array add up to at most 2^-L. They pay for the table in two parts, for
a subcube with too many errors, and for the rounding of the coins. -/
theorem array_advantage_le {n J L : ℕ} (h : 2 * n + (L + 2) ≤ J) :
    lv (L + 2) + 2 ^ (2 * n) * (1 / 2 ^ J) + 1 / 2 ^ (L + 2) ≤ lv L := by
  have a := lossx h
  unfold lv at *
  push_cast at *
  have b : (1 : ℝ) / 2 ^ L = 4 * (1 / 2 ^ (L + 2)) := by rw [pow_add]; field_simp; norm_num
  have c : (0 : ℝ) ≤ 1 / 2 ^ (L + 2) := by positivity
  linarith

/-- Allow 2^u errors on a subcube, choose one key length for all the arrays, and split at each of the at most 2^n inner
nodes. -/
theorem padSt (er : SparseErrorsSplit) : NoisyTwoPartGivesPads := by
  intro Pl _ _ n g u P t cost terms L L' pl g2 hu c2 c3 c1 l3 room big twoPart τ floor ka k m h h6 hk
  obtain ⟨L₁, rfl⟩ : ∃ L₁, L' = L₁ + 2 := ⟨L' - 2, by omega⟩
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- One key length serves the arrays for all sizes z and f of the segments.
  obtain ⟨lam, arr⟩ := exists_common_key_length (N := n) fun z hz => exists_common_key_length (N := n) fun f hf =>
    hasArrayWithFewErrors_of_noisyTwoPart (2 ^ u) (L₁ + 2)
      (twoPart (z + 1) (f + 1) (by omega) (by omega) (by omega) (by omega))
  refine ⟨lam, fun {C} label col d hd => ?_⟩
  -- An array has enough tables for all pairs of indices, and it splits at each inner node.
  have short := h.short
  have uk : u ≤ k * u := Nat.le_mul_of_pos_left _ hk
  obtain ⟨ι⟩ : Nonempty (V (4 * (k * u)) × V (4 * (k * u)) ↪ V n) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_add]; exact pow (by omega))
  have splits := noisy_array_splits_at_node Halving.nodeSt er (a := 8 * (k * u)) floor label col
    h6.ge pl g2 hu h.wide c1 l3 c2 c3 (arr lam le_rfl) (A := V (4 * (k * u))) (B := V (4 * (k * u)))
    (by simp [← pow_add, show 4 * (k * u) + 4 * (k * u) = 8 * (k * u) by omega]) ι ι.injective
  -- Add up the advantages over the inner nodes.
  have inner : Fintype.card ((Shape.system floor label col).Inner d) ≤ 2 ^ n :=
    (Fintype.card_subtype_le _).trans (h.card_node.trans (pow (by omega)))
  refine ⟨_, (Keys.Fix.padTree_holds_of_isSplit (σ := Shape.system floor label col) (s := 2 ^ (L₁ + 2)) (ε := lv L₁)
    (size := Fintype.card (V lam) * (len (V lam) + 2 * len (Table (Fin n))))
    (A₀ := V (4 * (k * u))) (B₀ := V (4 * (k * u))) (fun ν₀ hν₀ D S => ?_) hd (by simp) (by simp)).mono le_rfl
      (pow (by omega))
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast inner) (by positivity)).trans (lossx (x := n) (by omega)))⟩
  obtain ⟨f, P, Q, prf, split⟩ := splits ν₀ hν₀ D S
  exact ⟨f, P, Q, prf.mono le_rfl (array_advantage_le big), split⟩

end NoisyParity
