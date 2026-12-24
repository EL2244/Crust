import Shared.LinearAlgebra.GrowthTactic
import RandomShortening.Bias.Balanced
import RandomShortening.Remarks.Limits

/-!
# Minors that are far from random

The two remarks of `Limits.lean`, turned into counterexamples: one to Theorem 1.1 without balance, and one to
Theorem 1.1 from a dimension well below `n²`.
-/

namespace RandomShortening

open Complexity Cryptography Filter Finset Matrix Real

variable {k₀ n : ℕ}

/-! ## Two ones in a row -/

/-- The code of a graph with `n` edges. Row `j` has ones at the two ends of edge `j`, either of which may be missing. -/
def graphCode {m : ℕ} (ends : Fin n → Fin 2 → Option (Fin m)) : LinearCode F2 (Fin n) :=
  Submodule.span F2 (Set.range fun x : Str m => fun j => ∑ s, (ends j s).elim 0 x)

/-- At most `2 n` columns of a sparse matrix are in use, so its code is that of a graph on `2 n` vertices. -/
theorem exists_graphCode {B : Matrix (Fin n) (Fin k₀) F2} (sparse : ∀ j, hammingNorm (B j) ≤ 2) :
    ∃ ends : Fin n → Fin 2 → Option (Fin (2 * n)), code B = graphCode ends := by
  classical
  let ones (j : Fin n) : Finset (Fin k₀) := {l | B j l ≠ 0}
  have symbol (x : Str k₀) (j : Fin n) : (B *ᵥ x) j = ∑ l ∈ ones j, x l := by
    show ∑ l, B j l * x l = _
    rw [sum_filter]
    exact sum_congr rfl fun l _ => (by decide : ∀ a b : F2, a * b = if a ≠ 0 then b else 0) (B j l) (x l)
  let used := univ.biUnion ones
  obtain ⟨number⟩ : Nonempty (used ↪ Fin (2 * n)) := Function.Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact card_biUnion_le.trans ((sum_le_sum fun j _ => sparse j).trans (by simp [mul_comm]))
  let vertex (l : Fin k₀) := if h : l ∈ used then some (number ⟨l, h⟩) else none
  have edge (j : Fin n) : ∃ e : Fin 2 → Option (Fin (2 * n)), ∀ y : Str (2 * n),
      ∑ s, (e s).elim 0 y = ∑ l ∈ ones j, (vertex l).elim 0 y := by
    have : #(ones j) ≤ 2 := sparse j
    obtain h | h | h : #(ones j) = 0 ∨ #(ones j) = 1 ∨ #(ones j) = 2 := by omega
    · exact ⟨fun _ => none, by simp [card_eq_zero.1 h]⟩
    · obtain ⟨l, h⟩ := card_eq_one.1 h
      exact ⟨![vertex l, none], by simp [h]⟩
    · obtain ⟨l, l', ne, h⟩ := card_eq_two.1 h
      exact ⟨![vertex l, vertex l'], by simp [h, ne]⟩
  choose ends edge using edge
  refine ⟨ends, le_antisymm ?_ (Submodule.span_le.2 ?_)⟩
  · rintro _ ⟨x, rfl⟩
    refine Submodule.subset_span ⟨Function.extend number (x ·) 0, funext fun j => ?_⟩
    refine (edge j _).trans (Eq.trans (sum_congr rfl fun l hl => ?_) (symbol x j).symm)
    have : l ∈ used := mem_biUnion.2 ⟨j, mem_univ j, hl⟩
    simp only [vertex, dite_eq_left this, Option.elim_some, number.injective.extend_apply]
  · rintro _ ⟨y, rfl⟩
    exact ⟨fun l => (vertex l).elim 0 y, funext fun j => (symbol _ j).trans (edge j y).symm⟩

/-- There are too few graphs for the code of a graph to be random. -/
theorem twoOnesNeverRandom : TwoOnesNeverRandom := by
  intro ι _ _ k₀ n k b A sparse J forbidden
  have graphic (pool : Fin b → ι) : ∃ ends, minor (code A) J pool = graphCode (m := 2 * n) ends := by
    obtain ⟨B, sparse', same⟩ := twoOnesForever ι k₀ n b A sparse J pool
    exact same ▸ exists_graphCode sparse'
  simpa [← pow_mul] using le_statDist_randomMinor _ graphic forbidden k

/-! ## A small starting dimension -/

theorem nearlyQuadraticIsNeeded : NearlyQuadraticIsNeeded := by
  obtain ⟨n₀, most⟩ := eventually_atTop.1 (eventually_pr_balanced one_pos)
  filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 100] with n late large k₀ hk₀ small
  have : NeZero (2 * k₀ ^ 5) := ⟨by have := Nat.pow_pos (n := 5) (by omega : 0 < k₀); omega⟩
  obtain ⟨A, balanced⟩ := Law.exists_of_pr_pos _ ((sub_self (1 : ℝ)).symm.trans_lt (most k₀ (late.trans hk₀) _ le_rfl))
  -- A balanced code has full rank, so some `n` of its rows are linearly independent.
  have injective : Function.Injective A.mulVec := fun x x' same => by_contra fun ne => by
    have far := balanced.le_hammingDist (by omega) ne
    have : (0 : ℝ) < Fintype.card (Fin (2 * k₀ ^ 5)) := Nat.cast_pos.2 Fintype.card_pos
    rw [same, hammingDist_self, Nat.cast_zero] at far
    linarith
  obtain ⟨J, independent⟩ := exists_linearIndependent_comp_of_le_finrank (K := F2) A.row (d := n)
    (by rwa [← rank_eq_finrank_span_row, rank_eq_card_width_iff_injective.2 injective, Fintype.card_fin])
  refine ⟨_, this, A, J, balanced, independent, (countingBound _ _ _ _ _ _ _).trans' ?_⟩
  -- A position takes at most `11 log n` bits, and the random code has about `n² / 4`.
  have large' : (100 : ℝ) ≤ n := by exact_mod_cast large
  have log : 1 ≤ logb 2 n := by rw [le_logb_iff_rpow_le one_lt_two (by linarith), rpow_one]; linarith
  rw [le_div_iff₀ (by linarith)] at small
  have k₀_le : k₀ ≤ n ^ 2 := by
    exact_mod_cast (le_mul_of_one_le_right k₀.cast_nonneg (by linarith)).trans small
  have length : 2 * k₀ ^ 5 ≤ n ^ 11 := (Nat.mul_le_mul (by omega : 2 ≤ n) (Nat.pow_le_pow_left k₀_le 5)).trans_eq (by ring)
  have entropy : ((n : ℝ) - 1) * n ≤ 4 * (n / 2 * (n - n / 2) : ℕ) := by
    have := Nat.mul_le_mul (by omega : n - 1 ≤ 2 * (n / 2)) (by omega : n ≤ 2 * (n - n / 2))
    rw [← Nat.cast_pred (by omega)]
    exact_mod_cast this.trans_eq (by ring)
  have : ((2 * k₀ ^ 5 : ℕ) : ℝ) ^ (k₀ - n / 2) * 2 ≤ 2 ^ (n / 2 * (n - n / 2)) :=
    calc _ ≤ ((n : ℝ) ^ 11) ^ k₀ * 2 := by
          exact_mod_cast Nat.mul_le_mul_right 2 ((Nat.pow_le_pow_right (NeZero.pos _) (Nat.sub_le k₀ (n / 2))).trans
            (Nat.pow_le_pow_left length k₀))
      _ = 2 ^ (logb 2 n * (11 * k₀ : ℕ) + 1) := by
          rw [rpow_add two_pos, rpow_one, rpow_mul zero_le_two, two_rpow_logb (by linarith), rpow_natCast, pow_mul]
      _ ≤ _ := by
          rw [← rpow_natCast, Nat.cast_mul 11, Nat.cast_ofNat]
          exact rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_le_mul_of_nonneg_left large' n.cast_nonneg])
  rw [Fintype.card_fin, le_sub_comm, div_le_iff₀ (by positivity)]
  linarith

end RandomShortening
