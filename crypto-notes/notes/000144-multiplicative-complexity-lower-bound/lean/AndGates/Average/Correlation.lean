import AndGates.Average.Block
import AndGates.Average.Hash
import AndGates.Average.Record
import Shared.Algebra.Codes.Volume

/-!
# From blocks to the whole input

The inputs that fit a blurred record are arranged in tables, so that the circuit is constant on each column. The blocks
of a table show little correlation, and by (5.4) there are so few tables that almost all entries lie in blocks.

The paper has a table for each coset of `ψ̄(V)`. We take one for each value `ψ₀` instead, and enter an input once in every
column. This needs no representatives and gives the same bound.
-/

noncomputable section

namespace AndGates.Average

open Complexity Finset Module

variable {q m χ e s γ τ A M N : ℕ} (P : Construction q m χ e) (adm : Admissible q m χ e s γ τ A)

include adm

/-- Let a set `R` of inputs be tiled by cells that are parallel to `V`, and let `ψ` be affine on each cell, always with the
same linear part. Then `R` can be arranged in `2 ^ N` tables on whose columns `ψ` is constant, and only the rows outside the
blocks contribute to the excess of a function of `ψ`. -/
theorem sum_tables_le (ω : P.E × P.E) {R : Finset (Vec q)} {U : Vec q → Submodule 𝔽₂ (Vec q)} {V : Submodule 𝔽₂ (Vec q)}
    (tiled : Tiled (e * χ) U R) (parallel : ∀ x, U x ≤ V) (dim : finrank 𝔽₂ V = e * χ + s) {ψ : Vec q → Vec N}
    (slope : Vec q →ₗ[𝔽₂] Vec N) (isAffine : ∀ x ∈ R, ∀ a ∈ U x, ψ (x + a) = ψ x + slope a) (rest : Vec N → 𝔽₂) :
    ∑ x ∈ R, excess P τ ω x (U x) (rest (ψ x)) ≤ (s + 1) * 2 ^ (N + xi χ s γ τ) := by
  let φ (x : Vec q) := excess P τ ω x (U x) (rest (ψ x))
  let table (ψ₀ : Vec N) : Table q (e * χ) s :=
    { columns := cell 0 V
      row y := {t ∈ cell 0 V | ψ (y + t) - slope t = ψ₀ ∧ y + t ∈ R}
      dir y t := U (y + t)
      card_columns := by rw [card_cell, dim]
      row_subset _ := filter_subset ..
      tiled y := by
        refine ⟨fun t ht => tiled.finrank_eq _ (mem_filter.1 ht).2.2, fun t ht a ha => ?_⟩
        simp only [mem_filter, mem_cell, zero_add, ← add_assoc y] at ht ⊢
        obtain ⟨column, rfl, mem⟩ := ht
        obtain ⟨mem', same⟩ := tiled.slide _ mem a ha
        refine ⟨⟨V.add_mem column (parallel _ ha), ?_, mem'⟩, same⟩
        rw [isAffine _ mem a ha, map_add, add_sub_add_right_eq_sub] }
  have each (ψ₀) : ∑ y, ∑ t ∈ (table ψ₀).row y, φ (y + t) ≤ (s + 1) * 2 ^ (xi χ s γ τ + (e * χ + s)) := by
    refine le_of_eq_of_le (sum_congr rfl fun y _ => sum_congr rfl fun t ht => ?_) <|
      (table ψ₀).sum_le_of_blocks (fun y t => excess_le_one P ω (y + t) (U (y + t)) (rest (ψ₀ + slope t)))
        fun _ _ block => sum_block_le P adm block ω fun t => rest (ψ₀ + slope t)
    rw [← (mem_filter.1 ht).2.1, sub_add_cancel]
  -- Each input of `R` appears once in every column.
  have all : ∑ ψ₀, ∑ y, ∑ t ∈ (table ψ₀).row y, φ (y + t) = ∑ _t ∈ cell 0 V, ∑ x ∈ R, φ x := by
    simp only [table, sum_filter, ite_and]
    rw [sum_comm, sum_congr rfl fun y _ => sum_comm, sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp only [sum_ite_eq, mem_univ, ite_true]
    exact (Equiv.sum_comp (.addRight t) fun x => if x ∈ R then φ x else 0).trans (by simp)
  have total := all ▸ sum_le_card_nsmul univ _ _ fun ψ₀ _ => each ψ₀
  rw [sum_const, card_cell, dim, nsmul_eq_mul] at total
  exact le_of_mul_le_mul_left (total.trans_eq (by simp; ring)) (by positivity)

variable (G : Gates (P.E × P.E) q M) (early : M + (e * χ + s) = q) (ψ : Fin N → Wire (P.E × P.E) q M) (rest : Vec N → 𝔽₂)

include early

/-- This applies to the inputs whose record differs from `κ` in `s` places. -/
theorem sum_blurred_le (ω : P.E × P.E) (κ : Vec M) :
    ∑ x with hammingNorm (G.record ω x + κ) = s,
      excess P τ ω x (G.directions κ (G.record ω x + κ)) (rest fun j => G.wire (ψ j) ω x) ≤
      (s + 1) * 2 ^ (N + xi χ s γ τ) := by
  have direction {x a} (ha : a ∈ G.directions κ (G.record ω x + κ)) :
      a ∈ G.directions (G.record ω x + (G.record ω x + κ)) (G.record ω x + κ) := by rwa [add_add_cancel_left]
  refine sum_tables_le P adm ω ⟨fun x hx => ?_, fun x hx a ha => ?_⟩ (fun _ => G.directions_le κ _) ?_
    (LinearMap.pi fun j => (ψ j).slope (G.slopes κ)) (fun x _ a ha => funext fun j => ?_) rest
  · rw [G.finrank_directions, (mem_filter.1 hx).2]
    omega
  · simpa [(G.slide (direction ha)).1] using hx
  · rw [G.finrank_directions, hammingNorm_zero]
    omega
  · rw [G.wire_slide (direction ha), add_add_cancel_left]
    rfl

/-- Adding over all blurred records, we see each input once with every set `S` of `s` flipped places. -/
theorem sum_flips_le (ω : P.E × P.E) :
    ∑ S : Vec M with hammingNorm S = s, ∑ x,
      excess P τ ω x (G.directions (G.record ω x + S) S) (rest fun j => G.wire (ψ j) ω x) ≤
      2 ^ M * ((s + 1) * 2 ^ (N + xi χ s γ τ)) := by
  refine le_of_eq_of_le ?_
    ((sum_le_card_nsmul univ _ _ fun κ _ => sum_blurred_le P adm G early ψ rest ω κ).trans_eq (by simp))
  rw [sum_comm]
  simp only [sum_filter]
  exact (sum_congr rfl fun x _ => Fintype.sum_equiv (.addLeft (G.record ω x)) _ _ fun S => by
    simp [add_add_cancel_left]).trans sum_comm

/-- **Lemma 5.7.** The directions of a cell are independent of the key, so the hash seldom fails on them. -/
theorem ex_hashFails_le {S : Vec M} (weight : hammingNorm S = s) :
    ((unif (P.E × P.E)).ex fun ω => (unif (Vec q)).ex fun x => hashFails P ω (G.directions (G.record ω x + S) S)) ≤
      1 / 2 ^ τ := by
  have independent (ω) : ((unif (Vec q)).ex fun x => hashFails P ω (G.directions (G.record ω x + S) S)) =
      (unif (Vec M)).ex fun κ => hashFails P ω (G.directions κ S) := congrArg (·.ex (hashFails P ω)) (G.law_directions ω S)
  simp only [independent]
  refine (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun κ => ?_)
  have long : χ + τ + 1 ≤ e * χ := by
    have := adm.rank.trans (Nat.mul_le_mul_left e (Nat.sub_le ..))
    rw [eta] at this
    omega
  have key : χ + τ + 1 ≤ m :=
    (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ (by omega)).trans adm.seed)
  have seed : (q / 2 ^ m : ℝ) ≤ 1 / 2 ^ (χ + τ + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast adm.seed
  have large : (1 / 2 ^ finrank 𝔽₂ (G.directions κ S) : ℝ) ≤ 1 / 2 ^ (χ + τ + 1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by rw [G.finrank_directions]; omega))
  classical
  refine (Law.pr_eq ..).ge.trans ((P.pr_hash_not_onto (by omega) _).trans ?_)
  grw [seed, large]
  exact le_of_eq (by field_simp; ring)

/-- A function of `N` wires of the early gates has a signed correlation of at most `6 ε` with the construction, provided
that there are enough sets of `s` places. -/
theorem ex_agreement_le (enough : (s + 1) * 2 ^ (M + N + xi χ s γ τ + τ) ≤ M.choose s * 2 ^ q) :
    ((unif (P.E × P.E)).ex fun ω => (unif (Vec q)).ex fun x => bitSign (P.output ω x + rest fun j => G.wire (ψ j) ω x)) ≤
      6 / 2 ^ τ := by
  let flips : Finset (Vec M) := {S | hammingNorm S = s}
  have card : #flips = M.choose s := by simpa using Code.card_hammingNorm_eq (ι := Fin M) (A := 𝔽₂) s
  -- Lemma 5.9: the entries outside the blocks are a fraction `ε` of all entries, so the mean excess is at most `ε`.
  have mean : ∑ S ∈ flips, ((unif (P.E × P.E)).ex fun ω => (unif (Vec q)).ex fun x =>
      excess P τ ω x (G.directions (G.record ω x + S) S) (rest fun j => G.wire (ψ j) ω x)) ≤ ∑ _S ∈ flips, 1 / 2 ^ τ := by
    refine (Law.ex_sum ..).ge.trans (Law.ex_le_const _ fun ω => ?_)
    simp only [ex_unif, ← sum_div, show (Fintype.card (Vec q) : ℝ) = 2 ^ q by simp]
    grw [sum_flips_le P adm G early ψ rest ω, sum_const, card, nsmul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    exact le_of_eq_of_le (b := (s + 1 : ℝ) * 2 ^ (M + N + xi χ s γ τ + τ)) (by ring) (by exact_mod_cast enough)
  obtain ⟨S, hS, small⟩ := exists_le_of_sum_le (card_pos.1 (card ▸ Nat.choose_pos (by have := adm.room; omega))) mean
  have fails := ex_hashFails_le P adm G early (mem_filter.1 hS).2
  simp only [excess, Law.ex_sub, Law.ex_const] at small
  linear_combination small + fails

end AndGates.Average
