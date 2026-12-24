import QuantumOracleQueries.Presampling.Pieces
import QuantumOracleQueries.Quoted
import Shared.Cryptography.Ideal.RandomOracle

/-!
# Quantum queries cannot tell a piece from a bit-fixing source

This is Step 2 in the proof of Theorem 9.1. A shallow decision tree cannot tell the two apart, because no leaf is much more
likely on the piece. By Theorem 5.1 a shallow tree approximates the quantum algorithm. The piece may be exponentially small, but
the set where that approximation fails is even smaller.
-/

noncomputable section
namespace QuantumOracleQueries
open Cryptography (Agrees QueryAlg given given_pi)
open Real (exp)

variable {X Y Out : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

/-! ## Two facts about fakes -/

/-- A fake is a uniform oracle, conditioned on extending the partial assignment. -/
theorem unif_cond_extends (σ : List (X × Y)) : (unif (X → Y)).cond (Extends · σ) = fake σ := by
  let O := reprogram σ (Classical.ofNonempty : X → Y)
  have overwrite (G : X → Y) : reprogram σ G = fun i => if i ∈ σ.map Prod.fst then O i else G i := funext fun i => by
    split_ifs with hi
    exacts [reprogram_of_mem (List.mem_toFinset.2 hi) _ _, reprogram_of_notMem (mt List.mem_toFinset.1 hi) G]
  have agrees (H : X → Y) : Agrees H ((σ.map Prod.fst).map fun i => (i, O i)) ↔ Extends H σ := by
    rw [Agrees, List.forall_mem_map, Extends, overwrite, funext_iff]
    exact forall_congr' fun i => by grind
  have possible : O ∈ ((unif Y).iid X).support := unif_fun X Y ▸ mem_support_unif O
  have conditioned := given_pi possible ((agrees O).2 (extends_reprogram σ _))
  rw [List.map_map (g := Prod.fst), show Prod.fst ∘ (fun i => (i, O i)) = id from rfl, List.map_id] at conditioned
  rw [fake, Law.map_congr _ overwrite]
  simpa only [given, agrees, ← unif_fun] using conditioned

/-- Given the leaf of a decision tree, a fake is a fake of the assignment together with the path to that leaf. -/
theorem ex_fake_leaf (g : QueryAlg X Y Out) (σ : List (X × Y)) (φ : Out → (X → Y) → ℝ) :
    ((fake σ).ex fun H => φ (g.run H) H) = (fake σ).ex fun H => (fake (σ ++ g.trace H)).ex (φ (g.run H)) := by
  induction g generalizing σ with
  | ret _ => simp
  | ask i next ih =>
    refine (ex_fake_read σ i fun y H => φ ((next y).run H) H).trans (Eq.trans (Law.ex_congr _ fun H => ?_)
      (ex_fake_read σ i fun y H => (fake (σ ++ (i, y) :: (next y).trace H)).ex (φ ((next y).run H))).symm)
    simpa using ih (H i) (σ ++ [(i, H i)])

/-! ## One piece -/

namespace IsPiece
variable {B P : ℕ} {σ : List (X × Y)} {piece : (X → Y) → Prop} (h : IsPiece B P σ piece)
include h

theorem pos : 0 < (fake σ).pr piece := h.large.trans_lt' (by positivity)

/-- A uniform element of the piece is a fake of `σ`, conditioned on lying in the piece. -/
theorem unif_cond : (unif (X → Y)).cond piece = (fake σ).cond piece := by
  have within : (fun H => Extends H σ ∧ piece H) = piece := funext fun H => propext (and_iff_right_of_imp (h.fixed H))
  rw [← unif_cond_extends, Law.cond_cond (within.symm ▸ pr_unif_pos (Law.exists_of_pr_pos _ h.pos)), within]

/-- An event that is very rare for the source is still rare on the piece. -/
theorem pr_le (event : (X → Y) → Prop) : ((unif (X → Y)).cond piece).pr event ≤ 2 ^ B * (fake σ).pr event := calc
  _ ≤ (fake σ).pr event / (fake σ).pr piece := h.unif_cond ▸ Law.pr_cond_le h.pos event
  _ ≤ (fake σ).pr event / (1 / 2 ^ B) := div_le_div_of_nonneg_left (Law.pr_nonneg _ _) (by positivity) h.large
  _ = _ := by field_simp

/-- **A decision tree of depth `D` has advantage at most `D B / P`.** -/
theorem ex_tree_le {g : QueryAlg X Y ℝ} {D : ℕ} (depth : g.AtMost D) (bounded : ∀ H, g.run H ∈ Set.Icc 0 1) :
    (((unif (X → Y)).cond piece).ex fun H => g.run H) ≤ ((fake σ).ex fun H => g.run H) + B / P * D := by
  classical
  have leaves : (((unif (X → Y)).cond piece).ex fun H => g.run H) ≤ exp (B / P * D) * (fake σ).ex fun H => g.run H := by
    rw [h.unif_cond, Law.ex_cond h.pos, div_le_iff₀ h.pos, ex_fake_leaf g σ fun value H => if piece H then value else 0,
      mul_right_comm, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun H => ?_
    rw [Law.ex_ite, mul_zero, add_zero]
    refine mul_le_mul_of_nonneg_right ((h.dense _).trans (mul_le_mul_of_nonneg_right ?_ h.pos.le)) (bounded H).1
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (depth.length_trace_le H)) (by positivity))
  -- Both means lie between 0 and 1, so a factor `exp x` is a difference of at most `x`.
  have nonneg := Law.ex_nonneg ((unif (X → Y)).cond piece) _ fun H => (bounded H).1
  have le_one := Law.ex_le_const ((unif (X → Y)).cond piece) fun H => (bounded H).2
  rw [← inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_neg] at leaves
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(B / P * D))) nonneg,
    mul_le_mul_of_nonneg_left le_one (by positivity : (0 : ℝ) ≤ B / P * D)]

/-- **A quantum algorithm has a small advantage too,** since a tree of depth `O(T⁵ B³ / ε³)` approximates it within `ε` on
most of the source and on most of the piece. -/
theorem fools (A : QuantumQueryAlgorithm X Y Bool) {T : ℕ} {ε : ℝ} (hB : 0 < B) (hT : 1 ≤ T) (few : A.queries ≤ T)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |(((unif (X → Y)).cond piece).bind A.run).mass true - ((fake σ).bind A.run).mass true| ≤
      2 * ε + 6 / 2 ^ B + 2 ^ 29 * B ^ 4 * (T ^ 5 / P) / ε ^ 3 := by
  classical
  obtain ⟨g, depth, bounded, accurate⟩ := A.exists_tree σ (k := 2 * B) hT few hε hε1 (by omega)
  have approximates (μ : Law (X → Y)) (rare : μ.pr (fun H => ε < |(A.run H).mass true - g.run H|) ≤ 3 / 2 ^ B) :
      |(μ.bind A.run).mass true - μ.ex fun H => g.run H| ≤ ε + 3 / 2 ^ B := by
    refine ((μ.abs_ex_sub_le fun _ => le_rfl).trans (μ.ex_le_add_pr hε.le (fun H => ?_) fun _ => not_lt.1)).trans
      (add_le_add le_rfl rare)
    exact abs_sub_le_of_nonneg_of_le ((A.run H).mass_nonneg true) ((A.run H).mass_le_one true) (bounded H).1 (bounded H).2
  have on_source := approximates (fake σ) (accurate.trans (by gcongr <;> [norm_num; omega]))
  have on_piece := approximates ((unif (X → Y)).cond piece) <| (h.pr_le _).trans <|
    (mul_le_mul_of_nonneg_left accurate (by positivity)).trans_eq (by field_simp; ring)
  -- Neither the tree nor its complement tells the two apart.
  have above := h.ex_tree_le depth bounded
  have below := h.ex_tree_le (depth.map (1 - ·)) fun H => by simpa [and_comm] using bounded H
  simp only [QueryAlg.run_map, Law.ex_sub, Law.ex_const] at below
  have shallow : (B / P * ⌊2 ^ 26 * T ^ 5 * (2 * B : ℕ) ^ 3 / ε ^ 3⌋₊ : ℝ) ≤ 2 ^ 29 * B ^ 4 * (T ^ 5 / P) / ε ^ 3 :=
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)).trans_eq (by push_cast; ring)
  have twice : (6 / 2 ^ B : ℝ) = 2 * (3 / 2 ^ B) := by ring
  rw [abs_le] at on_source on_piece ⊢
  constructor <;> linarith [on_source.1, on_source.2, on_piece.1, on_piece.2]

end IsPiece
end QuantumOracleQueries
