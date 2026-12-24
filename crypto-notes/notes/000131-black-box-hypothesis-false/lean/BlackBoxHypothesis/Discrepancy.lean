import BlackBoxHypothesis.Circuits
import Shared.Complexity.Boolean.Counting
import Shared.Complexity.Circuit.Bridge
import Shared.Cryptography.Sampling
import Shared.Probability.Concentration.Hoeffding

/-!
# Discrepancy sets exist

There are at most `2 ^ (48 s²)` functions with `s` inputs and `s` gates. By Hoeffding's bound, `32 s⁴` random strings
measure the acceptance probabilities of all of them to within `1 / s`, with positive probability.
-/

noncomputable section

namespace BlackBoxHypothesis

open Complexity Cryptography Finset

variable {s : ℕ}

/-- There are few small circuits. -/
theorem exists_finset_small_circuits (pos : 0 < s) :
    ∃ F : Finset ((Fin s → Bool) → Bool), #F ≤ 2 ^ (48 * s ^ 2) ∧ ∀ f, HasCirc f s → f ∈ F := by
  obtain ⟨F, few, all⟩ := exists_finset_inSize (Fin s) s
  refine ⟨F, few.trans ?_, fun f circ => all f circ.inSize⟩
  rw [Fintype.card_fin]
  calc (4 * (s + 2 + s)) ^ (2 * s + 1)
      ≤ (2 ^ (16 * s)) ^ (2 * s + 1) := Nat.pow_le_pow_left (le_trans (by omega) Nat.lt_two_pow_self.le) _
    _ ≤ (2 ^ (16 * s)) ^ (3 * s) := Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
    _ = 2 ^ (48 * s ^ 2) := by rw [← pow_mul]; congr 1; ring

/-- One sample serves all of them. -/
theorem exists_sample_for_small_circuits (pos : 0 < s) :
    ∃ x : Fin (32 * s ^ 4) → Str s, ∀ f : Str s → F2, HasCirc f s →
      |(#{i | f (x i) = 1} : ℝ) / (32 * s ^ 4 : ℕ) - (unif (Str s)).pr (f · = 1)| ≤ 1 / s := by
  obtain ⟨F, few, all⟩ := exists_finset_small_circuits pos
  have pos' : (0 : ℝ) < s := Nat.cast_pos.2 pos
  have unionBound : #F * (2 * Real.exp (-((64 * s ^ 2 : ℕ) : ℝ))) < 1 := by
    have count : #F * 2 < 2 ^ (64 * s ^ 2) := (Nat.mul_le_mul_right 2 few).trans_lt
      (Nat.pow_lt_pow_right (m := 48 * s ^ 2 + 1) one_lt_two (by have := pow_pos pos 2; omega))
    rw [← mul_assoc, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    calc (#F * 2 : ℝ) < 2 ^ (64 * s ^ 2) := by exact_mod_cast count
      _ ≤ Real.exp 1 ^ (64 * s ^ 2) := pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le _
      _ = _ := Real.exp_one_pow _
  have exponent : 2 * (Fintype.card (Fin (32 * s ^ 4)) : ℝ) * (1 / s) ^ 2 / (1 - 0) ^ 2 = (64 * s ^ 2 : ℕ) := by
    rw [Fintype.card_fin]
    push_cast
    field_simp
    ring
  obtain ⟨x, -, close⟩ := Law.exists_sample_forall_abs_lt (Fin (32 * s ^ 4)) (unif (Str s)) (ε := 1 / s) F
    (fun f y => if f (fun i => F2.toBool (y i)) then 1 else 0) (l := 0) (u := 1)
    (fun _ _ _ => by split_ifs <;> norm_num) (by positivity) (by rwa [exponent])
  refine ⟨x, fun f circ => ?_⟩
  have := (close _ (all _ (circ.comp_proj (f := fun (y : Fin s → Bool) i => F2.ofBool (y i)) (by fun_prop)).toBool)).le
  simpa only [F2.ofBool_toBool, F2.toBool_eq_true, sum_boole, ← Law.pr_eq, Fintype.card_fin] using this

private theorem countP_ofFn {X : Type} {m : ℕ} (x : Fin m → X) (p : X → Prop) [DecidablePred p] :
    (List.ofFn x).countP (p ·) = #{i | p (x i)} := by
  rw [← List.toFinset_finRange, (List.nodup_finRange m).card_eq_countP, List.ofFn_eq_map, List.countP_map, Function.comp_def]

/-- **Sequences of discrepancy sets exist.** -/
theorem nonempty_discrepancySets : Nonempty DiscrepancySets := by
  choose x close using fun j => exists_sample_for_small_circuits (Nat.two_pow_pos j)
  refine ⟨{
    set := fun j => List.ofFn fun i => List.ofFn (x j i)
    nonempty := fun j => List.ne_nil_of_length_pos (by rw [List.length_ofFn]; positivity)
    length_eq := fun j y mem => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 mem; exact List.length_ofFn
    small := ⟨5, fun j => ?_⟩
    accurate := fun j g small => ?_ }⟩
  · rw [List.length_ofFn]
    calc 32 * (2 ^ j) ^ 4 = 2 ^ (5 + j * 4) := by rw [pow_add, pow_mul]; rfl
      _ ≤ 2 ^ (5 * (j + 1)) := Nat.pow_le_pow_right two_pos (by omega)
  · obtain ⟨gates, circ, le⟩ := BoolFun.hasSize_iff.1 small
    have fits := small.inputs_lt.le
    have := close j (fun y => g.eval fun i => y (i.castLE fits)) ((circ.comp_proj (by fun_prop)).mono (by omega))
    rw [pr_unif_comp (law_coordinates (Fin.castLE_injective fits)) (g.eval · = 1)] at this
    simpa only [BoolFun.averageOn, BoolFun.acceptance, countP_ofFn, List.length_ofFn, BoolFun.onString_ofFn_of_le fits,
      Nat.cast_pow, Nat.cast_ofNat] using this

end BlackBoxHypothesis
