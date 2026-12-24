import BranchingTimeSpace.LowerBound
import Shared.Complexity.PolyTime.Calculus.Matrix

/-!
# A language in P that needs time `Ω(n log(n/S))` at every large length

A string is read as five blocks of equal length, and the at most four bits that are left over are ignored. A program
without layers becomes a layered one by copying all of its nodes into every layer.
-/

noncomputable section

namespace BranchingTimeSpace

open Complexity

/-! ## Putting a program into layers -/

section Layered

variable {ι κ : Type} [Inhabited ι] (B : BranchingProgram κ Bool) (source : κ → ι)

/-- One step of `B`, where its input bit `i` is found at the position `source i`. A sink stays where it is. -/
def stepLayer : Layer ι (Fin B.size) where
  query v := match B.node v with
    | .sink _ => default
    | .query i _ => source i
  next v b := match B.node v with
    | .sink _ => v
    | .query _ next => next (b = 1)

/-- The first `T` steps of `B`. -/
def layered (T : ℕ) : Program ι where
  width := B.size
  start := B.start
  layers := .replicate T (stepLayer B source)
  output v := match B.node v with
    | .sink true => 1
    | _ => 0

theorem eval_layered {T : ℕ} {x : ι → Bit} {b : Bit} (h : B.Outputs (fun i => x (source i) = 1) (b = 1) T) :
    (layered B source T).eval x = b := by
  have same (t) : run (.replicate t (stepLayer B source)) x B.start = B.run (fun i => x (source i) = 1) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.replicate_succ', run_append, ih]
      simp only [run, stepLayer, BranchingProgram.run]
      cases B.node _ <;> rfl
  rw [BranchingProgram.Outputs, ← same] at h
  simp only [Program.eval, layered, h]
  obtain rfl | rfl := F2.eq_zero_or_one b <;> rfl

end Layered

/-! ## The language -/

/-- A string, read as five blocks of `N` bits. -/
def blocks (N : ℕ) (x : List Bool) : Input N := fun q => if x.getD (q.2.val + N * q.1.val) false then 1 else 0

/-- The block and the place in it to which an index belongs. -/
def locate (N : ℕ) [NeZero N] {n : ℕ} (i : Fin n) : Position N := (Fin.ofNat 5 (i / N), Fin.ofNat N i)

theorem blocks_ofFn {N n : ℕ} [NeZero N] (long : 5 * N ≤ n) (x : Input N) :
    blocks N (List.ofFn fun i : Fin n => x (locate N i) = 1) = x := by
  funext ⟨j, i⟩
  have inside : i + N * j < n := by have := Nat.mul_le_mul_left N j.is_le; omega
  have located : locate N ⟨_, inside⟩ = (j, i) := by
    simp [locate, Fin.ext_iff, Nat.add_mul_div_left _ _ (NeZero.pos N), Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]
  simp only [blocks, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left inside, located, Option.getD_some]
  generalize x (j, i) = b
  revert b
  decide

/-- The strings whose five factors have a product with first bit 1. -/
def prodLanguage (β : ∀ N, FieldBasis (N + 1)) : Lang := {x | prodBit (β (x.length / 5 - 1)) (blocks _ x) = 1}

theorem mem_prodLanguage (β : ∀ N, FieldBasis (N + 1)) {x : List Bool} {n : ℕ} (length : x.length = n) :
    x ∈ prodLanguage β ↔ prodBit (β (n / 5 - 1)) (blocks _ x) = 1 := by
  subst length
  rfl

theorem prodLanguage_mem_P {β : ∀ N, FieldBasis (N + 1)} (fast : PolyTime fun x : Σ N, Input (N + 1) => prodBit (β x.1) x.2) :
    prodLanguage β ∈ P := by
  have parse : PolyTime fun x : List Bool => (⟨x.length / 5 - 1, blocks _ x⟩ : Σ N, Input (N + 1)) := by polytime
  exact mem_P_iff.2 (PDec.eq (fast.call parse.ptime) (.const 1)).polyDecidable

/-- The lower bound holds for the language, whichever bases are chosen. -/
theorem prodLanguage_hard (β : ∀ N, FieldBasis (N + 1)) :
    ∃ c > (0 : ℝ), ∀ (n T : ℕ) (S : ℝ) (R : Law (BranchingProgram (Fin n) Bool)),
      1 ≤ S → S ≤ c * n → (∀ B ∈ R.support, B.size ≤ (2 : ℝ) ^ S) →
        (∀ x, 2 / 3 ≤ R.pr fun B => B.Outputs x (atLength (prodLanguage β) n x) T) → c * (n * Real.logb 2 (n / S)) ≤ T := by
  obtain ⟨c₀, c₀_pos, bound⟩ := tradeoff (1 / 6) (by norm_num)
  obtain ⟨c, c_pos, c_le, c_small⟩ : ∃ c > (0 : ℝ), c ≤ c₀ / 2 ∧ c ≤ 1 / 4000 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨c, c_pos, fun n T S R hS small space computes => ?_⟩
  have S_le := small.trans (mul_le_mul_of_nonneg_right c_le n.cast_nonneg)
  have S_small := small.trans (mul_le_mul_of_nonneg_right c_small n.cast_nonneg)
  have long : 5 ≤ n := (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith)
  let N := n / 5 - 1 + 1
  have half : (n : ℝ) ≤ 2 * (5 * N) := by exact_mod_cast (by omega : n ≤ 2 * (5 * N))
  -- The program, in layers, computes the product on `5N` bits.
  have slow : 5 * N * Real.logb 2 (5 * N / S) / 1000 ≤ T := by
    refine bound N (β _) T S (R.map fun B => layered B (locate N) T) hS (by linarith [mul_le_mul_of_nonneg_left half c₀_pos.le])
      (fun _ drawn => ?_) (Randomized.Computes.le_success fun x => ?_)
    · obtain ⟨B, mem, rfl⟩ := Law.mem_support_map.1 drawn
      exact ⟨by simp [layered], space B mem⟩
    · have answer : atLength (prodLanguage β) n (fun i => x (locate N i) = 1) = decide (prodBit (β _) x = 1) := by
        rw [atLength, decide_eq_decide, mem_prodLanguage β List.length_ofFn, blocks_ofFn (by omega)]
      exact (computes _).trans (R.pr_mono fun B outputs => eval_layered B _ (answer ▸ outputs))
  -- Those bits are at least half of the input.
  have S_pos : 0 < S := by linarith
  have four : 2 ^ 2 ≤ n / S := by rw [le_div_iff₀ S_pos]; linarith
  have two_le : (2 : ℕ) ≤ Real.logb 2 (n / S) := (Real.le_logb_iff_pow_le one_lt_two (by linarith)).2 four
  have close : Real.logb 2 (n / S / 2) ≤ Real.logb 2 (5 * N / S) :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) (by rw [div_right_comm]; exact div_le_div_of_nonneg_right (by linarith) S_pos.le)
  rw [Real.logb_div (by linarith) two_ne_zero, Real.logb_two_two] at close
  push_cast at two_le
  calc c * (n * Real.logb 2 (n / S)) ≤ 1 / 4000 * (n * Real.logb 2 (n / S)) :=
        mul_le_mul_of_nonneg_right c_small (mul_nonneg n.cast_nonneg (by linarith))
    _ ≤ 1 / 4000 * (2 * (5 * N) * (2 * Real.logb 2 (5 * N / S))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul half (by linarith) (by linarith) (by positivity)) (by norm_num)
    _ ≤ T := by linarith

theorem hardLanguage_of_prodInP : ProdInP → HardLanguage :=
  fun ⟨β, _, fast⟩ => ⟨prodLanguage β, prodLanguage_mem_P fast, prodLanguage_hard β⟩

end BranchingTimeSpace
