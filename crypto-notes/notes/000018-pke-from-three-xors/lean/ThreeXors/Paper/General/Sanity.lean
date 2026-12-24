import ThreeXors.Paper.General.PadStatements
import Shared.Algebra.MvPolynomial.Functions
import Shared.Cryptography.Indist
import Shared.Probability.Part

/-! # Tests of shallow functions and of pseudorandomness

The two models of shallow computation can multiply, but only as often as their depth or size allows, and the two notions
of pseudorandomness are not to be had for free. `TreeSanity` tests the tree and its pads, and `FromTheFunction` derives
the whole hypothesis from the one-wayness of Goldreich's function. -/

namespace ThreeXors.Paper
open Complexity Cryptography
variable {X : Type} [Bits X] {f : X → F2} {S : ℕ} {ε : ℝ}

/-! ## Shallow functions have small degree -/

/-- Each level at most doubles the degree, whatever the width. -/
theorem depth_bounds_degree {D B : ℕ} (h : HasDepthAndWidth f D B) : HasBitDegreeLE f (2 ^ D) := by
  obtain ⟨v, affine, quadratic, i, rfl⟩ := h
  induction D generalizing i with
  | zero => exact affine i
  | succ e below => exact pow_succ' 2 e ▸ (quadratic e i).comp (g := id) below

/-- Each node raises the degree by at most one. -/
theorem program_size_bounds_degree {B : ℕ} (h : HasBranchingProgram f B) : HasBitDegreeLE f B := by
  obtain ⟨A, p, affine, source, next, rfl⟩ := h
  induction B using Nat.case_strong_induction_on with
  | hz => exact source ▸ HasDegreeLEIn.const 1
  | hi v earlier =>
    rw [next _ v.succ_pos, Finset.sum_fn]
    refine HasDegreeLEIn.sum fun u hu => ?_
    have le := Finset.mem_range_succ_iff.1 hu
    exact ((earlier u le).mono le).mul (affine u _)

/-! ## The AND gate -/

/-- The AND of two bits has depth 1 and width 2, and a branching program of size 2. -/
theorem and_is_shallow (i j : Idx X) :
    HasDepthAndWidth (bit i * bit j : X → F2) 1 2 ∧ HasBranchingProgram (bit i * bit j : X → F2) 2 := by
  have affine {ι : Type} (v : ι → X → F2) (k : ι) : HasDegreeLEIn (flip v) (v k) 1 := .coord k
  constructor
  · -- Both wires of each level hold the product of the two wires before.
    let v : ℕ → Fin 2 → X → F2 := Nat.rec (fun k => bit (![i, j] k)) fun _ below _ => below 0 * below 1
    exact ⟨v, fun _ => affine bit _, fun e _ => (affine (v e) 0).mul (affine (v e) 1), 0, rfl⟩
  · -- The program is a single path.
    let edge (u : ℕ) : X → F2 := bit (if u = 0 then i else j)
    refine ⟨fun u v => if u = v - 1 then edge u else 0, fun v => ∏ u ∈ Finset.range v, edge u, ?_, rfl, ?_, ?_⟩
    · intro u v
      dsimp only
      split
      exacts [affine bit _, HasDegreeLEIn.const 0]
    · rintro (_ | v) pos
      · exact absurd pos (lt_irrefl 0)
      · simp [Finset.prod_range_succ]
    · simp [Finset.prod_range_succ, edge]

/-- It is not affine, so it has neither depth 0 nor a program of size 1. -/
theorem and_needs_a_product (B : ℕ) :
    ¬HasDepthAndWidth (fun x : Str 2 => x 0 * x 1) 0 B ∧ ¬HasBranchingProgram (fun x : Str 2 => x 0 * x 1) 1 := by
  have notAffine : ¬HasBitDegreeLE (fun x : Str 2 => x 0 * x 1) 1 := fun h =>
    have inCoordinates : HasDegreeLE (fun x : Str 2 => x 0 * x 1) 1 :=
      h.comp_affine (g := id) fun i => hasDegreeLE_apply i.1
    absurd (hasDegreeLEIn_one_iff.1 inCoordinates) (by decide)
  exact ⟨fun h => notAffine (depth_bounds_degree h), fun h => notAffine (program_size_bounds_degree h)⟩

/-! ## The hint problem -/

/-- The hint problem of the hypothesis is that of Theorem 11.3. -/
theorem hint_problems_agree (L : Level) : circuits.HintProblemIsHard L ↔ AtPowersOfTwo L HintIsHardAt := Iff.rfl

/-! ## Pseudorandomness is not free -/

/-- A function that ignores its key is not a weak pseudorandom function, however the points are chosen. The attacker
computes its value at the first point. -/
theorem key_is_needed {a b q : ℕ} {g : Str b → F2} (easy : HasCirc g S)
    (h : IsGeneralizedWeakPRF (fun p : Str a × Str b => g p.2) (q + 1) (S + 1) ε) : 1 / 2 ≤ ε := by
  obtain ⟨Coins, _, _, H, -, secure⟩ := h
  let test (y : (Fin (q + 1) → Str b) × Str (q + 1)) : F2 := if y.2 0 = g (y.1 0) then 1 else 0
  have size : HasCirc test (S + 1) :=
    HasCirc.op (s := S) (t := 0) (fun value claimed => if claimed = value then 1 else 0)
      (easy.comp_proj (by fun_prop)) (IsProj.hasCirc (by fun_prop))
  have half (c : F2) : ((unif (Str (q + 1))).pr fun y => y 0 = c) = 1 / 2 := by
    simpa using (pr_unif_comp (law_apply (K := fun _ : Fin (q + 1) => F2) 0) (· = c)).trans (pr_unif_eq c)
  refine le_trans (le_of_eq ?_) (secure test size)
  norm_num [test, Law.pr_prod, half]

variable [Finite X] [Nonempty X]

/-- If no structure is asked for, then the identity serves. -/
theorem pseudorandomWithin_univ : PseudorandomWithin (Set.univ : Set X) S 0 :=
  ⟨X, ‹_›, ‹_›, id, Set.mem_univ, Indist.refl _⟩

/-- A structure that a small circuit recognizes does not serve, unless nearly everything has it. -/
theorem structure_must_be_hidden {test : X → F2} (easy : HasCirc test S) (h : PseudorandomWithin {x | test x = 1} S ε) :
    1 - ε ≤ (unif X).pr (test · = 1) := by
  obtain ⟨Key, _, _, G, within, secure⟩ := h
  have close := secure test easy
  rw [pr_law, Law.pr_eq_one _ (E := fun k => test (G k) = 1) within] at close
  linarith [le_of_abs_le close]

end ThreeXors.Paper
