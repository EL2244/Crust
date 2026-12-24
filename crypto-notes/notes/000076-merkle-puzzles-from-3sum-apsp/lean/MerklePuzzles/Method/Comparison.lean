import MerklePuzzles.Method.Listing
import Shared.Probability.RandomLinear

/-!
# Count, list and compare (Construction 10.8 and Lemma 10.9)

The input is cut into pieces `w (b, g)`, which are arbitrary tables. The *block* `(b, j)` consists of the hyperedge `j`
in the pieces `w (b, g)` for all `g`, and we want to know which blocks contain a *solution*, that is, a sum of zero.

All pieces get the same masks. A *candidate* is a sum that is zero modulo the masks, which a short fingerprint detects.
We count the candidates of each block, have the false positives listed, and check each one. If the two numbers agree
then the block has no solution, and is *cleared*.
-/

noncomputable section
namespace MerklePuzzles
open Matrix

variable {F : Type} [Field F] {D κ d₀ : ℕ} [NeZero κ]

variable (D κ) in
/-- The first `D + 1` coordinates, which the masks clear. -/
def leading (i : Fin (D + 1)) : Fin (D + κ) := ⟨i, by have := NeZero.pos κ; omega⟩

/-- The linear map that hashes a vector by `Λ` and reduces it modulo the masks. Only `κ` coordinates remain. -/
def fingerprint (Λ : Matrix (Fin (D + κ)) (Fin d₀) F) (R : Masks F D κ) : Matrix (Fin κ) (Fin d₀) F :=
  .of fun k l => reduce (leading D κ) R (fun c => Λ c l) (Fin.natAdd D k)

/-- A vector with the fingerprint zero is hashed into the span of the masks. -/
theorem mem_span_of_fingerprint {Λ : Matrix (Fin (D + κ)) (Fin d₀) F} {R : Masks F D κ} {v : Fin d₀ → F}
    (nondegenerate : IsUnit (pivots (leading D κ) R)) (zero : fingerprint Λ R *ᵥ v = 0) :
    Λ *ᵥ v ∈ Submodule.span F (Set.range R) := by
  refine mem_span_of_reduce (e := leading D κ) (funext fun c => ?_)
  induction c using Fin.addCases with
  | left i => exact reduce_pivot nondegenerate _ i.castSucc
  | right k => exact (reduce_mulVec ..).trans (congrFun zero k)

/-- The masks are *degenerate* at `j` if the elimination fails there. The paper asks only that they be independent, and
gets a smaller probability. -/
theorem Hypergraph.pr_degenerate_le [Fintype F] {J C P : Type} [AddCommGroup J] [AddCommGroup P] [Fintype C]
    [Nonempty C] [Finite P] (H : Hypergraph J C P) (j : J) :
    ((unif (Table C P (Masks F D κ))).pr fun R => ¬ IsUnit (pivots (leading D κ) (H.sum R j))) ≤ 3 / 4 := by
  have often := quarter_le_pr_pivots (F := F) (e := leading D κ) fun _ _ h => Fin.ext (congrArg Fin.val h :)
  rw [← pr_unif_comp (H.law_sum j)] at often
  rw [Law.pr_not]
  linarith

/-- A random linear map takes a nonzero vector to a uniform one. -/
theorem pr_hash_zero [Fintype F] {d : ℕ} {v : Fin d₀ → F} (nonzero : v ≠ 0) :
    ((unif (Fin d → Fin d₀ → F)).pr fun Λ => Matrix.of Λ *ᵥ v = 0) = 1 / (Fintype.card F : ℝ) ^ d :=
  (pr_unif_comp (law_mulVec nonzero) (· = (0 : Fin d → F))).trans (by simp [pr_unif_eq])

/-! ## One block -/

variable [DecidableEq F] {G : Type} [Fintype G]

/-- The number of candidates among the sums `v g`. -/
def candidates (ρ : Matrix (Fin κ) (Fin d₀) F) (v : G → Fin d₀ → F) : ℕ := ∑ g, if ρ *ᵥ v g = 0 then 1 else 0

open Classical in
/-- The number of candidates that have been listed and are not solutions. -/
def recorded (ρ : Matrix (Fin κ) (Fin d₀) F) (v : G → Fin d₀ → F) (listed : G → Prop) : ℕ :=
  ∑ g, if listed g ∧ ρ *ᵥ v g = 0 ∧ v g ≠ 0 then 1 else 0

omit [NeZero κ] in
/-- A list as long as the count certifies that there is no solution. -/
theorem recorded_eq_candidates {ρ : Matrix (Fin κ) (Fin d₀) F} {v : G → Fin d₀ → F} {listed : G → Prop} :
    recorded ρ v listed = candidates ρ v ↔ ∀ g, ρ *ᵥ v g = 0 → listed g ∧ v g ≠ 0 := by
  rw [recorded, candidates, Finset.sum_eq_sum_iff_of_le fun g _ => by split_ifs <;> simp_all]
  refine forall_congr' fun g => ?_
  by_cases h : ρ *ᵥ v g = 0 <;> simp [h]

/-! ## One iteration, on all blocks at once -/

/-- The random choices of an iteration: the hash `Λ` and the masks `R`. -/
abbrev Choices (C P F : Type) (D κ d₀ : ℕ) : Type := (Fin (D + κ) → Fin d₀ → F) × Table C P (Masks F D κ)

variable {J C P I B : Type} [AddCommGroup J] [AddCommGroup P] [Fintype C] (H : Hypergraph J C P)
  (list : Table C P (Fin (D + κ) → F) × Table C P (Masks F D κ) → Law (I → J)) (w : B × G → Table C P (Fin d₀ → F))

/-- The fingerprint that all pieces use at the hyperedge `j`. -/
def Hypergraph.fingerprintAt (c : Choices C P F D κ d₀) (j : J) : Matrix (Fin κ) (Fin d₀) F :=
  fingerprint (.of c.1) (H.sum c.2 j)

/-- A block is cleared if it has as many recorded sums as candidates. -/
def Hypergraph.cleared (c : Choices C P F D κ d₀) (lists : B × G → I → J) : B × J → Bool := fun (b, j) =>
  let ρ := H.fingerprintAt c j
  let sums g := H.sum (w (b, g)) j
  decide (recorded ρ sums (fun g => ∃ i, lists (b, g) i = j) = candidates ρ sums)

theorem Hypergraph.cleared_iff {c : Choices C P F D κ d₀} {lists : B × G → I → J} {b : B} {j : J} :
    H.cleared w c lists (b, j) = true ↔
      ∀ g, H.fingerprintAt c j *ᵥ H.sum (w (b, g)) j = 0 → (∃ i, lists (b, g) i = j) ∧ H.sum (w (b, g)) j ≠ 0 :=
  decide_eq_true_iff.trans recorded_eq_candidates

variable [Fintype F] [Finite P] [Fintype B]

/-- Draw the hash and the masks, and run the listing function on every piece. -/
def listPieces : Law (Choices C P F D κ d₀ × (B × G → I → J)) :=
  (unif _).bind fun c => (Law.pi fun g => list (fun e => Matrix.of c.1 *ᵥ w g e, c.2)).map fun lists => (c, lists)

namespace Hypergraph

/-- **Construction 10.8.** The result says which blocks are cleared. -/
def iteration : Law (B × J → Bool) := (listPieces list w).map fun o => H.cleared w o.1 o.2

/-- **Lemma 10.9, first part.** No listing function can hide a solution. -/
theorem never_cleared {k : B × J} (solution : ∃ g, H.sum (w (k.1, g)) k.2 = 0) :
    (H.iteration list w).pr (· k = false) = 1 := by
  obtain ⟨g, zero⟩ := solution
  rw [iteration, Law.pr_map]
  exact Law.pr_eq_one _ fun o => Bool.eq_false_iff.2 fun h => ((H.cleared_iff w).1 h g (by simp [zero])).2 zero

variable [Nonempty C] {H list} {ε : ℝ}

/-- **Lemma 10.9, second part.** A block without a solution is cleared with constant probability. -/
theorem Complete.often_cleared (complete : H.Complete list ε) {k : B × J} (none : ∀ g, H.sum (w (k.1, g)) k.2 ≠ 0) :
    (H.iteration list w).pr (· k = false) ≤ 3 / 4 + Fintype.card G * (1 / (Fintype.card F : ℝ) ^ (D + κ) + ε) := by
  obtain ⟨b, j⟩ := k
  have choices (E : Choices C P F D κ d₀ → Prop) : ((listPieces list w).pr fun o => E o.1) = (unif _).pr E := by
    simp only [listPieces, Law.pr, Law.ex_bind, Law.ex_map]
    exact Law.ex_congr _ fun _ => by dsimp +instances only; exact Law.ex_const ..
  -- Three things can go wrong. The masks may be degenerate at `j`,
  have degenerate : ((listPieces list w).pr fun ((_, R), _) => ¬ IsUnit (pivots (leading D κ) (H.sum R j))) ≤ 3 / 4 :=
    ((choices _).trans (pr_unif_snd _)).trans_le (H.pr_degenerate_le j)
  -- a sum may be hashed to zero,
  have collides (g : G) : ((listPieces list w).pr fun ((Λ, _), _) => Matrix.of Λ *ᵥ H.sum (w (b, g)) j = 0) =
      1 / (Fintype.card F : ℝ) ^ (D + κ) :=
    ((choices _).trans (pr_unif_fst _)).trans (pr_hash_zero (none g))
  -- or a false positive may be missed.
  have missed (g : G) : ((listPieces list w).pr fun ((Λ, R), lists) =>
      FalsePositive (Matrix.of Λ *ᵥ H.sum (w (b, g)) j) (H.sum R j) ∧ ∀ i, lists (b, g) i ≠ j) ≤ ε := by
    simp only [listPieces, Law.pr_bind, Law.pr_map, ex_unif_pair]
    refine Law.ex_le_const _ fun Λ => le_of_eq_of_le (Law.ex_congr _ fun R => ?_)
      (complete (fun e => Matrix.of Λ *ᵥ w (b, g) e) j)
    rw [show H.sum (fun e => Matrix.of Λ *ᵥ w (b, g) e) j = Matrix.of Λ *ᵥ H.sum (w (b, g)) j from (mulVec_sum ..).symm]
    exact Law.pr_pi_apply (fun g => list (fun e => Matrix.of Λ *ᵥ w g e, R)) (b, g) fun l => _ ∧ ∀ i, l i ≠ j
  rw [iteration, Law.pr_map]
  refine (Law.pr_le_add _ fun ((Λ, R), lists) uncleared => ?_).trans (add_le_add degenerate
    (Law.pr_exists_le_card_mul_const _ fun g => (Law.pr_or_le ..).trans (add_le_add (collides g).le (missed g))))
  -- Otherwise every candidate is a false positive, and is listed.
  by_contra good
  simp only [not_or, not_not, not_exists] at good
  refine Bool.eq_false_iff.1 uncleared ((H.cleared_iff w).2 fun g candidate => ⟨?_, none g⟩)
  by_contra unlisted
  exact (good.2 g).2 ⟨⟨linearIndependent_of_pivots good.1, mem_span_of_fingerprint good.1 candidate, (good.2 g).1⟩,
    not_exists.1 unlisted⟩

variable (H list) in
/-- Run `t` iterations, and answer yes for the blocks that are never cleared. -/
def decideBlocks (t : ℕ) : Law (B × J → Bool) :=
  ((H.iteration list w).iid (Fin t)).map fun cleared k => decide (∀ i, cleared i k = false)

/-- With a complete listing function, all the answers are right except with exponentially small probability. -/
theorem Complete.decides [Fintype J] (complete : H.Complete list ε)
    (small : Fintype.card G * (1 / (Fintype.card F : ℝ) ^ (D + κ) + ε) ≤ 1 / 8) (t : ℕ) :
    (H.decideBlocks list w t).pr (· ≠ fun k => decide (∃ g, H.sum (w (k.1, g)) k.2 = 0)) ≤
      Fintype.card (B × J) * (7 / 8) ^ t := by
  refine (Law.pr_mono _ fun _ => Function.ne_iff.1).trans (Law.pr_exists_le_card_mul_const _ fun k => ?_)
  have always := Law.pr_iid_forall (ι := Fin t) (H.iteration list w) (· k = false)
  rw [Fintype.card_fin] at always
  simp only [decideBlocks, Law.pr_map, ne_eq, decide_eq_decide]
  by_cases solution : ∃ g, H.sum (w (k.1, g)) k.2 = 0
  · simp only [solution, iff_true]
    rw [Law.pr_not, always, H.never_cleared list w solution, one_pow, sub_self]
    positivity
  · simp only [solution, iff_false, not_not]
    rw [always]
    exact pow_le_pow_left₀ (Law.pr_nonneg _ _) (by linarith [complete.often_cleared w (not_exists.1 solution)]) t

end Hypergraph
end MerklePuzzles
