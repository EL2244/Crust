import AverageThreeSum.Method.Listing
import MerklePuzzles.Method.Function
import Shared.Probability.RandomLinear

/-!
# Surround the input with random copies (Sections 2.1 to 2.3)

Adding every combination of `D` random masks to a table gives `q ^ D` *copies*. One is the table itself. Each of the
others is a uniform table, whose zeros the solver can list. Whether a hyperedge is a zero of some copy depends only on
its sum modulo the sums of the masks. That is a shorter vector, so the zeros of all the copies together are easier to
count. If the listed zeros account for that total, the table itself has none.

The paper reduces modulo the span of the masks whenever they are independent. We ask that they be independent on the
first `D` coordinates, as in the example of Section 2.2. This happens with probability at least 1/4, which is enough.
From the companion note 000076, `pivots` is the matrix of these coordinates, and `reduce` subtracts from a vector the
combination of the masks that makes them vanish.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Matrix

variable {F : Type} [Field F] {D κ d₀ : ℕ}

/-- Add the combination `θ` of the masks `R` to `w`. This applies to tables, and also to their sums on one hyperedge. -/
def copy {V : Type} [AddCommGroup V] [Module F V] (w : V) (R : Fin D → V) (θ : Fin D → F) : V := w + ∑ i, θ i • R i

/-- **Every masked copy is uniform,** whatever the input is. -/
theorem law_copy [Fintype F] {V : Type} [AddCommGroup V] [Module F V] [Finite V] (w : V) {θ : Fin D → F}
    (masked : θ ≠ 0) : (law fun R => copy w R θ) = unif V :=
  (law_comp (law_sum_smul masked) (w + ·)).trans (law_add_left w)

/-! ## Why the total is easy

We follow one hyperedge through the copies. It has the sum `u` in the input and the sum `r i` in the mask `i`. -/

/-- From copy to copy, the first `D` coordinates of the sum run through all possibilities. -/
def Nondegenerate (r : Fin D → Fin (D + κ) → F) : Prop := IsUnit (pivots (Fin.castAdd κ) r)

/-- The last `κ` coordinates of the sum, in the copy in which the first `D` vanish. If these vanish too, the hyperedge
is a *candidate*. -/
def shorten (r : Fin D → Fin (D + κ) → F) (u : Fin (D + κ) → F) (k : Fin κ) : F :=
  reduce (Fin.castAdd κ) r u (Fin.natAdd D k)

variable [Fintype F] [DecidableEq F] {r : Fin D → Fin (D + κ) → F}

/-- **A candidate is a zero of exactly one copy,** and any other hyperedge is a zero of none. -/
theorem zeros_in_all_copies (h : Nondegenerate r) (u : Fin (D + κ) → F) :
    (∑ θ : Fin D → F, if copy u r θ = 0 then 1 else 0) = if shorten r u = 0 then 1 else 0 := by
  -- The copy in which the first `D` coordinates vanish.
  let θ₀ : Fin D → F := -((fun i => u (Fin.castAdd κ i)) ᵥ* (pivots (Fin.castAdd κ) r)⁻¹)
  have reduced : copy u r θ₀ = reduce (Fin.castAdd κ) r u := by simp [copy, reduce, θ₀, sub_eq_add_neg]
  have unique (θ : Fin D → F) (zero : copy u r θ = 0) : θ = θ₀ := by
    obtain rfl : u = ∑ i, (-θ) i • r i := by simpa using eq_neg_of_add_eq_zero_left zero
    exact (neg_neg θ).symm.trans (congrArg Neg.neg (coefficients_combination h (-θ)).symm)
  rw [Fintype.sum_eq_single θ₀ fun θ other => ite_eq_right (mt (unique θ) other), reduced]
  refine if_congr ⟨fun zero => funext fun k => congrFun zero _, fun zero => funext fun c => ?_⟩ rfl rfl
  induction c using Fin.addCases with
  | left i => exact reduce_pivot h u i
  | right k => exact congrFun zero k

/-! ## Subtracting within a block

A *block* consists of the same hyperedge in several pieces `g` of the input. All pieces get the same masks. -/

variable {G : Type} [Fintype G]

open Classical in
/-- A block is *cleared* if the zeros that were listed in its masked copies are as many as its candidates. -/
def Cleared (r : Fin D → Fin (D + κ) → F) (u : G → Fin (D + κ) → F) (listed : G × (Fin D → F) → Prop) : Prop :=
  Nondegenerate r ∧
    (∑ c, if listed c ∧ c.2 ≠ 0 ∧ copy (u c.1) r c.2 = 0 then 1 else 0) = ∑ g, if shorten r (u g) = 0 then 1 else 0

/-- The two numbers agree exactly if the input has no zero in the block and no zero of a masked copy was missed. -/
theorem cleared_iff {u : G → Fin (D + κ) → F} {listed : G × (Fin D → F) → Prop} :
    Cleared r u listed ↔
      Nondegenerate r ∧ (∀ g, u g ≠ 0) ∧ ∀ c : G × (Fin D → F), c.2 ≠ 0 → copy (u c.1) r c.2 = 0 → listed c := by
  refine and_congr_right fun nondegenerate => ?_
  have total : (∑ g, if shorten r (u g) = 0 then 1 else 0) =
      ∑ c : G × (Fin D → F), if copy (u c.1) r c.2 = 0 then 1 else 0 := by
    simp only [Fintype.sum_prod_type, zeros_in_all_copies nondegenerate]
  have unmasked (g : G) : copy (u g) r (0 : Fin D → F) = u g := by simp [copy]
  -- Every term on the left is also one on the right, so the sums agree only if they do term by term.
  rw [total]
  refine (Finset.sum_eq_sum_iff_of_le fun c _ => by split_ifs <;> simp_all).trans
    ⟨fun same => ⟨fun g zero => ?_, fun c _ zero => ?_⟩, fun ⟨nonzero, all⟩ c _ => ?_⟩
  · simpa [zero, copy] using same (g, 0) (Finset.mem_univ _)
  · exact by_contra fun missed => by simpa [missed, zero] using same c (Finset.mem_univ _)
  · by_cases masked : c.2 = 0
    · simp [masked, unmasked, nonzero]
    · by_cases zero : copy (u c.1) r c.2 = 0 <;> simp [masked, zero, all c]

/-! ## One round of the reduction

The input is cut into the pieces `w (b, g)`, which are arbitrary tables. The block `(b, j)` consists of the hyperedge
`j` in the pieces `w (b, g)` for all `g`. -/

variable {J C P B : Type} [AddCommGroup J] [AddCommGroup P] [Fintype C] [Finite P] [Finite B] (H : Hypergraph J C P)
  (list : Table C P (Fin (D + κ) → F) → Law (Set J))

/-- Draw the masks, have the zeros of every copy of every piece listed, and say which blocks are cleared. -/
def maskAndSubtract (w : B × G → Table C P (Fin (D + κ) → F)) : Law (B × J → Prop) :=
  (unif (Fin D → Table C P (Fin (D + κ) → F))).bind fun R =>
    (Law.pi fun c : B × G × (Fin D → F) => list (copy (w (c.1, c.2.1)) R c.2.2)).map fun listed k =>
      Cleared (fun i => H.sum (R i) k.2) (fun g => H.sum (w (k.1, g)) k.2) fun c => k.2 ∈ listed (k.1, c)

/-- **The four steps of Section 2.3.** The entries are first hashed to the length that the solver can take. -/
def oneRound (w : B × G → Table C P (Fin d₀ → F)) : Law (B × J → Prop) :=
  (unif (Fin (D + κ) → Fin d₀ → F)).bind fun Λ => maskAndSubtract H list fun g e => Matrix.of Λ *ᵥ w g e

omit [Fintype F] [DecidableEq F] [Finite P] in
theorem sum_hashed (Λ : Matrix (Fin (D + κ)) (Fin d₀) F) (W : Table C P (Fin d₀ → F)) (j : J) :
    H.sum (fun e => Λ *ᵥ W e) j = Λ *ᵥ H.sum W j := (mulVec_sum ..).symm

omit [Fintype F] [DecidableEq F] [Finite P] in
theorem sum_copy (W : Table C P (Fin (D + κ) → F)) (R : Fin D → Table C P (Fin (D + κ) → F)) (θ : Fin D → F) (j : J) :
    H.sum (copy W R θ) j = copy (H.sum W j) (fun i => H.sum (R i) j) θ := by
  simp only [Hypergraph.sum, copy, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply,
    Finset.smul_sum]
  rw [Finset.sum_comm]

/-- **A block with a solution is never cleared,** whatever is listed. -/
theorem never_cleared (w : B × G → Table C P (Fin d₀ → F)) {k : B × J} (solution : ∃ g, H.sum (w (k.1, g)) k.2 = 0) :
    (oneRound H list w).pr (· k) = 0 := by
  obtain ⟨g, zero⟩ := solution
  have survives (Λ : Fin (D + κ) → Fin d₀ → F) : ¬ ∀ g, H.sum (fun e => Matrix.of Λ *ᵥ w (k.1, g) e) k.2 ≠ 0 :=
    fun none => none g (by rw [sum_hashed, zero, mulVec_zero])
  simp only [oneRound, maskAndSubtract, Law.pr_bind, Law.pr_map, cleared_iff, survives, false_and, and_false,
    Law.pr_false, Law.ex_const]

variable [Nonempty C]

omit [DecidableEq F] in
theorem pr_degenerate (j : J) :
    ((unif (Fin D → Table C P (Fin (D + κ) → F))).pr fun R => ¬ Nondegenerate fun i => H.sum (R i) j) ≤ 3 / 4 := by
  have likely := quarter_le_pr_pivots (F := F) (e := Fin.castAdd κ (n := D)) fun _ _ h => Fin.ext (congrArg Fin.val h :)
  rw [← law_pi_unif fun _ : Fin D => H.law_sum (V := Fin (D + κ) → F) j] at likely
  rw [Law.pr_not]
  exact (sub_le_sub_left likely 1).trans_eq (by norm_num)

variable {H list} {ε : ℝ}

/-- A block without a zero is cleared unless its masks are degenerate or a zero of a masked copy is missed. -/
theorem MissesAtMost.pr_not_cleared (h : MissesAtMost H list ε) (w : B × G → Table C P (Fin (D + κ) → F)) {b : B}
    {j : J} (none : ∀ g, H.sum (w (b, g)) j ≠ 0) :
    (maskAndSubtract H list w).pr (¬ · (b, j)) ≤ 3 / 4 + Fintype.card (G × (Fin D → F)) * ε := by
  -- An outcome consists of the masks and all the lists.
  let lists (R : Fin D → Table C P (Fin (D + κ) → F)) (c : B × G × (Fin D → F)) := list (copy (w (c.1, c.2.1)) R c.2.2)
  let run := (unif _).bind fun R => (Law.pi (lists R)).map fun listed => (R, listed)
  have degenerate : (run.pr fun o => ¬ Nondegenerate fun i => H.sum (o.1 i) j) ≤ 3 / 4 := by
    have masks : run.map Prod.fst = unif _ := by simp [run]
    exact (masks ▸ pr_degenerate (F := F) (D := D) (κ := κ) H j :)
  -- A masked copy is uniform, so the promise about uniform tables applies to it.
  have missed (c : G × (Fin D → F)) :
      (run.pr fun o => c.2 ≠ 0 ∧ H.sum (copy (w (b, c.1)) o.1 c.2) j = 0 ∧ j ∉ o.2 (b, c)) ≤ ε := by
    by_cases masked : c.2 = 0
    · exact (Law.pr_eq_zero _ fun _ h => h.1 masked).trans_le h.nonneg
    refine le_trans ?_ (h j)
    rw [← law_copy (w (b, c.1)) masked]
    refine Law.ex_mono (unif (Fin D → Table C P (Fin (D + κ) → F))) fun R => ?_
    exact le_of_le_of_eq (Law.pr_mono (Law.pi _) fun _ h => h.2)
      (Law.pr_pi_apply (lists R) (b, c) fun S => H.sum (copy (w (b, c.1)) R c.2) j = 0 ∧ j ∉ S)
  refine le_trans ?_ (add_le_add degenerate (run.pr_exists_le_card_mul_const missed))
  refine run.pr_le_add (E := fun o =>
    ¬ Cleared (fun i => H.sum (o.1 i) j) (fun g => H.sum (w (b, g)) j) fun c => j ∈ o.2 (b, c)) fun o => ?_
  simp only [cleared_iff, sum_copy]
  grind

/-- **Any other block is often cleared.** The hash makes each of its sums zero by accident with probability
`q ^ (-(D + κ))`. -/
theorem MissesAtMost.often_cleared (h : MissesAtMost H list ε) (w : B × G → Table C P (Fin d₀ → F)) {k : B × J}
    (none : ∀ g, H.sum (w (k.1, g)) k.2 ≠ 0) : (oneRound H list w).pr (¬ · k) ≤
      3 / 4 + Fintype.card (G × (Fin D → F)) * ε + Fintype.card G * (1 / Fintype.card (Fin (D + κ) → F)) := by
  have accidents : ((unif (Fin (D + κ) → Fin d₀ → F)).pr fun Λ => ∃ g, Matrix.of Λ *ᵥ H.sum (w (k.1, g)) k.2 = 0) ≤
      Fintype.card G * (1 / Fintype.card (Fin (D + κ) → F)) :=
    Law.pr_exists_le_card_mul_const _ fun g => (pr_eq_of_unif (law_mulVec (none g)) 0).le
  rw [oneRound, Law.pr_bind]
  refine le_trans (Law.ex_le_add_pr _ (add_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) h.nonneg))
    (fun _ => Law.pr_le_one ..) fun Λ lucky => ?_) (add_le_add le_rfl accidents)
  exact h.pr_not_cleared _ fun g => by rw [sum_hashed]; exact not_exists.1 lucky g

end AverageThreeSum
