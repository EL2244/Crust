import Nechiporuk.Basic.Walks
import Nechiporuk.RankBound.Monomials

/-!
# A path has room for only a few long steps

This is the proof of Lemmas 5.4 and 9.4, in one setting that covers both. `B` is the set of the edges that read the block.
The weight of an edge is `w e + χ e`. The part `w e` lies in an algebra `A` (of functions, or polynomials, in the variables
outside the block) and is fixed. The part `χ e` is a scalar that depends on the assignment to the block, and is zero outside
`B`.

The scalars need only form a semiring. Taking them to be ℕ gives the bound on the cover number.
-/

noncomputable section

namespace Nechiporuk

open Finset Real Submodule

variable {K A : Type} [CommSemiring K] [CommSemiring A] [Algebra K A]

/-! ## Homogeneous combinations of given elements -/

section Homogeneous

open MvPolynomial

variable {σ : Type} {value : σ → A} {degree : σ → ℕ} {m n : ℕ}

variable (K) in
/-- The forms of degree `n` in the elements `value s`, of which each has the degree `degree s`. -/
def homogeneous (value : σ → A) (degree : σ → ℕ) (n : ℕ) : Submodule K A :=
  (weightedHomogeneousSubmodule K degree n).map (aeval value).toLinearMap

theorem value_mem_homogeneous (s : σ) : value s ∈ homogeneous K value degree (degree s) :=
  ⟨X s, isWeightedHomogeneous_X K degree s, aeval_X value s⟩

theorem mul_mem_homogeneous {a b : A} (ha : a ∈ homogeneous K value degree m) (hb : b ∈ homogeneous K value degree n) :
    a * b ∈ homogeneous K value degree (m + n) := by
  obtain ⟨⟨p, hp, rfl⟩, q, hq, rfl⟩ := And.intro ha hb
  exact ⟨p * q, IsWeightedHomogeneous.mul hp hq, map_mul (aeval value) p q⟩

theorem prod_mem_homogeneous {J : Type} (s : Finset J) {a : J → A} (h : ∀ j, a j ∈ homogeneous K value degree n) :
    ∏ j ∈ s, a j ∈ homogeneous K value degree (#s * n) := by
  choose p form equal using h
  exact ⟨∏ j ∈ s, p j, by simpa using IsWeightedHomogeneous.prod s p _ fun j _ => form j, by simp [← equal]⟩

/-- The monomials span the forms. -/
theorem homogeneous_le_span [Fintype σ] [DecidableEq σ] [DecidableEq A] (pos : ∀ s, 1 ≤ degree s) :
    homogeneous K value degree n ≤ span K ((exponents degree n).image fun ξ => ∏ s, value s ^ ξ s : Finset A) := by
  rintro _ ⟨p, form, rfl⟩
  simp only [AlgHom.toLinearMap_apply, aeval_def, eval₂_eq', ← Algebra.smul_def]
  refine sum_mem fun ξ hξ => smul_mem _ _ (subset_span (mem_image.2 ⟨ξ, (mem_exponents pos).2 ?_, rfl⟩))
  simpa [Finsupp.weight_eq_sum] using form (mem_support_iff.1 hξ)

end Homogeneous

namespace Graph

variable {G : Graph} {B : Finset G.Edge}

/-! ## Step 1: order -/

/-- A numbering of the edges in `B` by 1, …, `#B` that increases along every walk. -/
structure Numbering (G : Graph) (B : Finset G.Edge) where
  number : B → ℕ
  injective : Function.Injective number
  pos : ∀ e, 0 < number e
  le_card : ∀ e, number e ≤ #B
  increasing : ∀ e e' : B, G.Walk (G.head e) (G.tail e') → number e < number e'

/-- This is the one place where the bound depends on the absence of cycles. -/
theorem Acyclic.nonempty_numbering (hG : G.Acyclic) (B : Finset G.Edge) : Nonempty (G.Numbering B) := by
  obtain ⟨rank, increases⟩ := hG.exists_rank
  -- Sort the edges by the ranks of their tails.
  let key (i : Fin #B) := rank (G.tail (B.equivFin.symm i))
  let place : B ≃ Fin #B := B.equivFin.trans (Tuple.sort key).symm
  refine ⟨fun e => place e + 1, fun e e' h => place.injective (Fin.ext (Nat.succ_injective h)), fun _ => Nat.succ_pos _,
    fun e => (place e).2, fun e e' p => Nat.succ_lt_succ ((Tuple.monotone_sort key).reflect_lt ?_)⟩
  simpa [place, key] using (increases e).trans_le (rank_le_of_walk increases p)

namespace Numbering

variable (N : G.Numbering B)

/-- A step starts at an edge of `B` or at the source (`none`), which has the number 0. -/
def start (i : Option B) : ℕ := i.elim 0 N.number

/-- It stops at an edge of `B` or at the sink (`none`), which has the number `#B + 1`. -/
def stop (j : Option B) : ℕ := j.elim (#B + 1) N.number

/-- The possible steps. -/
abbrev Step := {s : Option B × Option B // N.start s.1 < N.stop s.2}

/-- The length of a step. -/
def length (s : N.Step) : ℕ := N.stop s.1.2 - N.start s.1.1

/-- The weight w_ij of a step: the sum over all the ways to make it. -/
def weight (w : G.Edge → A) (s : N.Step) : A :=
  G.walkSum w (s.1.1.elim G.source (G.head ·)) (s.1.2.elim G.sink (G.tail ·))

theorem length_pos (s : N.Step) : 1 ≤ N.length s := Nat.sub_pos_of_lt s.2

theorem stop_injective : Function.Injective N.stop := by
  rintro (_ | e) (_ | e') h
  · rfl
  · exact absurd (h.trans_le (N.le_card e')) (Nat.not_succ_le_self _)
  · exact absurd (h.symm.trans_le (N.le_card e)) (Nat.not_succ_le_self _)
  · exact congrArg _ (N.injective h)

/-- There are at most `#B + 1` possible steps of each length, since such a step is determined by its start. -/
theorem card_steps_le (d : ℕ) : #{s | N.length s = d} ≤ #B + 1 := by
  refine (card_le_card_of_injOn (t := univ) (·.1.1) (fun _ _ => mem_coe.2 (mem_univ _)) ?_).trans (by simp)
  rintro ⟨⟨i, j⟩, hj⟩ hs ⟨⟨_, j'⟩, hj'⟩ hs' ⟨⟩
  have same : N.stop j - N.start i = N.stop j' - N.start i := (mem_filter.1 hs).2.trans (mem_filter.1 hs').2.symm
  dsimp only at hj hj'
  obtain rfl : j = j' := N.stop_injective (by omega)
  rfl

/-! ## Step 2: decomposition of the value -/

/-- **(5.1).** The sum over all paths is a combination of products of steps. In each product the lengths add up to
`#B + 1`. -/
theorem pathSum_mem (hG : G.Acyclic) (w : G.Edge → A) {χ : G.Edge → K} (hχ : ∀ e ∉ B, χ e = 0) :
    G.pathSum (fun e => w e + algebraMap K A (χ e)) ∈ homogeneous K (N.weight w) N.length (#B + 1) := by
  suffices ∀ i : Option B, G.walkSum (w + fun e => algebraMap K A (χ e)) (i.elim G.source (G.head ·)) G.sink ∈
      homogeneous K (N.weight w) N.length (#B + 1 - N.start i) from this none
  intro i
  induction hn : #B + 1 - N.start i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    subst hn
    rw [hG.walkSum_add]
    refine add_mem ?_ (sum_mem fun e _ => ?_)
    · -- One step leads to the sink,
      exact value_mem_homogeneous (value := N.weight w) (degree := N.length)
        ⟨(i, none), by cases i; exacts [Nat.succ_pos _, Nat.lt_succ_of_le (N.le_card _)]⟩
    -- or the first step leads to an edge `e` of `B`, which comes later in the order.
    by_cases he : e ∈ B
    swap
    · simp [hχ e he]
    by_cases possible : G.walkSum w (i.elim G.source (G.head ·)) (G.tail e) = 0
    · simp [possible]
    obtain ⟨p⟩ := nonempty_walk_of_walkSum_ne_zero possible
    have later : N.start i < N.number ⟨e, he⟩ := by cases i; exacts [N.pos _, N.increasing _ ⟨e, he⟩ p]
    have := N.le_card ⟨e, he⟩
    rw [show #B + 1 - N.start i = (N.number ⟨e, he⟩ - N.start i) + (#B + 1 - N.number ⟨e, he⟩) by omega,
      ← Algebra.smul_def]
    exact mul_mem_homogeneous (value_mem_homogeneous (value := N.weight w) (degree := N.length) ⟨(i, some ⟨e, he⟩), later⟩)
      (smul_mem _ _ (ih _ (by omega) (some ⟨e, he⟩) rfl))

end Numbering

/-! ## Step 3: products -/

/-- **Few monomials span all the products of `r` outputs.** Here `r` is the number of elements of `J`. -/
theorem Acyclic.few_monomials_span (hG : G.Acyclic) (B : Finset G.Edge) (w : G.Edge → A) (J : Type) [Fintype J]
    [Nonempty J] : ∃ monomials : Finset A, #monomials ≤ exp (π * (#B + 1) * √(2 * Fintype.card J / 3)) ∧
      ∀ χ : J → G.Edge → K, (∀ j, ∀ e ∉ B, χ j e = 0) →
        ∏ j, G.pathSum (fun e => w e + algebraMap K A (χ j e)) ∈ span K (monomials : Set A) := by
  classical
  obtain ⟨N⟩ := hG.nonempty_numbering B
  refine ⟨(exponents N.length (Fintype.card J * (#B + 1))).image fun ξ => ∏ s, N.weight w s ^ ξ s, ?_, fun χ hχ => ?_⟩
  · refine (Nat.cast_le.2 card_image_le).trans ?_
    simpa using card_exponents_le N.length_pos N.card_steps_le (Nat.cast_pos.2 (Fintype.card_pos (α := J))) (Nat.cast_mul ..)
  · exact homogeneous_le_span N.length_pos (prod_mem_homogeneous univ fun j => N.pathSum_mem hG w (hχ j))

end Graph

end Nechiporuk
