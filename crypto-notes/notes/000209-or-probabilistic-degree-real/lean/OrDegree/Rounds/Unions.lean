import OrDegree.Rounds.Score

/-!
# Section 5.2: unions of supports of derivatives

The derivatives by the variables of a durable monomial are undone in steps, in order of lifetime. Step `b` may look only at
the lifetimes that exceed `b`, so it does not know the monomial, and takes a union over all the sets that could be what is
left of it.

The paper's `B_b(D)` is `derivUnion κ Q (after b life) (D - κ * b)`. That it does not look ahead is visible in this
expression, since `after b` forgets the lifetimes up to `b`. Subtraction stops at `0`, which does no harm, as durability
is never negative.
-/

noncomputable section

namespace OrDegree

open Finset Function

variable {ι : Type} [Fintype ι] {κ b D : ℕ} {life : ι → ℕ} {Q : Multilinear ι} {S W : Finset ι}

/-- **Equation (5.2).** The sets of surviving variables that have durability at least `D`. -/
def candidates (κ : ℕ) (life : ι → ℕ) (D : ℕ) : Finset (Finset ι) :=
  {W | (∀ i ∈ W, 0 < life i) ∧ D ≤ durability κ life W}

theorem mem_candidates : W ∈ candidates κ life D ↔ (∀ i ∈ W, 0 < life i) ∧ D ≤ durability κ life W := by
  simp [candidates]

/-- What is left of a durable set after `b` rounds is a candidate. -/
theorem filter_mem_candidates (h : D ≤ durability κ life S) (b : ℕ) :
    {i ∈ S | b < life i} ∈ candidates κ (after b life) (D - κ * b) :=
  mem_candidates.2 ⟨fun _ hi => Nat.sub_pos_of_lt (mem_filter.1 hi).2,
    (Nat.sub_le_sub_right h _).trans (durability_sub_le κ life S b)⟩

variable [DecidableEq ι]

/-- The union of the supports of `∂_W Q` over all candidates `W`. -/
def derivUnion (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) (D : ℕ) : Set (ι → Bool) :=
  {x | ∃ W ∈ candidates κ life D, x ∈ support (Q.deriv W)}

/-- **Lemma 5.4, first part.** Each union lies in the cylinder of the next one along `R_{b+1}`, the variables of lifetime
exactly `b + 1`. -/
theorem derivUnion_subset_cylinder (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) (D b : ℕ) :
    derivUnion κ Q (after b life) (D - κ * b) ⊆
      cylinder (derivUnion κ Q (after (b + 1) life) (D - κ * (b + 1))) {i | life i = b + 1} := by
  rintro x ⟨W, hW, hx⟩
  obtain ⟨alive, durable⟩ := mem_candidates.1 hW
  have next := filter_mem_candidates durable 1
  rw [after_after, Nat.sub_sub, ← mul_add] at next
  rw [← filter_union_filter_not_eq (fun i => 1 < after b life i) W, union_comm] at hx
  refine cylinder_mono (fun y hy => by exact ⟨_, next, hy⟩) (fun i hi => ?_) (Q.support_deriv_union _ _ hx)
  have := alive i (mem_filter.1 hi).1
  have := (mem_filter.1 hi).2
  simp only [after] at *
  exact mem_filter.2 ⟨mem_univ i, by omega⟩

/-- **Lemma 5.4, second part.** When no variable survives, no derivative is left. -/
theorem derivUnion_subset_support (dead : ∀ i, life i ≤ b) : derivUnion κ Q (after b life) D ⊆ support Q.eval := by
  rintro x ⟨W, hW, hx⟩
  obtain rfl : W = ∅ := eq_empty_of_forall_notMem fun i hi =>
    ((mem_candidates.1 hW).1 i hi).ne' (Nat.sub_eq_zero_of_le (dead i))
  rwa [Q.deriv_empty] at hx

/-! ## Guessing the durability -/

/-- **Definition 5.5.** The guess `D` is admissible in step `b` if it is within `2 κ b` of the largest guess with a nonempty
union, and its union is a support of degree `3 κ b`. -/
structure Admissible (κ b : ℕ) (Q : Multilinear ι) (life : ι → ℕ) (D : ℕ) : Prop where
  nonempty : (derivUnion κ Q life D).Nonempty
  near_largest : ∀ D', (derivUnion κ Q life D').Nonempty → D' < D + 2 * (κ * b)
  low_degree : IsSupport (3 * (κ * b)) (derivUnion κ Q life D)

open Classical in
/-- The unions that step `b` has to provide for. -/
def admissibleUnions (κ b : ℕ) (Q : Multilinear ι) (life : ι → ℕ) : Finset (Set (ι → Bool)) :=
  {B | ∃ D, Admissible κ b Q life D ∧ derivUnion κ Q life D = B}

theorem mem_admissibleUnions {B : Set (ι → Bool)} :
    B ∈ admissibleUnions κ b Q life ↔ ∃ D, Admissible κ b Q life D ∧ derivUnion κ Q life D = B := by
  simp [admissibleUnions]

theorem card_admissibleUnions_le (κ b : ℕ) (Q : Multilinear ι) (life : ι → ℕ) :
    #(admissibleUnions κ b Q life) ≤ 2 * (κ * b) := by
  classical
  let least := sInf {D | Admissible κ b Q life D}
  have window : admissibleUnions κ b Q life ⊆ (Ico least (least + 2 * (κ * b))).image (derivUnion κ Q life) := by
    intro B hB
    obtain ⟨D, hD, rfl⟩ := mem_admissibleUnions.1 hB
    have admissible : Admissible κ b Q life least := Nat.sInf_mem (s := {D | Admissible κ b Q life D}) ⟨D, hD⟩
    exact mem_image_of_mem _ (mem_Ico.2 ⟨Nat.sInf_le hD, admissible.near_largest D hD.nonempty⟩)
  simpa using (card_le_card window).trans card_image_le

end OrDegree
