import DegreeFalls.SecondExample.AddX
import DegreeFalls.SecondExample.AddY
import DegreeFalls.SecondExample.Condition
import DegreeFalls.SecondExample.Truncated

/-!
# A generic Frobenius sequence is regular (Lemma 10.5)

The two inductions of the paper. A system has the places `0, …, a`. The place `0` holds the sequence that we care about,
and the place `j` holds the block `B_j`, with `d` variables and length `q + ⌊lg j⌋`. Step 2 takes the variables of the
place `0` away in groups of `d`, until only blocks `B_j` remain. Step 1 then takes the variables `y` away one at a time,
following the recursion (10.1), until no forms remain.
-/

namespace DegreeFalls.SecondExample
open Finset Λ Function

variable {K α β : Type} {X X' V : Finset α} {Y Y' : Finset β} {κ s t k a l b d q j p : ℕ} {σ : Fin (a + 1) → Block α}

/-! ## The systems that occur -/

/-- A block of degree `1`, with at least `c` variables, all from `X'`, and at most `L` forms. -/
def Block.IsLinear (B : Block α) (X' : Finset α) (c L : ℕ) : Prop :=
  B.bound ≤ 1 ∧ B.vars ⊆ X' ∧ c ≤ #B.vars ∧ B.length ≤ L

/-- The systems of Step 1: some of the blocks `B_1, …, B_{j-1}`, and at the place `j` a block with `c` variables and
length `L`. -/
def FirstBlocks (X' : Finset α) (d q j c L : ℕ) (σ : Fin (a + 1) → Block α) : Prop :=
  ∀ r, (σ r).Idle ∨
    0 < r.val ∧ (r.val < j ∧ (σ r).IsLinear X' d (q + Nat.log 2 r) ∨ r.val = j ∧ (σ r).IsLinear X' c L)

theorem FirstBlocks.update {r : Fin (a + 1)} {c L c' L' : ℕ} {B : Block α} (blocks : FirstBlocks X' d q r c L σ)
    (pos : 0 < r.val) (hB : B.IsLinear X' c' L') : FirstBlocks X' d q r c' L' (update σ r B) := fun r' => by
  rcases eq_or_ne r' r with rfl | ne
  · rw [update_self]
    exact .inr ⟨pos, .inr ⟨rfl, hB⟩⟩
  · simpa only [update_of_ne ne, Fin.val_inj, ne, false_and] using blocks r'

variable [DecidableEq α]

/-- The systems of Step 2: a sequence of length `p q` and degree `min j (k + s)` that has all the marked variables and
enough others, together with some of the blocks `B_{j+1}, …, B_a`. -/
structure Stage (X X' : Finset α) (d q s j k p : ℕ) (σ : Fin (a + 1) → Block α) : Prop where
  separate : Separate σ
  unmarked_free : X' ⊆ X
  free : (σ 0).vars ⊆ X
  marked : X \ X' ⊆ (σ 0).vars
  length : (σ 0).length ≤ p * q
  bound : (σ 0).bound ≤ min j (k + s)
  many : (p + j - 1) * d ≤ #(σ 0).vars
  many_unmarked : (p + k - 1) * d ≤ #((σ 0).vars ∩ X')
  others : ∀ r, r ≠ 0 → (σ r).length = 0 ∨ j < r.val ∧ (σ r).IsLinear X' d (q + Nat.log 2 r)

private theorem le_card_sdiff_group {A : Finset α} {m n : ℕ} (many : m * d ≤ #A) (card : #V = d) (le : n ≤ m - 1) :
    n * d ≤ #(A \ V) := by
  have h := Nat.mul_le_mul_right d le
  have := le_card_sdiff V A
  rw [Nat.sub_one_mul] at h
  omega

namespace Stage

/-- Once the sequence has no forms or no degree left, only blocks remain. -/
theorem firstBlocks (h : Stage X X' d q s j k p σ) (zero : j = 0 ∨ p = 0) :
    FirstBlocks X' d q a d (q + Nat.log 2 a) σ := fun r => by
  rcases eq_or_ne r 0 with rfl | ne
  · rcases zero with rfl | rfl
    exacts [.inl (.inr (by simpa using h.bound)), .inl (.inl (by simpa using h.length))]
  · refine (h.others r ne).imp .inl fun ⟨lt, linear⟩ => ⟨by omega, ?_⟩
    exact (Nat.le_of_lt_succ r.2).lt_or_eq.imp (⟨·, linear⟩) fun e => ⟨e, by rwa [e] at linear⟩

theorem unmark (h : Stage X X' d q s j k p σ) : Stage X X d q s j j p σ :=
  { h with
    unmarked_free := Subset.rfl
    marked := by simp
    bound := h.bound.trans (by omega)
    many_unmarked := by rw [inter_eq_left.2 h.free]; exact h.many
    others := fun r ne => (h.others r ne).imp_right fun ⟨lt, bound, sub, rest⟩ =>
      ⟨lt, bound, sub.trans h.unmarked_free, rest⟩ }

private theorem marked_sdiff (h : Stage X X' d q s j k p σ) (sub : V ⊆ X') : X \ X' ⊆ (σ 0).vars \ V :=
  fun _ hx => mem_sdiff.2 ⟨h.marked hx, fun mem => (mem_sdiff.1 hx).2 (sub mem)⟩

/-- The case in which the group `V` does not appear. -/
theorem fewer_forms (h : Stage X X' d q s j k (p + 1) σ) (sub : V ⊆ X') (card : #V = d) :
    Stage X X' d q s j k p (update σ 0 ⟨(σ 0).vars \ V, (σ 0).length - q, (σ 0).bound⟩) where
  separate := h.separate.shrink sdiff_subset
  unmarked_free := h.unmarked_free
  free := by rw [update_self]; exact sdiff_subset.trans h.free
  marked := by rw [update_self]; exact h.marked_sdiff sub
  length := by simpa [add_mul] using h.length
  bound := by rw [update_self]; exact h.bound
  many := by rw [update_self]; exact le_card_sdiff_group h.many card (by omega)
  many_unmarked := by
    rw [update_self, sdiff_inter_right_comm]
    exact le_card_sdiff_group h.many_unmarked card (by omega)
  others r ne := by rw [update_of_ne ne]; exact h.others r ne

/-- The case in which the group `V` becomes the next block. -/
theorem lower_degree (h : Stage X X' d q s (j + 1) (k + 1) p σ) {r : Fin (a + 1)} (hr : r.val = j + 1)
    (sub : V ⊆ (σ 0).vars) (unmarked : V ⊆ X') (card : #V = d) :
    Stage X X' d q s j k p (splitOff σ 0 r V (q + Nat.log 2 r)) :=
  have ne : 0 ≠ r := by rintro rfl; simp at hr
  { separate := h.separate.splitOff sub
    unmarked_free := h.unmarked_free
    free := by rw [splitOff_old ne]; exact sdiff_subset.trans h.free
    marked := by rw [splitOff_old ne]; exact h.marked_sdiff unmarked
    length := by rw [splitOff_old ne]; exact h.length
    bound := by rw [splitOff_old ne]; exact (Nat.sub_le_sub_right h.bound 1).trans (by omega)
    many := by rw [splitOff_old ne]; exact le_card_sdiff_group h.many card (by omega)
    many_unmarked := by
      rw [splitOff_old ne, sdiff_inter_right_comm]
      exact le_card_sdiff_group h.many_unmarked card (by omega)
    others := fun r' ne' => by
      rcases eq_or_ne r' r with rfl | other
      · rw [splitOff_new]
        exact .inr ⟨by omega, le_rfl, unmarked, card.ge, le_rfl⟩
      · rw [splitOff_other ne' other]
        exact (h.others r' ne').imp_right (And.imp_left Nat.lt_of_succ_lt) }

end Stage

/-! ## The two inductions -/

variable [Field K] [CharP K 2] [Algebra 𝔽₂ K] [IsAlgClosed K] [Fintype α] [Fintype β] [DecidableEq β]

/-- **Step 1: adding the variables `y`.** The forms use the `u` variables `Z`, of which at most `marks` are marked. -/
theorem FirstBlocks.hasExample {marks c i u L b' : ℕ} {Z : Finset β} (hX : X' ⊆ X)
    (fits : Fits d q (fun i => if b < i + l then marks else 0) j c i u L) (blocks : FirstBlocks X' d q j c L σ)
    (separate : Separate σ) (hZ : Z ⊆ Y) (many : u ≤ #Z) (few : #(Z \ Y') ≤ marks) (low : b' ≤ min i (i + l - b + t)) :
    HasExample K (truncated κ X X' Y Y' s t) Z b' σ := by
  induction fits generalizing σ Z Y' b' with
  | no_block => exact .of_idle fun r => .inl ((blocks r).resolve_right (by omega))
  | no_degree => exact .of_idle fun _ => .inr (by omega)
  | @new_block j _ _ _ _ ih =>
    refine ih (fun r => ?_) separate hZ many few low
    rcases blocks r with idle | ⟨pos, ⟨lt, linear⟩ | ⟨-, empty⟩⟩
    · exact .inl idle
    · exact .inr ⟨pos, (Nat.le_of_lt_succ lt).lt_or_eq.imp (⟨·, linear⟩) fun e => ⟨e, e ▸ linear⟩⟩
    · exact .inl (.inl (Nat.le_zero.1 empty.2.2.2))
  | @new_variable j c i u L h room hc _ _ fewer_forms lower_degree =>
    by_cases present : ¬ ∃ r : Fin (a + 1), r.val = j ∧ 0 < r.val ∧ (σ r).IsLinear X' c L
    · refine fewer_forms (fun r => (blocks r).imp_right fun ⟨pos, hr⟩ => ?_) separate hZ (by omega) few low
      exact ⟨pos, .inl (hr.resolve_right fun ⟨e, linear⟩ => present ⟨r, e, pos, linear⟩)⟩
    obtain ⟨r, rfl, pos, linear, unmarked, wide, short⟩ := not_not.1 present
    -- Either there is an unmarked variable `y`, or the degree is so low that the marks play no role.
    suffices add : ∀ Y', #(Z \ Y') ≤ marks → #(Z \ Y') < #Z → HasExample K (truncated κ X X' Y Y' s t) Z b' σ by
      by_cases matter : b < i + 1 + l
      · exact add Y' few (by simp only [ite_eq_left matter] at room; omega)
      have no_marks : #(Z \ Z) = 0 := by simp
      refine (add Z (by omega) (by omega)).of_same_monomials separate (isLowerSet_fewMarks ..)
        (isLowerSet_fewMarks ..) fun m _ hm => ?_
      have within (A) : #(m.toRight \ A) ≤ t := (card_le_card sdiff_subset).trans (by omega)
      simp only [mem_truncated, within]
    intro Y' few lt
    obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨H, sub, rfl⟩ := exists_subset_card_eq (hc.trans wide)
    have hZ' := (erase_subset y Z).trans hZ
    have many' : u ≤ #(Z.erase y) := by rw [card_erase_of_mem hy]; omega
    have few' : #(Z.erase y \ Y') ≤ marks := (card_le_card (sdiff_subset_sdiff (erase_subset y Z) Subset.rfl)).trans few
    refine .add_y separate linear sub
      (fun x hx => unrestricted_fewMarks (by simpa using hX (unmarked (sub hx))) (by simpa using unmarked (sub hx))) hy
      (fun _ => unrestricted_fewMarks (by simpa using hZ hy) (by simpa [hy] using hy'))
      (fewer_forms (blocks.update pos ?_) (separate.shrink Subset.rfl) hZ' many' few' low)
      (lower_degree (blocks.update pos ?_) (separate.shrink sdiff_subset) hZ' many' few' (by omega))
    · exact ⟨linear, unmarked, wide, Nat.sub_le_sub_right short _⟩
    · exact ⟨linear, sdiff_subset.trans unmarked, (Nat.sub_le_sub_right wide _).trans (le_card_sdiff _ _), short⟩

omit [Algebra 𝔽₂ K] in
/-- **Step 2: adding the variables `x`,** given the result of Step 1. -/
theorem Stage.hasExample (h : Stage X X' d q s j k p σ) (hj : j ≤ a)
    (blocks : ∀ X' ⊆ X, ∀ σ : Fin (a + 1) → Block α, FirstBlocks X' d q a d (q + Nat.log 2 a) σ → Separate σ →
      HasExample K (truncated κ X X' Y Y' s t) Y b σ) :
    HasExample K (truncated κ X X' Y Y' s t) Y b σ := by
  induction j generalizing p k X' σ with
  | zero => exact blocks X' h.unmarked_free σ (h.firstBlocks (.inl rfl)) h.separate
  | succ j lower_degree =>
  induction p generalizing k X' σ with
  | zero => exact blocks X' h.unmarked_free σ (h.firstBlocks (.inr rfl)) h.separate
  | succ p fewer_forms =>
    -- If `k = 0`, then the degree is at most `s`, and we may remove the marks.
    suffices add : ∀ X' k, Stage X X' d q s (j + 1) (k + 1) (p + 1) σ →
        HasExample K (truncated κ X X' Y Y' s t) Y b σ by
      cases k with
      | succ k => exact add X' k h
      | zero =>
        refine (add X j h.unmark).of_same_monomials h.separate (isLowerSet_fewMarks ..) (isLowerSet_fewMarks ..)
          fun m hm _ => ?_
        rw [mem_truncated, mem_truncated]
        refine and_congr_right fun free => ?_
        have : #(m.toLeft \ X') ≤ s :=
          (card_le_card (subset_inter sdiff_subset ((sdiff_subset_sdiff free.1 Subset.rfl).trans h.marked))).trans
            ((hm 0).trans (h.bound.trans (by omega)))
        simp [this, sdiff_eq_empty_iff_subset.2 free.1]
    intro X' k h
    obtain ⟨V, sub, card⟩ := exists_subset_card_eq ((Nat.le_mul_of_pos_left d (by omega)).trans h.many_unmarked)
    obtain ⟨sub, unmarked⟩ := subset_inter_iff.1 sub
    let r : Fin (a + 1) := ⟨j + 1, by omega⟩
    have ne : r ≠ 0 := Fin.ne_of_val_ne j.succ_ne_zero
    exact .add_x (m := r) h.separate ne.symm ((h.others r ne).resolve_right fun h => lt_irrefl _ h.1) sub
      (fun x hx => unrestricted_fewMarks (by simpa using h.unmarked_free (unmarked hx)) (by simpa using unmarked hx))
      (h.bound.trans (min_le_left _ _)) (fewer_forms (h.fewer_forms unmarked card))
      (lower_degree (h.lower_degree rfl sub unmarked card) (by omega))

omit [CharP K 2] [Algebra 𝔽₂ K] [IsAlgClosed K] in
/-- The variables outside `X` are zero in the ring. -/
theorem onCopy_sub_sequence_mem (g : α × β → K) (e : ℕ) (c : Fin κ) :
    onCopy (conjugate e g) c - sequence X g (e, c) ∈ outside K (truncated κ X X' Y Y' s t) := by
  simp only [onCopy, sequence, conjugate, Fintype.sum_prod_type]
  rw [← sum_compl_add_sum X, add_sub_cancel_right]
  refine sum_mem fun x hx => sum_mem fun y _ => Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_right _ _ ?_)
  rw [← monomial_singleton]
  exact monomial_mem_outside fun mem => mem_compl.1 hx (by simpa using mem.1)

/-- Under the sufficient condition, each of the conditions that make up `Reg` holds for some Frobenius sequence. -/
theorem exists_regularCopies {M : ℕ} (hX : X' ⊆ X) (hY : Y' ⊆ Y) (condition : Sufficient M #X #X' #Y #Y' k a l b)
    (κ s t : ℕ) : ∃ g : α × β → K,
      RegularCopies (fun e : Fin M => conjugate e g) X X' Y Y' κ s t (min a (k + s)) (min b (l + t)) := by
  obtain ⟨d, p, q, length, many, many_unmarked, fits⟩ := condition
  let σ : Fin (a + 1) → Block α := update (fun _ => ⟨∅, 0, 0⟩) 0 ⟨X, M, min a (k + s)⟩
  have start : Stage X X' d q s a k p σ :=
    { separate := Separate.update (fun _ _ _ => disjoint_empty_left _) fun _ _ => disjoint_empty_left _
      unmarked_free := hX, free := Subset.rfl, marked := sdiff_subset, length, bound := le_rfl, many
      many_unmarked := by simpa [σ, inter_eq_right.2 hX] using many_unmarked
      others := fun r ne => by simp [σ, ne] }
  obtain ⟨g, reg, -⟩ : HasExample K (truncated κ X X' Y Y' s t) Y (min b (l + t)) σ :=
    start.hasExample le_rfl fun _ sub _ blocks separate =>
      blocks.hasExample sub fits separate Subset.rfl le_rfl (card_sdiff_of_subset hY).le (by omega)
  -- The system consists of the one sequence that we want.
  refine ⟨g, ((Regular.comp (start.separate.graded _ g) (isLowerSet_bounds _ _) reg
    (fun p : Fin κ × Fin M => (0, p.2.val, p.1)) (by simp [σ]) (by grind)).congr fun p _ => ?_).regrade
    fun _ _ m _ hm => ?_⟩
  · simp only [copies, allForms, σ, update_self]
    exact onCopy_sub_sequence_mem g p.2 p.1
  · simp only [degree_bidegree, Prod.mk_add_mk, Set.mem_Iic, Prod.mk_le_mk] at hm
    refine degree_add_mem_bounds.2 ⟨fun r => ?_, hm.2⟩
    rcases eq_or_ne r 0 with rfl | ne
    · exact (Nat.add_le_add_right (card_le_card inter_subset_left) 1).trans hm.1
    · simp [σ, ne, formDegree]

end DegreeFalls.SecondExample
