import DegreeFalls.SecondExample.Blocks
import DegreeFalls.SecondExample.Deformation

/-!
# Deforming one block

Both steps of Lemma 10.5 apply Lemma 10.4 to the sequence of one block, in the ring from which the other blocks have
been factored out. This file has what they share. The weights `2 ^ e` are chosen so that the deformed list is again a
Frobenius sequence.
-/

namespace DegreeFalls.SecondExample
noncomputable section
open Finset Λ Function

variable {K α β κ J : Type} [Field K] [DecidableEq α]

/-- Replaces the coefficients of the variables `X` by their `q`-th conjugates, which drops the first `q` members of
their sequence. -/
def advance (q : ℕ) (X : Finset α) (g : α × β → K) (p : α × β) : K := g p ^ 2 ^ (if p.1 ∈ X then q else 0)

/-- A product of at most `m` forms with `e < q` has weight below `2 ^ (q + ⌊lg m⌋)`. -/
theorem sum_two_pow_lt {R : Finset (ℕ × κ)} {q m : ℕ} (low : ∀ p ∈ R, p.1 < q) (few : #R ≤ m) :
    ∑ p ∈ R, 2 ^ p.1 < 2 ^ (q + Nat.log 2 m) := by
  refine Nat.lt_of_mul_lt_mul_right (a := 2) ?_
  calc (∑ p ∈ R, 2 ^ p.1) * 2
      ≤ ∑ _ ∈ R, 2 ^ q := (sum_mul ..).trans_le (sum_le_sum fun p hp => Nat.pow_le_pow_right two_pos (low p hp))
    _ = #R * 2 ^ q := by simp
    _ < 2 ^ (Nat.log 2 m + 1) * 2 ^ q :=
      Nat.mul_lt_mul_of_pos_right (few.trans_lt (Nat.lt_pow_succ_log_self one_lt_two m)) (Nat.two_pow_pos q)
    _ = _ := by ring

variable [Fintype β] [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] {Δ : Set (Finset (α ⊕ κ × β))}
  {σ σ' : J → Block α} {B : Block α} {j : J} {b b' : ℕ} {Y : Finset β} {g g' : α × β → K}

omit [DecidableEq α] in
theorem allMembers_update : allMembers κ (update σ j B) (univ.erase j) = allMembers κ σ (univ.erase j) := by
  ext p
  by_cases h : p.1 = j <;> simp [h]

omit [DecidableEq α] in
/-- The ideal of the other blocks does not depend on the block `j` or on its coefficients. -/
theorem blocksIdeal_others (separate : Separate σ) (same : ∀ x ∉ (σ j).vars, ∀ y, g' (x, y) = g (x, y)) :
    blocksIdeal Δ (update σ j B) g' (univ.erase j) = blocksIdeal Δ σ g (univ.erase j) :=
  blocksIdeal_congr allMembers_update fun i hi => by
    rw [update_of_ne (ne_of_mem_erase hi)]
    exact sequence_congr fun x hx => same x (disjoint_left.1 (separate (ne_of_mem_erase hi)) hx)

variable [CharP K 2]

/-- The ideal of the other blocks does not involve the unmarked variables of the block `j`. -/
theorem Separate.isOld_others [DecidableEq β] (separate : Separate σ) {V : Finset α} (sub : V ⊆ (σ j).vars)
    (unmarked : ∀ x ∈ V, Unrestricted Δ (.inl x)) : IsOld (V.disjSum ∅) (blocksIdeal Δ σ g (univ.erase j)) := by
  refine (isOld_outside (by simpa using unmarked)).sup (isOld_idealOf fun p hp => sequence_mem_old _ fun x hx _ _ => ?_)
  simp [disjoint_left.1 ((separate (ne_of_mem_erase (mem_allMembers.1 hp).1)).mono_right sub) hx]

/-- In a regular system with a smaller block `j`, that block is regular modulo the others. -/
theorem RegularBlocks.smaller_block (reg : RegularBlocks Δ b (update σ j B) g' univ) (separate : Separate σ)
    (sub : B.vars ⊆ (σ j).vars) (le : (σ j).bound ≤ B.bound) (same : ∀ x ∉ (σ j).vars, ∀ y, g' (x, y) = g (x, y)) :
    Regular (weight σ) (fun _ => formDegree j) (bounds σ b) (blocksIdeal Δ σ g (univ.erase j)) (sequence B.vars g')
      (members κ B.length) := by
  have := reg.block (separate.shrink sub) (notMem_erase j univ)
  rw [blocksIdeal_others separate same, update_self] at this
  exact this.regrade fun _ _ _ _ => mem_bounds_shrink sub le

/-- In a regular system with a smaller block `j`, the other blocks are regular. -/
theorem RegularBlocks.others (reg : RegularBlocks Δ b (update σ j B) g' univ) (separate : Separate σ)
    (sub : B.vars ⊆ (σ j).vars) (le : (σ j).bound ≤ B.bound) (same : ∀ x ∉ (σ j).vars, ∀ y, g' (x, y) = g (x, y)) :
    RegularBlocks Δ b σ g (univ.erase j) := by
  have := Regular.subset (S' := allMembers κ (update σ j B) (univ.erase j)) ((separate.shrink sub).graded Δ g')
    (isLowerSet_bounds _ b) reg fun _ hp => mem_allMembers.2 ⟨mem_univ _, (mem_allMembers.1 hp).2⟩
  rw [allMembers_update] at this
  refine (this.congr fun p hp => ?_).regrade fun _ _ _ _ => mem_bounds_shrink sub le
  have ne := ne_of_mem_erase (mem_allMembers.1 hp).1
  rw [allForms, allForms, update_of_ne ne, sequence_congr fun x hx => same x (disjoint_left.1 (separate ne) hx),
    sub_self]
  exact zero_mem _

variable [IsAlgClosed K] [Fintype α]

/-- Conjugates of generic coefficients are generic, so one array serves for two systems, also if a sequence of the first
is advanced. -/
theorem HasExample.common (h : HasExample K Δ Y b σ) (h' : HasExample K Δ Y b' σ') (separate : Separate σ)
    (separate' : Separate σ') (q : ℕ) (X : Finset α) :
    ∃ g : α × β → K, RegularBlocks Δ b σ (advance q X g) univ ∧ RegularBlocks Δ b' σ' g univ ∧
      ∀ x, ∀ y ∉ Y, g (x, y) = 0 := by
  obtain ⟨g₀, reg, support⟩ := h
  obtain ⟨g₁, reg', support'⟩ := h'
  choose root hroot using fun p : α × β =>
    IsAlgClosed.exists_pow_nat_eq (g₀ p) (Nat.two_pow_pos (if p.1 ∈ X then q else 0))
  obtain rfl : advance q X root = g₀ := funext hroot
  have advanced : IsOpenProperty fun g : α × β → K => RegularBlocks Δ b σ (advance q X g) univ := fun g curve =>
    isOpenProperty_regularBlocks separate (fun ζ => advance q X (g ζ)) fun p => (curve p).pow _
  obtain ⟨g, first, second, zero⟩ := advanced.exists_and (isOpenProperty_regularBlocks separate') reg reg'
  exact ⟨g, first, second, fun x y hy => zero _ (eq_zero_of_pow_eq_zero (support x y hy)) (support' x y hy)⟩

/-- **Lemma 10.4 for the block `j`.** The old sequence has the coefficients `g` on `X₀`, and the new one has the
coefficients `g'` on `X₁`. The last three hypotheses are the conditions (a), (b) and (c). -/
theorem HasExample.of_deformation [DecidableEq β] (separate : Separate σ) {X₀ X₁ : Finset α} (sub₀ : X₀ ⊆ (σ j).vars)
    (sub₁ : X₁ ⊆ (σ j).vars) (support : ∀ x, ∀ y ∉ Y, g (x, y) = 0 ∧ g' (x, y) = 0) {N : Finset (α ⊕ κ × β)}
    {ν : (J → ℕ) × ℕ} {q m : ℕ} (hm : (σ j).bound ≤ m)
    (setting : Deformable (weight σ) (fun _ => formDegree j) (blocksIdeal Δ σ g (univ.erase j)) N ν (sequence X₀ g)
      (sequence X₁ g'))
    (high : RegularBlocks Δ b (update σ j ⟨X₀, (σ j).length - q, (σ j).bound⟩) (advance q (σ j).vars g) univ)
    (all : Regular (weight σ) (fun _ => formDegree j) (shift (bounds σ b) ν)
      (blocksIdeal Δ σ g (univ.erase j) ⊔ idealOf var N) (sequence X₀ g) (members κ (σ j).length))
    (low : NoOldSyzygy (weight σ) (fun _ => formDegree j) (bounds σ b) N
      (blocksIdeal Δ σ g (univ.erase j) ⊔ idealOf (sequence X₀ g) (members κ (σ j).length)) (sequence X₁ g')
      (members κ (q + Nat.log 2 m))) :
    HasExample K Δ Y b σ := by
  have hT := isLowerSet_bounds σ b
  have high' : Regular (weight σ) (fun _ => formDegree j) (bounds σ b) (blocksIdeal Δ σ g (univ.erase j))
      (sequence X₀ g) {p ∈ members κ (σ j).length | q ≤ p.1} := by
    refine ((high.smaller_block (g := g) separate sub₀ le_rfl fun x hx y => by simp [advance, hx]).comp
      (separate.graded_block sub₀) hT (fun p : ℕ × κ => (p.1 - q, p.2)) (by grind) (by grind)).congr fun p hp => ?_
    suffices sequence X₀ g p = sequence X₀ (advance q (σ j).vars g) (p.1 - q, p.2) by simp [this]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y _ => ?_
    rw [advance, ite_eq_left (sub₀ hx), ← pow_mul, ← pow_add, Nat.add_sub_cancel' (mem_filter.1 hp).2]
  have conditions : Conditions (weight σ) (fun _ => formDegree j) (bounds σ b) (blocksIdeal Δ σ g (univ.erase j)) N ν
      (sequence X₀ g) (sequence X₁ g') (members κ (σ j).length) {p ∈ members κ (σ j).length | q ≤ p.1}
      (members κ (q + Nat.log 2 m)) (fun p => 2 ^ p.1) (2 ^ (q + Nat.log 2 m)) :=
    { high_subset := filter_subset _ _
      weight_ne_zero := fun _ => (Nat.two_pow_pos _).ne'
      light := fun R sub avoids mem =>
        sum_two_pow_lt (fun p hp => not_le.1 fun le => avoids p hp (mem_filter.2 ⟨sub hp, le⟩))
          (le_trans (by simp [formDegree]) ((mem.1 j).trans hm))
      mem_low := fun p lt => by simpa using (Nat.pow_lt_pow_iff_right one_lt_two).1 lt
      regular_high := setting.old_ideal.regular_mod setting.old_form high'
      regular_all := all
      no_syzygy := low }
  obtain ⟨ζ, reg⟩ := (conditions.eventually_regular setting hT).exists
  -- The deformed list is the Frobenius sequence of `g + ζ g'`.
  let sum (p : α × β) : K := (if p.1 ∈ (σ j).vars \ X₀ then 0 else g p) + if p.1 ∈ X₁ then ζ * g' p else 0
  have outside_block (x) (hx : x ∉ (σ j).vars) (y) : sum (x, y) = g (x, y) := by
    simp [sum, hx, show x ∉ X₁ from fun h => hx (sub₁ h)]
  have deformed : sequence (σ j).vars sum = fun p : ℕ × κ => sequence X₀ g p + ζ ^ 2 ^ p.1 • sequence X₁ g' p := by
    funext p
    conv_rhs => rw [← inter_eq_right.2 sub₀, ← inter_eq_right.2 sub₁]
    simp only [sequence, ← sum_ite_mem, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    by_cases h₀ : x ∈ X₀ <;> by_cases h₁ : x ∈ X₁ <;>
      simp [sum, hx, h₀, h₁, add_pow_char_pow, mul_pow, add_smul, sum_add_distrib, smul_sum, mul_smul]
  refine ⟨sum, ?_, fun x y hy => by simp [sum, support x y hy]⟩
  rw [← insert_erase (mem_univ j), regularBlocks_insert separate (notMem_erase j univ), deformed]
  refine ⟨high.others separate sub₀ le_rfl fun x hx y => by simp [advance, hx, outside_block x hx y], ?_⟩
  rwa [← blocksIdeal_others (B := σ j) separate outside_block, update_eq_self] at reg

end
end DegreeFalls.SecondExample
