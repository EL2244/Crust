import DegreeFalls.SecondExample.Limits
import DegreeFalls.SecondExample.NewVariables

/-!
# Systems of blocks

The induction in Lemma 10.5 is about several Frobenius sequences at once. Each belongs to a *block* of variables `x`,
and all share the variables `y` and their copies. Since different blocks have disjoint variables, one array `g` of
coefficients serves for all the sequences. A system is graded by the degree in each block and the total degree in the
copies of `y`. The paper's blocks `B_j` have the degree bound `1`, and its set `X'` is here one more block.
-/

namespace DegreeFalls.SecondExample
noncomputable section
open Finset Λ Function

variable {K α β κ J : Type} [Field K]

/-! ## Frobenius sequences -/

section
variable [Fintype β] {X : Finset α} {g g' : α × β → K}

/-- The Frobenius sequence of `g` in the variables `X`. Its member `(e, c)` is the conjugate `g^[e]` on the copy `c`. -/
def sequence (X : Finset α) (g : α × β → K) (p : ℕ × κ) : Λ K (α ⊕ κ × β) :=
  ∑ x ∈ X, ∑ y, g (x, y) ^ 2 ^ p.1 • (var (Sum.inl x) * var (Sum.inr (p.2, y)))

variable (κ) in
/-- The first `L` conjugates, on all copies. -/
abbrev members [Fintype κ] (L : ℕ) : Finset (ℕ × κ) := range L ×ˢ univ

theorem sequence_congr (h : ∀ x ∈ X, ∀ y, g (x, y) = g' (x, y)) : sequence (κ := κ) X g = sequence X g' :=
  funext fun _ => sum_congr rfl fun x hx => sum_congr rfl fun y _ => by rw [h x hx y]

theorem sequence_mem (U : Submodule K (Λ K (α ⊕ κ × β))) {p : ℕ × κ}
    (h : ∀ x ∈ X, ∀ y, g (x, y) ≠ 0 → var (Sum.inl x) * var (Sum.inr (p.2, y)) ∈ U) : sequence X g p ∈ U := by
  refine sum_mem fun x hx => sum_mem fun y _ => ?_
  by_cases zero : g (x, y) = 0
  · simp [zero]
  · exact U.smul_mem _ (h x hx y zero)

theorem sequence_mem_old [DecidableEq α] [DecidableEq β] [DecidableEq κ] {N : Finset (α ⊕ κ × β)} (p : ℕ × κ)
    (h : ∀ x ∈ X, ∀ y, g (x, y) ≠ 0 → .inl x ∉ N ∧ .inr (p.2, y) ∉ N) : sequence X g p ∈ old K N :=
  sequence_mem (supported K {s | Disjoint s N}) fun x hx y ne =>
    (old K N).mul_mem (var_mem_old (h x hx y ne).1) (var_mem_old (h x hx y ne).2)

end

/-! ## Blocks and their degrees -/

/-- A set of variables `x`, the length of its Frobenius sequence, and a bound for the degree in these variables. -/
structure Block (α : Type) where
  vars : Finset α
  length : ℕ
  bound : ℕ

/-- Different blocks have disjoint variables. -/
def Separate (σ : J → Block α) : Prop := Pairwise fun i j => Disjoint (σ i).vars (σ j).vars

variable {σ : J → Block α} {B : Block α} {j : J} {b : ℕ}

/-- The degrees within the bounds of the blocks and at most `b` in `y`. -/
def bounds (σ : J → Block α) (b : ℕ) : Set ((J → ℕ) × ℕ) := Set.Iic (fun j => (σ j).bound, b)

theorem isLowerSet_bounds (σ : J → Block α) (b : ℕ) : IsLowerSet (bounds σ b) := isLowerSet_Iic _

/-- The degree of the forms of the block `j`. -/
def formDegree [DecidableEq J] (j : J) : (J → ℕ) × ℕ := (Pi.single j 1, 1)

theorem formDegree_ne_zero [DecidableEq J] (j : J) : formDegree j ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

theorem Separate.update [DecidableEq J] (separate : Separate σ) (h : ∀ i, i ≠ j → Disjoint (σ i).vars B.vars) :
    Separate (update σ j B) := by
  intro i i' ne
  simp only [update_apply]
  split_ifs with e e' e'
  exacts [absurd (e.trans e'.symm) ne, (h i' e').symm, h i e, separate ne]

theorem Separate.shrink [DecidableEq J] (separate : Separate σ) (sub : B.vars ⊆ (σ j).vars) :
    Separate (Function.update σ j B) :=
  separate.update fun i ne => (separate ne).mono_right sub

variable [DecidableEq α]

/-- The grading by the degree in each block and the degree in `y`. -/
def weight (σ : J → Block α) : α ⊕ κ × β → (J → ℕ) × ℕ
  | .inl x => (fun j => if x ∈ (σ j).vars then 1 else 0, 0)
  | .inr _ => (0, 1)

theorem degree_add_mem_bounds {s : Finset (α ⊕ κ × β)} {d : (J → ℕ) × ℕ} :
    degree (weight σ) s + d ∈ bounds σ b ↔
      (∀ j, #(s.toLeft ∩ (σ j).vars) + d.1 j ≤ (σ j).bound) ∧ #s.toRight + d.2 ≤ b := by
  have : degree (weight σ) s = (fun j => #(s.toLeft ∩ (σ j).vars), #s.toRight) := by
    rw [degree, sum_sum_eq_sum_toLeft_add_sum_toRight]
    ext <;> simp [weight, Prod.fst_sum, Prod.snd_sum, filter_mem_eq_inter]
  rw [this]
  rfl

variable [DecidableEq J]

theorem Separate.weight_eq (separate : Separate σ) {x : α} (hx : x ∈ (σ j).vars) :
    weight σ (.inl x : α ⊕ κ × β) = (Pi.single j 1, 0) := by
  refine Prod.ext (funext fun i => ?_) rfl
  rcases eq_or_ne i j with rfl | ne
  · simp [weight, hx]
  · simp [weight, ne, disjoint_right.1 (separate ne) hx]

/-- A block with fewer variables admits more monomials. -/
theorem mem_bounds_shrink {s : Finset (α ⊕ κ × β)} {d : (J → ℕ) × ℕ} (sub : B.vars ⊆ (σ j).vars)
    (le : (σ j).bound ≤ B.bound) (h : degree (weight σ) s + d ∈ bounds σ b) :
    degree (weight (update σ j B)) s + d ∈ bounds (update σ j B) b := by
  rw [degree_add_mem_bounds] at h ⊢
  refine ⟨fun i => ?_, h.2⟩
  rcases eq_or_ne i j with rfl | ne
  · rw [update_self]
    exact (Nat.add_le_add_right (card_le_card (inter_subset_inter_left sub)) _).trans ((h.1 i).trans le)
  · rw [update_of_ne ne]
    exact h.1 i

variable [Fintype β]

theorem Separate.sequence_mem_forms (separate : Separate σ) {X : Finset α} (sub : X ⊆ (σ j).vars) (g : α × β → K)
    (p : ℕ × κ) : sequence X g p ∈ forms K (weight σ) (formDegree j) :=
  sequence_mem _ fun x hx y _ => var_mul_var_mem (by rw [separate.weight_eq (sub hx)]; rfl)

/-! ## Regular systems -/

variable [Fintype κ] [DecidableEq κ] {Δ Δ' : Set (Finset (α ⊕ κ × β))} {g g' : α × β → K} {A : Finset J}

/-- The forms of all blocks. -/
def allForms (σ : J → Block α) (g : α × β → K) (p : J × ℕ × κ) : Λ K (α ⊕ κ × β) := sequence (σ p.1).vars g p.2

variable (κ) in
/-- The members of the sequences of the blocks `A`. -/
def allMembers (σ : J → Block α) (A : Finset J) : Finset (J × ℕ × κ) :=
  A.biUnion fun j => {j} ×ˢ members κ (σ j).length

/-- The ideal of the monomials outside `Δ` and the forms of the blocks `A`. -/
def blocksIdeal (Δ : Set (Finset (α ⊕ κ × β))) (σ : J → Block α) (g : α × β → K) (A : Finset J) :
    Ideal (Λ K (α ⊕ κ × β)) :=
  outside K Δ ⊔ idealOf (allForms σ g) (allMembers κ σ A)

omit [DecidableEq α] in
@[simp] theorem mem_allMembers {p : J × ℕ × κ} : p ∈ allMembers κ σ A ↔ p.1 ∈ A ∧ p.2.1 < (σ p.1).length := by
  simp only [allMembers, mem_biUnion, mem_product, mem_singleton, mem_range, mem_univ, and_true]
  grind

omit [DecidableEq α] in
theorem blocksIdeal_congr {σ' : J → Block α} {A' : Finset J} (same : allMembers κ σ A = allMembers κ σ' A')
    (forms : ∀ j ∈ A, sequence (κ := κ) (σ j).vars g = sequence (σ' j).vars g') :
    blocksIdeal Δ σ g A = blocksIdeal Δ σ' g' A' := by
  rw [blocksIdeal, blocksIdeal, idealOf, idealOf, ← same,
    Set.image_congr (f := allForms σ g) (g := allForms σ' g') (s := allMembers κ σ A)
      fun p hp => congrFun (forms p.1 (mem_allMembers.1 hp).1) p.2]

omit [DecidableEq α] in
theorem blocksIdeal_insert : blocksIdeal Δ σ g (insert j A) =
    blocksIdeal Δ σ g A ⊔ idealOf (sequence (σ j).vars g) (members κ (σ j).length) := by
  have : idealOf (allForms σ g) ({j} ×ˢ members κ (σ j).length) =
      idealOf (sequence (σ j).vars g) (members κ (σ j).length) := by
    rw [idealOf, singleton_product, coe_map, Set.image_image]
    rfl
  rw [blocksIdeal, allMembers, biUnion_insert, union_comm, idealOf_union, this, ← sup_assoc]
  rfl

variable [Fintype J]

omit [Fintype κ] [DecidableEq κ] in
theorem Separate.graded (separate : Separate σ) (Δ : Set (Finset (α ⊕ κ × β))) (g : α × β → K) :
    Graded (weight σ) (fun p => formDegree p.1) (outside K Δ) (allForms σ g) :=
  ⟨isHomogeneous_outside _ Δ, fun p => separate.sequence_mem_forms Subset.rfl g p.2, fun _ => formDegree_ne_zero _⟩

theorem Separate.graded_block (separate : Separate σ) {X : Finset α} (sub : X ⊆ (σ j).vars) :
    Graded (weight σ) (fun _ => formDegree j) (blocksIdeal Δ σ g A) (sequence X g') :=
  ⟨((separate.graded Δ g).sup_idealOf _).ideal, separate.sequence_mem_forms sub g', fun _ => formDegree_ne_zero _⟩

/-- The forms of the blocks `A` are together regular on the ring with the monomials `Δ`, within the bounds. -/
def RegularBlocks (Δ : Set (Finset (α ⊕ κ × β))) (b : ℕ) (σ : J → Block α) (g : α × β → K) (A : Finset J) : Prop :=
  Regular (weight σ) (fun p => formDegree p.1) (bounds σ b) (outside K Δ) (allForms σ g) (allMembers κ σ A)

/-- (Concatenation) for one more block. -/
theorem regularBlocks_insert [CharP K 2] (separate : Separate σ) (hj : j ∉ A) :
    RegularBlocks Δ b σ g (insert j A) ↔ RegularBlocks Δ b σ g A ∧
      Regular (weight σ) (fun _ => formDegree j) (bounds σ b) (blocksIdeal Δ σ g A) (sequence (σ j).vars g)
        (members κ (σ j).length) := by
  have hT := isLowerSet_bounds σ b
  have union : allMembers κ σ (insert j A) = allMembers κ σ A ∪ allMembers κ σ {j} := by ext; simp; tauto
  rw [RegularBlocks, union, regular_union (separate.graded Δ g) hT (disjoint_left.2 (by simp; grind))]
  refine and_congr_right fun _ => ⟨fun reg => ?_, fun reg => ?_⟩
  · exact reg.comp ((separate.graded Δ g).sup_idealOf _) hT (Prod.mk j) (by simp) fun _ _ _ _ e => (Prod.ext_iff.1 e).2
  · have mem (p : allMembers κ σ {j}) : p.1.1 = j ∧ p.1.2.1 < (σ p.1.1).length := by
      simpa only [mem_singleton] using mem_allMembers.1 p.2
    refine regular_of_sublist (separate.graded_block Subset.rfl) hT reg (fun p => p.1.2)
      (fun p p' e => Subtype.ext (Prod.ext ((mem p).1.trans (mem p').1.symm) e)) fun p => ?_
    simpa [allForms, (mem p).1] using (mem p).2

/-- In a regular system, each block is regular modulo any other blocks. -/
theorem RegularBlocks.block [CharP K 2] (reg : RegularBlocks Δ b σ g univ) (separate : Separate σ) (hj : j ∉ A) :
    Regular (weight σ) (fun _ => formDegree j) (bounds σ b) (blocksIdeal Δ σ g A) (sequence (σ j).vars g)
      (members κ (σ j).length) :=
  ((regularBlocks_insert separate hj).1 <| Regular.subset (separate.graded Δ g) (isLowerSet_bounds σ b) reg
    fun _ hp => mem_allMembers.2 ⟨mem_univ _, (mem_allMembers.1 hp).2⟩).2

/-! ## Examples -/

variable (K) in
/-- The system is regular for some coefficients that involve only the variables `y` in `Y`. Since regularity is an open
condition, it is then regular for generic such coefficients. -/
def HasExample (Δ : Set (Finset (α ⊕ κ × β))) (Y : Finset β) (b : ℕ) (σ : J → Block α) : Prop :=
  ∃ g : α × β → K, RegularBlocks Δ b σ g univ ∧ ∀ x, ∀ y ∉ Y, g (x, y) = 0

variable {Y : Finset β}

/-- The block has no forms, or its bound admits no multiple of a form. -/
def Block.Idle (B : Block α) : Prop := B.length = 0 ∨ B.bound = 0

theorem HasExample.of_idle (idle : ∀ j, (σ j).Idle ∨ b = 0) : HasExample K Δ Y b σ := by
  refine ⟨0, Regular.of_no_multipliers fun p hp s hs => ?_, fun _ _ _ => rfl⟩
  obtain ⟨hx, hy⟩ := degree_add_mem_bounds.1 hs
  have hx := hx p.1
  have length := (mem_allMembers.1 hp).2
  have idle := idle p.1
  simp only [formDegree, Pi.single_eq_same, Block.Idle] at hx hy idle
  omega

/-- Only the monomials within the bounds matter. -/
theorem HasExample.of_same_monomials (h : HasExample K Δ Y b σ) (separate : Separate σ) (hΔ : IsLowerSet Δ)
    (hΔ' : IsLowerSet Δ')
    (same : ∀ s : Finset (α ⊕ κ × β), (∀ j, #(s.toLeft ∩ (σ j).vars) ≤ (σ j).bound) → #s.toRight ≤ b →
      (s ∈ Δ ↔ s ∈ Δ')) : HasExample K Δ' Y b σ := by
  obtain ⟨g, reg, support⟩ := h
  refine ⟨g, regular_of_same_monomials (separate.graded Δ g) (isLowerSet_bounds σ b) reg hΔ hΔ' fun s hs => ?_, support⟩
  rw [← add_zero (degree _ s), degree_add_mem_bounds] at hs
  exact same s hs.1 hs.2

theorem isOpenProperty_regularBlocks [CharP K 2] [Fintype α] (separate : Separate σ) :
    IsOpenProperty fun g : α × β → K => RegularBlocks Δ b σ g univ := fun g curve _ reg =>
  eventually_regular (fun ζ => separate.graded Δ (g ζ)) (isLowerSet_bounds σ b)
    (fun _ => .sum (fun _ => .sum (fun _ => ((curve _).pow _).smul _) _) _) reg

end
end DegreeFalls.SecondExample
