import GraphIsomorphism.Groups.Blocks
import GraphIsomorphism.Groups.Thickness
import GraphIsomorphism.Luks.Frames
import GraphIsomorphism.Luks.Nodes
import Shared.Complexity.PermGroups.Restriction

/-!
# The steps of Algorithm 11.6

Inserting a coarser partition, descending to the kernel on the blocks, and taking a product action apart are all of one
form: descend to a subgroup of index `d ^ O(j)`, and lower the scale by `j`. What remains is the case of a giant.
-/

noncomputable section

namespace GraphIsomorphism.Luks

open Finset PermGroups Pointwise

variable {A Ω : Type} [Group A] [MulAction A Ω] [Fintype Ω] [DecidableEq Ω]

/-- A descent from `G` to `H`, with a new chain, that keeps to the budget (2.1). -/
structure Branching (R : Run A Ω) (c d : ℕ) (G : Subgroup A) (W : Finset Ω) (chain : List (Labels Ω))
    (H : Subgroup A) (chain' : List (Labels Ω)) : Prop where
  le : H ≤ G
  admitted : Admitted R H W chain'
  progress : ∃ j, 1 ≤ j ∧ H.relIndex G ≤ d ^ (c * j) ∧ ∀ p ∈ W, scale (orb H p) chain' + j ≤ scale W chain

/-- The action on the blocks `B` amounts to a giant representation with one part of at most `d` points. -/
structure OneGiant {Y X : Type} [MulAction A Y] [MulAction A X] [DecidableEq X] (d : ℕ) (G : Subgroup A) (B : Finset Y)
    (parts : Finset (Finset X)) : Prop where
  giant : IsGiantOn G parts
  one : #parts = 1
  card_le : #(ground parts) ≤ d
  kernel : fixing G (ground parts) = fixing G B

variable {R : Run A Ω} {G H : Subgroup A} {W : Finset Ω} {chain new : List (Labels Ω)} {f : Labels Ω} {c d : ℕ}

namespace OneGiant

variable [Finite A] {Y X : Type} [MulAction A Y] [MulAction A X] [DecidableEq X] {B : Finset Y}
  {parts : Finset (Finset X)} (h : OneGiant d G B parts) (inv : Invariant G B)

include h

omit [Finite A] in
theorem ground_mem : ground parts ∈ parts := by
  obtain ⟨Γ, rfl⟩ := card_eq_one.1 h.one
  exact mem_singleton.2 singleton_biUnion

omit [Finite A] in
theorem eight_le : 8 ≤ #(ground parts) := h.giant.eight_le _ h.ground_mem

/-- The group on the blocks can be halved at most `d ^ 2` times. -/
theorem order_le : Nat.card (induced G B) ≤ 2 ^ d ^ 2 := calc
  _ ≤ Nat.card (induced G (ground parts)) :=
    (isSection_induced_induced le_rfl (invariant_ground h.giant.invariant)
      fun _ hg => (mem_fixing.1 (h.kernel ▸ hg)).2).card_le
  _ ≤ d.factorial := (card_le_factorial _).trans (Nat.factorial_le ((Nat.card_eq_finsetCard _).trans_le h.card_le))
  _ ≤ (2 ^ d) ^ d := (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le d)
  _ = _ := by rw [← pow_mul, pow_two]

include inv

/-- The queries at a giant are no larger than the thickness of the group on the blocks. -/
theorem card_le_thickness {Δ : Finset X} (hΔ : Δ ∈ parts) : #Δ ≤ thickness (induced G B) :=
  h.giant.card_le_thickness hΔ inv fun _ hg z hz => (mem_fixing.1 (h.kernel.ge hg)).2 z (mem_biUnion.2 ⟨Δ, hΔ, hz⟩)

theorem card_le_card : #(ground parts) ≤ #B := by
  have := (h.card_le_thickness inv h.ground_mem).trans (thickness_induced_le (le_max_right #B 4) (le_max_left ..))
  have := h.eight_le
  omega

end OneGiant

/-- Putting coarser partitions in front of the chain (Lemma 11.7). Each has at most `a` blocks, and at most `b` of the
old blocks agree in all of them. -/
theorem Admitted.branching (h : Admitted R G W (f :: chain)) {a b j : ℕ} (le : H ≤ G)
    (kernel : fixing G (blocks W f) ≤ H) (respects : ∀ g ∈ new, Respects H W g)
    (coarser : ∀ g ∈ new, ∀ p ∈ W, ∀ q ∈ W, f p = f q → g p = g q) (few : ∀ g ∈ new, #(W.image g) ≤ a)
    (rest : ∀ U ⊆ W, (∀ g ∈ new, ∀ p ∈ U, ∀ q ∈ U, g p = g q) → #(U.image f) ≤ b)
    (drop : new.length * (Nat.log 2 a - 1) + (Nat.log 2 b - 1) + j ≤ Nat.log 2 #(W.image f) - 1) (pos : 1 ≤ j)
    (short : new.length ≤ 2 * j) (index : H.relIndex G ≤ d ^ (c * j)) :
    Branching R c d G W (f :: chain) H (new ++ f :: chain) := by
  have lower := slack_append_le chain new (Subset.refl W) few rest
  have h' := h.of_kernel_le kernel le
  refine ⟨le, ⟨h'.subset, h'.invariant, h'.cut, List.forall_mem_append.2 ⟨respects, h'.respects⟩,
    List.forall_mem_append.2 ⟨fun f' hf' g hg still p hp => ?_, h'.still⟩,
    fun p hp q hq same => h.rows p hp q hq (List.forall_mem_append.1 same).2, ?_⟩, j, pos, index, fun p hp => ?_⟩
  · exact coarser f' hf' _ (h'.invariant g hg p hp) p hp (h'.still f List.mem_cons_self g hg still p hp)
  · have := h.short
    rw [List.length_append]
    omega
  · have sub := h'.invariant.orb_subset hp
    have := slack_mono (new ++ f :: chain) sub
    have := Nat.log_mono_right (b := 2) (card_le_card sub)
    unfold scale
    omega

/-- The partition of the window that comes from a partition of the set of blocks. -/
def merge {κ : Type} [DecidableEq κ] (W : Finset Ω) (f : Labels Ω) (ℓ : Finset Ω → κ) : Labels Ω :=
  fibers fun p => ℓ (block W f p)

section
variable {κ : Type} [DecidableEq κ] {ℓ : Finset Ω → κ} {p q : Ω}

theorem merge_eq_iff : merge W f ℓ p = merge W f ℓ q ↔ ℓ (block W f p) = ℓ (block W f q) := fibers_eq_iff

theorem merge_eq_of_eq (hp : p ∈ W) (eq : f p = f q) : merge W f ℓ p = merge W f ℓ q :=
  merge_eq_iff.2 (congrArg ℓ ((block_eq_iff hp).2 eq))

theorem card_image_merge : #(W.image (merge W f ℓ)) = #((blocks W f).image ℓ) := by
  rw [blocks, image_image]
  exact le_antisymm (card_image_le_of_determined fun _ _ _ _ => merge_eq_iff.2)
    (card_image_le_of_determined fun _ _ _ _ => merge_eq_iff.1)

theorem Admitted.respects_merge (h : Admitted R G W (f :: chain)) (le : H ≤ G) (hℓ : Respects H (blocks W f) ℓ) :
    Respects H W (merge W f ℓ) := fun g hg p hp q hq eq => by
  have smul := fun {p} => (h.respects f List.mem_cons_self).smul_block (p := p) h.invariant (le hg)
  rw [merge_eq_iff, ← smul hp, ← smul hq]
  exact hℓ g hg _ (block_mem_blocks hp) _ (block_mem_blocks hq) (merge_eq_iff.1 eq)

/-- **Step 2.** The group on the blocks is imprimitive: it respects labels `ℓ` that join some blocks, but not all. -/
theorem IsNode.imprimitive (h : IsNode R G W (f :: chain)) (pos : 0 < d) (hℓ : Respects G (blocks W f) ℓ)
    (two : 2 ≤ #((blocks W f).image ℓ)) (joins : ∃ β ∈ blocks W f, ∃ β' ∈ blocks W f, β ≠ β' ∧ ℓ β = ℓ β') :
    Branching R c d G W (f :: chain) G (merge W f ℓ :: f :: chain) := by
  have respects := h.respects_merge le_rfl hℓ
  rw [← card_image_merge] at two
  -- All the new blocks hold the same number of old ones, which is at least two.
  have inside {p} (hp : p ∈ W) : #((block W (merge W f ℓ) p).image f) ≤ #(W.image f) / #(W.image (merge W f ℓ)) := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    obtain rfl := h.eq_orb hp
    exact card_image_mul_le respects (h.respects f List.mem_cons_self) fun _ hq _ _ => merge_eq_of_eq hq
  have two' : 2 ≤ #(W.image f) / #(W.image (merge W f ℓ)) := by
    obtain ⟨_, hβ, _, hβ', ne, eq⟩ := joins
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hβ
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hβ'
    exact (one_lt_card.2 ⟨_, mem_image_of_mem f (mem_block.2 ⟨hp, merge_eq_iff.2 eq⟩), _,
      mem_image_of_mem f (mem_block.2 ⟨hq, rfl⟩), mt (block_eq_iff hp).2 ne⟩).trans_le (inside hq)
  refine h.branching (new := [merge W f ℓ]) (j := 1) (b := #(W.image f) / #(W.image (merge W f ℓ))) le_rfl fixing_le
    (List.forall_mem_singleton.2 respects) (List.forall_mem_singleton.2 fun _ hp _ _ => merge_eq_of_eq hp)
    (List.forall_mem_singleton.2 le_rfl) (fun U sub const => ?_) ?_ le_rfl (by simp) ?_
  · obtain rfl | ⟨p, hp⟩ := U.eq_empty_or_nonempty
    · simp
    exact (card_le_card (image_subset_image fun q hq => mem_block.2 ⟨sub hq, const _ (by simp) q hq p hp⟩)).trans
      (inside (sub hp))
  · have := (log_add_log_le (Nat.zero_lt_of_lt two) (Nat.zero_lt_of_lt two')).trans
      (Nat.log_mono_right (Nat.mul_div_le ..))
    have := Nat.log_pos one_lt_two two
    have := Nat.log_pos one_lt_two two'
    rw [List.length_singleton]
    omega
  · exact G.relIndex_self.trans_le (Nat.pow_pos pos)

end

variable [Finite A]

/-- **Step 3.** The group on the blocks is small enough for brute force. -/
theorem IsNode.small (h : IsNode R G W (f :: chain))
    (small : Nat.card (induced G (blocks W f)) ≤ d ^ (c * Nat.log 2 #(blocks W f))) :
    Branching R c d G W (f :: chain) (fixing G (blocks W f)) (f :: chain) := by
  refine ⟨fixing_le, h.of_kernel_le le_rfl fixing_le, _, Nat.log_pos one_lt_two (h.proper f chain rfl), ?_,
    fun p hp => ?_⟩
  · rwa [h.invariant_blocks.relIndex_fixing, ← card_blocks]
  · have := h.scale_kernel le_rfl hp
    omega

variable {frame : Finset (Finset (Finset (Finset Ω)))}

omit [Fintype Ω] [Finite A] in
/-- Whatever fixes every block fixes every star. -/
theorem smul_star_eq {B : Finset (Finset Ω)} (h : IsFrame d G B frame) {g : A} (hg : g ∈ fixing G B) {Γ X}
    (hΓ : Γ ∈ frame) (hX : X ∈ Γ) : g • X = X :=
  MulAction.mem_stabilizer_finset'.2 fun β hβ => by rwa [(mem_fixing.1 hg).2 β (h.subset Γ hΓ X hX hβ)]

/-- **Step 4.** A product action is taken apart, with one new partition for each coordinate. -/
theorem IsNode.product (h : IsNode R G W (f :: chain)) (hF : IsFrame d G (blocks W f) frame) (two : 2 ≤ #frame)
    (small : Nat.card (induced G frame) ≤ d ^ (c * (#frame - 1))) {l : List (Finset (Finset (Finset Ω)))}
    (mem : ∀ Γ, Γ ∈ l ↔ Γ ∈ frame) (length : l.length = #frame) :
    Branching R c d G W (f :: chain) (fixing G frame)
      ((l.map fun Γ => merge W f fun β => Γ.filter fun X => β ∈ X) ++ f :: chain) := by
  obtain ⟨q, -, hq, size, values⟩ := hF.values
  refine h.branching (a := q) (b := 1) (j := #frame - 1) fixing_le (fun g hg => ?_)
    (List.forall_mem_map.2 fun Γ hΓ => ?_) (List.forall_mem_map.2 fun _ _ _ hp _ _ => merge_eq_of_eq hp)
    (List.forall_mem_map.2 fun Γ hΓ => card_image_merge.trans_le (values Γ ((mem Γ).1 hΓ))) (fun U sub const => ?_) ?_
    (by omega) (by rw [List.length_map]; omega) (by rwa [hF.giant.invariant.relIndex_fixing])
  · -- What fixes every block fixes every coordinate.
    exact mem_fixing.2 ⟨fixing_le hg, fun Γ hΓ =>
      MulAction.mem_stabilizer_finset'.2 fun X hX => by rwa [smul_star_eq hF hg hΓ hX]⟩
  · -- What fixes a coordinate respects the partition by its value.
    refine h.respects_merge fixing_le fun g hg β _ β' _ eq => filter_congr fun X hX => ?_
    have hX' : g⁻¹ • X ∈ Γ := by rwa [inv_smul_mem_iff, (mem_fixing.1 hg).2 Γ ((mem Γ).1 hΓ)]
    simpa [hX', ← inv_smul_mem_iff (s := X)] using Finset.ext_iff.1 eq (g⁻¹ • X)
  · -- The values of all the coordinates determine the block.
    refine card_le_one.2 (forall_mem_image.2 fun p hp => forall_mem_image.2 fun q hq => (block_eq_iff (sub hp)).1 ?_)
    refine hF.separates _ (block_mem_blocks (sub hp)) _ (block_mem_blocks (sub hq)) fun Γ hΓ X hX => ?_
    simpa [hX] using Finset.ext_iff.1 (merge_eq_iff.1 (List.forall_mem_map.1 const Γ ((mem Γ).2 hΓ) p hp q hq)) X
  · have := Nat.mul_le_mul_left #frame (Nat.log_pos one_lt_two hq)
    rw [← card_blocks, List.length_map, length, Nat.mul_sub_one, Nat.log_one_right]
    omega

omit [Finite A] in
/-- **Step 5.** With one coordinate, the stars carry a giant representation that has the same kernel as the blocks. -/
theorem IsNode.oneGiant (h : IsNode R G W (f :: chain)) (hF : IsFrame d G (blocks W f) frame) (one : #frame = 1) :
    OneGiant d G (blocks W f) frame := by
  obtain ⟨Γ, rfl⟩ := card_eq_one.1 one
  have eq : ground {Γ} = Γ := singleton_biUnion
  refine ⟨hF.giant, one, by rw [eq]; exact hF.card_le Γ (mem_singleton_self Γ),
    le_antisymm (fun g hg => ?_) fun g hg => ?_⟩
  · refine mem_fixing.2 ⟨fixing_le hg, fun β hβ =>
      hF.separates _ (h.invariant_blocks g (fixing_le hg) β hβ) β hβ fun Γ' hΓ' X hX => ?_⟩
    exact MulAction.mem_stabilizer_finset.1 ((mem_fixing.1 hg).2 X (mem_biUnion.2 ⟨Γ', hΓ', hX⟩)) β
  · exact mem_fixing.2 ⟨fixing_le hg, fun X hX => smul_star_eq hF hg (mem_singleton_self Γ) (eq ▸ hX)⟩

end GraphIsomorphism.Luks
