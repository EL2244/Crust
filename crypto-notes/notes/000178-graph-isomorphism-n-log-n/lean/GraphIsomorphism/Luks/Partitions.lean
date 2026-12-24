import Shared.Complexity.PermGroups.Orbits

/-!
# Chains of partitions

A partition of a window is given by a map `f` that labels its points. A chain is a list of such maps, the coarsest
first. Each of them divides the blocks of those before it, so the maps themselves need not refine one another. The
`slack` of a chain is the paper's `δ`, a bound on the number of partitions that can still be inserted (Lemma 11.7).
-/

noncomputable section

namespace GraphIsomorphism

open Finset PermGroups Pointwise

theorem log_add_log_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Nat.log 2 a + Nat.log 2 b ≤ Nat.log 2 (a * b) :=
  Nat.le_log_of_pow_le Nat.one_lt_two <| by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 ha.ne') (Nat.pow_log_le_self 2 hb.ne')

variable {A Ω κ κ' : Type} [DecidableEq κ] [DecidableEq κ'] {W W' : Finset Ω} {f : Ω → κ} {p q : Ω}

/-- A label that is determined by another takes no more values. -/
theorem card_image_le_of_determined {f' : Ω → κ'} (h : ∀ p ∈ W, ∀ q ∈ W, f' p = f' q → f p = f q) :
    #(W.image f) ≤ #(W.image f') := by
  refine card_le_card_of_forall_subsingleton (fun c c' => ∃ p ∈ W, f p = c ∧ f' p = c')
    (forall_mem_image.2 fun p hp => ⟨_, mem_image_of_mem f' hp, p, hp, rfl, rfl⟩) ?_
  rintro _ - _ ⟨-, p, hp, rfl, rfl⟩ _ ⟨-, q, hq, rfl, eq⟩
  exact h p hp q hq eq.symm

/-- The points of the window that have the same label as `p`. -/
def block (W : Finset Ω) (f : Ω → κ) (p : Ω) : Finset Ω := {q ∈ W | f q = f p}

theorem mem_block : q ∈ block W f p ↔ q ∈ W ∧ f q = f p := mem_filter

theorem block_subset : block W f p ⊆ W := filter_subset ..

theorem block_eq_iff (hp : p ∈ W) : block W f p = block W f q ↔ f p = f q :=
  ⟨fun h => (mem_block.1 (h ▸ mem_block.2 ⟨hp, rfl⟩)).2, fun h => by simp only [block, h]⟩

/-- The paper's `δ`: the sum of `log nᵢ - 1` over the chain, where the `i`th map divides a block into `nᵢ` pieces. -/
def slack : Finset Ω → List (Ω → κ) → ℕ
  | _, [] => 0
  | W, f :: chain => (Nat.log 2 #(W.image f) - 1) + W.sup fun p => slack (block W f p) chain

/-- Restricting the chain to a smaller window does not increase the slack (Lemma 11.7). -/
theorem slack_mono (chain : List (Ω → κ)) (sub : W' ⊆ W) : slack W' chain ≤ slack W chain := by
  induction chain generalizing W W' with
  | nil => exact le_rfl
  | cons f chain ih =>
    exact Nat.add_le_add (Nat.sub_le_sub_right (Nat.log_mono_right (card_le_card (image_subset_image sub))) 1)
      (Finset.sup_le fun p hp => (ih (filter_subset_filter _ sub)).trans
        (le_sup (f := fun p => slack (block W f p) chain) (sub hp)))

/-- The slack after some maps have been put in front of `f`. Each of them has at most `a` values, and `f` has at most
`b` values where they are all constant. -/
theorem slack_append_le {a b : ℕ} (chain new : List (Ω → κ)) (sub : W' ⊆ W) (few : ∀ g ∈ new, #(W.image g) ≤ a)
    (rest : ∀ U ⊆ W', (∀ g ∈ new, ∀ p ∈ U, ∀ q ∈ U, g p = g q) → #(U.image f) ≤ b) :
    slack W' (new ++ f :: chain) + (Nat.log 2 #(W.image f) - 1) ≤
      new.length * (Nat.log 2 a - 1) + (Nat.log 2 b - 1) + slack W (f :: chain) := by
  suffices slack W' (new ++ f :: chain) ≤
      new.length * (Nat.log 2 a - 1) + ((Nat.log 2 b - 1) + W.sup fun p => slack (block W f p) chain) by
    rw [slack.eq_2 W]
    omega
  induction new generalizing W' with
  | nil =>
    rw [List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact Nat.add_le_add (Nat.sub_le_sub_right (Nat.log_mono_right (rest _ (Subset.refl _) nofun)) 1)
      (Finset.sup_le fun p hp => (slack_mono chain (filter_subset_filter _ sub)).trans
        (le_sup (f := fun p => slack (block W f p) chain) (sub hp)))
  | cons g new ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _), Nat.add_assoc]
    obtain ⟨first, few⟩ := List.forall_mem_cons.1 few
    refine Nat.add_le_add (Nat.sub_le_sub_right (Nat.log_mono_right
      ((card_le_card (image_subset_image sub)).trans first)) 1) (Finset.sup_le fun p _ => ?_)
    exact ih (block_subset.trans sub) few fun U hU const => rest U (hU.trans block_subset) (List.forall_mem_cons.2
      ⟨fun q hq q' hq' => (mem_block.1 (hU hq)).2.trans (mem_block.1 (hU hq')).2.symm, const⟩)

theorem block_eq_self (h : #(W.image f) ≤ 1) (hp : p ∈ W) : block W f p = W :=
  filter_true_of_mem fun _ hq => card_le_one.1 h _ (mem_image_of_mem f hq) _ (mem_image_of_mem f hp)

/-- The chain from its first partition with at least two blocks onwards. -/
def trim (W : Finset Ω) (chain : List (Ω → κ)) : List (Ω → κ) := chain.dropWhile fun f => #(W.image f) ≤ 1

theorem slack_trim_le (ne : W.Nonempty) (chain : List (Ω → κ)) : slack W (trim W chain) ≤ slack W chain := by
  obtain ⟨p, hp⟩ := ne
  induction chain with
  | nil => exact le_rfl
  | cons f chain ih =>
    rw [trim, List.dropWhile_cons]
    split
    · refine ih.trans (Nat.le_add_left_of_le (le_trans ?_ (le_sup (f := fun p => slack (block W f p) chain) hp)))
      rw [block_eq_self (of_decide_eq_true ‹_›) hp]
    · exact le_rfl

/-! ## Invariant partitions -/

variable [Group A] [MulAction A Ω] {G H : Subgroup A} {g : A}

/-- The partition of `W` by `f` is invariant under `G`. -/
def Respects (G : Subgroup A) (W : Finset Ω) (f : Ω → κ) : Prop :=
  ∀ g ∈ G, ∀ p ∈ W, ∀ q ∈ W, f p = f q → f (g • p) = f (g • q)

omit [DecidableEq κ] in
theorem Respects.mono (h : Respects G W f) (le : H ≤ G) (sub : W' ⊆ W) : Respects H W' f :=
  fun g hg p hp q hq => h g (le hg) p (sub hp) q (sub hq)

omit [DecidableEq κ] in
theorem Respects.iff (h : Respects G W f) (inv : Invariant G W) (hg : g ∈ G) (hp : p ∈ W) (hq : q ∈ W) :
    f (g • p) = f (g • q) ↔ f p = f q :=
  ⟨fun eq => by simpa using h _ (G.inv_mem hg) _ (inv g hg p hp) _ (inv g hg q hq) eq, h g hg p hp q hq⟩

/-- In an orbit, every block of a coarser partition `f` holds as many blocks of a finer one as any other. -/
theorem card_image_mul_le [Fintype Ω] {f' : Ω → κ'} (hf : Respects G (orb G p) f) (hf' : Respects G (orb G p) f')
    (finer : ∀ q ∈ orb G p, ∀ q' ∈ orb G p, f' q = f' q' → f q = f q') :
    #((orb G p).image f) * #((block (orb G p) f p).image f') ≤ #((orb G p).image f') := by
  classical
  let within (c : κ) := ({q ∈ orb G p | f q = c} : Finset Ω).image f'
  calc _ = ∑ _c ∈ (orb G p).image f, #((block (orb G p) f p).image f') := by simp
    _ ≤ ∑ c ∈ (orb G p).image f, #(within c) := sum_le_sum fun c hc => ?_
    _ = #(((orb G p).image f).biUnion within) :=
      (card_biUnion fun c _ c' _ ne => disjoint_left.2 fun z hz hz' => ?_).symm
    _ ≤ _ := card_le_card (biUnion_subset.2 fun _ _ => image_subset_image (filter_subset ..))
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hc
    obtain ⟨g, hg, rfl⟩ := mem_orb.1 hq
    refine (card_image_le_of_determined (f' := fun q => f' (g • q)) fun q hq q' hq' =>
      (hf'.iff invariant_orb hg (block_subset hq) (block_subset hq')).1).trans
      (card_le_card (image_subset_iff.2 fun q hq => mem_image_of_mem f' ?_))
    obtain ⟨mem, eq⟩ := mem_block.1 hq
    exact mem_filter.2 ⟨invariant_orb g hg q mem, hf g hg q mem p mem_orb_self eq⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hz
    obtain ⟨q', hq', eq⟩ := mem_image.1 hz'
    rw [mem_filter] at hq hq'
    exact ne (hq.2 ▸ hq'.2 ▸ finer q hq.1 q' hq'.1 eq.symm)

variable [DecidableEq Ω]

/-- The set of blocks. -/
def blocks (W : Finset Ω) (f : Ω → κ) : Finset (Finset Ω) := W.image fun p => block W f p

theorem block_mem_blocks (hp : p ∈ W) : block W f p ∈ blocks W f := mem_image_of_mem _ hp

theorem card_blocks : #(blocks W f) = #(W.image f) :=
  le_antisymm (card_image_le_of_determined fun _ hp _ _ => (block_eq_iff hp).2)
    (card_image_le_of_determined fun _ hp _ _ => (block_eq_iff hp).1)

theorem card_blocks_le [Fintype Ω] : #(blocks W f) ≤ Fintype.card Ω := card_image_le.trans (card_le_univ W)

theorem Respects.smul_block (h : Respects G W f) (inv : Invariant G W) (hg : g ∈ G) (hp : p ∈ W) :
    g • block W f p = block W f (g • p) := by
  ext q
  obtain ⟨q, rfl⟩ := MulAction.surjective g q
  rw [smul_mem_smul_finset_iff, mem_block, mem_block, inv.smul_mem_iff hg]
  exact and_congr_right fun hq => (h.iff inv hg hq hp).symm

theorem Respects.invariant_blocks (h : Respects G W f) (inv : Invariant G W) : Invariant G (blocks W f) :=
  fun g hg _ hb => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
    exact h.smul_block inv hg hp ▸ block_mem_blocks (inv g hg p hp)

/-- The kernel on the blocks consists of the elements that keep every label. -/
theorem Respects.mem_kernel (h : Respects G W f) (inv : Invariant G W) :
    g ∈ fixing G (blocks W f) ↔ g ∈ G ∧ ∀ p ∈ W, f (g • p) = f p := by
  rw [mem_fixing, blocks, forall_mem_image]
  exact and_congr_right fun hg => forall₂_congr fun p hp => by
    rw [h.smul_block inv hg hp, block_eq_iff (inv g hg p hp)]

/-- A set inside one of `m` blocks of an orbit is at least `m` times smaller than the orbit. -/
theorem Respects.log_card_add_le [Fintype Ω] (h : Respects G (orb G p) f) (ne : W.Nonempty)
    (sub : W ⊆ block (orb G p) f p) : Nat.log 2 #W + Nat.log 2 #((orb G p).image f) ≤ Nat.log 2 #(orb G p) := by
  have le := card_image_mul_le (f' := id) h (fun g _ _ _ _ _ eq => congrArg (g • ·) eq)
    fun _ _ _ _ eq => congrArg f eq
  rw [image_id, image_id, Nat.mul_comm] at le
  exact (log_add_log_le (card_pos.2 ne) (card_pos.2 ⟨_, mem_image_of_mem f mem_orb_self⟩)).trans
    (Nat.log_mono_right ((Nat.mul_le_mul_right _ (card_le_card sub)).trans le))

end GraphIsomorphism
