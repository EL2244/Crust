import GraphIsomorphism.Groups.Sections
import GraphIsomorphism.Luks.Partitions
import GraphIsomorphism.Strings.Basic
import Shared.Algebra.Groups.Index

/-!
# The nodes of Luks's recursion, and their prices

The recursion is analysed once, with the potential of Section 13. The price of a node is its `weight`, which accounts
for `Λ`, times its `rate`. The rate is exponential in the `scale`, which falls when the window is halved or a partition
is inserted. It is only linear in the `excess`, which falls with every deduction. This is how the costs of guesses come
to multiply, while the costs of deductions add.
-/

noncomputable section

namespace GraphIsomorphism.Luks

open Finset PermGroups Pointwise

/-- A partition, given by labels that can be written down in polynomial space. -/
abbrev Labels (Ω : Type) : Type := Ω → Finset Ω

variable {A Ω : Type} [Group A] [MulAction A Ω] [Fintype Ω] [DecidableEq Ω]

/-- Any labels can be replaced by such labels. -/
def fibers {κ : Type} [DecidableEq κ] (f : Ω → κ) : Labels Ω := fun p => block univ f p

omit [DecidableEq Ω] in
theorem fibers_eq_iff {κ : Type} [DecidableEq κ] {f : Ω → κ} {p q : Ω} : fibers f p = fibers f q ↔ f p = f q :=
  block_eq_iff (mem_univ p)

/-- What stays the same during one run: the group and the window at the start, the division of the window into rows, and
a group that moves no row. -/
structure Run (A Ω : Type) [Group A] where
  group : Subgroup A
  window : Finset Ω
  row : Labels Ω
  still : Subgroup A

/-- The groups, windows and chains that can come up during a run. -/
structure Admitted (R : Run A Ω) (G : Subgroup A) (W : Finset Ω) (chain : List (Labels Ω)) : Prop where
  subset : W ⊆ R.window
  invariant : Invariant G W
  /-- This keeps the group of Young type (Lemma 11.3). -/
  cut : CutByString R.window R.still R.group G
  /-- The partitions are invariant. -/
  respects : ∀ f ∈ chain, Respects G W f
  /-- What moves no row moves no block. -/
  still : ∀ f ∈ chain, ∀ g ∈ G, g ∈ R.still → ∀ p ∈ W, f (g • p) = f p
  /-- Together the partitions separate the rows. -/
  rows : ∀ p ∈ W, ∀ q ∈ W, (∀ f ∈ chain, f p = f q) → R.row p = R.row q
  /-- The chain stays short enough to be written down. -/
  short : chain.length + 2 * slack W chain ≤ 2 * lg (Fintype.card Ω)

/-- At a node, the window is an orbit, and the chain is empty or begins with a partition into two or more blocks. -/
structure IsNode (R : Run A Ω) (G : Subgroup A) (W : Finset Ω) (chain : List (Labels Ω)) : Prop
    extends Admitted R G W chain where
  orbit : ∃ p, W = orb G p
  proper : ∀ f rest, chain = f :: rest → 2 ≤ #(W.image f)

/-- The part of the potential that pays for branching. -/
def scale (W : Finset Ω) (chain : List (Labels Ω)) : ℕ := 6 * Nat.log 2 #W + slack W chain

/-- How often the group on the coarsest blocks can be halved. This matters only for a giant of degree at most `d`. -/
def excess (d : ℕ) (G : Subgroup A) (W : Finset Ω) : List (Labels Ω) → ℕ
  | [] => 0
  | f :: _ => min (d ^ 2) (Nat.log 2 (Nat.card (induced G (blocks W f))))

/-- The price of a node per unit of weight. -/
def rate (d D : ℕ) (G : Subgroup A) (W : Finset Ω) (chain : List (Labels Ω)) : ℕ :=
  (excess d G W chain + 1) * D ^ scale W chain

/-- All the nodes into which the chain rule can divide an instance have a rate of at most `u`. -/
def RateAtMost (d D u : ℕ) (G : Subgroup A) (W : Finset Ω) (chain : List (Labels Ω)) : Prop :=
  ∀ H ≤ G, ∀ p ∈ W, rate d D H (orb H p) (trim (orb H p) chain) ≤ u

variable {R : Run A Ω} {G H : Subgroup A} {W W' : Finset Ω} {chain : List (Labels Ω)} {f : Labels Ω} {p : Ω} {d D s : ℕ}

/-- At the start, the chain consists of the partition into rows. -/
theorem Admitted.start (inv : Invariant R.group R.window) (respects : Respects R.group R.window R.row)
    (still : ∀ g ∈ R.group, g ∈ R.still → ∀ p ∈ R.window, R.row (g • p) = R.row p) :
    Admitted R R.group R.window [R.row] := by
  refine ⟨le_rfl, inv, .refl, List.forall_mem_singleton.2 respects, List.forall_mem_singleton.2 still,
    fun _ _ _ _ => List.forall_mem_singleton.1, ?_⟩
  have := Nat.log_mono_right (b := 2) ((card_image_le (f := R.row)).trans (card_le_univ R.window))
  have : (R.window.sup fun _ => 0) ≤ 0 := Finset.sup_le fun _ _ => le_rfl
  simp only [slack, lg, List.length_singleton]
  omega

theorem Admitted.mono (h : Admitted R G W chain) (cut : CutByString W R.still G H) (sub : W' ⊆ W)
    (inv : Invariant H W') : Admitted R H W' chain where
  subset := sub.trans h.subset
  invariant := inv
  cut := h.cut.trans (cut.mono h.subset fun _ _ h => h)
  respects f hf := (h.respects f hf).mono cut.le sub
  still f hf g hg still p hp := h.still f hf g (cut.le hg) still p (sub hp)
  rows p hp q hq := h.rows p (sub hp) q (sub hq)
  short := by have := h.short; have := slack_mono chain sub; omega

/-- An orbit becomes a node when the partitions with one block are dropped from the front of the chain. -/
theorem Admitted.isNode (h : Admitted R G (orb G p) chain) : IsNode R G (orb G p) (trim (orb G p) chain) := by
  have sub : (trim (orb G p) chain).Sublist chain := List.dropWhile_sublist _
  refine ⟨⟨h.subset, h.invariant, h.cut, fun f hf => h.respects f (sub.subset hf),
    fun f hf => h.still f (sub.subset hf), fun q hq q' hq' same => h.rows q hq q' hq' fun f hf => ?_, ?_⟩,
    ⟨p, rfl⟩, fun f rest eq => ?_⟩
  · rw [← List.takeWhile_append_dropWhile (p := fun f => #((orb G p).image f) ≤ 1) (l := chain)] at hf
    refine (List.mem_append.1 hf).elim (fun hf => ?_) (same f)
    have one : #((orb G p).image f) ≤ 1 := by simpa using List.mem_takeWhile_imp hf
    exact card_le_one.1 one _ (mem_image_of_mem f hq) _ (mem_image_of_mem f hq')
  · have := h.short
    have := sub.length_le
    have := slack_trim_le (W := orb G p) ⟨p, mem_orb_self⟩ chain
    omega
  · have := List.head?_dropWhile_not (fun f : Labels Ω => #((orb G p).image f) ≤ 1) chain
    rw [← trim, eq] at this
    exact not_le.1 (of_decide_eq_false this)

/-- The chain rule divides an admitted instance into nodes. -/
theorem Admitted.isNode_of_orbit (h : Admitted R G W chain) (cut : CutByString W ⊤ G H) (hp : p ∈ W)
    (eq : W' = orb H p) : IsNode R H W' (trim W' chain) := by
  subst eq
  exact (h.mono (cut.mono le_rfl fun _ _ _ => trivial) ((h.invariant.mono cut.le).orb_subset hp) invariant_orb).isNode

theorem IsNode.eq_orb (h : IsNode R G W chain) (hp : p ∈ W) : W = orb G p := by
  obtain ⟨q, rfl⟩ := h.orbit
  exact (orb_eq hp).symm

theorem IsNode.nonempty (h : IsNode R G W chain) : W.Nonempty := by
  obtain ⟨p, rfl⟩ := h.orbit
  exact ⟨p, mem_orb_self⟩

theorem Admitted.mem_kernel (h : Admitted R G W (f :: chain)) {g : A} :
    g ∈ fixing G (blocks W f) ↔ g ∈ G ∧ ∀ p ∈ W, f (g • p) = f p :=
  (h.respects f List.mem_cons_self).mem_kernel h.invariant

theorem Admitted.still_mem_kernel (h : Admitted R G W (f :: chain)) {g : A} (hg : g ∈ G) (still : g ∈ R.still) :
    g ∈ fixing G (blocks W f) := h.mem_kernel.2 ⟨hg, h.still f List.mem_cons_self g hg still⟩

theorem Admitted.invariant_blocks (h : Admitted R G W (f :: chain)) : Invariant G (blocks W f) :=
  (h.respects f List.mem_cons_self).invariant_blocks h.invariant

/-- The run may pass to any subgroup that contains the kernel on the coarsest blocks. -/
theorem Admitted.of_kernel_le (h : Admitted R G W (f :: chain)) (kernel : fixing G (blocks W f) ≤ H) (le : H ≤ G) :
    Admitted R H W (f :: chain) :=
  h.mono (.of_le le fun _ hg still => kernel (h.still_mem_kernel hg still)) le_rfl (h.invariant.mono le)

/-! ## How the scale and the rate fall -/

theorem Admitted.scale_le (h : Admitted R G W chain) : scale W chain ≤ 7 * lg (Fintype.card Ω) := by
  have := h.short
  have := Nat.log_mono_right (b := 2) (card_le_univ W)
  unfold scale lg at *
  omega

omit [Fintype Ω] in
theorem scale_trim_le (ne : W'.Nonempty) (sub : W' ⊆ W) : scale W' (trim W' chain) ≤ scale W chain :=
  Nat.add_le_add (Nat.mul_le_mul_left 6 (Nat.log_mono_right (card_le_card sub)))
    ((slack_trim_le ne chain).trans (slack_mono chain sub))

/-- A window inside one of `m` blocks has a scale that is lower by `6 log m`. -/
theorem IsNode.scale_add_le (h : IsNode R G W (f :: chain)) (hp : p ∈ W') (sub : W' ⊆ block W f p) :
    scale W' (f :: chain) + 6 * Nat.log 2 #(W.image f) ≤ scale W (f :: chain) := by
  obtain rfl := h.eq_orb (block_subset (sub hp))
  have := (h.respects f List.mem_cons_self).log_card_add_le ⟨p, hp⟩ sub
  have := slack_mono (f :: chain) (sub.trans block_subset)
  unfold scale
  omega

/-- This applies to the orbits of the kernel on the blocks. -/
theorem IsNode.scale_kernel (h : IsNode R G W (f :: chain)) (le : H ≤ fixing G (blocks W f)) (hp : p ∈ W) :
    scale (orb H p) (f :: chain) + 6 * Nat.log 2 #(W.image f) ≤ scale W (f :: chain) :=
  h.scale_add_le mem_orb_self fun q hq => by
    obtain ⟨g, hg, rfl⟩ := mem_orb.1 hq
    obtain ⟨hg, same⟩ := h.mem_kernel.1 (le hg)
    exact mem_block.2 ⟨h.invariant g hg p hp, same p hp⟩

theorem IsNode.six_le_scale (h : IsNode R G W (f :: chain)) : 6 ≤ scale W (f :: chain) := by
  obtain ⟨p, hp⟩ := h.nonempty
  have := h.scale_kernel le_rfl hp
  have := Nat.log_pos one_lt_two (h.proper f chain rfl)
  omega

omit [Fintype Ω] in
/-- The excess contributes a factor of at most `d ^ 3`. -/
theorem rate_le (two : 2 ≤ d) (pos : 0 < D) (le : scale W chain ≤ s) : rate d D G W chain ≤ d ^ 3 * D ^ s := by
  have : excess d G W chain ≤ d ^ 2 := by cases chain <;> simp [excess]
  exact Nat.mul_le_mul (this.trans_lt (Nat.pow_lt_pow_right two (by omega))) (Nat.pow_le_pow_right pos le)

theorem rateAtMost_of_scale (two : 2 ≤ d) (pos : 0 < D) (le : ∀ p ∈ W, scale (orb G p) chain ≤ s) :
    RateAtMost d D (d ^ 3 * D ^ s) G W chain := fun _ hH p hp =>
  rate_le two pos ((scale_trim_le ⟨p, mem_orb_self⟩ (orb_mono hH)).trans (le p hp))

omit [Fintype Ω] [DecidableEq Ω] in
/-- A proper subgroup that contains the kernel of an action induces at most half as many permutations. -/
theorem two_mul_card_induced_le [Finite A] (inv : Invariant G W) (kernel : fixing G W ≤ H) (lt : H < G) :
    2 * Nat.card (induced H W) ≤ Nat.card (induced G W) := by
  have same : fixing H W = fixing G W := le_antisymm (fixing_mono lt.le le_rfl) (le_inf kernel inf_le_right)
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := fixing G W))
  rw [card_induced_mul_card_fixing inv, ← same, Nat.mul_assoc, card_induced_mul_card_fixing (inv.mono lt.le)]
  exact Subgroup.two_mul_card_le_of_lt lt

/-- **A deduction lowers the rate by one unit.** Either the new orbit lies inside one block, or the same blocks are
still the coarsest, and the group on them has been halved. -/
theorem IsNode.rateAtMost_of_lt [Finite A] (h : IsNode R G W (f :: chain)) (two : 2 ≤ d) (base : d ^ 3 ≤ D)
    (small : Nat.card (induced G (blocks W f)) ≤ 2 ^ d ^ 2) (kernel : fixing G (blocks W f) ≤ H) (lt : H < G) :
    RateAtMost d D (excess d G W (f :: chain) * D ^ scale W (f :: chain)) H W (f :: chain) := by
  intro H' le p hp
  have pos : 0 < D := (Nat.pow_pos (by omega)).trans_le base
  have sub : orb H' p ⊆ W := (h.invariant.mono (le.trans lt.le)).orb_subset hp
  have respects := h.respects f List.mem_cons_self
  have inv := h.invariant_blocks
  -- With respect to the same blocks, the excess has fallen.
  have halved := two_mul_card_induced_le inv kernel lt
  have part : Nat.card (induced H' (blocks (orb H' p) f)) ≤ Nat.card (induced H (blocks W f)) :=
    (isSection_induced_induced le (inv.mono lt.le) fun g hg =>
      (mem_fixing.1 (((respects.mono (le.trans lt.le) sub).mem_kernel invariant_orb).2 ⟨fixing_le hg, fun q hq =>
        (h.mem_kernel.1 (fixing_mono (le.trans lt.le) le_rfl hg)).2 q (sub hq)⟩)).2).card_le
  have lower : excess d H' (orb H' p) (f :: chain) + 1 ≤ excess d G W (f :: chain) := by
    rw [excess.eq_2 d G, min_eq_right ((Nat.log_mono_right small).trans_eq (Nat.log_pow Nat.one_lt_two _))]
    refine (Nat.succ_le_succ (min_le_right ..)).trans ((Nat.log_mul_base Nat.one_lt_two Nat.card_pos.ne').ge.trans ?_)
    exact Nat.log_mono_right (by omega)
  by_cases one : #((orb H' p).image f) ≤ 1
  · -- The orbit lies inside one block. The excess may start afresh, but the fall of the scale outweighs that.
    have drop := h.scale_add_le mem_orb_self ((block_eq_self one mem_orb_self).ge.trans (filter_subset_filter _ sub))
    have := Nat.log_pos one_lt_two (h.proper f chain rfl)
    calc _ ≤ d ^ 3 * D ^ scale (orb H' p) (f :: chain) := rate_le two pos (scale_trim_le ⟨p, mem_orb_self⟩ le_rfl)
      _ ≤ D ^ (scale (orb H' p) (f :: chain) + 1) := by rw [pow_succ' D]; exact Nat.mul_le_mul_right _ base
      _ ≤ D ^ scale W (f :: chain) := Nat.pow_le_pow_right pos (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  · -- The orbit meets two blocks, so they are still the coarsest.
    have same : trim (orb H' p) (f :: chain) = f :: chain := List.dropWhile_cons_of_neg (by simpa using one)
    exact Nat.mul_le_mul (by rwa [same]) (Nat.pow_le_pow_right pos (scale_trim_le ⟨p, mem_orb_self⟩ sub))

end GraphIsomorphism.Luks
