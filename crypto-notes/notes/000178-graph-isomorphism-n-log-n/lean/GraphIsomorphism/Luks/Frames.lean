import GraphIsomorphism.Luks.Naming
import GraphIsomorphism.Luks.Partitions

/-!
# The frame of a Cameron group

The star `X_{i,a}` of Lemma 11.5 is the set of the points that have `a` in coordinate `i`. The stars, grouped by
coordinates, carry a giant representation. They are all that the algorithm needs to know of a Cameron group, and they do
not depend on the names.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv Finset Johnson PermGroups Pointwise

variable {A Y : Type} [Group A] [MulAction A Y] [DecidableEq Y] {H : Subgroup A} {B : Finset Y} {k j r d : ℕ}

/-- The properties of the stars that the algorithm tests and uses. -/
@[mk_iff]
structure IsFrame (d : ℕ) (H : Subgroup A) (B : Finset Y) (frame : Finset (Finset (Finset Y))) : Prop where
  giant : IsGiantOn H frame
  nonempty : frame.Nonempty
  card_le : ∀ Γ ∈ frame, #Γ ≤ d
  subset : ∀ Γ ∈ frame, ∀ X ∈ Γ, X ⊆ B
  /-- A point is determined by its coordinates. -/
  separates : ∀ ω ∈ B, ∀ ν ∈ B, (∀ Γ ∈ frame, ∀ X ∈ Γ, ω ∈ X ↔ ν ∈ X) → ω = ν
  /-- Each of the `r` coordinates has no more than about `|B| ^ (1 / r)` values. -/
  values : ∃ q < #B + 1, 2 ≤ q ∧ #frame * Nat.log 2 q ≤ Nat.log 2 #B ∧
    ∀ Γ ∈ frame, #(B.image fun ω => {X ∈ Γ | ω ∈ X}) ≤ q

namespace Naming

variable (N : Naming H B k j r) {i i' : Fin r} {a a' : Fin k} {ω : Y}

/-- The points that have `a` in coordinate `i`. -/
def star (i : Fin r) (a : Fin k) : Finset Y := {ω ∈ B | a ∈ N.name ω i}

/-- The stars of one coordinate. -/
def stars (i : Fin r) : Finset (Finset Y) := univ.image (N.star i)

/-- All the stars, grouped by coordinates. -/
def frame : Finset (Finset (Finset Y)) := univ.image N.stars

omit [DecidableEq Y] in
theorem mem_star : ω ∈ N.star i a ↔ ω ∈ B ∧ a ∈ N.name ω i := mem_filter

omit [DecidableEq Y] in
theorem star_inj : N.star i a = N.star i' a' ↔ i = i' ∧ a = a' := by
  refine ⟨fun eq => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have imp {ω} (hω : ω ∈ B) (h : a ∈ N.name ω i) : a' ∈ N.name ω i' := (N.mem_star.1 (eq ▸ N.mem_star.2 ⟨hω, h⟩)).2
  obtain rfl : i = i' := by
    by_contra ne
    obtain ⟨_, ω, _, h⟩ := N.exists_arc_removing i a
    obtain ⟨_, _, ν, h'⟩ := N.exists_arc_removing i' a'
    obtain ⟨η, hη, name⟩ := N.surj (fun l => if i = l then N.name ω l else N.name ν l) fun l => by
      split
      exacts [N.card _ h.1 l, N.card _ h'.2.1 l]
    exact h'.symm.2.2.new (by simpa [name, ne] using imp hη (by simpa [name] using h.2.2.old))
  refine ⟨rfl, not_not.1 fun ne => ?_⟩
  obtain ⟨ω, _, h⟩ := N.exists_arc i ne
  exact h.2.2.new (imp h.1 h.2.2.old)

theorem smul_star {g : A} {σ π} (hg : g ∈ H) (acts : Renames B N.name g σ π) :
    g • N.star i a = N.star (π i) (σ i a) := by
  ext ω
  obtain ⟨ω, rfl⟩ := MulAction.surjective g ω
  rw [smul_mem_smul_finset_iff, mem_star, mem_star, N.invariant.smul_mem_iff hg]
  exact and_congr_right fun hω => (acts ω hω i a).symm

theorem card_stars : #(N.stars i) = k := by
  rw [stars, card_image_of_injective _ fun _ _ h => (N.star_inj.1 h).2, card_univ, Fintype.card_fin]

theorem forall_frame {P : Finset (Finset Y) → Prop} : (∀ Γ ∈ N.frame, P Γ) ↔ ∀ i, P (N.stars i) := by simp [frame]

theorem forall_stars {P : Finset Y → Prop} : (∀ X ∈ N.stars i, P X) ↔ ∀ a, P (N.star i a) := by simp [stars]

/-- The group permutes the coordinates, and induces `A_k^r` on the stars. -/
theorem isGiantOn_frame : IsGiantOn H N.frame where
  disjoint := N.forall_frame.2 fun i => N.forall_frame.2 fun i' => N.forall_stars.2 fun a h => by
    obtain ⟨_, -, eq⟩ := mem_image.1 h
    rw [(N.star_inj.1 eq).1]
  eight_le := N.forall_frame.2 fun _ => N.bounds.1.trans N.card_stars.ge
  invariant g hg := N.forall_frame.2 fun i => by
    obtain ⟨σ, π, acts⟩ := N.acts g hg
    refine mem_image.2 ⟨π i, mem_univ _, (eq_of_subset_of_card_le ?_ (by simp [card_stars])).symm⟩
    exact image_subset_iff.2 (N.forall_stars.2 fun a => N.smul_star hg acts ▸ mem_image_of_mem _ (mem_univ _))
  threeCycle := N.forall_frame.2 fun i => N.forall_stars.2 fun a => N.forall_stars.2 fun b => N.forall_stars.2
    fun c ab ac bc => by
    have ne {a b} (h : N.star i a ≠ N.star i b) : a ≠ b := mt (congrArg _) h
    obtain ⟨g, hg, acts⟩ := N.even (fun l => if l = i then Perm.threeCycle a b c else 1) fun l => by
      split
      exacts [(Perm.isThreeCycle_threeCycle (ne ab) (ne ac) (ne bc)).mem_alternatingGroup, one_mem _]
    refine ⟨g, hg, fun X hX => ?_⟩
    obtain ⟨Γ, hΓ, hX⟩ := mem_biUnion.1 hX
    obtain ⟨l, -, rfl⟩ := mem_image.1 hΓ
    obtain ⟨x, -, rfl⟩ := mem_image.1 hX
    rw [N.smul_star hg acts, Perm.threeCycle_apply ab ac bc]
    by_cases h : l = i
    · simp only [h, ite_true, Perm.threeCycle_apply (ne ab) (ne ac) (ne bc), N.star_inj, true_and, Perm.one_apply]
      split_ifs <;> rfl
    · simp [h, N.star_inj]

omit [DecidableEq Y] in
include N in
theorem two_le_choose (two : 2 ≤ #B) : 2 ≤ k.choose j := not_lt.1 fun h => by
  have := Nat.pow_le_pow_left (Nat.le_of_lt_succ h) r
  rw [Nat.one_pow, ← N.size] at this
  omega

/-- The stars pass the test. -/
theorem isFrame (le : k ≤ d) (two : 2 ≤ #B) : IsFrame d H B N.frame where
  giant := N.isGiantOn_frame
  nonempty := ⟨_, mem_image_of_mem _ (mem_univ ⟨0, N.bounds.2.1⟩)⟩
  card_le := N.forall_frame.2 fun _ => N.card_stars.trans_le le
  subset := N.forall_frame.2 fun _ => N.forall_stars.2 fun _ => filter_subset ..
  separates ω hω ν hν h := N.inj ω hω ν hν <| funext fun i => Finset.ext fun a => by
    simpa [mem_star, hω, hν] using N.forall_stars.1 (N.forall_frame.1 h i) a
  values := by
    let q := k.choose j
    have size : #B = q ^ r := N.size
    have hq : 2 ≤ q := N.two_le_choose two
    refine ⟨q, Nat.lt_succ_of_le (size ▸ Nat.le_self_pow (Nat.ne_of_gt N.bounds.2.1) q), hq, ?_,
      N.forall_frame.2 fun i => ?_⟩
    · refine (Nat.mul_le_mul_right _ (card_image_le.trans (by simp) : #N.frame ≤ r)).trans
        (Nat.le_log_of_pow_le Nat.one_lt_two ?_)
      rw [size, pow_mul']
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) r
    refine (card_image_le_of_determined (f' := fun ω => N.name ω i) fun ω hω ν hν eq =>
      filter_congr (N.forall_stars.2 fun a => by simp [mem_star, hω, hν, eq])).trans ?_
    exact (card_le_card (image_subset_iff.2 fun ω hω => mem_powersetCard_univ.2 (N.card ω hω i))).trans (by simp [q])

end Naming

end GraphIsomorphism
