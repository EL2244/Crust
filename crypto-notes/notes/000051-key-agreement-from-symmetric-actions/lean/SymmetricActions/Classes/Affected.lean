import SymmetricActions.Classes.Marks

/-! # A class is truly symmetric, or cheap to halve (Sections 13.4 and 13.5)

A class that takes many points to halve contains a large free set. If a piece of this set affects few points, the parties
have tried that piece, so its symmetry is true and the solver has a free mark. Otherwise the set affects many points, and
naming it halves all their classes, which pays for the guesses. Because of the free marks, the solver needs no first stage
that removes the small automorphisms. -/

noncomputable section
namespace SymmetricActions.LocalSymmetries
open Equiv Finset

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k t b d w : ℕ} {L : LocalSymmetries Ω k} {C F G M Y Z : Finset Ω}
  {marks : List (Finset Ω)} {K : Subgroup (Perm Ω)} {σ : Perm Ω} {p : Ω}

open Classical in
/-- The points that cannot be held still while `Y` is moved freely. -/
def affected (L : LocalSymmetries Ω k) (Y : Finset Ω) : Finset Ω := {p | ¬L.Free {p} Y}

open Classical in
/-- The points whose classes are halved when the points of `F` are named. -/
def halved (L : LocalSymmetries Ω k) (F : Finset Ω) : Finset Ω := {p | ¬L.Generic F p}

theorem mem_affected : p ∈ L.affected Y ↔ ¬L.Free {p} Y := by simp [affected]

theorem mem_halved : p ∈ L.halved F ↔ ¬L.Generic F p := by simp [halved]

theorem Resists.subset_affected (hC : L.Resists C t) (hY : Y ⊆ C) : Y ⊆ L.affected Y :=
  fun y hy => mem_affected.2 fun free => hC.notMem (hY hy) (free.generic hy) (mem_singleton_self y)

theorem halved_mono (sub : F ⊆ G) : L.halved F ⊆ L.halved G :=
  fun _ h => mem_halved.2 fun generic => mem_halved.1 h (generic.mono sub)

/-! ## A piece that affects few points -/

theorem Holds.card_affected_le (h : L.Holds Y σ) (small : #Y < k) : #(L.affected (Y.image σ)) ≤ #(L.affected Y) := by
  refine (L.inv h).card_le_card (card_image_le.trans_lt small) fun ψ eq p hp hψ => ?_
  have back : (Y.image σ).image ψ = Y := by
    rw [image_image]
    exact image_of_fixes (σ := ψ * σ) fun a ha => by simp [eq _ (mem_image_of_mem σ ha)]
  rwa [mem_affected, ← back, ← image_singleton ψ, hψ.free_iff (by simp), ← mem_affected]

/-- A point with a mark of its own is never affected. -/
theorem notMem_affected (respects : L.Respects marks) (marked : {p} ∈ marks) (free : L.Free ∅ Y) (small : #Y < k) :
    p ∉ L.affected Y := by
  refine fun h => mem_affected.1 h fun y hy => (free y hy).trans_le (Nat.mul_le_mul_left 2 (card_le_card fun q hq => ?_))
  obtain ⟨σ, hσ, fix, rfl⟩ := mem_typeOver.1 hq
  rw [empty_union] at hσ fix
  rw [insert_erase hy] at hσ
  obtain ⟨τ, eq, hτ⟩ := L.extend hσ small
  have still : τ p = p := by simpa using respects _ _ (hτ p) _ marked p (mem_insert_self _ _)
  exact mem_typeOver.2 ⟨τ, (hτ p).mono fun c => by simp; grind, fun a ha => by simp at ha fix; grind, eq y hy⟩

/-- **A true symmetry gives a free mark** (Lemma 13.6). Suppose that the free sets of `b` points that affect at most `d`
points are permuted by symmetries that move nothing else. One such set can be carried onto any generic pair. -/
theorem Resists.hasFreeMark_of_affected (hC : L.Resists C t) (three : 3 ≤ t) (respects : L.Respects marks)
    (single : ∀ M ∈ marks, #M ≤ 1) (two : 1 < b) (small : b < k) (room : 2 * d ≤ k)
    (real : ∀ Y ⊆ C, #Y = b → L.Free ∅ Y → #(L.affected Y) ≤ d →
      ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ∃ g ∈ K, g u = v ∧ g.support ⊆ L.affected Y)
    (hY : Y ⊆ C) (card : #Y = b) (free : L.Free ∅ Y) (few : #(L.affected Y) ≤ d) : L.HasFreeMark K marks := by
  subst card
  refine hC.hasFreeMark three fun u hu v hv generic => ?_
  obtain ⟨y, hy, z, hz, ne⟩ := one_lt_card.1 two
  obtain ⟨σ, hσ, -, rfl, rfl⟩ := exists_holds_pair (free.generic hy) (free.generic_insert hy hz ne)
    (generic_empty (by omega)) generic (hC.mem_classOf (hY hy) hu) (hC.mem_classOf (hY hz) hv)
  obtain ⟨τ, hτ, eq⟩ := hσ.extendTo (G := Y) (by simp [insert_subset_iff, hy, hz]) small.le
  rw [← eq y (by simp), ← eq z (by simp)]
  have free' : L.Free ∅ (Y.image τ) := (hτ.free_iff (F := ∅) (by simp)).2 free
  have few' := (hτ.card_affected_le small).trans few
  obtain ⟨g, hg, moves, support⟩ := real (Y.image τ)
    (image_subset_iff.2 fun a ha => hC.isClass a (hY ha) ▸ hτ.mem_classOf ha) (card_image_of_injective _ τ.injective)
    free' few' _ (mem_image_of_mem τ hy) _ (mem_image_of_mem τ hz) (τ.injective.ne ne)
  refine ⟨g, hg, moves, by have := card_le_card support; omega, fun M hM p => ?_⟩
  have still (q : Ω) (hq : q ∈ M) : g q = q := by
    obtain rfl : {q} = M := eq_of_subset_of_card_le (singleton_subset_iff.2 hq) (by simpa using single M hM)
    exact Perm.notMem_support.1 fun h => notMem_affected respects hM free' (card_image_le.trans_lt small) (support h)
  exact ⟨fun h => g.injective (still _ h) ▸ h, fun h => (still p h).symm ▸ h⟩

/-! ## Pieces that affect many points -/

/-- **Double counting** (the inequality (13.4)). If every piece of `b` points of `Z` affects more than `b w` points, then all
but `b` points of `Z` are lost to `w` points each. Each point loses fewer than `b`, and only if `Z` halves its class. -/
theorem Resists.le_card_halved (hC : L.Resists C t) (hZ : Z ⊆ C) (free : L.Free ∅ Z) (few : Fintype.card Ω < 2 ^ b)
    (large : b ≤ #Z) (small : #Z + b < t) (many : ∀ Y ⊆ Z, #Y = b → b * w < #(L.affected Y)) :
    (#Z - b) * w ≤ b * #(L.halved Z) := by
  classical
  have lt (p : Ω) := hC.card_loss_lt hZ free p few small
  let losers (z : Ω) : Finset Ω := {p ∈ L.halved Z | z ∈ L.loss {p} Z}
  have light : #{z ∈ Z | #(losers z) ≤ w} < b := by
    by_contra! le
    obtain ⟨Y, hY, rfl⟩ := exists_subset_card_eq le
    have sub := hY.trans (filter_subset _ _)
    have covered : L.affected Y ⊆ Y.biUnion losers := fun p hp => by
      obtain ⟨y, hy, special⟩ : ∃ y ∈ Y, ¬L.Generic ({p} ∪ Y.erase y) y := by
        simpa only [Free, not_forall, exists_prop] using mem_affected.1 hp
      have lost : y ∈ L.loss {p} Z :=
        mem_loss.2 ⟨sub hy, fun h => special (h.mono (union_subset_union (Subset.refl _) (erase_subset_erase y sub)))⟩
      exact mem_biUnion.2 ⟨y, hy, mem_filter.2
        ⟨mem_halved.2 (hC.not_generic_of_loss hZ free (by omega) lost ((lt p).trans_le large)), lost⟩⟩
    exact (many Y sub rfl).not_ge
      ((card_le_card covered).trans (card_biUnion_le_card_mul _ _ _ fun y hy => (mem_filter.1 (hY hy)).2))
  calc (#Z - b) * w
      ≤ #(Z \ {z ∈ Z | #(losers z) ≤ w}) * w := Nat.mul_le_mul_right w (le_trans (by omega) (le_card_sdiff _ _))
    _ ≤ #(L.halved Z) * b := card_mul_le_card_mul (fun z p => z ∈ L.loss {p} Z)
        (fun z hz => le_of_not_ge fun h => (mem_sdiff.1 hz).2 (mem_filter.2 ⟨(mem_sdiff.1 hz).1, h⟩))
        fun p _ => (card_le_card fun z hz => (mem_filter.1 hz).2).trans (lt p).le
    _ = _ := mul_comm _ _

/-- **A halving step** (Lemma 13.8). If every piece affects more than `b w` points, then a class with more than `b w` points
is halved by a set that halves the classes of `w / 4 b` points for each point that it names. -/
theorem exists_halving_set (isClass : ∀ u ∈ C, L.classOf u = C) (large : b * w < #C) (three : 3 ≤ b) (pos : 0 < w)
    (few : Fintype.card Ω < 2 ^ b) {m : ℕ} (most : b * Fintype.card Ω < m * w) (room : 2 * (m + 2 * b + 1) ≤ k)
    (many : ∀ t, 3 ≤ t → L.Resists C t → ∀ Y ⊆ C, #Y = b → L.Free ∅ Y → b * w < #(L.affected Y)) :
    ∃ F : Finset Ω, #F < k ∧ C ⊆ L.halved F ∧ #F * w ≤ 4 * b * #(L.halved F) := by
  have one_lt : 1 < #C := by nlinarith
  -- A class that resists `t` points has a free set that pays for them.
  have pays (t : ℕ) (hC : L.Resists C t) : ∃ Z : Finset Ω, #Z ≤ t ∧ (t - (2 * b + 1)) * w ≤ b * #(L.halved Z) := by
    by_cases short : t ≤ 2 * b + 1
    · exact ⟨∅, by simp, by simp [Nat.sub_eq_zero_of_le short]⟩
    obtain ⟨Z, hZ, card, free⟩ := hC.exists_free ∅ (t - (b + 1)) (by simp)
    refine ⟨Z, by omega, le_trans (Nat.mul_le_mul_right w (by omega))
      (hC.le_card_halved hZ free few (by omega) (by omega) ?_)⟩
    exact fun Y sub eq => many t (by omega) hC Y (sub.trans hZ) eq (free.mono (Subset.refl _) sub)
  -- So it does not resist for long.
  obtain ⟨t, lt, hC, V, card, halves⟩ :
      ∃ t < m + 2 * b + 1, L.Resists C t ∧ ∃ V : Finset Ω, #V ≤ t ∧ ∀ u ∈ C, ¬L.Generic V u := by
    by_contra! never
    have resists (t : ℕ) : t ≤ m + 2 * b + 1 → L.Resists C t := by
      induction t with
      | zero => exact fun _ => ⟨isClass, one_lt, k.zero_le, by simp⟩
      | succ t ih => exact fun le => ⟨isClass, one_lt, by omega, fun V hV => never t le (ih (by omega)) V (by omega)⟩
    obtain ⟨Z, -, le⟩ := pays _ (resists _ le_rfl)
    rw [add_assoc, Nat.add_sub_cancel] at le
    exact most.not_ge (le.trans (Nat.mul_le_mul_left b (card_le_univ _)))
  obtain ⟨Z, card', paid⟩ := pays t hC
  have size := card_union_le Z V
  have sub : C ⊆ L.halved (Z ∪ V) := fun u hu => halved_mono subset_union_right (mem_halved.2 (halves u hu))
  refine ⟨Z ∪ V, by omega, sub, ?_⟩
  have paid := paid.trans (Nat.mul_le_mul_left b (card_le_card (halved_mono (subset_union_left (s₂ := V)))))
  have rest := large.le.trans (card_le_card sub)
  calc #(Z ∪ V) * w ≤ (2 * (t - (2 * b + 1)) + 6 * b) * w := Nat.mul_le_mul_right w (by omega)
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right #(L.halved (Z ∪ V)) three]

end SymmetricActions.LocalSymmetries
