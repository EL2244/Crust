import Superquadratic.Hiding.Tests
import Superquadratic.Hiding.States
import Superquadratic.Hiding.Shears
/-!
# Distant parts are independent (Lemma 9.4)

On a small ball away from the bottom, a version of the planted labeling *is* a decoy: the one whose seed is the planted
seed, sheared and then restricted to a slightly larger ball. Two distant balls therefore use disjoint parts of one seed,
and these are as good as two seeds.
-/
namespace Superquadratic
variable [Parameters] (T : Tables) {d t : ℕ} {x y : Site}

/-- The tiles on B(x, d) are made from the values on this set. -/
def surroundings (x : Site) (d : ℕ) : Set Site := {v | x.dist v ≤ d + 2}

theorem mem_surroundings {v : Site} (near : x.dist y ≤ d) (close : y.dist v ≤ 2) : v ∈ surroundings x d :=
  (x.dist_triangle y v).trans (Nat.add_le_add near close)

/-- On B(x, d), the labeling l has the tiles of a decoy that knows only the nearby part of l's sheared seed. -/
def LooksLikeDecoy (l : Seed → Labeling) (x : Site) (d : ℕ) : Prop :=
  ∃ σ : Shear, ∀ seed y, x.dist y ≤ d →
    tile (l seed) y = tile (decoy T (restrictSeed (surroundings x d) (σ.apply seed))) y

/-- **Steps 1 and 2.** The identifier at o_z, which selects the entry, is either nearby or of no consequence. -/
theorem looksLikeDecoy_decoy (x : Site) (small : d ≤ R) : LooksLikeDecoy T (decoy T) x d := by
  have := cylinder_large
  by_cases top : H ≤ x.height + (d + 2)
  · -- The surroundings reach the top row. If they meet the middle column, they contain o_z.
    refine ⟨⟨0, 0⟩, fun seed y near => tile_Λ_congr fun v close => ?_⟩
    have mem := mem_surroundings near close
    refine ⟨by simp [restrictSeed_of_mem mem, Shear.apply], by simp [restrictSeed_of_mem mem, Shear.apply], ?_⟩
    refine topRow_column.trans (Eq.trans (ite_congr rfl (fun middle => ?_) fun _ => rfl) topRow_column.symm)
    have above : (⟨v.column, Fin.last H⟩ : Site) = topMiddle v.zone := Site.eq_topMiddle_iff.2 ⟨rfl, middle, rfl⟩
    have top_mem : topMiddle v.zone ∈ surroundings x d := by
      simp only [← above, surroundings, Set.mem_ofPred_eq, Site.dist, Nat.dist, Fin.val_last] at mem ⊢
      omega
    simp [selected, restrictSeed_of_mem top_mem, Shear.apply]
  · -- The surroundings miss the top row. A change of the entry is absorbed by the potential.
    let step (p : Site → Word) := stepAt x.zone (entry T x.zone (selected p x.zone))
    let change (p : Site → Word) (v : Site) := step (restrictSeed (surroundings x d) (p + 0, 0)).1 v - step p v
    refine ⟨⟨0, change⟩, fun seed y near => tile_gauge (change seed.1) (fun _ => rfl) fun v close => ?_⟩
    have mem := mem_surroundings near close
    have dist : x.dist v ≤ d + 2 := mem
    have below : v.height.val < H := by have := x.height_le v; omega
    refine ⟨by simp [restrictSeed_of_mem mem, Shear.apply],
      by simp [restrictSeed_of_mem mem, Shear.apply, below, add_assoc, ZModModule.add_self], ?_⟩
    show topRow T seed.1 v.column + _ + _ = topRow T (restrictSeed (surroundings x d) (seed.1 + 0, 0)).1 v.column
    simp only [topRow_eq_step (show x.dist v < w by omega), change, step]
    ring

/-- **Step 3.** Away from the bottom, a version is a decoy with a sheared seed. The shear supplies the digits of P and of
the entry that have not yet been introduced. -/
theorem looksLikeDecoy_version (small : d ≤ R) (high : d + 4 ≤ x.height.val) (j : Index) (P : Word) :
    LooksLikeDecoy T (fun seed => version T seed ⟨x.zone, j, P⟩) x d := by
  have := cylinder_large
  let full (p : Site → Word) (v : Site) := P + stepAt x.zone (entry T x.zone (selected p x.zone + j)) v
  let σ : Shear := ⟨indexShift x.zone j, fun p v => firstDigits (v.height / w) (full p v) - full p v⟩
  suffices h : ∀ seed y, x.dist y ≤ d → tile (version T seed ⟨x.zone, j, P⟩) y = tile (decoy T (σ.apply seed)) y by
    obtain ⟨σ', forget⟩ := looksLikeDecoy_decoy T x small
    obtain ⟨both, comp⟩ := σ'.exists_comp σ
    exact ⟨both, fun seed y near => by rw [h seed y near, forget _ y near, comp]⟩
  intro seed y near
  rw [version_eq, decoy_eq]
  refine tile_gauge (full seed.1) (fun _ => rfl) fun v close => ?_
  have dist : x.dist v ≤ d + 2 := mem_surroundings near close
  have above : 1 < v.height.val := by have := x.height_le' v; omega
  refine ⟨by rw [plantedIds, ite_eq_left above]; rfl, ?_, ?_⟩
  · by_cases below : v.height.val < H
    · simp only [plantedPotential, above, below, and_self, ite_true, Shear.apply, Pi.add_apply, σ, full, entry_renumbered]
      ring
    · simp only [plantedPotential, below, and_false, ite_false, full, entry_renumbered]
      rw [show v.height.val = H by omega, firstDigits_top]
  · simp only [topRow_eq_step (show x.dist v < w by omega), Shear.apply, σ, full, selected_add_indexShift, Pi.zero_apply]
    linear_combination ZModModule.add_self P

/-! ## Step 4: two balls -/

/-- The sites where a test of level t may look at the planted seed. -/
def lowRows (t : ℕ) : Set Site := {v | v.height.val ≤ ρ t + 2}

theorem lowRows_disjoint (high : 3 * ρ t < x.height.val) : Disjoint (lowRows t) (surroundings x (ρ t)) :=
  Set.disjoint_left.2 fun v (low : v.height.val ≤ ρ t + 2) (near : x.dist v ≤ ρ t + 2) => by
    have := x.height_le' v; have := ten_le_ρ t; omega

theorem surroundings_disjoint (far : 3 * ρ t < x.dist y) : Disjoint (surroundings x (ρ t)) (surroundings y (ρ t)) :=
  Set.disjoint_left.2 fun v (near : x.dist v ≤ ρ t + 2) (near' : y.dist v ≤ ρ t + 2) => by
    have := x.dist_triangle v y; have := v.dist_comm y; have := ten_le_ρ t; omega

private theorem radius_le (ht : t ≤ s) : ρ t ≤ R := ρ_mono (Nat.le_succ_of_le ht)

namespace IsTest
variable {T} {φ : Labeling → Labeling → Prop} (test : IsTest t x φ)
include test

theorem planted_restrict (seed : Seed) (l : Labeling) :
    φ (planted (restrictSeed (lowRows t) seed)) l ↔ φ (planted seed) l := by
  refine test _ _ _ _ (fun y low => tile_Λ_congr fun v close => ?_) fun _ _ => rfl
  have mem : v ∈ lowRows t := show v.height.val ≤ ρ t + 2 by have := y.height_le v; omega
  simp only [plantedIds, plantedPotential, restrictSeed_of_mem mem, and_self]

theorem exists_shear {l : Seed → Labeling} (h : LooksLikeDecoy T l x (ρ t)) : ∃ σ : Shear, ∀ l₀ seed,
    φ l₀ (decoy T (restrictSeed (surroundings x (ρ t)) (σ.apply seed))) ↔ φ l₀ (l seed) :=
  h.imp fun _ same _ seed => (test _ _ _ _ (fun _ _ => rfl) (same seed)).symm

theorem pr_decoy_restrict (ht : t ≤ s) (l₀ : Labeling) :
    ((unif Seed).pr fun d => φ l₀ (decoy T (restrictSeed (surroundings x (ρ t)) d))) =
      (unif Seed).pr fun d => φ l₀ (decoy T d) := by
  obtain ⟨σ, h⟩ := test.exists_shear (looksLikeDecoy_decoy T x (radius_le ht))
  exact (pr_unif_comp σ.law_apply _).symm.trans (Law.pr_congr _ (h l₀))

end IsTest

/-- **Lemma 9.4(i).** Two distant parts of one decoy. -/
theorem likeTwoDecoys_decoy (ht : t ≤ s) (far : 3 * ρ t < x.dist y) :
    LikeTwoDecoys T t (fun _ d => decoy T d) x (fun _ d => decoy T d) y := by
  refine fun φ φ' test test' => Law.ex_congr _ fun seed => ?_
  obtain ⟨σ, h⟩ := test.exists_shear (looksLikeDecoy_decoy T x (radius_le ht))
  obtain ⟨σ', h'⟩ := test'.exists_shear (looksLikeDecoy_decoy T y (radius_le ht))
  simpa only [h, h', test.pr_decoy_restrict ht, test'.pr_decoy_restrict ht, Law.ex_const] using
    pr_sheared_parts (O := ∅) (by simp) (by simp) (surroundings_disjoint far) σ σ'
      (fun _ d => φ (planted seed) (decoy T d)) fun _ d => φ' (planted seed) (decoy T d)

/-- **Lemma 9.4(ii).** A part of a decoy, and a part of λ₀ a little above the bottom. -/
theorem likeTwoDecoys_planted (ht : t ≤ s) (high : 3 * ρ t < y.height.val) (low : y.height.val ≤ R) :
    LikeTwoDecoys T t (fun _ d => decoy T d) x (fun seed _ => planted seed) y := by
  classical
  intro φ φ' test test'
  have := ten_le_ρ t
  have := radius_le ht
  -- At this height λ₀ has the tiles of any version.
  have like : LooksLikeDecoy T planted y (ρ t) :=
    (looksLikeDecoy_version T (x := y) (radius_le ht) (by omega) 0 0).imp fun σ h seed v near =>
      (tile_version_of_low (by have := y.height_le v; omega)).symm.trans (h seed v near)
  obtain ⟨σ, h⟩ := test'.exists_shear like
  have parts := ex_sheared_parts (X := ∅) (by simp) (lowRows_disjoint high) (by simp) σ σ fun seed _ d' =>
    ((unif Seed).pr fun d => φ (planted seed) (decoy T d)) * if φ' (planted seed) (decoy T d') then 1 else 0
  simp only [h, test.planted_restrict, test'.planted_restrict, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq,
    test'.pr_decoy_restrict ht] at parts
  exact (Law.ex_congr _ fun seed => by by_cases passes : φ' (planted seed) (planted seed) <;> simp [passes]).trans parts

/-- **Lemma 9.4(iii).** Two parts of the planted labeling that are far from each other and from the bottom, each in a
version of its own zone. -/
theorem likeTwoDecoys_versions (ht : t ≤ s) (far : 3 * ρ t < x.dist y) (hx : 3 * ρ t < x.height.val)
    (hy : 3 * ρ t < y.height.val) (j j' : Index) (P P' : Word) :
    LikeTwoDecoys T t (fun seed _ => version T seed ⟨x.zone, j, P⟩) x
      (fun seed _ => version T seed ⟨y.zone, j', P'⟩) y := by
  intro φ φ' test test'
  have := ten_le_ρ t
  obtain ⟨σ, h⟩ := test.exists_shear (looksLikeDecoy_version T (radius_le ht) (by omega) j P)
  obtain ⟨σ', h'⟩ := test'.exists_shear (looksLikeDecoy_version T (radius_le ht) (by omega) j' P')
  have parts := pr_sheared_parts (lowRows_disjoint hx) (lowRows_disjoint hy) (surroundings_disjoint far) σ σ'
    (fun seed d => φ (planted seed) (decoy T d)) fun seed d => φ' (planted seed) (decoy T d)
  simp only [h, h', test.planted_restrict, test'.planted_restrict, test.pr_decoy_restrict ht,
    test'.pr_decoy_restrict ht] at parts
  exact (Law.ex_congr _ fun seed => Law.ex_const _ _).trans parts

end Superquadratic
