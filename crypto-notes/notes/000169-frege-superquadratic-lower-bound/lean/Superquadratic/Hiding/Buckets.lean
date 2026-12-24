import Shared.Probability.Basic
import Superquadratic.Parameters
import Superquadratic.Hiding.Assignment
/-!
# How one more labeling changes the assignment

A variable sees only the tiles that its own bucket receives.
-/
namespace Superquadratic
variable [Parameters] {T : Tables} {D D' : Finset Labeling} {l l' : Labeling} {B : Bucket} {v : Variable}

/-- The labeling sends a tile to the bucket. -/
def SendsTo (l : Labeling) (B : Bucket) : Prop := address B.stage (tile l B.site) = B.address

/-- Addresses no longer change after the last hash table. -/
theorem sendsTo_min_stage : SendsTo l ⟨B.site, min B.stage (14 * μ), B.address⟩ ↔ SendsTo l B := by
  obtain le | ge := le_total B.stage (14 * μ)
  · rw [min_eq_left le]
  · simp only [SendsTo, min_eq_right ge, address_last _ ge, address_last _ le_rfl]

/-- Bit k of an address is bit k of some identifier, so the addresses of a random decoy are uniform. -/
theorem pr_decoy_sendsTo (T : Tables) (B : Bucket) : ((unif Seed).pr fun d => SendsTo (decoy T d) B) = 1 / (N : ℝ) := by
  let addressOf : Seed →+ Address := .mk' (fun d => address B.stage (tile (decoy T d) B.site)) fun _ _ => rfl
  have onto : Function.Surjective addressOf := fun a =>
    ⟨(fun _ k => if h : k.val < 7 * μ then a ⟨k, h⟩ else 0, 0), funext fun k => dite_eq_left k.isLt⟩
  rw [← card_address]
  exact pr_eq_of_unif (law_of_surjective addressOf onto) B.address

theorem SendsTo.received_insert (h : SendsTo l B) :
    received (insert l D) B = insert (tile l B.site) (received D B) := by
  rw [received, Finset.image_insert, Finset.filter_insert]
  exact ite_eq_left h

theorem received_insert_of_not_sendsTo (h : ¬SendsTo l B) : received (insert l D) B = received D B := by
  rw [received, Finset.image_insert, Finset.filter_insert]
  exact ite_eq_right h

theorem SendsTo.mem_received (h : SendsTo l B) (hl : l ∈ D) : tile l B.site ∈ received D B :=
  Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hl, h⟩

theorem assignment_eq_of_listing_eq (h : ∀ B, v.bucket = some B → listing (received D B) = listing (received D' B)) :
    assignment T D v = assignment T D' v := by
  cases v with
  | table => rfl
  | occupied B | tile B => simp only [assignment, h B rfl]

/-- A labeling that misses the bucket of a variable does not change it. -/
theorem assignment_insert_of_miss (h : ∀ B, v.bucket = some B → ¬SendsTo l B) (D : Finset Labeling) :
    assignment T (insert l D) v = assignment T D v :=
  assignment_eq_of_listing_eq fun B hB => by rw [received_insert_of_not_sendsTo (h B hB)]

/-- The effect of a labeling on a variable depends only on its tile at the variable's site. -/
theorem assignment_insert_of_tile_eq {x : Site} (hv : v.BelongsTo x) (h : tile l x = tile l' x) :
    assignment T (insert l D) v = assignment T (insert l' D) v := by
  obtain ⟨B, hB, rfl⟩ := hv
  refine assignment_eq_of_listing_eq fun B' hB' => ?_
  obtain rfl : B = B' := Option.some.inj (hB.symm.trans hB')
  simp only [received, Finset.image_insert, h]

/-- To change a variable, a labeling must send a new tile to its bucket, and the bucket must not be overfull already. -/
theorem new_tile_of_assignment_ne (hB : v.bucket = some B) (h : assignment T (insert l D) v ≠ assignment T D v) :
    SendsTo l B ∧ tile l B.site ∉ received D B ∧ (received (insert l D) B).card ≤ 21 * μ + 2 := by
  have differ : listing (received (insert l D) B) ≠ listing (received D B) := fun same =>
    h (assignment_eq_of_listing_eq fun B' hB' => Option.some.inj (hB.symm.trans hB') ▸ same)
  have sends : SendsTo l B := by_contra fun miss => differ (by rw [received_insert_of_not_sendsTo miss])
  rw [sends.received_insert] at differ ⊢
  refine ⟨sends, fun old => differ (by rw [Finset.insert_eq_of_mem old]), by_contra fun overfull => differ ?_⟩
  have := Finset.card_insert_le (tile l B.site) (received D B)
  rw [listing, listing, ite_eq_right (by omega), ite_eq_right (by omega)]

end Superquadratic
