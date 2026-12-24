import LowDegreeSharing.Tightness.IndexPolynomials

/-!
# Short schemes when all the coalitions in question have about the same size

Cut the parties into `d + 1` parts. A coalition is an index into a database, with one coordinate for each part. If the
number of its members in each part is known, then a short linear scheme can release a bit exactly when a coordinate has a
given value, or exactly when it does not. With these, the index polynomials give a scheme of about `2 ^ (n / (d + 1))` bits.

The reduction from nearly equal sizes to known ones follows Liu and Vaikuntanathan: count members in many small blocks,
and deal by brute force with the few blocks in which the counts differ.
-/

namespace LowDegreeSharing

open Finset

variable {ι : Type} {d size : ℕ} {Yes No : Set (Finset ι)}

/-- Suppose that each coalition has an index that tells to which family it belongs, and that each statement "coordinate
`h` is `j`" and its negation have short linear schemes. Then three such schemes for each `h` and `j` are enough. -/
theorem Separable.of_index {T : Type} [Fintype T] [DecidableEq T] (hd : d = 1 ∨ d = 2)
    (index : Finset ι → Fin (d + 1) → T) (distinct : ∀ A ∈ Yes, ∀ B ∈ No, index A ≠ index B)
    (test : ∀ h j (c : Bool), Separable 1 {A ∈ Yes ∪ No | decide (j = index A h) = c}
      {B ∈ Yes ∪ No | decide (j = index B h) ≠ c} size) :
    Separable d Yes No ((d + 1) * Fintype.card T * 3 * size) := by
  classical
  have one : 1 ≤ d := by omega
  obtain ⟨q⟩ := IndexPolynomials.nonempty hd fun i => if i ∈ index '' Yes then 1 else 0
  -- A coalition gets all the variables, shifted by the secret at its index, and a sum of the polynomials at its index.
  let E : Encoding ((Fin (d + 1) × T) × Option Bool) d :=
    { Var := Fin (d + 1) × T ⊕ Fin (d + 1)
      wire := fun
        | (p, some c), s, r => r (.inl p) + if c then s else 0
        | (p, none), _, r => q.poly p.1 p.2 (r ∘ .inl) + summand 0 0 (r ∘ .inr) p.1
      degree := fun
        | (p, some true) => ((hasDegreeLE_apply _).add (hasDegreeLE_apply none)).mono one
        | (p, some false) => ((hasDegreeLE_apply _).add (.const 0)).mono one
        | (p, none) => .add ((q.degree p.1 p.2).comp_affine fun _ => hasDegreeLE_apply _)
            ((summand_degree 0 (.const 0) (fun h => some (Sum.inr h)) p.1).mono one) }
  refine (compose E (fun w => test w.1.1 w.1.2 (w.2.getD true)) one (fun A hA s r s' r' same => ?_)
    fun B hB s s' => ?_).weaken (one_mul d).le (by simp)
  · have shifted : shift (index A) s (r ∘ .inl) = shift (index A) s' (r' ∘ .inl) := funext fun p => by
      simpa [E, shift] using same (p, some (decide (p.2 = index A p.1))) ⟨.inl hA, rfl⟩
    have sums := sum_congr (s₁ := univ) rfl fun h _ => same ((h, index A h), none) ⟨.inl hA, by simp⟩
    simp only [E, sum_add_distrib, sum_summand, add_zero] at sums
    have identity := q.sum_shift (index A) s (r ∘ .inl)
    rw [shifted, q.sum_shift, sums, ite_eq_left ⟨A, hA, rfl⟩] at identity
    simpa using identity.symm
  · let adjust (b) (h) := q.poly h (index B h) b - q.poly h (index B h) (shift (index B) (s - s') b)
    have balanced (b) : ∑ h, adjust b h = 0 - 0 := by
      rw [sum_sub_distrib, q.sum_shift, ite_eq_right fun ⟨A, hA, same⟩ => distinct A hA B hB same]
      simp
    refine ⟨_, shift_masks_injective (index B) (s - s') adjust, fun r ⟨⟨h, j⟩, kind⟩ visible => ?_⟩
    have visible : decide (j = index B h) = kind.getD true := by_contra fun wrong => visible ⟨.inr hB, wrong⟩
    cases kind with
    | some c =>
      obtain rfl : decide (j = index B h) = c := visible
      simpa [E, shift] using congrFun (shift_shift (index B) s s' (r ∘ .inl)) (h, j)
    | none =>
      obtain rfl : j = index B h := of_decide_eq_true visible
      simp only [E, Sum.elim_comp_inl, Sum.elim_comp_inr, summand_add 0 _ _ (balanced _)]
      simp only [adjust]
      ring

variable [Fintype ι] [DecidableEq ι]

/-- **Known sizes.** Among coalitions with the same number of members in each part, having exactly the members `X` there
means having all of `X`, and the negation means having some other member. Both have short linear schemes. -/
theorem Separable.of_same_sizes {p : ℕ} (hd : d = 1 ∨ d = 2) (part : Fin (d + 1) → Finset ι) (small : ∀ h, #(part h) ≤ p)
    (sizes : ∀ A ∈ Yes, ∀ B ∈ No, ∀ h, #(A ∩ part h) = #(B ∩ part h))
    (distinct : ∀ A ∈ Yes, ∀ B ∈ No, ∃ h, A ∩ part h ≠ B ∩ part h) :
    Separable d Yes No (9 * 2 ^ p * (Fintype.card ι + 1)) := by
  refine of_nonempty (by omega) (Nat.mul_pos (by positivity) (Nat.succ_pos _)) fun A₀ hA₀ B₀ hB₀ => ?_
  have common (h) : ∀ A ∈ Yes ∪ No, #(A ∩ part h) = #(B₀ ∩ part h)
    | A, .inl hA => sizes A hA B₀ hB₀ h
    | B, .inr hB => (sizes A₀ hA₀ B hB h).symm.trans (sizes A₀ hA₀ B₀ hB₀ h)
  have code (h) : (part h).powerset ↪ Fin (2 ^ p) := Nonempty.some <| Function.Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_coe, card_powerset, Fintype.card_fin]
    exact Nat.pow_le_pow_right two_pos (small h)
  obtain ⟨index, same⟩ : ∃ index : Finset ι → Fin (d + 1) → Fin (2 ^ p),
      ∀ A B h, index A h = index B h ↔ A ∩ part h = B ∩ part h :=
    ⟨fun A h => code h ⟨A ∩ part h, mem_powerset.2 inter_subset_right⟩, by simp⟩
  refine (of_index (size := Fintype.card ι + 1) hd index (fun A hA B hB => ?_) fun h j c => ?_).weaken le_rfl ?_
  · simpa only [Function.ne_iff, Ne, same] using distinct A hA B hB
  · refine of_nonempty le_rfl (Nat.succ_pos _) fun A₁ hA₁ B₁ hB₁ => ?_
    obtain ⟨X, hX, rfl⟩ : ∃ X ∈ Yes ∪ No, j = index X h := by
      cases c
      exacts [⟨B₁, hB₁.1, by simpa using hB₁.2⟩, ⟨A₁, hA₁.1, by simpa using hA₁.2⟩]
    have equal {A B} (hA : A ∈ Yes ∪ No) (hB : B ∈ Yes ∪ No) : index A h = index B h ↔ A ∩ part h ⊆ B :=
      (same A B h).trans ⟨fun eq => eq ▸ inter_subset_left, fun sub =>
        eq_of_subset_of_card_le (subset_inter sub inter_subset_right) (by rw [common h A hA, common h B hB])⟩
    cases c
    · refine (anyOf (part h \ X)).mono (fun A ⟨hA, test⟩ => ?_) fun A ⟨hA, test⟩ => ?_ <;>
      · have := equal hA hX
        simp only [Set.mem_ofPred_eq, subset_iff, mem_inter, mem_sdiff] at this ⊢
        grind
    · exact (allOf (X ∩ part h)).mono (fun A ⟨hA, test⟩ => (equal hX hA).1 (of_decide_eq_true test))
        fun B ⟨hB, test⟩ sub => test (decide_eq_true ((equal hX hB).2 sub))
  · rw [Fintype.card_fin, mul_right_comm (d + 1)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

section Blocks

variable {b w k : ℕ} (block : ι → Fin (d + 1) × Fin b)

/-- The number of members that a coalition has in each block. -/
def profile (A : Finset ι) (β : Fin (d + 1) × Fin b) : ℕ := #{i ∈ A | block i = β}

/-- The parties in the given blocks. -/
def partiesOf (J : Finset (Fin (d + 1) × Fin b)) : Finset ι := {i | block i ∈ J}

theorem card_inter_partiesOf (A : Finset ι) (J) : #(A ∩ partiesOf block J) = ∑ β ∈ J, profile block A β := by
  simp only [profile, sum_card_fiberwise_eq_card_filter, partiesOf, inter_filter, inter_univ]

/-- If `B` has at most `k` more members than `A`, then either it has fewer in some block, or the profiles differ in at most
`k` blocks. -/
theorem exists_few_blocks {A B : Finset ι} (hk : 1 ≤ k) (close : #B ≤ #A + k) :
    ∃ J, #J ≤ k ∧ ((∀ β ∈ J, profile block A β ≤ profile block B β) → ∀ β ∉ J, profile block A β = profile block B β) := by
  by_cases! below : ∀ β, profile block A β ≤ profile block B β
  · refine ⟨({β | profile block A β ≠ profile block B β} : Finset _), ?_, by simp⟩
    have total (A : Finset ι) : ∑ β, profile block A β = #A := by simp [← card_inter_partiesOf, partiesOf]
    have : #A + #{β | profile block A β ≠ profile block B β} ≤ #B := by
      rw [← total A, ← total B, card_filter, ← sum_add_distrib]
      exact sum_le_sum fun β _ => by have := below β; split_ifs <;> omega
    omega
  · obtain ⟨β, fewer⟩ := below
    exact ⟨{β}, hk, fun h => absurd (h β (mem_singleton_self β)) fewer.not_ge⟩

/-- **Known profiles.** Try all the ways in which an authorized coalition can meet the few blocks that matter. An
unauthorized coalition either lacks one of those members, or has the same sizes as the authorized one elsewhere. -/
theorem Separable.of_same_profiles (hd : d = 1 ∨ d = 2) (hk : 1 ≤ k) (small : ∀ β, profile block univ β ≤ w) {c c'}
    (yes : ∀ A ∈ Yes, profile block A = c) (no : ∀ B ∈ No, profile block B = c')
    (close : ∀ A ∈ Yes, ∀ B ∈ No, ¬A ⊆ B ∧ #B ≤ #A + k) :
    Separable d Yes No (2 ^ (k * w) * (2 * (9 * 2 ^ (b * w) * (Fintype.card ι + 1)))) := by
  refine of_nonempty (by omega) (by generalize Fintype.card ι = n; positivity) fun A₀ hA₀ B₀ hB₀ => ?_
  obtain ⟨J, few, elsewhere⟩ := exists_few_blocks block hk (close A₀ hA₀ B₀ hB₀).2
  rw [yes A₀ hA₀, no B₀ hB₀] at elsewhere
  have parties {J m} (h : #J ≤ m) : #(partiesOf block J) ≤ m * w := by
    rw [← univ_inter (partiesOf block J), card_inter_partiesOf]
    exact (sum_le_card_nsmul _ _ _ fun β _ => small β).trans (Nat.mul_le_mul_right w h)
  refine (any (J := (partiesOf block J).powerset) (fun X => {A ∈ Yes | A ∩ partiesOf block J = X})
    (fun A hA => ⟨⟨_, mem_powerset.2 inter_subset_right⟩, hA, rfl⟩) fun ⟨X, _⟩ => ?_).weaken le_rfl
    (Nat.mul_le_mul_right _ (by
      rw [Nat.card_eq_finsetCard, card_powerset]; exact Nat.pow_le_pow_right two_pos (parties few)))
  refine (all (size := 9 * 2 ^ (b * w) * (Fintype.card ι + 1)) (fun has : Bool => {B ∈ No | decide (X ⊆ B) = has})
    (fun B hB => ⟨_, hB, rfl⟩) fun has => ?_).weaken le_rfl (by simp)
  cases has
  · exact ((allOf X).mono (fun A hA => hA.2.ge.trans inter_subset_left) fun B hB => of_decide_eq_false hB.2).weaken
      (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
  refine of_same_sizes hd (fun h => partiesOf block (({h} ×ˢ univ) \ J))
    (fun h => parties ((card_le_card sdiff_subset).trans (by simp))) ?_ ?_
  all_goals
    rintro A ⟨hA, rfl : _ = X⟩ B ⟨hB, has⟩
    have has (i) (hi : i ∈ A) (hJ : block i ∈ J) : i ∈ B := of_decide_eq_true has (by simp [partiesOf, hi, hJ])
  · rw [← yes A hA, ← no B hB] at elsewhere
    intro h
    rw [card_inter_partiesOf, card_inter_partiesOf]
    refine sum_congr rfl fun β hβ => elsewhere (fun β hβ => card_le_card fun i hi => ?_) β (mem_sdiff.1 hβ).2
    obtain ⟨inA, rfl⟩ := mem_filter.1 hi
    exact mem_filter.2 ⟨has i inA hβ, rfl⟩
  · obtain ⟨i, inA, notB⟩ := not_subset.1 (close A hA B hB).1
    refine ⟨(block i).1, fun same => notB (mem_inter.1 (same.le (mem_inter.2 ⟨inA, mem_filter.2 ⟨mem_univ i, ?_⟩⟩))).1⟩
    exact mem_sdiff.2 ⟨mem_product.2 ⟨mem_singleton_self _, mem_univ _⟩, mt (has i inA) notB⟩

end Blocks

/-- **Nearly equal sizes.** Cut each of the `d + 1` parts into `b` blocks of `w` parties, and try all pairs of profiles. -/
theorem Separable.of_close_sizes {b w k : ℕ} (hd : d = 1 ∨ d = 2) (hk : 1 ≤ k) (room : Fintype.card ι ≤ (d + 1) * b * w)
    (close : ∀ A ∈ Yes, ∀ B ∈ No, ¬A ⊆ B ∧ #B ≤ #A + k) :
    Separable d Yes No (2 ^ (b * w) * 2 ^ (k * w) * (w + 1) ^ (2 * ((d + 1) * b)) * (18 * (Fintype.card ι + 1))) := by
  obtain ⟨seat⟩ : Nonempty (ι ↪ (Fin (d + 1) × Fin b) × Fin w) := Function.Embedding.nonempty_of_card_le (by simpa)
  let block (i : ι) := (seat i).1
  have small (A β) : profile block A β ≤ w :=
    (card_le_card_of_injOn (t := univ) (fun i => (seat i).2) (fun _ _ => mem_univ _) fun i hi j hj same =>
      seat.injective (Prod.ext ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm) same)).trans (by simp)
  let having (F : Set (Finset ι)) (c : Fin (d + 1) × Fin b → Fin (w + 1)) := {A ∈ F | profile block A = fun β => (c β).1}
  have cover (F) : ∀ A ∈ F, ∃ c, A ∈ having F c := fun A hA => ⟨fun β => ⟨_, Nat.lt_succ_of_le (small A β)⟩, hA, rfl⟩
  refine (any (having Yes) (cover _) fun c => all (having No) (cover _) fun c' =>
    of_same_profiles block hd hk (small univ) (fun _ h => h.2) (fun _ h => h.2)
      fun A hA B hB => close A hA.1 B hB.1).weaken le_rfl (le_of_eq ?_)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  ring

end LowDegreeSharing
