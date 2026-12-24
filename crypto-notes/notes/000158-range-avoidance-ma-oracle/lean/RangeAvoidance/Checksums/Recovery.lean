import RangeAvoidance.Checksums.Definitions
import Shared.Algebra.Polynomial.Roots

/-!
# Recovering a few changes

When the checksums of two sets are subtracted, the common elements cancel. If few elements are left, they can be read
off from the result (Lemma 9.2).

The paper uses power sums and Prony's method. We use checksums that are decoded by a vote. Read an element as a
polynomial modulo a prime `p`, and for each point `ξ` put it in the bucket named by its value at `ξ`. Two elements share
a bucket for few `ξ`, so an element of a small set is alone in most of its buckets, and these spell it out.
-/

noncomputable section

namespace RangeAvoidance.Checksum

open Complexity Finset Polynomial

variable {n p : ℕ} {X : Type}

/-- The value at `ξ` of the polynomial with the coefficients `x`. -/
def bucket (ξ : ZMod p) (x : Str n) : ZMod p := ∑ i, (if x i = 1 then 1 else 0) * ξ ^ i.val

/-- What an element adds to a bucket: a 1, to say that it is there, and its bits. -/
def mark (x : Str n) (j : Option (Fin n)) : ZMod 3 := if j.elim 1 x = 1 then 1 else 0

/-- A cell of a checksum: a point, a bucket for this point, and a place in the bucket. -/
abbrev Cell (n p : ℕ) : Type := (ZMod p × ZMod p) × Option (Fin n)

/-- The checksum of a single element. That of a set is the sum over its elements. -/
def syndrome (x : Str n) (c : Cell n p) : ZMod 3 := if bucket c.1.1 x = c.1.2 then mark x c.2 else 0

variable [NeZero p]

/-- The elements that most of their buckets spell out. Elements are written as strings by `pack`. -/
def recover [DecidableEq X] (pack : X → Str n) (unpack : Str n → X) (σ : Cell n p → ZMod 3) : Finset X :=
  (univ.image fun b : ZMod p × ZMod p => unpack fun i => if σ (b, some i) = 1 then 1 else 0).filter fun x =>
    p < 2 * #{ξ : ZMod p | ∀ j, σ ((ξ, bucket ξ (pack x)), j) = mark (pack x) j}

theorem card_same_bucket (prime : p.Prime) {x y : Str n} (ne : x ≠ y) : #{ξ : ZMod p | bucket ξ x = bucket ξ y} ≤ n := by
  have := Fact.mk prime
  let P (x : Str n) : Polynomial (ZMod p) := ofFn n fun i => if x i = 1 then 1 else 0
  have degree (x) : (P x).natDegree ≤ n := natDegree_le_of_degree_le (ofFn_degree_lt _).le
  have value (x ξ) : (P x).eval ξ = bucket ξ x := by simp only [P, bucket, ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial]
  have differ : P x ≠ P y := fun eq => ne <| funext fun i => by
    have := congrFun (injective_ofFn n eq) i
    rcases F2.eq_zero_or_one (x i) with hx | hx <;> rcases F2.eq_zero_or_one (y i) with hy | hy <;>
      simp [hx, hy] at this ⊢
  simpa only [value] using card_filter_eval_eq_eval_le differ (degree x) (degree y) univ

/-- From the difference of the checksums of two small sets, one recovers the difference of the sets. -/
theorem recover_sub [DecidableEq X] {pack : X → Str n} {unpack : Str n → X} (back : ∀ x, unpack (pack x) = x)
    (prime : p.Prime) {A B : Finset X} (small : 2 * (#(A ∪ B) * n) < p) :
    recover pack unpack (fun c : Cell n p => ∑ y ∈ A, syndrome (pack y) c - ∑ y ∈ B, syndrome (pack y) c) = A \ B := by
  ext x
  let shared : Finset (ZMod p) := ((A ∪ B).erase x).biUnion fun y => {ξ | bucket ξ (pack y) = bucket ξ (pack x)}
  have few : 2 * #shared < p := lt_of_le_of_lt (Nat.mul_le_mul_left 2 <|
    (card_biUnion_le_card_mul _ _ n fun y hy => card_same_bucket prime
      ((Function.LeftInverse.injective back).ne (ne_of_mem_erase hy))).trans (Nat.mul_le_mul_right n card_erase_le)) small
  have many : p < 2 * #sharedᶜ := by rw [card_compl, ZMod.card]; omega
  have alone {ξ : ZMod p} (hξ : ξ ∉ shared) {T : Finset X} (sub : T ⊆ A ∪ B) (j : Option (Fin n)) :
      ∑ y ∈ T, syndrome (pack y) ((ξ, bucket ξ (pack x)), j) = if x ∈ T then mark (pack x) j else 0 := by
    rw [← sum_ite_eq' T x fun y => mark (pack y) j]
    refine sum_congr rfl fun y hy => if_congr ⟨fun same => ?_, fun eq => eq ▸ rfl⟩ rfl rfl
    by_contra ne
    exact hξ (mem_biUnion.2 ⟨y, mem_erase.2 ⟨ne, sub hy⟩, mem_filter.2 ⟨mem_univ _, same⟩⟩)
  rw [recover, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨-, votes⟩
    obtain ⟨ξ, vote, hξ⟩ := exists_mem_notMem_of_card_lt_card (Nat.lt_of_mul_lt_mul_left (few.trans votes))
    have present := (mem_filter.1 vote).2 none
    rw [alone hξ subset_union_left, alone hξ subset_union_right, show mark (pack x) none = 1 from rfl] at present
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp only [hA, hB, ite_true, ite_false] at present <;>
      first | exact ⟨hA, hB⟩ | exact absurd present (by decide)
  · rintro ⟨hA, hB⟩
    obtain ⟨ξ, hξ⟩ : sharedᶜ.Nonempty := card_pos.1 (by omega)
    refine ⟨mem_image.2 ⟨(ξ, bucket ξ (pack x)), mem_univ _, (congrArg unpack (funext fun i => ?_)).trans (back x)⟩,
      many.trans_le (Nat.mul_le_mul_left 2 (card_le_card fun ξ hξ => mem_filter.2 ⟨mem_univ _, fun j => ?_⟩))⟩ <;>
      rw [alone (mem_compl.1 hξ) subset_union_left, alone (mem_compl.1 hξ) subset_union_right, ite_eq_left hA, ite_eq_right hB, sub_zero]
    rw [mark, Option.elim_some]
    generalize pack x i = b
    revert b
    decide

/-! ## The changes between two tables -/

variable {h : ℕ} {V : Type} [DecidableEq V]

/-- The checksum of the entries of the table `w` at the positions `T`. Each entry is written together with its position. -/
def checksum (pack : Str h × V → Str n) (w : Str h → V) (T : Finset (Str h)) (c : Cell n p) : ZMod 3 :=
  ∑ a ∈ T, syndrome (pack (a, w a)) c

/-- Recover the entries that have gone and those that have come, and match them by position. -/
def changes (pack : Str h × V → Str n) (unpack : Str n → Str h × V) (σ σ' : Cell n p → ZMod 3) : Finset (Change h V) :=
  (((recover pack unpack fun c => σ c - σ' c) ×ˢ (recover pack unpack fun c => σ' c - σ c)).filter
    fun x => x.1.1 = x.2.1).image fun x => (x.1.1, x.1.2, x.2.2)

/-- **Lemma 9.2.** If two tables differ at few positions of `T`, their checksums over `T` reveal these changes. -/
theorem changes_checksum {pack : Str h × V → Str n} {unpack : Str n → Str h × V} (back : ∀ x, unpack (pack x) = x)
    (prime : p.Prime) {w w' : Str h → V} {T : Finset (Str h)} (small : 4 * (#(T ∩ differences w w') * n) < p) :
    changes (p := p) pack unpack (checksum pack w T) (checksum pack w' T) =
      (T ∩ differences w w').image fun a => (a, w a, w' a) := by
  have gone (u u' : Str h → V) (same : ∀ a, a ∈ differences w w' ↔ u a ≠ u' a) :
      (recover pack unpack fun c : Cell n p => checksum pack u T c - checksum pack u' T c) =
        (T ∩ differences w w').image fun a => (a, u a) := by
    have cancel (c : Cell n p) : checksum pack u T c - checksum pack u' T c =
        ∑ y ∈ (T ∩ differences w w').image fun a => (a, u a), syndrome (pack y) c -
          ∑ y ∈ (T ∩ differences w w').image fun a => (a, u' a), syndrome (pack y) c := by
      rw [sum_image fun _ _ _ _ eq => (Prod.mk.inj eq).1, sum_image fun _ _ _ _ eq => (Prod.mk.inj eq).1, checksum, checksum,
        ← sum_sub_distrib, ← sum_sub_distrib]
      refine (sum_subset inter_subset_left fun a ha out => ?_).symm
      rw [of_not_not fun ne => out (mem_inter.2 ⟨ha, (same a).2 ne⟩), sub_self]
    rw [funext cancel, recover_sub back prime, Finset.sdiff_eq_self_iff_disjoint, disjoint_left]
    · rintro _ mem mem'
      obtain ⟨a, ha, rfl⟩ := mem_image.1 mem
      obtain ⟨b, -, eq⟩ := mem_image.1 mem'
      obtain ⟨rfl, eq⟩ := Prod.mk.inj eq
      exact (same b).1 (mem_inter.1 ha).2 eq.symm
    · refine lt_of_le_of_lt ?_ small
      have := Nat.mul_le_mul_right n ((card_union_le _ _).trans (Nat.add_le_add
        (card_image_le (s := T ∩ differences w w') (f := fun a => (a, u a)))
        (card_image_le (s := T ∩ differences w w') (f := fun a => (a, u' a)))))
      rw [Nat.add_mul] at this
      omega
  rw [changes, gone w w' (by simp [differences]), gone w' w (by simp [differences, eq_comm])]
  ext t
  simp only [mem_image, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨⟨⟨a, ha, rfl⟩, b, -, rfl⟩, same⟩, rfl⟩
    obtain rfl : a = b := same
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨((a, w a), a, w' a), ⟨⟨⟨a, ha, rfl⟩, a, ha, rfl⟩, rfl⟩, rfl⟩

end RangeAvoidance.Checksum
