import MappingClasses.Graphs.Dials

/-!
# Maps that commute with a permutation

Let a permutation of a finite set permute the *blocks* of a partition. We prove the two facts behind the tests in Step 1
of Proposition 7.8.

* For pseudo-Anosov pieces: the times at which a point visits a block form a residue class (`exists_modulus`).
* For periodic pieces: suppose that the points of a block have equal periods. If two invariant sets meet each block
  equally often, then a bijection between them keeps the blocks and commutes with the permutation (`exists_bijOn`). It
  is chosen on one orbit at a time.
-/

noncomputable section

namespace MappingClasses

open Equiv Finset

variable {X : Type*} {π : Perm X} {r : X → X → Prop} {s : Set X} {a b x : X}

/-- A finite set can shrink only as often as it has members. -/
theorem iterate_stops (f : Finset X → Finset X) {s : Finset X} {n : ℕ} (le : s.card ≤ n)
    (shrinks : ∀ k, f (f^[k] s) ⊆ f^[k] s) : f (f^[n] s) = f^[n] s := by
  induction n generalizing s with
  | zero => exact eq_of_subset_of_card_le (shrinks 0) (le.trans (Nat.zero_le _))
  | succ n ih =>
    obtain small | large := le_or_gt (f s).card n
    · exact ih small fun k => shrinks (k + 1)
    · have fixed : f s = s := eq_of_subset_of_card_le (shrinks 0) (le.trans large)
      rwa [Function.iterate_fixed fixed]

namespace Blocks

/-- The union of the orbits of the points of `s`. -/
def orbits (π : Perm X) (s : Set X) : Set X := {x | ∃ n : ℕ, ∃ z ∈ s, (π ^ n) z = x}

theorem mem_orbits [Finite X] : x ∈ orbits π s ↔ ∃ z ∈ s, π.SameCycle z x :=
  ⟨fun ⟨n, z, hz, eq⟩ => ⟨z, hz, n, eq⟩, fun ⟨z, hz, same⟩ => same.exists_nat_pow_eq.imp fun _ eq => ⟨z, hz, eq⟩⟩

theorem apply_mem_orbits [Finite X] : π x ∈ orbits π s ↔ x ∈ orbits π s := by
  simp only [mem_orbits, Perm.sameCycle_apply_right]

/-- A map of `s` that commutes with the returns to `s` can be carried around the orbits. -/
theorem exists_carried (π : Perm X) (s : Set X) (ω : X → X)
    (returns : ∀ n : ℕ, ∀ z ∈ s, (π ^ n) z ∈ s → ω ((π ^ n) z) = (π ^ n) (ω z)) :
    ∃ θ : X → X, (∀ n : ℕ, ∀ z ∈ s, θ ((π ^ n) z) = (π ^ n) (ω z)) ∧ ∀ x ∈ orbits π s, θ (π x) = π (θ x) := by
  have agree (m n : ℕ) {z w} (hz : z ∈ s) (hw : w ∈ s) (eq : (π ^ m) z = (π ^ n) w) :
      (π ^ m) (ω z) = (π ^ n) (ω w) := by
    wlog le : m ≤ n generalizing m n z w
    · exact (this n m hw hz eq.symm (by omega)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [pow_add, Perm.mul_apply] at eq ⊢
    obtain rfl := (π ^ m).injective eq
    rw [returns k w hw hz]
  have value (x : X) : ∃ y, ∀ n : ℕ, ∀ z ∈ s, (π ^ n) z = x → y = (π ^ n) (ω z) := by
    by_cases mem : x ∈ orbits π s
    · obtain ⟨m, w, hw, rfl⟩ := mem
      exact ⟨_, fun n z hz eq => agree m n hw hz eq.symm⟩
    · exact ⟨x, fun n z hz eq => (mem ⟨n, z, hz, eq⟩).elim⟩
  choose θ spec using value
  refine ⟨θ, fun n z hz => spec _ n z hz rfl, fun x ⟨n, z, hz, eq⟩ => ?_⟩
  rw [spec x n z hz eq, spec (π x) (n + 1) z hz (by rw [pow_succ', Perm.mul_apply, eq]), pow_succ', Perm.mul_apply]

end Blocks

/-- `r` is an equivalence relation whose classes are permuted by `π`. -/
structure Blocks (π : Perm X) (r : X → X → Prop) : Prop extends Equivalence r where
  apply : ∀ {a b}, r a b → r (π a) (π b)

namespace Blocks

theorem eq (π : Perm X) : Blocks π Eq := ⟨eq_equivalence, congrArg π⟩

theorem pow (h : Blocks π r) (n : ℕ) : Blocks (π ^ n) r := by
  refine ⟨h.toEquivalence, fun related => ?_⟩
  induction n with
  | zero => exact related
  | succ n ih => rw [pow_succ']; exact h.apply ih

variable [Finite X]

/-- The times at which a point visits a block form a residue class. -/
theorem exists_modulus (h : Blocks π r) {t₀ : ℕ} (visit : r b ((π ^ t₀) a)) :
    ∃ n, ∀ t, r b ((π ^ t) a) ↔ t ≡ t₀ [MOD n] := by
  let S : Setoid X := ⟨r, h.toEquivalence⟩
  let f : Quotient S → Quotient S := Quotient.map π fun _ _ => h.apply
  have induced : Function.Semiconj (Quotient.mk S) π f := fun _ => rfl
  refine ⟨Function.minimalPeriod f (.mk S a), fun t => ?_⟩
  rw [← iterate_eq_iterate_iff_modEq (induced.mapsTo_periodicPts (π.injective.mem_periodicPts a)),
    ← induced.iterate_right, ← induced.iterate_right, Quotient.eq]
  exact ⟨fun k => h.trans (h.symm k) visit, fun k => h.trans visit (h.symm k)⟩

/-- Two invariant sets that meet each block in equally many points can be matched, and the matching can be prescribed on
one point. Related points are to have the same period. -/
theorem exists_bijOn [DecidableRel r] (h : Blocks π r)
    (periods : ∀ {a b} (n : ℕ), r a b → (π ^ n) a = a → (π ^ n) b = b)
    {A B : Finset X} (hA : ∀ x ∈ A, π x ∈ A) (hB : ∀ x ∈ B, π x ∈ B)
    (count : ∀ z, #(A.filter (r z)) = #(B.filter (r z))) (ha : a ∈ A) (hb : b ∈ B) (related : r a b) :
    ∃ ω : X → X, Set.BijOn ω A B ∧ (∀ x ∈ A, ω (π x) = π (ω x) ∧ r x (ω x)) ∧ ω a = b := by
  classical
  induction size : A.card using Nat.strong_induction_on generalizing A B a b with | _ n ih
  -- Match the orbit of `a` with that of `b`.
  have carry {a b} (related : r a b) := exists_carried π {a} (fun _ => b) fun n z hz fixed =>
    (periods n related (by simp_all)).symm
  obtain ⟨θ, there, commutes⟩ := carry related
  obtain ⟨θ', back, -⟩ := carry (h.symm related)
  have inside {A : Finset X} {a} (hA : ∀ x ∈ A, π x ∈ A) (ha : a ∈ A) : ∀ x ∈ orbits π {a}, x ∈ A := by
    rintro _ ⟨n, _, rfl, rfl⟩
    exact Set.MapsTo.perm_pow (f := π) (s := A) (hA ·) n ha
  have bij : Set.BijOn θ (orbits π {a}) (orbits π {b}) := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro _ ⟨n, _, rfl, rfl⟩
    · exact ⟨n, _, rfl, (there n _ rfl).symm⟩
    · rintro _ ⟨m, _, rfl, rfl⟩ eq
      simpa only [there _ _ rfl, back _ _ rfl] using congrArg θ' eq
    · exact ⟨_, ⟨n, _, rfl, rfl⟩, there n _ rfl⟩
  have keeps : ∀ x ∈ orbits π {a}, r x (θ x) := by
    rintro _ ⟨n, _, rfl, rfl⟩
    exact there n _ rfl ▸ (h.pow n).apply related
  -- What is left of the two sets still meets each block equally often.
  have rest (z) : #((A.filter (· ∉ orbits π {a})).filter (r z)) = #((B.filter (· ∉ orbits π {b})).filter (r z)) := by
    have same : #((A.filter (r z)).filter (· ∈ orbits π {a})) = #((B.filter (r z)).filter (· ∈ orbits π {b})) := by
      refine card_nbij θ (fun x hx => ?_) (bij.injOn.mono fun x hx => (mem_filter.1 hx).2) fun y hy => ?_
      · simp only [mem_coe, mem_filter] at hx ⊢
        exact ⟨⟨inside hB hb _ (bij.mapsTo hx.2), h.trans hx.1.2 (keeps x hx.2)⟩, bij.mapsTo hx.2⟩
      · simp only [Set.mem_image, mem_coe, mem_filter] at hy ⊢
        obtain ⟨x, hx, rfl⟩ := bij.surjOn hy.2
        exact ⟨x, ⟨⟨inside hA ha x hx, h.trans hy.1.2 (h.symm (keeps x hx))⟩, hx⟩, rfl⟩
    have := card_filter_add_card_filter_not (s := A.filter (r z)) (· ∈ orbits π {a})
    have := card_filter_add_card_filter_not (s := B.filter (r z)) (· ∈ orbits π {b})
    have := count z
    rw [filter_comm (· ∉ orbits π {a}) (r z), filter_comm (· ∉ orbits π {b}) (r z)]
    omega
  -- So it can be matched, by induction.
  obtain ⟨ω, bij', good⟩ : ∃ ω : X → X, Set.BijOn ω (A.filter (· ∉ orbits π {a})) (B.filter (· ∉ orbits π {b})) ∧
      ∀ x ∈ A.filter (· ∉ orbits π {a}), ω (π x) = π (ω x) ∧ r x (ω x) := by
    have partner {A B : Finset X} {x} (eq : #(A.filter (r x)) = #(B.filter (r x))) (hx : x ∈ A) : ∃ y ∈ B, r x y :=
      filter_nonempty_iff.1 (card_pos.1 ((card_pos.2 ⟨x, mem_filter.2 ⟨hx, h.refl x⟩⟩).trans_eq eq))
    by_cases more : ∃ x, x ∈ A.filter (· ∉ orbits π {a})
    · obtain ⟨x, hx⟩ := more
      obtain ⟨y, hy, related⟩ := partner (rest x) hx
      have closed {A : Finset X} (a) (hA : ∀ x ∈ A, π x ∈ A) (x) (hx : x ∈ A.filter (· ∉ orbits π {a})) :
          π x ∈ A.filter (· ∉ orbits π {a}) :=
        mem_filter.2 ((mem_filter.1 hx).imp (hA x) (mt apply_mem_orbits.1))
      exact (ih _ (size ▸ card_lt_card (filter_ssubset.2 ⟨a, ha, not_not.2 ⟨0, a, rfl, rfl⟩⟩)) (closed a hA)
        (closed b hB) rest hx hy related rfl).imp fun _ k => ⟨k.1, k.2.1⟩
    · exact ⟨id, ⟨fun x hx => (more ⟨x, hx⟩).elim, fun _ _ _ _ => id,
        fun y hy => (more ((partner (rest y).symm hy).imp fun _ => And.left)).elim⟩, fun x hx => (more ⟨x, hx⟩).elim⟩
  -- Put the two bijections together.
  refine ⟨fun x => if x ∈ orbits π {a} then θ x else ω x, ?_, fun x hx => ?_,
    (ite_eq_left ⟨0, a, rfl, rfl⟩).trans (there 0 a rfl)⟩
  · obtain ⟨maps, inj, surj⟩ := bij
    obtain ⟨maps', inj', surj'⟩ := bij'
    have inA := inside hA ha
    have inB := inside hB hb
    clear * - maps inj surj maps' inj' surj' inA inB
    simp only [Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn, Set.subset_def, Set.mem_image, mem_coe,
      mem_filter] at *
    refine ⟨by grind, by grind, fun y hy => ?_⟩
    by_cases mem : y ∈ orbits π {b}
    exacts [(surj y mem).imp (by grind), (surj' y ⟨hy, mem⟩).imp (by grind)]
  · simp only [apply_mem_orbits]
    split
    exacts [⟨commutes x ‹_›, keeps x ‹_›⟩, good x (mem_filter.2 ⟨hx, ‹_›⟩)]

end Blocks

end MappingClasses
