import RingLPN.Ring.Windows
import Shared.LinearAlgebra.Binomial
import Shared.LinearAlgebra.Sums

/-!
# There are few cyclic codes of prime length (Lemma 7.2(b))

By Maschke's theorem the ring is a product of fields. These *factors* are its minimal ideals, and every ideal is the sum
of those that it contains.

Among the elements of even weight, the rotations act freely modulo every ideal, because `n` is prime. So each factor
that is added to an ideal adds more than `log n` to its dimension. Hence there are few factors, and an ideal of small
dimension contains few of them. The paper gets this from the order of 2 modulo `n`.
-/

noncomputable section
namespace RingLPN.Cyclic
open Complexity Finset

variable {n : ℕ} [NeZero n] {I J : Ideal (R n)} {x : R n}

/-- All codewords have even weight. -/
def IsEven (I : Ideal (R n)) : Prop := ∀ x ∈ I, x.parity = 0

theorem isEven_span {s : Set (R n)} (even : ∀ x ∈ s, x.parity = 0) : IsEven (Ideal.span s) := fun _ mem => by
  induction mem using Submodule.span_induction <;> simp_all

/-- The least integer above `log n`. -/
def leastDim (n : ℕ) : ℕ := Nat.log 2 n + 1

omit [NeZero n] in
theorem lt_two_pow_leastDim : n < 2 ^ leastDim n := Nat.lt_pow_succ_log_self one_lt_two n

/-- The factors of even weight, which are all but `(Φ)`. -/
def evenFactors (n : ℕ) [NeZero n] : Finset (Ideal (R n)) := (Set.toFinite {A | IsAtom A ∧ IsEven A}).toFinset

@[simp] theorem mem_evenFactors : I ∈ evenFactors n ↔ IsAtom I ∧ IsEven I := by simp [evenFactors]

theorem isSemisimpleRing (odd : Odd n) : IsSemisimpleRing (R n) :=
  have : NeZero (Nat.card (ZMod n) : F2) := ⟨by simp [odd.natCast_zmod_two]⟩
  inferInstance

/-- The ideals of even weight and dimension `h`. -/
def evenIdeals (n h : ℕ) [NeZero n] : Finset (Ideal (R n)) := (Set.toFinite {I | IsEven I ∧ dim I = h}).toFinset

@[simp] theorem mem_evenIdeals {h : ℕ} : I ∈ evenIdeals n h ↔ IsEven I ∧ dim I = h := by simp [evenIdeals]

variable [Fact n.Prime] (odd : Odd n)
include odd

/-- Modulo `J`, a nontrivial rotation fixes no element of even weight but zero, since `X ^ d + 1` is a unit modulo `Φ`. -/
theorem mem_of_rotation_mem (even : x.parity = 0) {d : ZMod n} (nonzero : d ≠ 0) (mem : mono d * x + x ∈ J) : x ∈ J := by
  obtain ⟨u, inverse⟩ := R.binomial_dvd odd nonzero
  have zero : x * Φ = 0 := by simp [R.mul_Φ, even]
  rw [R.mono_zero] at inverse
  exact J.mem_of_dvd ⟨u, by linear_combination x * inverse - zero⟩ mem

/-- Zero and the `n` rotations of a codeword outside `J` lie in different cosets of `J`. -/
theorem dim_add_le (le : J ≤ I) (even : x.parity = 0) (inside : x ∈ I) (outside : x ∉ J) :
    dim J + leastDim n ≤ dim I := by
  have unrotate (j : ZMod n) (y : R n) : mono (-j) * (mono j * y) = y := by simp [← mul_assoc, R.mono_mul_mono]
  let coset (o : Option (ZMod n)) : R n := o.elim 0 (mono · * x)
  have distinct : ∀ o o', coset o + coset o' ∈ J → o = o'
    | none, none, _ => rfl
    | none, some j, mem | some j, none, mem =>
      (outside (by simpa [coset, unrotate] using J.mul_mem_left (mono (-j)) mem)).elim
    | some i, some j, mem => congrArg some <| by_contra fun ne => outside <|
      mem_of_rotation_mem odd even (sub_ne_zero.2 ne) <| by
        simpa [coset, mul_add, ← mul_assoc, R.mono_mul_mono, neg_add_eq_sub] using J.mul_mem_left (mono (-j)) mem
  have count : Nat.card (Option (ZMod n) × J) ≤ Nat.card I := by
    refine Nat.card_le_card_of_injective (fun p => ⟨coset p.1 + p.2.val, I.add_mem ?_ (le p.2.2)⟩) ?_
    · obtain _ | j := p.1
      exacts [I.zero_mem, I.mul_mem_left _ inside]
    · rintro ⟨o, y⟩ ⟨o', y'⟩ eq
      have eq : coset o + y = coset o' + y' := Subtype.mk.inj eq
      obtain rfl := distinct o o' <| by
        rw [← CharTwo.sub_eq_add, show coset o - coset o' = y' - y by linear_combination eq]
        exact J.sub_mem y'.2 y.2
      rw [Subtype.ext (add_left_cancel eq)]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (dim_mono le)
  have large : n < 2 ^ d := by
    rw [Nat.card_prod, card_eq, card_eq, hd, pow_add, mul_comm] at count
    simpa using Nat.le_of_mul_le_mul_left count (Nat.two_pow_pos _)
  exact hd ▸ Nat.add_le_add_left (Nat.log_lt_of_lt_pow (NeZero.ne n) large) _

/-- A nonzero ideal of even weight has dimension above `log n`. -/
theorem leastDim_le (even : x.parity = 0) (nonzero : x ≠ 0) : leastDim n ≤ dim (Ideal.span {x}) :=
  (Nat.le_add_left ..).trans (dim_add_le odd bot_le even (Ideal.mem_span_singleton_self x) (by simpa using nonzero))

theorem card_mul_leastDim_le {S : Finset (Ideal (R n))} (sub : S ⊆ evenFactors n) (inside : ∀ A ∈ S, A ≤ I) :
    #S * leastDim n ≤ dim I := by
  classical
  have := isSemisimpleRing odd
  induction S using Finset.induction_on generalizing I with
  | empty => simp
  | insert A S new ih =>
    obtain ⟨atom, even⟩ := mem_evenFactors.1 (sub (mem_insert_self ..))
    obtain ⟨x, mem, nonzero⟩ := A.ne_bot_iff.1 atom.ne_bot
    -- the other factors lie in the part of `I` that annihilates `A`, and `A` does not
    have rest := ih (I := I ⊓ A.annihilator) ((subset_insert ..).trans sub) fun B hB =>
      le_inf (inside B (mem_insert_of_mem hB)) <| Submodule.le_annihilator_iff.2 <| le_bot_iff.1 <| Ideal.mul_le_inf.trans
        ((mem_evenFactors.1 (sub (mem_insert_of_mem hB))).1.disjoint_of_ne atom (ne_of_mem_of_not_mem hB new)).le_bot
    have step := dim_add_le odd (inf_le_left (b := A.annihilator)) (even x mem) (inside A (mem_insert_self ..) mem)
      fun kills => nonzero (IsReduced.eq_zero x ⟨2, (sq x).trans (Submodule.mem_annihilator.1 kills.2 x mem)⟩)
    rw [card_insert_of_notMem new, Nat.succ_mul]
    omega

theorem card_evenFactors_mul_le : #(evenFactors n) * leastDim n ≤ n :=
  (card_mul_leastDim_le odd (I := ⊤) subset_rfl fun _ _ => le_top).trans (dim_le _)

/-- **Lemma 7.2(b).** There are at most about `(n / log n) ^ (h / log n)` ideals of even weight and dimension `h`. -/
theorem card_evenIdeals_le (h : ℕ) : #(evenIdeals n h) ≤ (n / leastDim n + 1) ^ (h / leastDim n) := by
  classical
  have pos : 0 < leastDim n := Nat.succ_pos _
  have := isSemisimpleRing odd
  have determined {I J : Ideal (R n)} (even : IsEven I) (eq : {A ∈ evenFactors n | A ≤ I} = {A ∈ evenFactors n | A ≤ J}) :
      I ≤ J := le_iff_atom_le_imp.2 fun A atom le => by
    simpa [atom, le, show IsEven A from fun x mem => even x (le mem)] using Finset.ext_iff.1 eq A
  calc #(evenIdeals n h) ≤ #((range (h / leastDim n + 1)).biUnion fun k => (evenFactors n).powersetCard k) := by
        refine card_le_card_of_injOn (fun I => {A ∈ evenFactors n | A ≤ I}) (fun I hI => ?_) fun I hI J hJ eq =>
          le_antisymm (determined (mem_evenIdeals.1 hI).1 eq) (determined (mem_evenIdeals.1 hJ).1 eq.symm)
        refine mem_biUnion.2 ⟨_, mem_range.2 (Nat.lt_succ_of_le ?_), mem_powersetCard.2 ⟨filter_subset .., rfl⟩⟩
        rw [Nat.le_div_iff_mul_le pos, ← (mem_evenIdeals.1 hI).2]
        exact card_mul_leastDim_le odd (filter_subset ..) fun _ mem => (mem_filter.1 mem).2
    _ ≤ (#(evenFactors n) + 1) ^ (h / leastDim n) :=
        card_biUnion_le.trans (by simpa only [card_powersetCard] using Nat.sum_choose_le_add_one_pow ..)
    _ ≤ _ := Nat.pow_le_pow_left (Nat.succ_le_succ ((Nat.le_div_iff_mul_le pos).2 (card_evenFactors_mul_le odd))) _

/-- At most `4 ^ h` elements of even weight generate an ideal of dimension `h`. -/
theorem card_generators_le (h : ℕ) : #{x : R n | x.parity = 0 ∧ dim (Ideal.span {x}) = h} ≤ 4 ^ h := by
  classical
  have few : #(evenIdeals n h) ≤ 2 ^ h :=
    calc _ ≤ (2 ^ leastDim n) ^ (h / leastDim n) :=
          (card_evenIdeals_le odd h).trans (Nat.pow_le_pow_left ((Nat.div_le_self ..).trans_lt lt_two_pow_leastDim) _)
      _ ≤ _ := pow_mul 2 _ _ ▸ Nat.pow_le_pow_right two_pos (Nat.mul_div_le ..)
  calc _ ≤ #((evenIdeals n h).biUnion fun I => {x | x ∈ I}) := card_le_card fun x mem => by
        obtain ⟨even, dim⟩ := (mem_filter.1 mem).2
        exact mem_biUnion.2 ⟨_, mem_evenIdeals.2 ⟨isEven_span (by simpa), dim⟩,
          mem_filter.2 ⟨mem_univ _, Ideal.mem_span_singleton_self x⟩⟩
    _ ≤ ∑ _I ∈ evenIdeals n h, 2 ^ h := card_biUnion_le.trans <| sum_le_sum fun I mem => by
        rw [← (mem_evenIdeals.1 mem).2, ← card_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ ≤ 2 ^ h * 2 ^ h := by simpa using few
    _ = 4 ^ h := (mul_pow 2 2 h).symm

/-- The union bound over the nonzero elements of even weight, sorted by the dimension of the ideal that they generate. -/
theorem pr_exists_even_le {Ω : Type} (μ : Law Ω) (E : R n → Ω → Prop) {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z)
    (small : 4 * z ≤ 1 / 2) (rare : ∀ x, x.parity = 0 → μ.pr (E x) ≤ C * z ^ dim (Ideal.span {x})) :
    (μ.pr fun ω => ∃ x, x ≠ 0 ∧ x.parity = 0 ∧ E x ω) ≤ C * (2 * (4 * z) ^ leastDim n) :=
  calc _ ≤ μ.pr fun ω => ∃ h ∈ Icc (leastDim n) n,
          ∃ x ∈ ({x | x.parity = 0 ∧ dim (Ideal.span {x}) = h} : Finset (R n)), E x ω :=
        μ.pr_mono fun _ ⟨x, nonzero, even, h⟩ =>
          ⟨_, mem_Icc.2 ⟨leastDim_le odd even nonzero, dim_le _⟩, x, by simpa using even, h⟩
    _ ≤ ∑ h ∈ Icc (leastDim n) n, C * (4 * z) ^ h := by
        refine (μ.pr_exists_mem_le ..).trans (sum_le_sum fun h _ => ?_)
        refine (μ.pr_exists_mem_le_card_mul _ (p := C * z ^ h) fun x mem => ?_).trans ?_
        · obtain ⟨even, rfl⟩ := (mem_filter.1 mem).2
          exact rare x even
        · rw [mul_pow, mul_left_comm C]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_generators_le odd h) (by positivity)
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Real.sum_pow_le_two_mul_pow (by positivity) small fun _ mem => (mem_Icc.1 mem).1) hC

end RingLPN.Cyclic
