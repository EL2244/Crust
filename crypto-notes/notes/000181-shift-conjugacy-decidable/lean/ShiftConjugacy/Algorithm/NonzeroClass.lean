import ShiftConjugacy.Algorithm.ListsOfSteps
import ShiftConjugacy.ObstructionGroup
import ShiftConjugacy.Periods
/-!
# Confirming that a class is not 0

A class is 0 when some exchanges of orbits account for all its residues at the missing periods. Below any bound this is
a finite check, because each length need be used at most once. So a class that is not 0 fails one of these checks, and a
search finds it.
-/
namespace ShiftConjugacy.Algorithm
open Complexity Finset

/-- Some exchanges account for the residues `r` at the missing periods less than `q`. This is written in the arithmetic
of ℕ, so that a program can check it. `cleared_iff` restates it with `halfTurns`. -/
def Cleared (o r : ℕ → ℕ) (q : ℕ) : Prop :=
  ∃ used : Fin q → Bool, (∀ k, used k → 2 ≤ o k) ∧ ∀ m < q, 0 < m → o m = 0 →
    r m % m = (∑ k, if used k ∧ ∃ i < m, m = 2 ^ (i + 1) * k then m / 2 else 0) % m

theorem cleared_iff {o r : ℕ → ℕ} {q : ℕ} : Cleared o r q ↔ ∃ used : Fin q → Bool, (∀ k, used k → 2 ≤ o k) ∧
    ∀ m < q, 0 < m → o m = 0 → (r m : ZMod m) = ∑ k, if used k then halfTurns k m else 0 := by
  refine exists_congr fun used => and_congr_right' (forall₄_congr fun m _ pos _ => ?_)
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_sum]
  refine Eq.congr_right (sum_congr rfl fun k _ => ?_)
  have bounded : (∃ i < m, m = 2 ^ (i + 1) * k) ↔ ∃ i, m = 2 ^ (i + 1) * k :=
    exists_congr fun i => and_iff_right_of_imp fun h =>
      (i.lt_succ_self.trans Nat.lt_two_pow_self).trans_le (Nat.le_of_dvd pos ⟨k, h⟩)
  simp only [halfTurns, ite_and, Nat.cast_ite, Nat.cast_zero]
  exact if_congr .rfl (by classical exact if_congr bounded rfl rfl) rfl

/-- Below `q`, a list of exchanges has the same effect as a set of exchanges of lengths less than `q`. -/
theorem exists_set_of_exchanges (lengths : List ℕ) (q : ℕ) : ∃ used : Fin q → Bool, (∀ k, used k → k.1 ∈ lengths) ∧
    ∀ m < q, (lengths.map (halfTurns · m)).sum = ∑ k, if used k then halfTurns k m else 0 := by
  induction lengths with
  | nil => exact ⟨fun _ => false, by simp⟩
  | cons j lengths ih =>
    obtain ⟨used, mem, sum⟩ := ih
    obtain lt | ge := lt_or_ge j q
    · -- A second exchange of the same length undoes the first.
      refine ⟨fun k => if k = ⟨j, lt⟩ then !used k else used k, by grind, fun m hm => ?_⟩
      rw [List.map_cons, List.sum_cons, sum m hm, ← Fintype.sum_ite_eq' (⟨j, lt⟩ : Fin q) fun k => halfTurns k m,
        ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      obtain rfl | hk := eq_or_ne k ⟨j, lt⟩
      · cases h : used ⟨j, lt⟩ <;> simp [h, halfTurns_add_self]
      · simp [hk]
    · -- An exchange affects only longer periods.
      refine ⟨used, fun k hk => .tail _ (mem k hk), fun m hm => ?_⟩
      rw [List.map_cons, List.sum_cons, sum m hm, halfTurns, ite_eq_right, zero_add]
      exact fun ⟨i, h⟩ => by have := Nat.le_mul_of_pos_left j (Nat.two_pow_pos (i + 1)); omega

/-- **A class is 0 exactly when it passes the check below every bound.** -/
theorem ob_eq_zero_iff_cleared {o r : ℕ → ℕ} (finite : ∃ q, ∀ k, q ≤ k → 0 < o k) :
    Ob.mk o (fun m => r m) = 0 ↔ ∀ q, Cleared o r q := by
  simp only [cleared_iff]
  refine ⟨fun h q => ?_, fun h => ?_⟩
  · obtain ⟨lengths, two, h⟩ := Ob.mk_eq_zero.1 h
    obtain ⟨used, mem, same⟩ := exists_set_of_exchanges lengths q
    exact ⟨used, fun k hk => two k (mem k hk), fun m lt pos missing => (h m pos missing).trans (same m lt)⟩
  · obtain ⟨q, long⟩ := finite
    obtain ⟨used, two, h⟩ := h q
    have short {m} (missing : o m = 0) : m < q := not_le.1 fun le => (long m le).ne' missing
    rw [Ob.mk_congr (s := ∑ k, if used k then halfTurns k else 0) fun m pos missing => by
      simpa only [Finset.sum_apply, ite_apply, Pi.zero_apply] using h m (short missing) pos missing]
    refine (map_sum (Ob.mkHom o) _ _).trans (sum_eq_zero fun k _ => ?_)
    split_ifs with hk
    exacts [Ob.mk_halfTurns (two k hk), rfl]

/-- The orbit counts come from the traces by recursion. -/
theorem orbits_recursion {n : ℕ} {A : IntMat n n} (hA : Nonneg A) (k : ℕ) : orbits A k =
    ((∑ i, (A ^ k) i i).toNat -
      ∑ d ∈ range k, if d ∣ k then d * ((List.range k).map (orbits A)).getD d 0 else 0) / k := by
  obtain rfl | hk := k.eq_zero_or_pos
  · simp [orbits, orbitCount]
  have : ∑ i, (A ^ k) i i = _ := trace_pow hA hk
  rw [this, Int.toNat_natCast, ← Nat.filter_dvd_eq_divisors hk.ne', sum_filter, sum_range_succ, ite_eq_left dvd_rfl]
  refine (Nat.div_eq_of_eq_mul_right hk (Nat.sub_eq_of_eq_add ?_)).symm
  rw [add_comm]
  exact congrArg _ (sum_congr rfl fun d hd => by simp [mem_range.1 hd])

variable {α : Type} {e : α → Tree} {n m k : α → ℕ} {A : ∀ a, IntMat (n a) (n a)} {B : ∀ a, IntMat (m a) (m a)}
  {R : ∀ a, IntMat (n a) (m a)}

@[computable] theorem computable_orbits (hn : CTime e n) (hA : CTime e A) (hk : CTime e k) :
    CTime e fun a => orbits (A a) (k a) := by
  -- Replace the negative entries by 0, as `orbits` does, and build the table of the counts up to `k`.
  obtain ⟨A', hA', nonneg, same⟩ : ∃ A' : ∀ a, IntMat (n a) (n a),
      CTime e A' ∧ (∀ a, Nonneg (A' a)) ∧ ∀ a, orbits (A a) = orbits (A' a) :=
    ⟨fun a => .of fun i j => ((A a i j).toNat : ℤ), by computable, fun a => nonneg_toInt (toNat (A a)), fun _ => rfl⟩
  have table : CTime e fun a => (List.range (k a + 1)).map (orbits (A' a)) := by
    refine CTime.natRec (F := fun a k => (List.range k).map (orbits (A' a)))
      (fun a k l => l ++ [((∑ i, (A' a ^ k) i i).toNat - ∑ d ∈ range k, if d ∣ k then d * l.getD d 0 else 0) / k])
      (fun a k => by rw [← orbits_recursion (nonneg a), List.range_succ, List.map_append]; rfl) ?_
      (.const ([] : List ℕ)) ?_ <;> computable
  exact CTime.congr (f := fun a => ((List.range (k a + 1)).map (orbits (A' a))).getD (k a) 0) (by computable)
    fun a => by simp [same]

/-- **A search confirms that a class is not 0.** Find signed steps for R, add up their residues, and find a bound below
which no exchanges clear them. -/
theorem semidecidable_nonzero_class (hn : CTime e n) (hm : CTime e m) (hA : CTime e A) (hB : CTime e B)
    (hR : CTime e R) : Semidecidable e fun a => Mixing (A a) ∧ IsEquivalence (A a) (B a) (R a) ∧
      Ob.mk (orbits (A a)) (residue (A a) (B a) (R a)) ≠ 0 := by
  refine .congr (p := fun a => ∃ c : ℕ × ℕ × List StepData, (0 < n a ∧ ∀ i j, 0 ≤ A a i j ∧ 2 ≤ (A a ^ c.1) i j) ∧
    follow true (A a) c.2.2 = some ⟨m a, B a, R a⟩ ∧ ¬ Cleared (orbits (A a)) (totalResidue c.2.2) c.2.1)
    (.search (by unfold Cleared; computable)) fun a => ⟨fun ⟨mixing, equivalence, ne⟩ => ?_, ?_⟩
  · obtain ⟨steps, h⟩ := exists_signed_list equivalence
    rw [(residue_of_list h).2, Ne, ob_eq_zero_iff_cleared mixing.eventually_orbits_pos] at ne
    obtain ⟨q, hq⟩ := not_forall.1 ne
    obtain ⟨nonneg, ⟨i⟩, k, two⟩ := mixing
    exact ⟨(k, q, steps), ⟨i.pos, fun i j => ⟨nonneg i j, two i j⟩⟩, h, hq⟩
  · rintro ⟨⟨k, q, steps⟩, ⟨pos, entries⟩, h, hq⟩
    have mixing : Mixing (A a) := ⟨fun i j => (entries i j).1, ⟨⟨0, pos⟩⟩, k, fun i j => (entries i j).2⟩
    refine ⟨mixing, (residue_of_list h).1, ?_⟩
    rw [(residue_of_list h).2, Ne, ob_eq_zero_iff_cleared mixing.eventually_orbits_pos]
    exact fun all => hq (all q)

end ShiftConjugacy.Algorithm
