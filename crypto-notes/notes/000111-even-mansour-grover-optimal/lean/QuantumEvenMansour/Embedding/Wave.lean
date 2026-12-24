import QuantumEvenMansour.Embedding.Definition
import QuantumEvenMansour.Embedding.Tables

/-! # Three identities for `wave`

Given a permutation `P`, draw an entry (u, v) as the set {P u, v}, which is a single point if `P` contains the entry. The
value `wave I P` is zero unless these sets are disjoint, and then it depends only on how many of them there are and how
many have two points. So it is easy to follow while entries are added. -/

noncomputable section
namespace QuantumEvenMansour.Waves
open Equiv Finset
open Fintype (card)

/-- The value of a wave with `t` entries, of which the permutation lacks `k`. -/
def amp (N t k : ℕ) : ℝ := √(N.descFactorial t) * (-1) ^ k / (N - t).descFactorial k

theorem amp_eq_mul_amp_succ {N t k : ℕ} (h : t + k < N) : amp N t k = -((N : ℝ) - t - k) * amp N t (k + 1) := by
  have cast : (N : ℝ) - t - k = (N - t - k : ℕ) := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have : ((N - t - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have : ((N - t).descFactorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 (by omega)).ne'
  rw [amp, amp, cast, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
  field_simp

theorem amp_succ {N t k : ℕ} (h : t + k < N) : amp N t (k + 1) = -amp N (t + 1) k / √((N : ℝ) - t) ^ 3 := by
  obtain ⟨a, ha⟩ : ∃ a, N - t = a + 1 := ⟨N - (t + 1), by omega⟩
  have : (a.descFactorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 (by omega)).ne'
  have pos : (0 : ℝ) < (a + 1 : ℕ) := Nat.cast_pos.2 a.succ_pos
  have := Real.sqrt_pos.2 pos
  rw [amp, amp, ← Nat.cast_sub (by omega : t ≤ N), Nat.descFactorial_succ N, show N - (t + 1) = a by omega, ha,
    Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul pos.le, pow_succ _ 2,
    Real.sq_sqrt pos.le, pow_succ]
  field_simp

variable {X : Type} [DecidableEq X] {I J : Table X} {P : Perm X} {e : X × X} {x : Bool × X}

/-- The sets {P u, v} of the entries are disjoint. -/
def Fits (I : Table X) (P : Perm X) : Prop := IsMatching I ∧ ∀ e ∈ I, ∀ e' ∈ I, P e.1 = e'.2 → e = e'

instance (I : Table X) (P : Perm X) : Decidable (Fits I P) := by unfold Fits; infer_instance

/-- The union of these sets. -/
def covered (I : Table X) (P : Perm X) : Finset X := I.biUnion fun e => {P e.1, e.2}

/-- The number of entries that `P` lacks. -/
def missing (I : Table X) (P : Perm X) : ℕ := #{e ∈ I | P e.1 ≠ e.2}

theorem covered_insert : covered (insert e J) P = insert (P e.1) (insert e.2 (covered J P)) := by
  rw [covered, biUnion_insert, insert_union, ← insert_eq, covered]

theorem missing_insert (new : e ∉ J) : missing (insert e J) P = missing J P + if P e.1 = e.2 then 0 else 1 := by
  simp only [missing, card_filter, sum_insert new, ite_not, add_comm]

theorem fits_insert (new : e ∉ J) : Fits (insert e J) P ↔ Fits J P ∧ P e.1 ∉ covered J P ∧ e.2 ∉ covered J P := by
  have ne (e') (he' : e' ∈ J) : e ≠ e' := fun h => new (h ▸ he')
  simp only [covered, mem_biUnion, mem_insert, mem_singleton, not_exists, not_and, not_or, P.injective.eq_iff]
  constructor
  · rintro ⟨matching, joins⟩
    have self := mem_insert_self e J
    refine ⟨⟨matching.mono (subset_insert _ _), fun a ha b hb => joins a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)⟩,
      fun a ha => ⟨fun h => ?_, fun h => ?_⟩, fun a ha => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact ne a ha (eq_of_side (b := false) matching self (mem_insert_of_mem ha) h)
    · exact ne a ha (joins e self a (mem_insert_of_mem ha) h)
    · exact ne a ha (joins a (mem_insert_of_mem ha) e self h.symm).symm
    · exact ne a ha (eq_of_side (b := true) matching self (mem_insert_of_mem ha) h)
  · rintro ⟨⟨matching, joins⟩, left, right⟩
    simp only [Fits, IsMatching, forall_mem_insert]
    exact ⟨⟨⟨by simp, fun a ha => iff_of_false (left a ha).1 (right a ha).2⟩,
      fun a ha => ⟨iff_of_false (Ne.symm (left a ha).1) (Ne.symm (right a ha).2), matching a ha⟩⟩,
      ⟨by simp, fun a ha h => ((left a ha).2 h).elim⟩, fun a ha => ⟨fun h => ((right a ha).1 h.symm).elim, joins a ha⟩⟩

theorem card_covered (fits : Fits I P) : #(covered I P) = #I + missing I P := by
  induction I using Finset.induction_on with
  | empty => simp [covered, missing]
  | insert e J new ih =>
    obtain ⟨fits, left, right⟩ := (fits_insert new).1 fits
    have := ih fits
    rw [covered_insert, missing_insert new, card_insert_of_notMem new]
    split_ifs with h
    · rw [h, insert_idem, card_insert_of_notMem right]; omega
    · rw [card_insert_of_notMem (by simp [h, left]), card_insert_of_notMem right]; omega

theorem missing_le (I : Table X) (P : Perm X) : missing I P ≤ #I := card_filter_le _ _

variable [Fintype X]

theorem wave_eq (I : Table X) (P : Perm X) : wave I P = if Fits I P then amp (card X) #I (missing I P) else 0 :=
  if_congr Iff.rfl rfl rfl

theorem wave_eq_zero (h : ¬IsMatching I) : wave I = 0 := funext fun _ => ite_eq_right fun fits => h fits.1

theorem wave_insert (new : e ∉ J) (P : Perm X) :
    wave (insert e J) P = if Fits J P ∧ P e.1 ∉ covered J P ∧ e.2 ∉ covered J P then
      amp (card X) (#J + 1) (missing J P + if P e.1 = e.2 then 0 else 1) else 0 := by
  rw [wave_eq, missing_insert new, card_insert_of_notMem new]
  exact if_congr (fits_insert new) rfl rfl

/-- **The waves of the extensions of a table at one point sum to zero.** The one that `P` contains cancels the others. -/
theorem sum_wave_insert (small : 2 * #J + 1 < card X) (hx : ¬Recorded J x) : ∑ y, wave (insert (entry x y) J) = 0 := by
  funext P
  simp only [Finset.sum_apply, wave_insert (entry_notMem hx _), Pi.zero_apply]
  by_cases fits : Fits J P
  swap
  · exact sum_eq_zero fun y _ => ite_eq_right fun h => fits h.1
  have cancel (z : X) : ∑ w, (if Fits J P ∧ z ∉ covered J P ∧ w ∉ covered J P then
      amp (card X) (#J + 1) (missing J P + if z = w then 0 else 1) else 0) = 0 := by
    by_cases hz : z ∈ covered J P
    · exact sum_eq_zero fun y _ => ite_eq_right fun h => h.2.1 hz
    have := missing_le J P
    have others : (#((covered J P)ᶜ.erase z) : ℝ) = card X - (#J + 1 : ℕ) - missing J P := by
      rw [← Nat.cast_sub (by omega), ← Nat.cast_sub (by omega), card_erase_of_mem (mem_compl.2 hz), card_compl,
        card_covered fits]
      exact congrArg _ (by omega)
    have allowed : ({w | Fits J P ∧ z ∉ covered J P ∧ w ∉ covered J P} : Finset X) = (covered J P)ᶜ := by
      ext w; simp only [mem_filter, mem_univ, mem_compl, and_iff_right fits, and_iff_right hz, true_and]
    rw [← sum_filter, allowed, ← add_sum_erase _ _ (mem_compl.2 hz), ite_eq_left rfl, add_zero,
      sum_congr rfl fun w hw => by rw [ite_eq_right (ne_of_mem_erase hw).symm], sum_const, nsmul_eq_mul, others,
      amp_eq_mul_amp_succ (k := missing J P) (by omega)]
    ring
  obtain ⟨_ | _, u⟩ := x
  · exact cancel (P u)
  · refine Eq.trans ?_ ((Equiv.sum_comp P _).trans (cancel u))
    exact sum_congr rfl fun y _ => if_congr (and_congr_right' and_comm) (by simp only [entry, ite_true, eq_comm (a := u)]) rfl

/-- **Adding an entry of `P`** at two unrecorded points. -/
theorem wave_of_unrecorded (small : 2 * #J < card X) (fresh : ∀ e' ∈ J, e'.1 ≠ e.1 ∧ e'.2 ≠ e.2) (has : P e.1 = e.2) :
    wave J P = (card X - #J - missing J P) * wave (insert e J) P / √((card X : ℝ) - #J) ^ 3 := by
  have uncovered : e.2 ∉ covered J P := by
    simp only [covered, mem_biUnion, mem_insert, mem_singleton]
    rintro ⟨e', he', h | h⟩
    · exact (fresh e' he').1 (P.injective (has.trans h)).symm
    · exact (fresh e' he').2 h.symm
  have := missing_le J P
  rw [wave_insert fun mem => (fresh e mem).1 rfl, wave_eq]
  by_cases fits : Fits J P
  · rw [ite_eq_left fits, ite_eq_left ⟨fits, has ▸ uncovered, uncovered⟩, ite_eq_left has, add_zero, amp_eq_mul_amp_succ (by omega),
      amp_succ (by omega)]
    ring
  · rw [ite_eq_right fits, ite_eq_right fun h => fits h.1, mul_zero, zero_div]

/-- **Replacing an entry that `P` lacks** by the two entries of `P` at its ends. -/
theorem wave_of_missing (small : 2 * #I < card X) (matching : IsMatching I) (mem : e ∈ I) (lacks : P e.1 ≠ e.2) :
    wave I P = -wave (insert (e.1, P e.1) (insert (P.symm e.2, e.2) (I.erase e))) P / √((card X : ℝ) - #I) ^ 3 := by
  have apart (b : Bool) (e' : X × X) (same : side b e' = side b e) : e' ∉ I.erase e := fun h =>
    ne_of_mem_erase h (eq_of_side matching b (mem_of_mem_erase h) mem same)
  have second := apart true (P.symm e.2, e.2) rfl
  have first : (e.1, P e.1) ∉ insert (P.symm e.2, e.2) (I.erase e) := fun h =>
    (mem_insert.1 h).elim (fun h => lacks (Prod.mk.inj h).2) (apart false _ rfl)
  have size : #(I.erase e) + 1 = #I := card_erase_add_one mem
  have := missing_le (I.erase e) P
  have left := wave_insert (notMem_erase e I) P
  rw [insert_erase mem, ite_eq_right lacks, size, amp_succ (by omega)] at left
  rw [left, wave_insert first, missing_insert second, card_insert_of_notMem second, size]
  simp only [fits_insert second, covered_insert, Equiv.apply_symm_apply, mem_insert, lacks, false_or,
    and_self, ite_true, add_zero]
  by_cases h : Fits (I.erase e) P ∧ P e.1 ∉ covered (I.erase e) P ∧ e.2 ∉ covered (I.erase e) P
  · rw [ite_eq_left h, ite_eq_left ⟨⟨h.1, h.2.2⟩, h.2.1⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1.1, h'.2, h'.1.2⟩, neg_zero, zero_div]

end QuantumEvenMansour.Waves
