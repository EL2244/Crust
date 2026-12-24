import Tanner.Twists.Digits
import TestableCodes.Chance

/-!
# How many digits the partition needs (Lemma 3.6 and Section 7.2)

The note on Tanner codes shows that the digits can be partitioned as required if there are enough of them. For the size
of the constant `C` we need to know how many are enough. Divide the digits at random. A set of `k` residues has many
disjoint translates, and each of them lies in a given part with probability `3 ^ -k`. So a number of digits that is
exponential in `k` suffices.
-/

namespace TestableCodes
open Finset

variable {e k t j r L : ℕ} [NeZero e]

/-- Disjoint translates can be chosen greedily. -/
theorem exists_disjoint_translates (A : Finset (ZMod e)) (small : t * #A ^ 2 < e) :
    ∃ y : Fin t → ZMod e, Function.Injective fun p : Fin t × A => y p.1 + p.2 := by
  induction t with
  | zero => exact ⟨0, fun p => p.1.elim0⟩
  | succ t ih =>
    have room : t * #A ^ 2 < e := (Nat.mul_le_mul_right _ t.le_succ).trans_lt small
    obtain ⟨y, disjoint⟩ := ih room
    obtain ⟨y₀, new⟩ : ∃ y₀, ∀ p : Fin t × A × A, y p.1 + p.2.1 - p.2.2 ≠ y₀ := by
      by_contra! onto
      exact room.not_ge (by simpa [sq] using Fintype.card_le_of_surjective _ onto)
    refine ⟨Fin.cons y₀ y, ?_⟩
    rintro ⟨i, a⟩ ⟨i', a'⟩ same
    cases i using Fin.cases <;> cases i' using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] at same
    · rw [Subtype.ext (add_left_cancel same)]
    · exact (new (_, a', a) (sub_eq_of_eq_add same.symm)).elim
    · exact (new (_, a, a') (sub_eq_of_eq_add same)).elim
    · simpa using @disjoint (_, a) (_, a') same

/-- In a random partition, each part very probably contains a translate of a given set of `k` residues. -/
theorem pr_no_translate_le {A : Finset (ZMod e)} (few : #A ≤ k) (room : j * 3 ^ k * k ^ 2 < e) (part : ZMod 3) :
    ((unif (ZMod e → ZMod 3)).pr fun J => ¬∃ y, ∀ a ∈ A, J (y + a) = part) ≤ 1 / 2 ^ j := by
  obtain ⟨y, disjoint⟩ := exists_disjoint_translates (t := j * 3 ^ k) A
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left few 2)).trans_lt room)
  refine le_trans (Law.pr_mono _ fun J none i inside => none ⟨y i, fun a ha => congrFun inside ⟨a, ha⟩⟩)
    (pr_blocks_fail_le disjoint (· = fun _ => part) ?_)
  rw [pr_unif_eq, mul_one_div, le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos), ← Nat.cast_mul, Nat.cast_le]
  simpa using Nat.mul_le_mul_left j (Nat.pow_le_pow_right (by omega : 0 < 3) few)

/-- If `e ≥ 2 ^ (10 k)`, then there is room for so many translates that a union bound over `3 e ^ r` events succeeds. -/
private theorem exists_room (hr : 0 < r) (le : r ≤ k) (large : 2 ^ (10 * k) ≤ e) :
    ∃ j, j * 3 ^ k * k ^ 2 < e ∧ 3 * e ^ r < 2 ^ j := by
  obtain ⟨b, hb, lower, upper⟩ : ∃ b, 10 * k ≤ b ∧ 2 ^ b ≤ e ∧ e ≤ 2 ^ (b + 1) :=
    ⟨Nat.log 2 e, Nat.le_log_of_pow_le Nat.one_lt_two large, Nat.pow_log_le_self 2 (NeZero.ne e),
      (Nat.lt_pow_succ_log_self Nat.one_lt_two e).le⟩
  refine ⟨(b + 1) * r + 2, ?_, ?_⟩
  · obtain ⟨v, rfl⟩ : ∃ v, b = 5 * k + v + 2 := ⟨b - 5 * k - 2, by omega⟩
    have hk := k.lt_two_pow_self.le
    have first : (5 * k + v + 2 + 1) * r + 2 < 4 * 2 ^ v * 2 ^ k := calc
      _ ≤ (5 * k + v + 5) * r := by linarith
      _ < _ := Nat.mul_lt_mul_of_lt_of_le (by have := v.lt_two_pow_self; omega) (le.trans hk) (Nat.two_pow_pos k)
    calc _ ≤ ((5 * k + v + 2 + 1) * r + 2) * (2 ^ 2) ^ k * (2 ^ k) ^ 2 := by gcongr; omega
      _ < 4 * 2 ^ v * 2 ^ k * (2 ^ 2) ^ k * (2 ^ k) ^ 2 := by gcongr ?_ * _ * _
      _ ≤ e := le_of_eq_of_le (by rw [← pow_mul]; ring) lower
  · have bounded := Nat.pow_le_pow_left upper r
    have positive := Nat.pow_pos (n := r) (NeZero.pos e)
    rw [pow_add, pow_mul]
    omega

/-- **Lemma 3.6**, with a bound. If `e ≥ 2 ^ (10 r L)`, then the digits can be divided so that any `r` shifts of one
part share `L` consecutive digits. -/
theorem exists_sharesRuns (hr : 0 < r) (hL : 0 < L) (large : 2 ^ (10 * (r * L)) ≤ e) :
    ∃ J : ZMod e → ZMod 3, Tanner.Twists.SharesRuns J r L := by
  obtain ⟨j, room, count⟩ := exists_room hr (Nat.le_mul_of_pos_right r hL) large
  -- The shifts of a part by s share a run if the part contains a translate of this set of at most r L residues.
  let needed (s : Fin r → ZMod e) := (univ ×ˢ Icc 1 L).image fun p : Fin r × ℕ => -(p.2 : ZMod e) - s p.1
  have few (s) : #(needed s) ≤ r * L := card_image_le.trans (by simp)
  have rare : ((unif (ZMod e → ZMod 3)).pr fun J =>
      ∃ c : ZMod 3 × (Fin r → ZMod e), ¬∃ y, ∀ a ∈ needed c.2, J (y + a) = c.1) < 1 := by
    refine (Law.pr_exists_le_card_mul_const _ fun c => pr_no_translate_le (few _) room _).trans_lt ?_
    rw [mul_one_div, div_lt_one (by positivity)]
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact_mod_cast count
  obtain ⟨J, -, good⟩ := Law.exists_not_of_pr_lt_one _ rare
  refine ⟨J, fun part s => (not_not.1 (not_exists.1 good (part, s))).imp fun y inside p l hl => ?_⟩
  exact Eq.trans (congrArg J (by ring)) (inside _ (mem_image_of_mem _ (mk_mem_product (mem_univ p) hl)))

end TestableCodes
