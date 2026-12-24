import QuantumEntropy.Definitions
import QuantumEntropy.Systems.Coordinates

/-!
# Consequences of the basic inequalities (Lemmas 2.1 and 4.1)

Everything here holds for any table of numbers that obeys the basic inequalities.
-/

namespace QuantumEntropy.Basic
open Finset
variable {α : Type} [DecidableEq α] {S : Finset α → ℝ} (h : Basic S) {J X Y : Finset α} {x y z : α} {ε : ℝ}
include h

theorem smul {c : ℝ} (hc : 0 ≤ c) : Basic fun X => c * S X where
  empty := by rw [h.empty, mul_zero]
  strong_subadditivity X Y Z xy xz yz := by
    simpa only [condInfo, condEntropy, mul_sub] using mul_nonneg hc (h.strong_subadditivity X Y Z xy xz yz)
  weak_monotonicity X Y Z xy xz yz := by
    simpa only [condEntropy, mul_sub, mul_add] using mul_nonneg hc (h.weak_monotonicity X Y Z xy xz yz)

/-- Conditioning on more does not raise the entropy. -/
theorem condEntropy_anti (sub : Y ⊆ J) (apart : Disjoint X J) : condEntropy S X J ≤ condEntropy S X Y := by
  have := h.strong_subadditivity X (J \ Y) Y (by sets) (by sets) sdiff_disjoint
  rwa [condInfo, sdiff_union_of_subset sub, sub_nonneg] at this

/-! ## Replacing systems by copies -/

/-- Lemma 4.1(i): adding systems raises the entropy by at most `ε` each, if each has a copy that is already present. -/
theorem union_le (hε : 0 ≤ ε) (present : ∀ x ∈ X, x ∉ J → ∃ y ∈ J, condEntropy S {x} {y} ≤ ε) :
    S (X ∪ J) ≤ S J + X.card * ε := by
  induction X using Finset.induction_on with
  | empty => simp
  | insert x X new ih =>
    replace ih := ih fun x hx => present x (mem_insert_of_mem hx)
    rw [card_insert_of_notMem new, insert_union, Nat.cast_succ]
    by_cases old : x ∈ J
    · rw [insert_eq_of_mem (mem_union_right _ old)]
      linarith
    obtain ⟨y, hy, close⟩ := present x (mem_insert_self x X) old
    have step := (h.condEntropy_anti (J := X ∪ J) (by simp [hy]) (by simp [new, old])).trans close
    rw [condEntropy, ← insert_eq] at step
    linarith

/-- Lemma 4.1(i): adding systems lowers the entropy by at most `ε` each, if each has a copy that stays outside. -/
theorem le_union (hε : 0 ≤ ε) (absent : ∀ x ∈ X, ∃ z ∉ X ∪ J, condEntropy S {x} {z} ≤ ε) :
    S J ≤ S (X ∪ J) + X.card * ε := by
  induction X using Finset.induction_on with
  | empty => simp
  | insert x X new ih =>
    rw [insert_union] at absent
    replace ih := ih fun x hx => (absent x (mem_insert_of_mem hx)).imp fun _ => And.imp_left (mt mem_insert_of_mem)
    rw [card_insert_of_notMem new, insert_union, Nat.cast_succ]
    by_cases old : x ∈ X ∪ J
    · rw [insert_eq_of_mem old]
      linarith
    obtain ⟨z, hz, close⟩ := absent x (mem_insert_self x X)
    rw [mem_insert, not_or] at hz
    have step := h.weak_monotonicity {x} (X ∪ J) {z} (disjoint_singleton_left.2 old) (disjoint_singleton.2 (Ne.symm hz.1))
      (disjoint_singleton_right.2 hz.2)
    rw [condEntropy, ← insert_eq] at step
    linarith

/-- **Lemma 4.1(ii)**, for many systems at once. To replace the systems `Y` by their copies `X`, add `X` and then remove `Y`. -/
theorem replace {m : ℕ} (hε : 0 ≤ ε) (hX : X.card ≤ m) (hY : Y.card ≤ m)
    (present : ∀ x ∈ X, x ∉ Y ∪ J → ∃ y ∈ Y ∪ J, condEntropy S {x} {y} ≤ ε)
    (absent : ∀ y ∈ Y, ∃ z ∉ Y ∪ (X ∪ J), condEntropy S {y} {z} ≤ ε) : S (X ∪ J) ≤ S (Y ∪ J) + 2 * m * ε := by
  have add := h.union_le hε present
  rw [union_left_comm] at add
  linarith [h.le_union hε absent, mul_le_mul_of_nonneg_right (Nat.cast_le.2 hX) hε,
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hY) hε]

/-! ## Five systems -/

/-- **Lemma 2.1.** If `e` were an exact second sample of `a`, the last term would vanish and the rest would be the expression of
Zhang and Yeung. The left side of (2.1) is a sum of ten conditional mutual informations. -/
theorem five_systems {a b c d e : α} (distinct : [a, b, c, d, e].Nodup) :
    0 ≤ info S {a} {b} + condInfo S {c} {d} {a} + condInfo S {c} {d} {b} - info S {c} {d}
      + condInfo S {c} {d} {e} + condInfo S {e} {c} {d} + condInfo S {e} {d} {c} + 3 * condInfo S {a, b} {e} {c, d} := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at distinct
  have I (X Y Z : Finset α) (apart : Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) :=
    h.strong_subadditivity X Y Z apart.1 apart.2.1 apart.2.2
  have ten : 0 ≤ condInfo S {a} {b} {e} + condInfo S {a} {e} {c} + condInfo S {a} {e} {d} + condInfo S {b} {e} {c}
      + condInfo S {b} {e} {d} + condInfo S {a} {e} {b, c, d} + condInfo S {b} {e} {a, c, d} + condInfo S {c} {d} {a, e}
      + condInfo S {c} {d} {b, e} + condInfo S {c, d} {e} {a, b} := by
    repeat' with_reducible apply add_nonneg
    all_goals exact I _ _ _ (by simp [distinct, @eq_comm _ e, @eq_comm _ _ a, @eq_comm _ c b, @eq_comm _ d b, @eq_comm _ d c])
  simp only [info, condInfo, condEntropy, union_empty, h.empty] at ten ⊢
  simp only [insert_eq, union_assoc, union_comm, union_left_comm] at ten ⊢
  linarith

/-- The same with its terms collected, (7.4). The entropy of cd has cancelled. -/
theorem five_systems_collected {a b c d e : α} (distinct : [a, b, c, d, e].Nodup) :
    0 ≤ S {a, c} + S {a, d} + S {b, c} + S {b, d} + 3 * S {a, b, c, d} - 2 * S {c} - 2 * S {d} - S {a, b} - S {a, c, d}
      - S {b, c, d} + 2 * S {c, e} + 2 * S {d, e} - S {e} - 3 * S {c, d, e} - 3 * condEntropy S {a, b} {c, d, e} := by
  have five := h.five_systems distinct
  simp only [info, condInfo, condEntropy, union_empty, h.empty] at five ⊢
  simp only [insert_eq, union_assoc, union_comm, union_left_comm] at five ⊢
  linarith

end QuantumEntropy.Basic
