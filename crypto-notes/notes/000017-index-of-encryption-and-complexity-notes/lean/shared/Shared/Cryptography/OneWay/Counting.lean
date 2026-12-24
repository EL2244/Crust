import Shared.Complexity.Circuit.Majority

/-! # Circuits that count votes and take inner products -/

noncomputable section
namespace Cryptography
open Complexity Finset

variable {α ι : Type} [Bits α] [Fintype ι] {s m : ℕ}

/-- Any function of the number of ones among the outputs of at most `m` circuits. -/
theorem hasCirc_count {b : ι → α → F2} (hb : ∀ l, HasCirc (b l) s) (hm : Fintype.card ι ≤ m) (φ : ℕ → F2) :
    HasCirc (fun x => φ #{l | b l x = 1}) (m * s + (m + 2) ^ 3) := by
  obtain ⟨d, lt, digits, values⟩ : ∃ d, m < 2 ^ d ∧ d ≤ m + 1 ∧ 2 ^ d ≤ 2 * (m + 1) := by
    refine ⟨Nat.log 2 m + 1, Nat.lt_pow_succ_log_self one_lt_two m, Nat.succ_le_succ (Nat.log_le_self 2 m), ?_⟩
    have := Nat.pow_log_le_add_one 2 m
    omega
  refine (((HasCirc.table fun z : Fin d → F2 => φ (num z)).comp (hasCirc_bin_card univ (fun l _ => hb l) d)).congr
    fun x => ?_).mono ?_
  · rw [num_bin (((card_le_univ _).trans hm).trans_lt lt)]
  · calc _ = 2 ^ d * (d + 2) + Fintype.card ι * (s + d * (d + 2)) := by simp
      _ ≤ 2 * (m + 1) * (m + 1 + 2) + m * (s + (m + 1) * (m + 1 + 2)) := by gcongr
      _ ≤ _ := by nlinarith

theorem hasCirc_majority_of {b : ι → α → F2} (hb : ∀ l, HasCirc (b l) s) (hm : Fintype.card ι ≤ m) :
    HasCirc (fun x => majority fun l => b l x) (m * s + (m + 2) ^ 3) :=
  hasCirc_count hb hm fun c => if Fintype.card ι < 2 * c then 1 else 0

/-- The majority is `c` unless at most half of the votes are for `c`. -/
theorem two_mul_card_le_of_majority_ne {x : ι → F2} {c : F2} (h : majority x ≠ c) :
    2 * #{l | x l = c} ≤ Fintype.card ι := by
  have le := card_le_of_majority_ne h
  have total := card_filter_add_card_filter_not (s := univ) fun l => x l = c
  rw [card_univ] at total
  omega

theorem hasCirc_const_dotProduct (r : ι → F2) {x : α → ι → F2} (hx : IsProj x) :
    HasCirc (fun a => r ⬝ᵥ x a) (Fintype.card ι) :=
  (HasCirc.sum univ fun i _ => (((IsProj.apply i).comp hx).const_mul (r i)).hasCirc (s := 0)).mono (by simp)

theorem hasCirc_dotProduct_of_isProj {r x : α → ι → F2} (hr : IsProj r) (hx : IsProj x) :
    HasCirc (fun a => r a ⬝ᵥ x a) (2 * Fintype.card ι) :=
  (HasCirc.sum univ fun i _ => IsProj.op (· * ·) ((IsProj.apply i).comp hr) ((IsProj.apply i).comp hx)).mono
    (by simp [mul_comm])

/-- A circuit that outputs a candidate whose test succeeds, if there is one. -/
theorem exists_hasCirc_passing {β : Type} [Bits β] [Nonempty β] {t : ℕ} {test : ι → α → F2} {A : ι → α → β}
    (ht : ∀ j, HasCirc (test j) t) (hA : ∀ j, HasCirc (A j) s) :
    ∃ B, HasCirc B (Fintype.card ι * (t + s + 3 * len β)) ∧ ∀ x, (∃ j, test j x = 1) → ∃ j, test j x = 1 ∧ B x = A j x := by
  suffices ∀ T : Finset ι, ∃ B, HasCirc B (#T * (t + s + 3 * len β)) ∧
      ∀ x, (∃ j ∈ T, test j x = 1) → ∃ j, test j x = 1 ∧ B x = A j x by simpa using this univ
  intro T
  induction T using Finset.cons_induction with
  | empty => exact ⟨_, (IsProj.const (Classical.arbitrary β)).hasCirc, by simp⟩
  | cons i T _ ih =>
    obtain ⟨B, small, passes⟩ := ih
    refine ⟨_, ((ht i).ite (hA i) small).mono (by rw [card_cons, add_one_mul]; omega), fun x ⟨j, mem, hj⟩ => ?_⟩
    split_ifs with h
    · exact ⟨i, h, rfl⟩
    · exact passes x ⟨j, (mem_cons.1 mem).resolve_left fun e => h (e ▸ hj), hj⟩

end Cryptography
