import Vrf.Ring.Statement.Circuit
namespace Vrf.Ring
open Finset
variable {K : Type} {t : ℕ} {c : Fin t → ℕ}

theorem full_selector [CommRing K] [CharP K 2] (i : Digits c) (a : Fin t) (j : Fin (c a + 1)) :
    full (selector i : Sel c K) a j = if i a = j then 1 else 0 := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [full, Fin.snoc_last, selector]
    by_cases h : i a = Fin.last _
    · rw [if_pos h, Finset.sum_eq_zero, add_zero]
      intro j _; rw [if_neg]; rw [h]; exact (Fin.castSucc_lt_last j).ne'
    · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 h
      rw [if_neg h, Finset.sum_eq_single j, if_pos hj.symm, CharTwo.add_self_eq_zero]
      · intro b _ hb; rw [if_neg]; rw [← hj]; exact fun e => hb (Fin.castSucc_injective _ e).symm
      · simp
  · simp [full, selector]

theorem lookUp_selector [CommRing K] [CharP K 2] (T : Digits c → K) (i : Digits c) : lookUp T (selector i) = T i := by
  unfold lookUp
  rw [Finset.sum_eq_single i]
  · simp [full_selector]
  · intro b _ hb
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hb
    rw [Finset.prod_eq_zero (mem_univ a) (by rw [full_selector, if_neg (Ne.symm ha)]), mul_zero]
  · simp

theorem oneHot_selector [CommRing K] (i : Digits c) (p) : oneHot (selector i : Sel c K) p = 0 := by
  unfold oneHot selector
  split_ifs with h
  · rw [one_mul]; refine Finset.sum_eq_zero fun j hj => if_neg fun e => ?_
    have := congrArg Fin.val (h.symm.trans e)
    simp at this hj; omega
  · exact zero_mul _

theorem one_vector [Field K] {n : ℕ} (s : Fin n → K) (hb : ∀ j, s j * s j = s j)
    (h : ∀ (p : ℕ) (hp : p + 1 < n), s ⟨p + 1, hp⟩ * ∑ j with j.val ≤ p, s j = 0) :
    ∃ i : Fin (n + 1), ∀ j, s j = if i = j.castSucc then 1 else 0 := by
  have b01 : ∀ j, s j = 0 ∨ s j = 1 := fun j => by
    have : s j * (s j - 1) = 0 := by rw [mul_sub, hb, mul_one, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h)
  by_cases e : ∃ j, s j = 1
  · classical
    obtain ⟨a, ha, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n)) {j | s j = 1} e
    have key : ∀ m : ℕ, ∀ j : Fin n, j.val = m → j ≠ a → s j = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro j hj hne
        rcases b01 j with h0 | h1
        · exact h0
        · have hlt : a < j := lt_of_le_of_ne (not_lt.1 (hmin j h1)) hne.symm
          obtain ⟨p, hp⟩ : ∃ p, j.val = p + 1 := ⟨j.val - 1, by have : a.val < j.val := hlt; omega⟩
          have := h p (hp ▸ j.2)
          rw [show (⟨p + 1, hp ▸ j.2⟩ : Fin n) = j from Fin.ext hp.symm, h1, one_mul, Finset.sum_eq_single a] at this
          · exact absurd ((show s a = 1 from ha).symm.trans this) one_ne_zero
          · intro b hb hba; exact ih b.val (by simp at hb; omega) b rfl hba
          · intro hh; exact absurd (by simp; have : a.val < j.val := hlt; omega) hh
    refine ⟨a.castSucc, fun j => ?_⟩
    by_cases hj : j = a
    · subst hj; rw [if_pos rfl]; exact ha
    · rw [key _ j rfl hj, if_neg fun e => hj (Fin.castSucc_injective _ e).symm]
  · exact ⟨Fin.last _, fun j => by
      rw [if_neg (Fin.castSucc_lt_last j).ne']; exact (b01 j).resolve_right fun h => e ⟨j, h⟩⟩

theorem selectorExact : SelectorExact := fun K _ _ t c => ⟨fun s hb => ⟨fun h => by
  choose i hi using fun a => one_vector (s a) (hb a) fun p hp => h ⟨a, ⟨p, by omega⟩⟩
  exact ⟨i, funext fun a => funext (hi a)⟩, fun ⟨i, e⟩ p => e ▸ oneHot_selector i p⟩, lookUp_selector⟩

end Vrf.Ring
