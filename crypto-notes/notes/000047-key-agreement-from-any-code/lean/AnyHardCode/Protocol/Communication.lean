import AnyHardCode.Protocol.Lengths
import AnyHardCode.Protocol.Simulation

/-! # The number of bits that the parties send

Each message is a table, with a few more bits for its kind and its round. The number of an attempt takes `O(K)` bits. -/

noncomputable section
namespace AnyHardCode.Run
open Complexity

variable (ι : Type) [Finite ι] [Coded ι]

/-- A table with `k` bits for each attempt and each of its copies. -/
theorem exists_length_tables : ∃ c : ℕ, ∀ {K k : ℕ} {X : Type} [Coded X] (f : Fin K × ι → X),
    (∀ s, codeLength (f s) ≤ k) → codeLength f ≤ c * ((K + 1) * (k + K + 1)) := by
  obtain ⟨c, index⟩ := Finite.exists_le (codeLength : ι → ℕ)
  refine ⟨Nat.card ι * (c + 2) + 1, fun {K k X} _ f short => ?_⟩
  grw [Length.table (k := 2 * K + c + k) fun (a, i) => by linarith [Length.pair a i, Length.fin a, index i, short (a, i)]]
  rw [Nat.card_prod, Nat.card_fin]
  ring_nf
  omega

/-- A table with an element of a fixed finite type for each attempt. -/
theorem exists_length_bits : ∃ c : ℕ, ∀ {K : ℕ} (f : Fin K → ι), codeLength f ≤ c * ((K + 1) * (K + 1)) := by
  obtain ⟨c, entry⟩ := Finite.exists_le (codeLength : ι → ℕ)
  refine ⟨c + 2, fun {K} f => ?_⟩
  grw [Length.table (k := 2 * K + c) fun a => add_le_add (Length.fin a).le (entry _), Nat.card_fin]
  ring_nf
  omega

/-- A transcript has `O(K)` copies of the top and of each round. -/
theorem exists_fits : ∃ C : ℕ, ∀ {m K : ℕ} {D M Q R A B : Type} [Coded D] [Coded Q] [Coded R] (S : Staircase m D M Q R)
    (T : Attempt m ι A B) {top : ℕ} {size : Fin m → ℕ}, S.Fits top size →
      (conversation K S T).Fits (C * (K + 1) * (top + ∑ j, size j + (m + 1) * (m + K + 1))) := by
  obtain ⟨c, table⟩ := exists_length_tables ι
  obtain ⟨c₁, announcements⟩ := exists_length_bits (ι → F2)
  obtain ⟨c₂, decisions⟩ := exists_length_bits Bool
  obtain ⟨c₃, encrypted⟩ := exists_length_bits (Option F2)
  refine ⟨2 * c + c₁ + c₂ + c₃ + 50, fun {m K D M Q R A B} _ _ _ S T top size fits o possible => ?_⟩
  simp only [sessions_conversation, session, fromRound_zero, Law.bind_eq, Law.pure_eq, Law.bind_pure_comp, Law.mem_support_bind,
    Law.mem_support_map, Law.mem_support_pi] at possible
  obtain ⟨key, -, w, -, first, written, _, ⟨l, drawn, rfl⟩, rfl⟩ := possible
  have rounds (j) : codeLength (l j) ≤ 2 * c * (K + 1) * size j + (2 * c * (K + 1) * (K + 1) + 4 * m + 16) + 1 := by
    obtain ⟨x, exchanged, eq⟩ := Law.mem_support_map.1 (drawn j)
    have short (s) := fits.2 j _ _ _ (Law.mem_support_pi.1 exchanged s)
    simp only [← eq, Length.cons, Length.nil, Length.inl, Length.inr, Length.pair]
    linarith [Length.fin j, table _ fun s => le_of_add_le_left (short s), table _ fun s => le_of_add_le_right (short s)]
  simp only [Length.cons, Length.inl]
  grw [(Nat.le_succ _).trans (Length.append ..).le, Length.flatten_ofFn rounds, table first fun s => fits.1 _ _ (written s)]
  simp only [closing, Length.cons, Length.nil, Length.inl, Length.inr]
  grw [announcements, decisions, encrypted, Finset.sum_add_distrib, ← Finset.mul_sum, Fin.sum_const, smul_eq_mul]
  ring_nf
  omega

end AnyHardCode.Run
