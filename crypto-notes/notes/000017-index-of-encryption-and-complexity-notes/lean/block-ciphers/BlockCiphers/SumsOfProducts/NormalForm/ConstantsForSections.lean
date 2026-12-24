import BlockCiphers.SumsOfProducts.NormalForm.GreedyCodes
import BlockCiphers.SumsOfProducts.NormalForm.SectionsFromCaching
import Foundations.Bits.Degree
import Foundations.Math.Span
import Foundations.Math.TwoPow

/-! For all large `w` there are a section for the symbols at one position and a list code with lists of constant
size for the labels (`exists_section_listCode`). The stored spaces and the spans of the shares have dimension at
most `w`, and the numbers of classes and code symbols are polynomial in `w`. -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open Finset Module

/-- Sections at a single place with dimensions at most `w`, for at most `W ^ Λ` columns, where `W = w ^ a`. -/
theorem exists_section_pow {a : ℕ} (ha : 0 < a) (Λ : ℕ) : ∃ a' : ℕ, 0 < a' ∧ ∀ q : ℕ, 0 < q → ∃ Y E : ℕ,
    ∀ P : ℕ, ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ (C : Type) [Fintype C] [DecidableEq C], Fintype.card C ≤ (w ^ a) ^ Λ →
      ∃ β N : ℕ, w ^ a ≤ 2 ^ (Y * β) ∧ q ^ β ≤ (w ^ a) ^ (2 * (Λ + 2)) ∧ P * (q + 1) ^ β ≤ w ∧ 0 < N ∧
        N ≤ (w ^ a) ^ E ∧ ∃ σ : Section C (Fin P) q β a' (Fin N), ∀ s, finrank F2 (σ.D s) ≤ w := by
  obtain ⟨a', ha', h⟩ := exists_section (a * (Λ + 2))
  refine ⟨a', ha', fun q hq => ?_⟩
  obtain ⟨Y, E, h⟩ := h q hq
  refine ⟨Y, (Λ + 2) * E, fun P => ?_⟩
  obtain ⟨n₀, h⟩ := h (Fin P)
  refine ⟨n₀ + 2, fun w hw C _ _ hC => ?_⟩
  have hW : w ≤ w ^ a := Nat.le_self_pow ha.ne' w
  have hlo : w ^ a ≤ Fintype.card (C ⊕ Fin (w ^ a)) := by simp
  have hhi : Fintype.card (C ⊕ Fin (w ^ a)) ≤ (w ^ a) ^ (Λ + 2) := by
    have h1 : (w ^ a) ^ Λ ≤ (w ^ a) ^ (Λ + 1) := Nat.pow_le_pow_right (by omega) Λ.le_succ
    have h2 : w ^ a ≤ (w ^ a) ^ (Λ + 1) := Nat.le_self_pow Λ.succ_ne_zero _
    have h3 : (w ^ a) ^ (Λ + 1) * 2 ≤ (w ^ a) ^ (Λ + 2) := Nat.mul_le_mul_left _ (by omega)
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hroot {x : ℕ} (hx : x ^ (a * (Λ + 2)) ≤ Fintype.card (C ⊕ Fin (w ^ a))) : x ≤ w :=
    (Nat.pow_le_pow_iff_left (by positivity)).1 (hx.trans (hhi.trans_eq (pow_mul _ _ _).symm))
  obtain ⟨β, hβ, hqβ, hP, σ, hσ⟩ := h (C ⊕ Fin (w ^ a)) (by omega)
  refine ⟨β, _, hlo.trans hβ, hqβ.trans ?_, by simpa using hroot hP, Nat.pow_pos (by omega), ?_,
    σ.comap .inl, fun s => (Submodule.finrank_map_le _ _).trans (hroot (hσ s))⟩
  · rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hhi 2
  · rw [pow_mul]
    exact Nat.pow_le_pow_left hhi E

/-- A section for the symbols at a single place and a list code for the labels over all digits, along with the
counts and dimensions that pass to the family of lists and the family of fibre windows. -/
theorem exists_section_listCode {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (Λ : ℕ) : ∃ Λ₁ c L₀ : ℕ, ∀ P : ℕ, ∃ Λ₂ w₀ : ℕ,
    ∀ w ≥ w₀, ∀ (C : Type) [Fintype C] [DecidableEq C], Fintype.card C ≤ (w ^ a) ^ Λ →
    ∃ (q β a' N : ℕ) (_ : NeZero q) (σ : Section C (Fin P) q β a' (Fin (N + 1))),
      Fintype.card (C × Fin (N + 1)) ≤ (w ^ a) ^ Λ₁ ∧ Fintype.card (Fin P → Fin β → Fin q) ≤ (w ^ a) ^ Λ₂ ∧
      (∀ t : C × Fin (N + 1), finrank F2 (Submodule.span F2 (Set.range
        fun x : Fin P × (Fin β → Option (Fin q)) => σ.z t.1 t.2 x.1 x.2)) ≤ w) ∧ (∀ s, finrank F2 (σ.D s) ≤ w) ∧
      ∀ l n : ℕ, n ^ c ≤ (w ^ a) ^ l → ∃ code : Fin n → Fin l × Fin β → Fin q,
        ∀ ω : Fin l × Fin β → Option (Fin q), #{s | l * β < a' * b * #{x | ω x = some (code s x)}} ≤ L₀ := by
  obtain ⟨a', ha', hsec⟩ := exists_section_pow ha Λ
  obtain ⟨q, L, hq, hcode⟩ := exists_listCode (Nat.mul_pos ha' hb)
  obtain ⟨Y, E, hsec⟩ := hsec q hq
  refine ⟨Λ + E, Y + 1, L, fun P => ?_⟩
  obtain ⟨w₀, hsec⟩ := hsec P
  refine ⟨2 * (Λ + 2) * P, w₀, fun w hw C _ _ hC => ?_⟩
  obtain ⟨β, N, hW, hqβ, hP, hN, hNW, σ, hσ⟩ := hsec w hw C hC
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN.ne'
  refine ⟨q, β, a', N, ⟨hq.ne'⟩, σ, ?_, ?_, fun t => ?_, hσ, fun l n hn => ?_⟩
  · rw [pow_add, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul hC hNW
  · rw [pow_mul]
    simpa using Nat.pow_le_pow_left hqβ P
  · exact (finrank_range_le_card _).trans (by simpa using hP)
  · obtain ⟨code, hcode⟩ := hcode (Fin n) (Fin l × Fin β) <| by
      refine (Nat.pow_le_pow_iff_left Y.succ_ne_zero).1 ?_
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
      refine hn.trans ((pow_le_pow_mul hW l).trans ?_)
      exact Nat.pow_le_pow_right two_pos (Nat.le.intro (k := l * β) (by rw [Nat.succ_eq_add_one]; ring))
    exact ⟨code, by simpa using hcode⟩

/-- A bound on the number of fibres, each given by a word of symbols and a word of class values. -/
theorem card_words_mul_pow_le {C : Type} [Fintype C] {N W Λ : ℕ} (h : Fintype.card (C × Fin N) ≤ W ^ Λ) (l : ℕ) :
    Fintype.card (Fin l → C) * N ^ l ≤ W ^ (l * Λ) := by
  simpa [mul_pow] using card_fun_le_pow h l

end Pke.NormalForm
