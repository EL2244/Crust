import EKEM.Correctness.Equations

/-! # A failure yields four codewords (Step 2 of Proposition 10.3)

Call a quarter exact if the message solves its equations. If the message is no candidate, then another message solves
the equations of all the exact quarters. Each quarter, exact or not, then gives a codeword with prescribed zeros. -/

noncomputable section
namespace EKEM
open Module Finset

/-- The four quarters. Opposite ones have indices that differ by two. -/
def quarter (J I : Finset (Fin n)) : Fin 4 → Finset (Fin n) := ![I ∩ J, I ∩ Jᶜ, Iᶜ ∩ Jᶜ, Iᶜ ∩ J]

/-- The codewords of (10.3). Here `X` is the set of exact quarters, and `K` is the difference of the two messages. -/
structure Quadruple (C : Submodule F Word) (J I : Finset (Fin n)) (X : Finset (Fin 4)) (K : Message) (u u' : Word)
    (v : Fin 4 → Word) : Prop where
  left : u ∈ C ⊓ halfSpace (if 1 ∈ X then J else Jᶜ)
  right : u' ∈ C ⊓ halfSpace (if 3 ∈ X then Jᶜ else J)
  mem j : v j ∈ C
  zeros j : v j ∈ vanishing (if j ∈ X then quarter J I j else quarter J I (j + 2))
  blocks j : (v j).2 = (block₁ (![0, u, 0, u'] j), messageVector (if j ∈ X then K else 0))
  ne : ∀ j ∉ X, v j ≠ ![0, u, 0, u'] j

def HasQuadruple (J I : Finset (Fin n)) (C : Submodule F Word) : Prop :=
  ∃ X K u u' v, K ≠ 0 ∧ Quadruple C J I X K u u' v

/-- A message is a candidate if no other solves the equations of all the quarters that it solves. -/
theorem mem_candidates {S : Spaces} {a : Block → Block} {K : Message}
    (unique : ∀ K', (∀ j, S.Solves a K j → S.Solves a K' j) → K' = K) : K ∈ S.candidates a := by
  classical
  have sets : ∀ a b c d : Bool, ∃ X < 16, ∀ j : Fin 4, Nat.testBit X j = ![a, b, c, d] j := by decide
  obtain ⟨X, lt, bits⟩ := sets (S.Solves a K 0) (S.Solves a K 1) (S.Solves a K 2) (S.Solves a K 3)
  have exact (j : Fin 4) : X.testBit j ↔ S.Solves a K j := by rw [bits]; fin_cases j <;> exact decide_eq_true_iff
  have nonempty : X ≠ 0 := by
    rintro rfl
    have := unique (K + 1) fun j hj => by simpa using (exact j).2 hj
    simpa using congrFun this ⟨0, by simp [κ_eq]⟩
  have spec (K') : (∀ j : Fin 4, X.testBit j → S.Solves a K' j) ↔ K' = K := by
    simp only [exact]
    exact ⟨unique K', fun eq _ h => eq ▸ h⟩
  exact List.mem_filterMap.2 ⟨X, List.mem_range'_1.2 (by omega),
    solution_eq_some spec fun K' h => (spec K').1 ((h K').2 rfl)⟩

variable {C : Submodule F Word} {θ : Word} {A A' J I : Finset (Fin n)} {K K' : Message} {p : Prop} [Decidable p]

theorem exists_word_shared (hC : C.SelfDual) (exact : p ↔ SolvesShared C θ A A' K K)
    (other : p → SolvesShared C θ A A' K K') :
    ∃ v ∈ C, v ∈ vanishing (if p then A' ∩ A else A'ᶜ ∩ Aᶜ) ∧ v.2 = (0, messageVector (if p then K' - K else 0)) ∧
      (¬ p → v ≠ 0) := by
  by_cases h : p
  · simpa only [h, ite_true, not_true, false_imp_iff, and_true] using exists_of_ambiguous_shared hC (exact.1 h) (other h)
  · simpa only [h, ite_false, not_false_iff, true_imp_iff, messageVector_zero] using
      exists_of_false_shared (mt exact.2 h)

theorem exists_word_mixed (hC : C.SelfDual) (exact : p ↔ SolvesMixed C θ A A' K K)
    (other : p → SolvesMixed C θ A A' K K') :
    ∃ u ∈ C ⊓ halfSpace (if p then A else Aᶜ), ∃ v ∈ C, v ∈ vanishing (if p then A' ∩ Aᶜ else A'ᶜ ∩ A) ∧
      v.2 = (block₁ u, messageVector (if p then K' - K else 0)) ∧ (¬ p → v ≠ u) := by
  by_cases h : p
  · simpa only [h, ite_true, not_true, false_imp_iff, and_true] using exists_of_ambiguous_mixed hC (exact.1 h) (other h)
  · simpa only [h, ite_false, not_false_iff, true_imp_iff, messageVector_zero] using exists_of_false_mixed (mt exact.2 h)

variable (C θ J I K) in
/-- The ciphertext when the two public codes are the same. -/
def plainSpaces : Spaces := ⟨sent C θ J I K, sent C θ Jᶜ Iᶜ K, join (withPad C θ) J (withPad C θ) Jᶜ⟩

/-- The last quarter is the mixed quarter of the other two halves. -/
theorem solves_last : (plainSpaces C θ J I K).Solves id K' 3 ↔ SolvesMixed C θ Jᶜ Iᶜ K K' := by
  rw [SolvesMixed, compl_compl]
  exact ⟨fun h y y' τ s mem mem' => (sub_eq_add_neg ..).trans (h y y' τ _ mem (swap_mem_join mem')),
    fun h y y' τ s mem mem' => (sub_neg_eq_add ..).symm.trans (h y y' τ _ mem (swap_mem_join mem'))⟩

theorem hasQuadruple_of_failure (hC : C.SelfDual) (fail : K ∉ (plainSpaces C θ J I K).candidates id) :
    HasQuadruple J I C := by
  classical
  obtain ⟨K', hK'⟩ := not_forall.1 (mt mem_candidates fail)
  obtain ⟨other, ne⟩ := Classical.not_imp.1 hK'
  obtain ⟨X, exact⟩ : ∃ X : Finset (Fin 4), ∀ j, j ∈ X ↔ (plainSpaces C θ J I K).Solves id K j :=
    ⟨univ.filter ((plainSpaces C θ J I K).Solves id K), by simp⟩
  have other (j) (hj : j ∈ X) := other j ((exact j).1 hj)
  have v₀ := exists_word_shared (θ := θ) (A := J) (A' := I) (K := K) (K' := K') hC (exact 0) (other 0)
  have v₂ := exists_word_shared (θ := θ) (A := Jᶜ) (A' := Iᶜ) (K := K) (K' := K') hC (exact 2) (other 2)
  obtain ⟨u, hu, v₁⟩ := exists_word_mixed (θ := θ) (A := J) (A' := I) (K := K) (K' := K') hC (exact 1) (other 1)
  obtain ⟨u', hu', v₃⟩ := exists_word_mixed hC ((exact 3).trans solves_last) fun h => solves_last.1 (other 3 h)
  simp only [compl_compl] at v₂ v₃ hu'
  have all : ∀ j, ∃ v ∈ C, v ∈ vanishing (if j ∈ X then quarter J I j else quarter J I (j + 2)) ∧
      v.2 = (block₁ (![0, u, 0, u'] j), messageVector (if j ∈ X then K' - K else 0)) ∧ (j ∉ X → v ≠ ![0, u, 0, u'] j)
    | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  choose v mem zeros blocks new using all
  exact ⟨X, _, u, u', v, sub_ne_zero.2 ne, hu, hu', mem, zeros, blocks, new⟩

end EKEM
