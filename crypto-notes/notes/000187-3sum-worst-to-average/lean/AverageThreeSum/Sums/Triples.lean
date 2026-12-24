import AverageThreeSum.Definitions.Problems

/-! # Triples of positions -/

namespace AverageThreeSum

variable {n : ℕ} {Γ : Type} [AddCommGroup Γ]

theorem tripleSum_eq (h : Fin n → Γ) (I : Triple n) : tripleSum Γ n h I = h (I.val 0) + h (I.val 1) + h (I.val 2) :=
  Fin.sum_univ_three _

theorem Triple.strictMono (I : Triple n) : StrictMono I.val := Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_two.2 I.2)

theorem Triple.injective (I : Triple n) : Function.Injective I.val := I.strictMono.injective

/-- A triple is a set of three positions. -/
def Triple.positions : Triple n ≃ Set.powersetCard (Fin n) 3 :=
  .trans (β := Fin 3 ↪o Fin n)
    { toFun I := .ofStrictMono I.val I.strictMono
      invFun f := ⟨f, by simp, by simp⟩ }
    Set.powersetCard.ofFinEmbEquiv

theorem Triple.mem_positions (I : Triple n) (u : Fin n) : u ∈ positions I ↔ ∃ t, I.val t = u :=
  Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range ..

/-- A triple has a position outside any other triple. -/
theorem Triple.exists_outside {I I' : Triple n} (ne : I ≠ I') : ∃ t, ∀ t', I'.val t' ≠ I.val t := by
  simpa [mem_positions] using (Set.powersetCard.exists_mem_notMem_iff_ne ..).1 (positions.injective.ne ne)

/-- Three different positions can be put in order. -/
theorem exists_triple (h : Fin n → Γ) {i j k : Fin n} (distinct : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
    ∃ I, tripleSum Γ n h I = h i + h j + h k := by
  have sorted {a b c : Fin n} (lt : a < b ∧ b < c) (eq : h a + h b + h c = h i + h j + h k) :
      ∃ I, tripleSum Γ n h I = h i + h j + h k := ⟨⟨![a, b, c], lt⟩, (tripleSum_eq ..).trans eq⟩
  obtain lt | lt | lt | lt | lt | lt : (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨
      (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨ (k < j ∧ j < i) := by omega
  all_goals exact sorted lt (by abel)

theorem card_triple (n : ℕ) : Fintype.card (Triple n) = n.choose 3 := by
  rw [Fintype.card_eq_nat_card, Nat.card_congr Triple.positions, Set.powersetCard.card, Nat.card_fin]

theorem six_mul_card_triple (n : ℕ) : 6 * Fintype.card (Triple n) = n * (n - 1) * (n - 2) := by
  rw [card_triple, show 6 = Nat.factorial 3 from rfl, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Nat.descFactorial, Nat.sub_zero]
  ring

theorem card_triple_le (n : ℕ) : Fintype.card (Triple n) ≤ n ^ 3 := (Fintype.card_subtype_le _).trans_eq (by simp)

theorem cube_le_card_triple (three : 3 ≤ n) : n ^ 3 ≤ 27 * Fintype.card (Triple n) := by
  have count := six_mul_card_triple n
  have := Nat.mul_le_mul_left n (Nat.mul_le_mul (show 2 * n ≤ 3 * (n - 1) by omega) (show n ≤ 3 * (n - 2) by omega))
  generalize n - 1 = a, n - 2 = b at *
  linarith

theorem nonempty_triple (three : 3 ≤ n) : Nonempty (Triple n) :=
  ⟨⟨Fin.castLE three, Nat.zero_lt_one, Nat.one_lt_two⟩⟩

end AverageThreeSum
