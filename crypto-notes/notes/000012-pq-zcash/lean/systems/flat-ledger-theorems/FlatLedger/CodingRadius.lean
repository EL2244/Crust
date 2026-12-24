import FlatLedger.PaymentProofClaims
/-! Lemma 2 needs 2A ≥ l + k: at l = 5, k = 1, A = 2 over F_11 the bad multipliers have density 7/11 > 5/10. -/
open Finset Classical Polynomial TapeTheorems
namespace FlatLedger.PaymentProof
instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
theorem fit_pair {p q : ℕ} {u : ℕ → ZMod 11} : Fit (fun p => (p : ZMod 11)) 1 {p, q} u ↔ u p = u q := by
  constructor
  · rintro ⟨g, d, h⟩
    have e := eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.mp (by simpa using d))
    rw [← h p (by simp), ← h q (by simp), e, eval_C, eval_C]
  · exact fun e => ⟨C (u p), degree_C_lt, fun r hr => by
      rcases mem_insert.mp hr with rfl | hr
      exacts [eval_C, by rw [mem_singleton.mp hr, eval_C, e]]⟩
theorem radius_needed : ((#(range 5) : ℕ) : ℝ) / (Fintype.card (ZMod 11) - 1) <
    (Law.uniform (Unit → ZMod 11)).P (Bad (range 5) (fun p => (p : ZMod 11)) 1 2 (fun p => (p : ZMod 11) ^ 2) fun _ p => (p : ZMod 11)) := by
  rw [P_uniform]
  have k : ∀ p q : ℕ, p < 5 → q < 5 → p ≠ q → (p : ZMod 11) ≠ q → Bad (range 5) (fun p => (p : ZMod 11)) 1 2 (fun p => (p : ZMod 11) ^ 2)
      (fun (_ : Unit) p => (p : ZMod 11)) fun _ => -((p : ZMod 11) + q) := fun p q hp hq ne ne' =>
    ⟨{p, q}, by intro r hr; simp at hr ⊢; omega, by rw [card_pair ne], fit_pair.mpr (by simp; ring),
      .inr ⟨(), fun h => ne' (fit_pair.mp h)⟩⟩
  have s : 7 ≤ #{a : Unit → ZMod 11 | Bad (range 5) (fun p => (p : ZMod 11)) 1 2 (fun p => (p : ZMod 11) ^ 2) (fun _ p => (p : ZMod 11)) a} := by
    have i : Function.Injective fun (y : ZMod 11) (_ : Unit) => y := fun _ _ e => congrFun e ()
    have c : #(([(0, 1), (0, 2), (0, 3), (0, 4), (1, 4), (2, 4), (3, 4)].map fun z : ℕ × ℕ => -((z.1 : ZMod 11) + z.2)).toFinset) = 7 := by decide
    rw [← c, ← card_image_of_injective _ i]
    refine card_le_card fun a ha => ?_
    simp only [mem_image, List.mem_toFinset, List.mem_map] at ha
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rw [mem_filter]
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨mem_univ _, k _ _ (by omega) (by omega) (by omega) (by decide)⟩
  have s' := (Nat.cast_le (α := ℝ)).mpr s
  simp only [card_range, ZMod.card, Fintype.card_fun, Fintype.card_unit, pow_one]
  refine lt_of_lt_of_le (b := 7 / 11) (by norm_num) ?_
  push_cast
  exact div_le_div_of_nonneg_right (by convert s' using 1) (by norm_num)
end FlatLedger.PaymentProof
