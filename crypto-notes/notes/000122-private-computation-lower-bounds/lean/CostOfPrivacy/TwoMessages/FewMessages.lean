import CostOfPrivacy.Counting.Compression

/-!
# A party with few messages (Theorem 10.2, Step 1)

Fix randomness on which the referee is mostly right. If one party has far fewer messages than inputs, the referee's
answers form a table with few distinct lines, and that compresses the function. Privacy plays no part here.
-/

namespace CostOfPrivacy.TwoMessages

open Finset Function

variable {n s : ℕ} {γ δ : ℝ}

/-- Which party has few messages, its message on each input, and the output for each of its messages and each input
of the other party. -/
abbrev FewLines (n s : ℕ) := Fin 2 × (Str n → Fin s) × (Fin s × Str n → Bit)

def FewLines.decode (d : FewLines n s) : Table (Inputs 2 n) := fun x b => b = d.2.2 (d.2.1 (x d.1), x (d.1 + 1))

theorem card_fewLines (hs : s ≤ 2 ^ n) : Nat.card (FewLines n s) ≤ 2 ^ (1 + n * 2 ^ n + s * 2 ^ n) :=
  calc Nat.card (FewLines n s) = 2 * (s ^ 2 ^ n * 2 ^ (s * 2 ^ n)) := by simp [FewLines]
    _ ≤ 2 * ((2 ^ n) ^ 2 ^ n * 2 ^ (s * 2 ^ n)) := by gcongr
    _ = _ := by rw [pow_add, pow_add, pow_one, ← pow_mul, mul_assoc]

/-- For some value of the randomness, the referee errs on at most a `δ` fraction of the inputs. -/
theorem exists_mostly_right {π : PSM 2 n} {f : Fn 2 n} (correct : π.Correct f δ) :
    ∃ r, (#{x | π.dec (fun i => π.enc i (x i) r) ≠ f x} : ℝ) ≤ δ * (2 ^ n) ^ 2 := by
  obtain ⟨r, hr⟩ := π.rand.exists_le_ex fun r => #{x | π.dec (fun i => π.enc i (x i) r) ≠ f x}
  refine ⟨r, hr.trans ?_⟩
  rw [Law.ex_card_filter]
  refine (sum_le_sum fun x _ => correct x).trans_eq ?_
  rw [sum_const, card_univ, card_inputs, nsmul_eq_mul]; push_cast; ring

/-- Few functions have a protocol in which some party has at most `s` messages, if `s` is well below `2ⁿ`. -/
theorem few_messages_rare (pos : 0 < γ) (le : γ ≤ 1) (hδ : δ ≤ 1 / (2 + γ)) (hs : s ≤ 2 ^ n)
    (room : 1 + n * 2 ^ n + s * 2 ^ n + n ≤ γ ^ 2 / 18 * (2 ^ n) ^ 2) :
    fraction (fun f => ∃ π : PSM 2 n, π.Correct f δ ∧ ∃ i, Nat.card (π.Msg i) ≤ s) ≤ 2 ^ (-n : ℝ) := by
  refine (fraction_mono ?_).trans
    ((worth_noisy pos le).incompressible (isCode_bits (card_fewLines hs)) FewLines.decode n)
  rintro f ⟨π, correct, i, few⟩
  obtain ⟨r, hr⟩ := exists_mostly_right correct
  have : Nonempty (π.Msg i) := ⟨π.enc i 0 r⟩
  have := Fintype.ofFinite (π.Msg i)
  obtain ⟨number⟩ : Nonempty (π.Msg i ↪ Fin s) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  let d : FewLines n s :=
    (i, fun y => number (π.enc i y r), fun p => π.dec (update (fun j => π.enc j p.2 r) i (invFun number p.1)))
  have decodes (x b) : d.decode x b ↔ b = π.dec fun j => π.enc j (x j) r := by
    refine Eq.congr_right (congrArg π.dec (update_eq_iff.2 ⟨leftInverse_invFun number.injective _, fun j hj => ?_⟩))
    exact congrArg (fun j' => π.enc j (x j') r) ((by decide : ∀ i j : Fin 2, j ≠ i → i + 1 = j) i j hj)
  have everywhere : (#(filled d.decode) : ℝ) = (2 ^ n) ^ 2 := by
    rw [show filled d.decode = univ by ext; simp [decodes], card_univ, card_inputs]; push_cast; rfl
  refine ⟨d, ?_, by rw [everywhere]; push_cast; exact room⟩
  rw [everywhere, show wrong d.decode f = ({x | π.dec (fun i => π.enc i (x i) r) ≠ f x} : Finset _) by
    ext; simp [decodes]]
  exact hr.trans (mul_le_mul_of_nonneg_right hδ (by positivity))

end CostOfPrivacy.TwoMessages
