import BlockCiphers.LargeSBoxes.Notions
import ManyRounds.Cipher.Prediction
import ManyRounds.Cipher.Strings

/-! # The first ingredient, in the terms of the scheme -/

noncomputable section
namespace ManyRounds
open Pke Function Classical
open BlockCiphers.LargeSBoxes (HardToPredict UnpredictableSumAt)

variable {Key X : Type} [Finite Key] [Nonempty Key] [Fintype X] [AddCommGroup X] [Bits X] [LinearBits X]
  {E : Key → X → X} {q M Z : ℕ}

theorem PairsLookUniform.hardToPredict (secure : PairsLookUniform E q (Z + 1)) (enough : M + 1 ≤ q)
    (birthday : 200 * q ^ 2 ≤ Fintype.card X) (o : Idx X) {l : ℕ} (hl : 8 ≤ l) :
    HardToPredict (fun key p => bit o (E key p)) M l Z := by
  intro A small
  rw [Pke.pr_unif_prod]
  have : (1 / l : ℝ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hl)
  exact le_trans (by linarith) (secure.mispredicts enough (le_trans (by gcongr) birthday) o small)

/-- A short sum of products that is hard to predict, in the form in which the scheme wants it. -/
theorem unpredictableSumAt {D u m k z z' c : ℕ} {K : BinaryField u} {f : Key → State D K → F2}
    (sum : IsSumOfProducts f m k z') (few : m ≤ 2 ^ z) (narrow : z' ≤ z) (hard : HardToPredict f M (2 ^ z) Z) :
    UnpredictableSumAt k z M Z c := by
  obtain ⟨reads, sum⟩ := sum
  choose table sum using sum
  exact ⟨Key, inferInstance, inferInstance, State D K, inferInstance, inferInstance, inferInstance, f,
    ⟨Fin m, inferInstance, z', fun x i a b => bit (reads i a b) x, table, by simpa using few, narrow,
      IsProj.hasCirc fun ⟨i, a, b, _⟩ => Or.inl ⟨reads i a b, rfl⟩, sum⟩, hard⟩

end ManyRounds
