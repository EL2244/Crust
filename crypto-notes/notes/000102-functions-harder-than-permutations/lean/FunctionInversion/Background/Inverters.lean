import FunctionInversion.Definitions
import FunctionInversion.Background.Probability

/-! # Writing the advice in bits, and computing a success probability -/

noncomputable section
namespace FunctionInversion
open Cryptography

variable {M N S T : ℕ}

/-- Notes of any kind can be written as `S` bits of advice, if there are at most `2 ^ S` possibilities for them. -/
theorem Inverter.exists_of_notes {Notes : Type} [Fintype Notes] [Nonempty Notes] (few : Fintype.card Notes ≤ 2 ^ S)
    (notes : (Fin M → Fin N) → Notes) (search : Notes → Fin N → QueryAlg (Fin M) (Fin N) (Fin M))
    (queries : ∀ a y, (search a y).AtMost T) :
    ∃ A : Inverter M N S T, ∀ f y, A.output f y = (search (notes f) y).run f := by
  obtain ⟨write⟩ : Nonempty (Notes ↪ (Fin S → Bool)) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  obtain ⟨read, read_write⟩ := write.injective.hasLeftInverse
  exact ⟨⟨fun f => write (notes f), fun bits => search (read bits), fun _ => queries _⟩,
    fun f y => by simp only [Inverter.output, read_write (notes f)]⟩

theorem success_eq_ex_pr [NeZero M] (𝒜 : Law (Inverter M N S T)) (F : Law (Fin M → Fin N)) :
    success 𝒜 F = 𝐄 A ∼ 𝒜, 𝐄 f ∼ F, Pr[x : Fin M | f (A.output f (f x)) = f x] := rfl

end FunctionInversion
