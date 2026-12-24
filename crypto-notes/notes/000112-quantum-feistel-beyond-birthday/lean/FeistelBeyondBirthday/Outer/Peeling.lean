import FeistelBeyondBirthday.Definitions

/-! # Peeling in phases

Here a key is good if a small but noticeable part of every set of plaintexts reads entries alone, in two rounds in a row. Removing
all those members at once, and repeating, empties the set in few phases. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

namespace Outer
variable {G : Type} [AddCommGroup G] {r : ℕ}

/-- In round `h`, no other member of `T` reads the entry that `x` reads. -/
def Alone (key : Fin r → G → G) (T : Finset (G × G)) (h : ℕ) (x : G × G) : Prop :=
  ∀ x' ∈ T, x' ≠ x → entry key h x' ≠ entry key h x

open Classical in
/-- The members of `T` that are alone in two rounds in a row. -/
def loners (key : Fin r → G → G) (T : Finset (G × G)) : Finset (G × G) :=
  {x ∈ T | ∃ h, h + 1 < r ∧ Alone key T h x ∧ Alone key T (h + 1) x}

/-- In every set of at most `D` plaintexts, at least one member in `K` is a loner. -/
def Peels (key : Fin r → G → G) (D K : ℝ) : Prop := ∀ T : Finset (G × G), #T ≤ D → #T ≤ K * #(loners key T)

variable {key : Fin r → G → G} {T : Finset (G × G)} {D K K' : ℝ}

theorem mem_loners {x : G × G} :
    x ∈ loners key T ↔ x ∈ T ∧ ∃ h, h + 1 < r ∧ Alone key T h x ∧ Alone key T (h + 1) x := by
  simp only [loners, mem_filter]

theorem Peels.mono (good : Peels key D K) (hK : K ≤ K') : Peels key D K' := fun T hT => (good T hT).trans (by gcongr)

/-- Peeling takes about `K log |T|` phases. They are numbered backwards, so each plaintext is a loner among those of its own and
of lower phases. -/
theorem Peels.exists_phases (good : Peels key D K) (hK : 0 < K) {p : ℕ} (hD : #T ≤ D) (hp : #T < Real.exp (p / K)) :
    ∃ phase : G × G → ℕ, ∀ x ∈ T, phase x < p ∧ x ∈ loners key {x' ∈ T | phase x' ≤ phase x} := by
  classical
  induction p generalizing T with
  | zero =>
    rw [Nat.cast_zero, zero_div, Real.exp_zero] at hp
    exact ⟨0, fun x hx => (hp.not_ge (Nat.one_le_cast.2 (card_pos.2 ⟨x, hx⟩))).elim⟩
  | succ p ih =>
    have split : (#(T \ loners key T) : ℝ) + #(loners key T) = #T := by
      exact_mod_cast card_sdiff_add_card_eq_card fun x hx => (mem_loners.1 hx).1
    have shrinks : #(T \ loners key T) < Real.exp (p / K) :=
      calc (#(T \ loners key T) : ℝ) ≤ #T - #T / K := by linarith [(div_le_iff₀' hK).2 (good T hD)]
        _ = #T * (-(1 / K) + 1) := by ring
        _ ≤ #T * Real.exp (-(1 / K)) := by gcongr; exact Real.add_one_le_exp _
        _ < Real.exp ((p + 1 : ℕ) / K) * Real.exp (-(1 / K)) := by gcongr
        _ = Real.exp (p / K) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    obtain ⟨phase, hphase⟩ := ih ((Nat.cast_le.2 (card_le_card sdiff_subset)).trans hD) shrinks
    refine ⟨fun x => if x ∈ loners key T then p else phase x, fun x hx => ?_⟩
    by_cases first : x ∈ loners key T
    · obtain ⟨-, h, hr, alone, alone'⟩ := mem_loners.1 first
      exact ⟨by simp [first], mem_loners.2 ⟨mem_filter.2 ⟨hx, le_rfl⟩, h, hr,
        fun x' hx' => alone x' (mem_filter.1 hx').1, fun x' hx' => alone' x' (mem_filter.1 hx').1⟩⟩
    · obtain ⟨lt, loner⟩ := hphase x (mem_sdiff.2 ⟨hx, first⟩)
      have same : {x' ∈ T | (if x' ∈ loners key T then p else phase x') ≤ phase x} =
          {x' ∈ T \ loners key T | phase x' ≤ phase x} := by
        ext x'
        by_cases hx' : x' ∈ loners key T <;> simp [hx', lt]
      simp only [ite_eq_right first, same]
      exact ⟨by omega, loner⟩

end Outer

end FeistelBeyondBirthday
