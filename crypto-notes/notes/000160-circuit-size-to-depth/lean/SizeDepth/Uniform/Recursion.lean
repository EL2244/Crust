import SizeDepth.Uniform.Formula

/-! The three properties of the formula, its value, its cost and its uniformity, in the form in which machines use them. -/

noncomputable section

namespace SizeDepth

open Complexity

/-- **The uniform form of the main theorem.** Suppose that each of the bits `z 0, …, z (H⁴ - 1)` is computed from the input
and the earlier bits by uniform formulas of depth `O(d)`, where `d ≥ log H`. Then each of them is computed from the input
alone by uniform formulas in which a path passes `O(H d)` nodes and sums over `O(H³ d²)` bits. -/
theorem Definable.recursion {Ω ι : Type} [Coded ι] {e : Ω → Tree} {x : Ω → ι → Bool} {z : Ω → ℕ → Bool} {H d k : Ω → ℕ}
    (step : Definable (sub (ext e fun _ => Binary ℕ) fun p => p.2.val < H p.1 ^ 4) (fun p => z p.1.1 p.1.2.val = true) Empty
      (fun p => Sum.elim (x p.1.1) fun j : Binary ℕ => decide (j.val < p.1.2.val) && z p.1.1 j.val) (fun p => d p.1.1)
      fun _ => 0)
    (hH : BTime e H) (hd : PTime e d) (log : ∀ ω, H ω ≤ 2 ^ d ω) (hk : BTime e k) (lt : ∀ ω, k ω < H ω ^ 4) :
    Definable e (fun ω => z ω (k ω) = true) SumVariable x (fun ω => H ω * (d ω + 1)) fun ω => H ω ^ 3 * (d ω + 1) ^ 2 := by
  obtain ⟨F, c, uniform, decides, cost⟩ := step
  -- The steps form a program, which we continue by zeros. Its depth includes the constant `c`.
  let program (ω) : Program ι := fun n => if h : n < H ω ^ 4 then F ⟨⟨ω, ⟨n⟩⟩, h⟩ else 0
  let depth (ω) := d ω + c * (d ω + 1)
  have pos (ω) : 0 < H ω := Nat.pos_of_ne_zero fun zero => by simpa [zero] using lt ω
  have log' (ω) : H ω ≤ 2 ^ depth ω := (log ω).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..))
  have shallow (ω n s) : (program ω n).cost s ≤ s * depth ω := by
    simp only [program, depth]
    split
    exacts [(cost _ s).trans (Nat.le.intro (k := s * d ω) (by dsimp only; ring)), Nat.zero_le _]
  have computes (ω) : (program ω).Computes (x ω) fun n => decide (n < H ω ^ 4) && z ω n := fun n γ => by
    by_cases h : n < H ω ^ 4
    · have (j : ℕ) : (decide (j < n) && (decide (j < H ω ^ 4) && z ω j)) = (decide (j < n) && z ω j) := by grind
      simpa only [program, h, this, ↓reduceDIte, decide_true, Bool.true_and] using decides ⟨⟨ω, ⟨n⟩⟩, h⟩ γ
    · simp [program, h]
  refine ⟨fun ω => (Shape.balanced (H ω) (depth ω) (pos ω) (log' ω)).recycled (program ω) (k ω), 30000 * (c + 1) ^ 2,
    ?uniform, fun ω => ?correct, fun ω s => ?shallow⟩
  case correct => simpa [lt ω] using recycled_decides (pos ω) (log' ω) (shallow ω) (computes ω) (lt ω)
  case shallow =>
    calc _ ≤ _ := cost_recycled_le (pos ω) (log' ω) (shallow ω) _ s
      _ = 30000 * ((c + 1) * 1 * (s * (H ω * (d ω + 1))) + (c + 1) ^ 2 * (H ω ^ 3 * (d ω + 1) ^ 2)) := by simp only [depth]; ring
      _ ≤ 30000 * ((c + 1) * (c + 1) * (s * (H ω * (d ω + 1) + 1)) + (c + 1) ^ 2 * (H ω ^ 3 * (d ω + 1) ^ 2)) := by
        gcongr <;> omega
      _ = _ := by ring
  case uniform =>
    have hℓ : BTime e fun ω => indexBits (depth ω) := by dsimp only [depth]; polytime
    have hu : BTime e fun ω => wordBits (H ω) (depth ω) :=
      (BTime.const 3).powNat ((BTime.const 3).clog ((BTime.const 6).mulNat (hℓ.mulNat hH)))
    have hW : BTime e fun ω => H ω ^ 2 / wordBits (H ω) (depth ω) + 1 := ((hH.powNat (.const 2)).divNat hu).addNat (.const 1)
    have steps : Uniform (ext e fun _ => Binary ℕ) fun p => program p.1 p.2.val := .dite (by polytime) uniform .zero
    exact uniform_recycled (S := fun ω => .balanced (H ω) (depth ω) (pos ω) (log' ω)) hH hH hW hu hℓ steps hk

end SizeDepth
