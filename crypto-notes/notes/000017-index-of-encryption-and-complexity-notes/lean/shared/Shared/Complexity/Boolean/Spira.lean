import Shared.Complexity.Boolean.Formula

/-!
# Spira's theorem

Every De Morgan formula can be rebuilt with depth logarithmic in its size, and a monotone formula stays monotone (Wegener). Find
a subformula `G` that has between a third and two thirds of the leaves. If `F₀` and `F₁` have the constants 0 and 1 in its
place, the formula equals `(G ∧ F₁) ∨ F₀`, since no negation lies above `G`.
-/

noncomputable section

namespace Complexity

variable {ι : Type}

namespace DeMorganFormula

attribute [local simp] eval size depth IsMonotone

/-- A subformula with between `t` and `2 t - 2` leaves (or a single leaf) is cut out. -/
theorem exists_split {t : ℕ} (pos : 0 < t) (F : DeMorganFormula ι) (large : t ≤ F.size) :
    ∃ (G : DeMorganFormula ι) (R : Bool → DeMorganFormula ι), t ≤ G.size ∧ (G.size = 1 ∨ G.size + 2 ≤ 2 * t) ∧
      (∀ b, (R b).size + G.size = F.size) ∧ (F.IsMonotone → G.IsMonotone ∧ ∀ b, (R b).IsMonotone) ∧
      ∀ x, F.eval x = (G.eval x && (R true).eval x || (R false).eval x) := by
  induction F with
  | const b => exact absurd large (Nat.not_le.2 pos)
  | lit i b => exact ⟨lit i b, const, large, .inl rfl, by simp, by simp, by simp⟩
  | and A B hA hB =>
    by_cases a : t ≤ A.size
    · obtain ⟨G, R, h1, h2, h3, h4, h5⟩ := hA a
      exact ⟨G, fun b => and (R b) B, h1, h2, fun b => by have := h3 b; simp only [size]; omega,
        fun m => ⟨(h4 m.1).1, fun b => ⟨(h4 m.1).2 b, m.2⟩⟩, fun x => by simp only [eval, h5]; cases B.eval x <;> simp⟩
    by_cases b : t ≤ B.size
    · obtain ⟨G, R, h1, h2, h3, h4, h5⟩ := hB b
      exact ⟨G, fun b => and A (R b), h1, h2, fun b => by have := h3 b; simp only [size]; omega,
        fun m => ⟨(h4 m.2).1, fun b => ⟨m.1, (h4 m.2).2 b⟩⟩, fun x => by simp only [eval, h5]; cases A.eval x <;> simp⟩
    exact ⟨and A B, const, large, .inr (by simp only [size]; omega), by simp, by simp +contextual, by simp⟩
  | or A B hA hB =>
    by_cases a : t ≤ A.size
    · obtain ⟨G, R, h1, h2, h3, h4, h5⟩ := hA a
      exact ⟨G, fun b => or (R b) B, h1, h2, fun b => by have := h3 b; simp only [size]; omega,
        fun m => ⟨(h4 m.1).1, fun b => ⟨(h4 m.1).2 b, m.2⟩⟩, fun x => by simp only [eval, h5]; cases B.eval x <;> simp⟩
    by_cases b : t ≤ B.size
    · obtain ⟨G, R, h1, h2, h3, h4, h5⟩ := hB b
      exact ⟨G, fun b => or A (R b), h1, h2, fun b => by have := h3 b; simp only [size]; omega,
        fun m => ⟨(h4 m.2).1, fun b => ⟨m.1, (h4 m.2).2 b⟩⟩, fun x => by simp only [eval, h5]; cases A.eval x <;> simp⟩
    exact ⟨or A B, const, large, .inr (by simp only [size]; omega), by simp, by simp +contextual, by simp⟩

/-- A formula with at most one variable is a leaf, once the constants are removed. -/
theorem exists_leaf (F : DeMorganFormula ι) (small : F.size ≤ 1) :
    ∃ G : DeMorganFormula ι, G.depth = 0 ∧ (F.IsMonotone → G.IsMonotone) ∧ ∀ x, G.eval x = F.eval x := by
  induction F with
  | const b => exact ⟨const b, rfl, id, fun _ => rfl⟩
  | lit i b => exact ⟨lit i b, rfl, id, fun _ => rfl⟩
  | and A B hA hB | or A B hA hB =>
    simp only [size] at small
    obtain ⟨A', a1, a2, a3⟩ := hA (by omega)
    obtain ⟨B', b1, b2, b3⟩ := hB (by omega)
    rcases (by omega : A.size = 0 ∨ B.size = 0) with zero | zero <;>
    obtain ⟨_ | _, e⟩ := exists_const_of_size_eq_zero zero <;>
    solve
      | refine ⟨A', a1, fun m => a2 m.1, fun x => ?_⟩; simp [e, a3]
      | refine ⟨B', b1, fun m => b2 m.2, fun x => ?_⟩; simp [e, b3]
      | refine ⟨const false, rfl, fun _ => trivial, fun x => ?_⟩; simp [e]
      | refine ⟨const true, rfl, fun _ => trivial, fun x => ?_⟩; simp [e]

/-- **Spira's theorem.** A formula of size at most `(3/2) ^ k` has an equivalent of depth at most `2 k`, which is monotone
if the formula is. -/
theorem exists_balanced (k : ℕ) (F : DeMorganFormula ι) (small : F.size * 2 ^ k ≤ 3 ^ k) :
    ∃ G : DeMorganFormula ι, G.depth ≤ 2 * k ∧ (F.IsMonotone → G.IsMonotone) ∧ ∀ x, G.eval x = F.eval x := by
  induction k generalizing F with
  | zero => exact (F.exists_leaf (by simpa using small)).imp fun _ h => h.imp_left le_of_eq
  | succ k ih =>
    by_cases leaf : F.size ≤ 1
    · exact (F.exists_leaf leaf).imp fun _ h => h.imp_left fun _ => by omega
    obtain ⟨G, R, lower, upper, rest, mono, eq⟩ := F.exists_split (t := (F.size + 2) / 3) (by omega) (by omega)
    have shrink {n : ℕ} (h : 3 * n ≤ 2 * F.size) : n * 2 ^ k ≤ 3 ^ k := by
      have := Nat.mul_le_mul_right (2 ^ k) h
      simp only [Nat.pow_succ] at small
      linarith
    obtain ⟨G', d, m, e⟩ := ih G (shrink (by omega))
    choose R' d' m' e' using fun b => ih (R b) (shrink (by have := rest b; omega))
    exact ⟨or (and G' (R' true)) (R' false), by have := d' true; have := d' false; simp only [depth]; omega,
      fun h => ⟨⟨m (mono h).1, m' _ ((mono h).2 _)⟩, m' _ ((mono h).2 _)⟩, fun x => by simp only [eval, e, e', eq]⟩

end DeMorganFormula

/-- **Spira's theorem**, with round numbers: size `2 ^ k` gives depth `4 k`. -/
theorem InFormula.balance {f : (ι → Bool) → Bool} {k d : ℕ} (h : InFormula f (2 ^ k) d) :
    InFormula f (2 ^ (4 * k)) (4 * k) := by
  obtain ⟨F, size, -, rfl⟩ := h
  obtain ⟨G, depth, -, eq⟩ := F.exists_balanced (2 * k) <| (Nat.mul_le_mul_right _ size).trans <| by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega) k
  exact InFormula.two_pow ⟨G, le_rfl, by omega, funext eq⟩

end Complexity
