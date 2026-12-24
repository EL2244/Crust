import TriangleKeys.Protocol.Parties
import TriangleKeys.Products

/-!
# The gap (Section 2)

In Construction 2.1, one value costs `s ^ 2`, a party's values cost a flat product, and all the values cost a square product.
-/

namespace TriangleKeys
set_option synthInstance.maxSize 2048

variable {m : Model} {w : ℝ}

/-- The indices of matrices of side `s`. -/
private abbrev Row (s : ℕ) : Type := Str (Nat.clog 2 s)

@[locality] private theorem Local.entries {X : ℕ → Type} [∀ s, Written (X s)] {A : ∀ s, X s → Square (Nat.clog 2 s)}
    (h : Local w A) : Local w fun s x => Matrix.of.symm (A s x) :=
  h.of_write fun _ _ => rfl

theorem large_side : Large fun s => 2 ^ Nat.clog 2 s :=
  ⟨1, one_pos, .of_forall fun s => (Real.rpow_one _).trans_le (Nat.cast_le.2 (Nat.le_pow_clog one_lt_two s))⟩

theorem one_value : HasExponent m 2 fun s (p : _ × _) => .pure (p.1, value (triangleSum s) p.1 p.2) := by
  have schoolbook : HasExponent m 2 fun s (p : _ × _) => .pure (value (triangleSum s) p.1 p.2) := by
    simp only [value, triangleSum, Matrix.mul_apply]
    exact .of_local
  exact (schoolbook.keep (.mono inferInstance (by exponents)) (.mono inferInstance (by exponents))).bind
    (.mono inferInstance (by exponents)) (.mono inferInstance (by exponents)) (.mono inferInstance (by exponents))
    (.of_local (f := fun _ p => (p.1.1, p.2)))

theorem some_values (lt : ω' m < w) : Evaluates m triangleSum w := by
  have := two_le_ω' m
  have rows := ((Multiplies.flat one_pos (by rwa [one_mul])).field (Nat.clog 2) (fun s => Place (Nat.clog 2 s)) Row Row).call
    (a := w) fun s (p : Matrices (Nat.clog 2 s) × (Place (Nat.clog 2 s) → Row s)) =>
      (fun π => p.1.1 (p.2 π), Matrix.of.symm p.1.2.1)
  exact ⟨Width.clog_size.mono (by linarith), large_side, .mono inferInstance (by exponents),
    rows.step fun _ p XY π => ∑ l, XY π l * p.1.2.2 l (p.2 π)⟩

theorem all_values (lt : ω m < w) : Computes m w triangleSum := by
  have := two_le_ω m
  have square := ((Multiplies.square one_pos (by rwa [one_mul])).field (Nat.clog 2) Row Row Row).call
    (a := w) fun s (M : Matrices (Nat.clog 2 s)) => (Matrix.of.symm M.1, Matrix.of.symm M.2.1)
  exact square.step fun _ M XY i => ∑ l, XY i l * M.2.2 l i

theorem cost_of_the_parties : CostOfTheParties := fun _ _ lt => (some_values lt).works

end TriangleKeys
