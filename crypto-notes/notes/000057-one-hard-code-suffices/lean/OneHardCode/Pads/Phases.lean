import OneHardCode.Pads.Merge
import OneHardCode.Pads.Larger

/-!
# Two ways to shorten the secret again

The matrices grow in stages, and after each stage the secret must be shortened again. In the first phase this is done
exactly, which multiplies the number of factors. In the second phase the matrices are large enough for the secret factor to
consist of many copies. It can then be merged into one codeword, so the number of factors stops growing. These are the two
phases in the proof of Lemma 11.9, with their sizes left open.
-/

noncomputable section
namespace OneHardCode.Pads
open Complexity Fintype Matrix
open scoped Kronecker

/-- **The first phase.** Each of `n` stages adds `H` index bits to the matrix, and `H + E` to the width. -/
theorem first_phase (T : Tools) {H D δ ω f E W : ℕ} (selects : Selects (T.s₀ + 2 * H + δ) ω f) (grid : H ≤ D * D)
    (wider : δ + T.steps * (T.j * (f + 1)) ≤ E) (room : ω + f + T.j * ω ≤ W) (short : T.s₀ + 2 * H + δ ≤ T.N) (n : ℕ)
    (overhead : (n * (T.steps * T.j) + 6) * (D + 1) ≤ δ) (narrow : W + n * (H + E) ≤ T.N) :
    Factored (fun U : Square (n * H) => U) (W + n * (H + E)) (ω + f) T.s₀ (n * (T.steps * T.j)) 0
      (loss T.κ (n * (6 * T.N + T.steps * (9 * T.N)))) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul H]
    obtain ⟨L, R, eq⟩ := submatrix_eq_mul (fun x : Fin (2 ^ 0) => (x, (0 : Fin (2 ^ 0))))
      fun x : Fin (2 ^ 0) => (x, (0 : Fin (2 ^ 0)))
    refine ((Factored.self (S := .of F2 (Square 0)) (Γ := fun U => U) (s := 0) (.refl _) (by simp) 0 T.κ).sandwich id L R
      fun U => ?_).mono le_rfl (by omega)
    rw [← eq]
    ext
    simp
  | succ n ih =>
    rw [Nat.succ_mul n H]
    simp only [Nat.add_one_mul n] at overhead narrow ⊢
    have earlier : (n * (T.steps * T.j) + 6) * (D + 1) ≤ δ := (Nat.mul_le_mul_right _ (by omega)).trans overhead
    have := (Nat.le_mul_of_pos_right _ D.succ_pos).trans overhead
    have larger := (ih earlier (by omega)).larger grid earlier
    exact (larger.shorten (N := T.N) (T.shortens _ short (by omega)) selects T.pos (by omega) (by omega) (by omega)).mono
      le_rfl (by omega)

/-- **Shortening the secret without more factors** (Lemma 11.8). The secret factor is merged on `2 ^ t` of its copies, as in
`Factored.spanned`. The selector then moves the public list of the result into the neighbouring public factors. -/
theorem Factored.refresh (T : Tools) {I m n : Type} [Fintype n] {U : I → Matrix m n F2} {x W a s h r ω f ω' f' : ℕ}
    (H : Factored U W a s h r (loss T.κ x)) (selects : Selects s ω f) (selects' : Selects T.σ ω' f') (t E d ρ : ℕ)
    (room : ω + f + T.j * ω ≤ t) (room' : a + t + d * T.σ + ω' ≤ W) (wider : T.steps * (T.j * (f + 1)) ≤ E)
    (levels : T.steps * T.j < d) (low : W + E + d + h ≤ ρ + T.g)
    (bounds : T.g ≤ t ∧ T.s₀ ≤ s ∧ s ≤ T.N ∧ W + E + f' < T.N ∧ d + h + 5 ≤ T.N) :
    Factored U (W + f' + 1) (ω' + f') T.σ h (r + 2 ^ ρ) (loss T.κ (x + d * (21 * T.N) + 9 * T.N)) := by
  refine (H.subst (W' := W + f' + 1) (a' := ω' + f') (s' := T.σ) (h' := 0) (r' := 2 ^ (W + E + d - T.g))
    (x' := d * (21 * T.N) + 4 * T.N + 2) (by omega) fun b copies S Γ _ fits short affine => ?_).mono
    (Nat.add_le_add_left (pow_add 2 h _ ▸ two_pow_le (by omega)) r) (by omega)
  obtain ⟨ι, _, few, merged⟩ := ((Factored.self affine short t T.κ).spanned T selects E d (b + t + E - T.g) _
    (by omega) wider (by omega) le_rfl (by omega) (by omega)).join_copies le_rfl
  have linear := Degree.zero.succ (S := ι → F2)
    (fun A : ι → Matrix (Fin (2 ^ b) × Fin (2 ^ (t + d * T.σ))) (Fin (2 ^ b) × Fin (2 ^ (t + d * T.σ))) F2 => codeword A)
    (.pi fun _ => by affine) fun A => (AffineIn.refl _).additive _ (codeword_add A)
  have factored := Degree.factored (S := .of F2 (ι → F2)) (b := b + (t + d * T.σ)) (t := W - (b + (t + d * T.σ))) (W := W) (h := 0)
    linear merged selects' (by simpa using few) (by simp [pow_add]) (by simp [pow_add])
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨row, column, split⟩ := split_copies (Fin (2 ^ b)) (Fin (2 ^ b))
    (show copies ≤ t + d * T.σ + (W - (b + (t + d * T.σ))) by omega)
  obtain ⟨L, R, eq⟩ := submatrix_eq_mul row column
  refine (factored.sandwich id L R fun _ => (split _).trans (eq _)).mono ?_ (by omega)
  rw [Nat.zero_add, ← pow_add, ← pow_add]
  exact two_pow_le (by omega)

end OneHardCode.Pads
