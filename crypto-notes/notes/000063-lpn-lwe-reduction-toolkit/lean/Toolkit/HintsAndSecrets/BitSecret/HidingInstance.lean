import Toolkit.HintsAndSecrets.FairBits
/-!
# Step 1: an instance that hides its secret

Given a matrix `Y`, draw a binary secret `s` and a small matrix `X'`, and put

    Aⱼ = (2 sⱼ - 1) (Yⱼ - X'ⱼ),        b = A s + ∑ X'ⱼ.

If `Y` is uniform, this is a real instance of the target. If `Y = L S + X`, it depends on `s` only through the short vector
`S' s`, where `S'` is distributed like `S`.
-/
namespace Toolkit.BitSecret
noncomputable section
open Classical Law Matrix
open Fintype (card)
variable {R m n k : Type} [Fintype m] [Fintype n] [Fintype k]

/-! ## Matrices with independent entries -/

variable (m n) in
/-- A matrix whose entries are drawn independently from `ψ`. -/
abbrev entries (ψ : Law R) : Law (Matrix m n R) := columns n (ψ.iid m)

/-- It can be drawn row by row as well. -/
theorem entries_eq_rows (ψ : Law R) : entries m n ψ = ((ψ.iid n).iid m).map of := by
  have swap : (ψ.iid n).iid m = ((ψ.iid m).iid n).map (Equiv.piComm _) :=
    eq_map_of_mass_equiv _ fun E => by simp only [mass_pi]; exact Finset.prod_comm
  rw [swap]; rfl

variable [CommRing R]

variable (m n) in
/-- The distribution of the error `∑ X'ⱼ`. -/
def sumOfColumns (ψ : Law R) : Law (m → R) := (entries m n ψ).map (· *ᵥ 1)

/-- A sum of independent binomial errors is a binomial error. -/
theorem ex_sum_binomial (η : ℕ) (T : Finset n) (f : ℤ → ℝ) :
    (((Bin η).iid n).ex fun x => f (∑ j ∈ T, x j)) = (Bin (η * T.card)).ex f := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp [ex_Bin_zero]
  | insert j T new ih =>
    rw [Finset.card_insert_of_notMem new, mul_add_one, Bin_add, ex_pi_update _ j]
    simp only [conv, ex_bind', ex_pure', ← ih, Finset.sum_insert new, Function.update_self, Finset.sum_update_of_notMem new]
    exact ex_congr _ fun x => ex_congr _ fun a => by rw [add_comm]

theorem sumOfColumns_binomial (η : ℕ) : sumOfColumns m n (inRing R (Bin η)) = (inRing R (Bin (η * card n))).iid m := by
  have row : ((inRing R (Bin η)).iid n).map (· ⬝ᵥ 1) = inRing R (Bin (η * card n)) := Law.ext' fun f => by
    simpa [inRing, pi_map, dotProduct] using ex_sum_binomial η (Finset.univ : Finset n) fun x => f x
  rw [sumOfColumns, entries_eq_rows, ← row]
  exact (pi_map (fun _ : m => (inRing R (Bin η)).iid n) fun _ => (· ⬝ᵥ 1)).symm

/-! ## Two symmetries -/

/-- Negate the columns at which `s` is zero. -/
def signed (s : n → R) (M : Matrix m n R) : Matrix m n R := of fun i j => (2 * s j - 1) * M i j

/-- The columns of `X` where `s` is one, and those of `X'` elsewhere.
The paper's `G` is `mix s X X'`, and `G'` is `mix s X' X`. -/
def mix (s : n → R) (X X' : Matrix m n R) : Matrix m n R := of fun i j => if s j = 1 then X i j else X' i j

variable {s : n → R} {σ : Law (n → R)} {ψ : Law R}

/-- Negating columns keeps a symmetric distribution. -/
theorem ex_signed (symmetric : ψ.map Neg.neg = ψ) (binary : IsBinary s) (F : Matrix k n R → ℝ) :
    ((entries k n ψ).ex fun S => F (signed s S)) = (entries k n ψ).ex F := by
  have entry (j : n) : ψ.map (fun x => (2 * s j - 1) * x) = ψ := by
    rcases binary j with h | h
    · simpa [h] using symmetric
    · simp [h, show (2 : R) - 1 = 1 by ring]
  have all : (pi fun j : n => pi fun _ : k => ψ.map fun x => (2 * s j - 1) * x) = (ψ.iid k).iid n := by simp only [entry]
  conv_rhs => rw [entries, columns, ← all]
  simp only [entries, columns, pi_map, ex_map]
  rfl

/-- Exchanging columns between two independent matrices keeps their joint distribution. -/
theorem ex_mix (s : n → R) (F : Matrix m n R → Matrix m n R → ℝ) :
    ((entries m n ψ).ex fun X => (entries m n ψ).ex fun X' => F (mix s X X') (mix s X' X))
      = (entries m n ψ).ex fun G => (entries m n ψ).ex fun G' => F G G' := by
  have column (j : n) :
      ((ψ.iid m).bind fun x => (ψ.iid m).map fun y => (if s j = 1 then x else y, if s j = 1 then y else x))
        = (ψ.iid m).bind fun x => (ψ.iid m).map fun y => (x, y) := by
    split_ifs
    exacts [rfl, bind_comm (ψ.iid m) (ψ.iid m) fun x y => .pure (y, x)]
  have by_columns (X X' : n → m → R) : mix s (of X)ᵀ (of X')ᵀ = (of fun j => if s j = 1 then X j else X' j)ᵀ := by
    ext i j; by_cases h : s j = 1 <;> simp [mix, h]
  have all := congrArg (fun μ : n → Law ((m → R) × (m → R)) =>
    (pi μ).ex fun v => F (of fun j => (v j).1)ᵀ (of fun j => (v j).2)ᵀ) (funext column)
  simp only [pi_bind (fun _ : n => ψ.iid m), pi_map (fun _ : n => ψ.iid m), ex_bind, ex_map] at all
  simpa only [entries, columns, ex_map, by_columns] using all

/-! ## The instance -/

variable [Finite R]

variable (m n k) in
/-- The matrix `L S + X`, where `L` is uniform with `k` columns, and `S` and `X` have entries from `ψ`. -/
def nearLowRank (ψ : Law R) : Law (Matrix m n R) := do
  let L ← unif (Matrix m k R)
  let S ← entries k n ψ
  let X ← entries m n ψ
  pure (L * S + X)

/-- The instance `(A, b)` that the reduction builds on `Y`, together with its secret. -/
def hideSecret (σ : Law (n → R)) (ψ : Law R) (Y : Matrix m n R) : Law (Samples R m n × (n → R)) := do
  let s ← σ
  let X' ← entries m n ψ
  let A ← pure (signed s (Y - X'))
  pure ((A, A *ᵥ s + X' *ᵥ 1), s)

/-- An instance made without the secret, from `S'` and `v = S' s` alone. -/
def simulate (ψ : Law R) (S' : Matrix k n R) (v : k → R) : Law (Samples R m n) := do
  let L ← unif (Matrix m k R)
  let G ← entries m n ψ
  let G' ← entries m n ψ
  pure (L * S' + (G - G'), L *ᵥ v + G *ᵥ 1)

/-- If `Y` is uniform, then `(A, b)` is a real instance of the target. -/
theorem hideSecret_uniform (binary : ∀ s ∈ σ.support, IsBinary s) (F : Samples R m n × (n → R) → ℝ) :
    ((unif (Matrix m n R)).ex fun Y => (hideSecret σ ψ Y).ex F)
      = σ.ex fun s => (sumOfColumns m n ψ).ex fun e => (unif (Matrix m n R)).ex fun A => F ((A, A *ᵥ s + e), s) := by
  simp only [hideSecret, sumOfColumns, ex_bind', ex_pure', ex_map]
  rw [ex_comm]
  refine ex_congr_support _ fun s possible => (ex_comm _ _ _).trans (ex_congr _ fun X' => ?_)
  have twice : Function.Involutive (signed (m := m) s) := fun M => by
    ext i j; rcases binary s possible j with h | h <;> simp only [signed, of_apply, h] <;> ring
  exact ex_unif_comp (law_bijective (twice.bijective.comp (Equiv.subRight X').bijective))
    fun A => F ((A, A *ᵥ s + X' *ᵥ 1), s)

/-- If `Y = L S + X`, then `(A, b)` depends on the secret only through `S' s`. -/
theorem hideSecret_nearLowRank (symmetric : ψ.map Neg.neg = ψ) (binary : ∀ s ∈ σ.support, IsBinary s)
    (F : Samples R m n × (n → R) → ℝ) :
    ((nearLowRank m n k ψ).ex fun Y => (hideSecret σ ψ Y).ex F)
      = σ.ex fun s => (entries k n ψ).ex fun S' => (simulate ψ S' (S' *ᵥ s)).ex fun x => F (x, s) := by
  simp only [hideSecret, ex_bind', ex_pure']
  rw [ex_comm]
  refine ex_congr_support _ fun s possible => ?_
  have zero (j : n) : s j ≠ 1 → s j = 0 := (binary s possible j).resolve_right
  have matrix (L : Matrix m k R) (S : Matrix k n R) (X X' : Matrix m n R) :
      signed s (L * S + X - X') = L * signed s S + (mix s X X' - mix s X' X) := by
    ext i j
    simp only [signed, mix, of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, mul_left_comm (L i _),
      ← Finset.mul_sum]
    split_ifs with h
    · rw [h]; ring
    · rw [zero j h]; ring
  have labels (X X' : Matrix m n R) : (mix s X X' - mix s X' X) *ᵥ s + X' *ᵥ 1 = mix s X X' *ᵥ 1 := by
    ext i
    simp only [mix, Pi.add_apply, mulVec, dotProduct, Matrix.sub_apply, of_apply, Pi.one_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [h]; ring
    · rw [zero j h]; ring
  rw [← ex_signed symmetric (binary s possible)]
  simp only [nearLowRank, simulate, ex_bind', ex_pure', matrix]
  simp only [add_mulVec, add_assoc, labels, ← mulVec_mulVec]
  rw [ex_comm]
  exact ex_congr _ fun S => ex_congr _ fun L =>
    ex_mix s fun G G' => F ((L * signed s S + (G - G'), L *ᵥ signed s S *ᵥ s + G *ᵥ 1), s)

theorem hideSecret_program {B : Operations} [Arith B R] {c c' : ℕ} (drawError : Draws B ψ c) (drawSecret : Draws B σ c') :
    Program B (hideSecret (m := m) σ ψ) (c' + (card m + 2) * (card n + 1) * (c + 14)) := by
  have drawMatrix : Draws B (entries m n ψ) _ := draw_columns (Program.pi fun _ => drawError)
  have signs : Computes B (fun p : (n → R) × Matrix m n R => signed p.1 p.2) (card m * (card n * (5 + 1) + 1)) :=
    Computes.matrix fun _ _ => ((Computes.const.mul Computes.id.fst.get).sub Computes.const).mul Computes.id.snd.entry
  unfold hideSecret; prog [signs]; cost

end
end Toolkit.BitSecret
