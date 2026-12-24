import Toolkit.Background
/-!
# Exchanging the secret for a part of the error

The samples are indexed by `k ⊕ m`. Among the first `k`, a function `pick` of the matrix chooses `n` samples `(A₁, b₁)`.
The last `m` are `(A₂, b₂)`. If `A₁` is invertible, then `C = -A₂ A₁⁻¹` is uniform, and the secret cancels in
`C b₁ + b₂ = C e₁ + e₂`.
-/
namespace Toolkit.NormalForm
noncomputable section
open Classical Law Matrix Sum
open Fintype (card)
variable {R k m n : Type} [CommRing R] [Finite R] [Fintype k] [Fintype m] [Fintype n]

/-- The systematic form: distinguish `(C, [C | I] e)` from uniform, for a uniform `C` and an error from `χ`. -/
def systematic (χ : Law (n ⊕ m → R)) : Decision (Samples R m n) := vsUniform do
  let C ← unif (Matrix m n R)
  let e ← χ
  pure (C, C *ᵥ (e ∘ inl) + e ∘ inr)

/-- With independent errors, the systematic form is the normal form. -/
theorem systematic_iid (ψ : Law R) : systematic (ψ.iid (n ⊕ m)) = noisy (unif _) (ψ.iid n) (ψ.iid m) := by
  refine Decision.ext ?_ joint_uniform.symm
  rw [iid, pi_sumElim]; rfl

variable [DecidableEq n]

/-! ## The reduction -/

/-- Keep the `n` samples that `pick` chooses among the first `k`, and the last `m`. -/
def select (pick : Matrix k n R → n → k) (x : Samples R (k ⊕ m) n) : Samples R (n ⊕ m) n :=
  (x.1.submatrix (Sum.map (pick (x.1.submatrix inl id)) id) id, x.2 ∘ Sum.map (pick (x.1.submatrix inl id)) id)

/-- The rows that `pick` chooses form an invertible matrix. -/
def PicksWell (pick : Matrix k n R → n → k) (A : Matrix k n R) : Prop := IsUnit (A.submatrix (pick A) id).det

/-- For decision, call the solver on `(C, C b₁ + b₂)`, and reject if `A₁` is singular. -/
def test (D : Samples R m n → Law Bool) (x : Samples R (n ⊕ m) n) : Law Bool := do
  let inverse ← pure (invert (x.1.submatrix inl id))
  let C ← pure (-(x.1.submatrix inr id * inverse.2))
  let answer ← D (C, C *ᵥ (x.2 ∘ inl) + x.2 ∘ inr)
  pure (if inverse.1 = true then answer else false)

/-- For search, the solver returns `e₁`, and the reduction returns `A₁⁻¹ (b₁ - e₁)`. -/
def solve (D : Samples R m n → Law (n → R)) (x : Samples R (n ⊕ m) n) : Law (n → R) := do
  let inverse ← pure (invert (x.1.submatrix inl id))
  let C ← pure (-(x.1.submatrix inr id * inverse.2))
  let e₁ ← D (C, C *ᵥ (x.2 ∘ inl) + x.2 ∘ inr)
  pure (inverse.2 *ᵥ (x.2 ∘ inl - e₁))

/-! ## At a fixed matrix -/

/-- The matrix `C = -A₂ A₁⁻¹`. -/
def newMatrix (A : Matrix (n ⊕ m) n R) : Matrix m n R := -(A.submatrix inr id * (A.submatrix inl id)⁻¹)

/-- Equation (4.1): `C b₁ + b₂ = C e₁ + e₂`. -/
theorem secret_cancels {A : Matrix (n ⊕ m) n R} (h : IsUnit (A.submatrix inl id).det) (s : n → R) (e : n ⊕ m → R) :
    newMatrix A *ᵥ ((A *ᵥ s + e) ∘ inl) + (A *ᵥ s + e) ∘ inr = newMatrix A *ᵥ (e ∘ inl) + e ∘ inr := by
  have product : newMatrix A * A.submatrix inl id = -A.submatrix inr id := by
    rw [newMatrix, Matrix.neg_mul, nonsing_inv_mul_cancel_right _ _ h]
  show newMatrix A *ᵥ (A.submatrix inl id *ᵥ s + e ∘ inl) + (A.submatrix inr id *ᵥ s + e ∘ inr) = _
  rw [mulVec_add, mulVec_mulVec, product, neg_mulVec]
  abel

theorem acc_test (D : Samples R m n → Law Bool) (A : Matrix (n ⊕ m) n R) (b) : acc (test D) (A, b) =
    if IsUnit (A.submatrix inl id).det then acc D (newMatrix A, newMatrix A *ᵥ (b ∘ inl) + b ∘ inr) else 0 := by
  by_cases h : IsUnit (A.submatrix inl id).det <;> simp [acc, test, invert, h, newMatrix]

/-- If the solver finds `e₁`, then the reduction finds the secret. -/
theorem solve_succeeds (D : Samples R m n → Law (n → R)) {A : Matrix (n ⊕ m) n R}
    (h : IsUnit (A.submatrix inl id).det) (s e) :
    (D (newMatrix A, newMatrix A *ᵥ (e ∘ inl) + e ∘ inr)).pr (· = e ∘ inl) ≤ (solve D (A, A *ᵥ s + e)).pr (· = s) := by
  rw [← secret_cancels h s]
  simp only [solve, pure_bind, bind_pure_comp, map_eq, pr_map, invert]
  refine pr_mono _ fun y found => ?_
  show _ *ᵥ (A.submatrix inl id *ᵥ s + e ∘ inl - y) = s
  rw [found, add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]

/-! ## On average over the matrix -/

section
variable (pick : Matrix k n R → n → k)

/-- Given that the chosen rows are invertible, `C` is uniform, because `A₂` is. -/
theorem newMatrix_uniform (F : Matrix m n R → ℝ) :
    ((unif (Matrix (k ⊕ m) n R)).ex fun A => if PicksWell pick (A.submatrix inl id)
      then F (newMatrix (A.submatrix (Sum.map (pick (A.submatrix inl id)) id) id)) else 0)
      = (unif _).pr (PicksWell pick) * (unif _).ex F := by
  refine (ex_rows fun (A : Matrix k n R) (A₂ : Matrix m n R) =>
    if PicksWell pick A then F (-(A₂ * (A.submatrix (pick A) id)⁻¹)) else 0).trans ?_
  rw [pr, ← ex_mul_const]
  refine ex_congr _ fun A => ?_
  split_ifs with h
  · rw [one_mul, ex_unif_mul_unit (isUnit_nonsing_inv_det _ h) fun C => F (-C)]
    exact ex_unif_equiv (Equiv.neg _) F
  · simp

/-- The chosen rows are distinct, so independent errors stay independent. -/
theorem chosen_errors [Nontrivial R] (ψ : Law R) (A : Matrix k n R) (h : PicksWell pick A) :
    (ψ.iid (k ⊕ m)).map (· ∘ Sum.map (pick A) id) = ψ.iid (n ⊕ m) :=
  iid_comp ((injective_of_pivots h).sumMap Function.injective_id) ψ

/-- Rejection is equally likely on real and on random instances, so it only multiplies the advantage by the probability
that the chosen rows are invertible. Here `χ'` is the distribution of the errors of the samples that are kept. -/
theorem test_adv {χ : Law (k ⊕ m → R)} {χ' : Law (n ⊕ m → R)}
    (kept : ∀ A, PicksWell pick A → χ.map (· ∘ Sum.map (pick A) id) = χ') (D : Samples R m n → Law Bool) :
    (plain R _ n χ).adv (fun x => test D (select pick x)) = (unif _).pr (PicksWell pick) * (systematic χ').adv D := by
  have target : (systematic χ').adv D = |(unif _).ex fun C =>
      (χ'.ex fun e => acc D (C, C *ᵥ (e ∘ inl) + e ∘ inr)) - (unif _).ex fun y => acc D (C, y)| := by
    simp only [Decision.adv_eq, systematic, vsUniform, ex_unif_pair, ex_bind', ex_pure', ex_sub]
  rw [plain, noisy_adv, target, ← abs_of_nonneg (pr_nonneg _ (PicksWell pick)), ← abs_mul, ← newMatrix_uniform]
  refine congrArg _ (ex_congr _ fun A => ?_)
  obtain ⟨A', hA'⟩ : ∃ A', A' = A.submatrix (Sum.map (pick (A.submatrix inl id)) id) id := ⟨_, rfl⟩
  have invertible : PicksWell pick (A.submatrix inl id) ↔ IsUnit (A'.submatrix inl id).det := by rw [hA']; rfl
  have selected : matrixGap (unif _) χ (fun x => test D (select pick x)) A =
      ((unif _).ex fun s => χ.ex fun e => acc (test D) (A', A' *ᵥ s + e ∘ Sum.map (pick (A.submatrix inl id)) id)) -
      (unif (k ⊕ m → R)).ex fun b => acc (test D) (A', b ∘ Sum.map (pick (A.submatrix inl id)) id) := by
    rw [hA']; rfl
  rw [selected, ← hA']
  by_cases h : PicksWell pick (A.submatrix inl id)
  · simp only [acc_test, ite_eq_left h, ite_eq_left (invertible.1 h), secret_cancels (invertible.1 h), ex_const]
    rw [← kept _ h, ex_map, sub_right_inj]
    -- Uniform labels stay uniform, because `b₂` is a one-time pad.
    refine ex_unif_onto (fun b : k ⊕ m → R => newMatrix A' *ᵥ (b ∘ inl ∘ pick (A.submatrix inl id)) + b ∘ inr)
      (fun a b => ?_) (fun y => ⟨Sum.elim 0 y, ?_⟩) fun y => acc D (newMatrix A', y)
    · exact (congrArg (· + _) (mulVec_add (newMatrix A') _ _)).trans (add_add_add_comm _ _ (a ∘ inr) (b ∘ inr))
    · show newMatrix A' *ᵥ 0 + y = y
      simp
  · simp only [acc_test, ite_eq_right h, ite_eq_right (mt invertible.2 h), ex_const, sub_self]

/-- The same for search, with independent errors. -/
theorem solve_adv [Nontrivial R] (ψ : Law R) (D : Samples R m n → Law (n → R)) :
    (unif _).pr (PicksWell pick) * (noisySearch (unif _) (ψ.iid n) (ψ.iid m)).adv D
      ≤ (plainSearch R (k ⊕ m) n (ψ.iid _)).adv fun x => solve D (select pick x) := by
  have target : (noisySearch (unif _) (ψ.iid n) (ψ.iid m)).adv D = (unif _).ex fun C =>
      (ψ.iid (n ⊕ m)).ex fun e => (D (C, C *ᵥ (e ∘ inl) + e ∘ inr)).pr (· = e ∘ inl) := by
    simp only [noisySearch_adv, iid, pi_sumElim, ex_bind, ex_map, elim_comp_inl, elim_comp_inr]
  rw [target, plainSearch, noisySearch_adv, ← newMatrix_uniform]
  refine ex_mono _ fun A => ?_
  split_ifs with h
  · rw [← chosen_errors pick ψ _ h, ex_map]
    exact ((unif (n → R)).ex_const _).ge.trans (ex_mono _ fun s => ex_mono _ fun e =>
      solve_succeeds D (A := A.submatrix (Sum.map (pick (A.submatrix inl id)) id) id) h s _)
  · exact ex_nonneg _ _ fun _ => ex_nonneg _ _ fun _ => pr_nonneg _ _

end

/-! ## The steps -/

variable {B : Operations} [Arith B R] {c : ℕ}

theorem test_calls (inverts : Computes B (invert : Matrix n n R → _) c) :
    Calls B (test : (Samples R m n → _) → _) 1 (c + 2 * (card m + 2) * (card n + 2) ^ 2) := by
  unfold test; calls! [inverts]; cost

theorem solve_calls (inverts : Computes B (invert : Matrix n n R → _) c) :
    Calls B (solve : (Samples R m n → _) → _) 1 (c + 2 * (card m + 2) * (card n + 2) ^ 2) := by
  unfold solve; calls! [inverts]; cost

theorem select_program {pick : Matrix k n R → n → k} (picks : Computes B pick c) :
    Computes B (select (m := m) pick) (c + 4 * (card k + card n + 2) * (card n + card m + 1)) := by
  have indices : Computes B (fun p : n → k => (Sum.map p id : n ⊕ m → k ⊕ m)) _ :=
    Computes.array (c := card k + 2) fun i => by
      rcases i with i | i
      · exact (Program.call (Computes.tableCell inl) (Computes.get (i := i) Computes.id)).le (by simp)
      · exact (Computes.const (y := inr i)).le (by simp)
  have read : Computes B (fun p : Samples R (k ⊕ m) n × (n ⊕ m → k ⊕ m) =>
      ((p.1.1.submatrix p.2 id, fun i => p.1.2 (p.2 i)) : Samples R (n ⊕ m) n)) _ :=
    Computes.pair (Program.call₂ rows_program Computes.id.fst.fst Computes.id.snd)
      (Computes.array fun i => Computes.lookupCell Computes.id.fst.snd (Computes.get (i := i) Computes.id.snd))
  exact (Program.call₂ read Computes.id (Program.call indices
    (Program.call picks (Computes.submatrix (r := inl) (s := id) Computes.id.fst)))).le (by cost)

/-- The steps of the whole reduction: two eliminations, one product and some copying. They are linear in `m`, which the
theorems on small secrets need. -/
def steps (n g m c : ℕ) : ℕ :=
  2 * (n + g + m) + gaussCost (n + g) n c + gaussCost n n c + 2 * (m + 2) * (n + 2) ^ 2 + 4 * (2 * n + g + 2) * (n + m + 1)

end
end Toolkit.NormalForm
