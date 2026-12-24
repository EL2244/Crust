import Mathlib

/-!
# Local matrices and the vote (Lemma 8.4)

A matrix that depends on the state is local if each of its rows depends only on that row's address, so that each column
is a list of lookups. The vote among matrices `N l` is the threshold polynomial with tensor products for products. We
write it as a sum over the outcomes, and not over monomials as the paper does. Then Lemma 8.4 is the remark that an
outcome vanishes on a row as soon as one factor of that row votes against it.
-/

noncomputable section

namespace RandomizedEncodings.Junk

open Finset Matrix

variable {R L Y A α β γ : Type} [CommRing R]

/-- Some rows of a matrix and the same columns of its inverse. -/
theorem submatrix_mul_submatrix_eq_one [Fintype α] [DecidableEq β] [DecidableEq γ] {Φ : Matrix β α R}
    {Ψ : Matrix α β R} (h : Φ * Ψ = 1) {e : γ → β} (he : Function.Injective e) :
    Φ.submatrix e id * Ψ.submatrix id e = 1 := by
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, h, submatrix_one e he]

/-! ## Tensor products -/

section Tensor
variable [Fintype L]

/-- The tensor product of the matrices `M l`. -/
def tensor (M : L → Matrix α β R) : Matrix (L → α) (L → β) R := of fun x y => ∏ l, M l (x l) (y l)

theorem tensor_apply (M : L → Matrix α β R) (x : L → α) (y : L → β) : tensor M x y = ∏ l, M l (x l) (y l) := rfl

theorem tensor_one [DecidableEq α] : tensor (fun _ : L => (1 : Matrix α α R)) = 1 := by
  ext x y
  simp only [tensor_apply, Matrix.one_apply, Fintype.prod_boole, funext_iff]

theorem tensor_smul (c : L → R) (M : L → Matrix α β R) : tensor (fun l => c l • M l) = (∏ l, c l) • tensor M := by
  ext x y
  simp [tensor_apply, prod_mul_distrib]

theorem tensor_mul [DecidableEq L] [Fintype β] (M : L → Matrix α β R) (N : L → Matrix β γ R) :
    tensor M * tensor N = tensor fun l => M l * N l := by
  ext x z
  simp only [Matrix.mul_apply, tensor_apply, Fintype.prod_sum, prod_mul_distrib]

end Tensor

/-! ## The vote -/

section Vote
variable [Fintype L] [DecidableEq L] [DecidableEq α] {N : L → Matrix α α R} {θ : ℕ}

/-- The outcome in which exactly the factors in `T` vote yes. -/
def outcome (N : L → Matrix α α R) (T : Finset L) : Matrix (L → α) (L → α) R :=
  tensor fun l => if l ∈ T then N l else 1 - N l

/-- The vote with the threshold `θ`. -/
def vote (θ : ℕ) (N : L → Matrix α α R) : Matrix (L → α) (L → α) R := ∑ T : Finset L with θ ≤ #T, outcome N T

theorem sum_outcome (N : L → Matrix α α R) : ∑ T, outcome N T = 1 := by
  ext x y
  rw [← tensor_one, tensor_apply, Matrix.sum_apply]
  convert (Fintype.prod_add (fun l => N l (x l) (y l)) fun l => (1 - N l) (x l) (y l)).symm using 2 with T
  · rw [outcome, tensor_apply, ← prod_mul_prod_compl T]
    congr 1 <;> exact prod_congr rfl (by simp +contextual)
  · simp

variable [Fintype α] {Φ : L → Matrix β α R} {x : L → β}

/-- **Lemma 8.4**, for `v = 1`. The vote fixes a product of row vectors if at least `θ` of its factors are fixed. -/
theorem vote_yes (yes : Finset L) (h : ∀ l ∈ yes, ∀ j, (Φ l * N l) (x l) j = Φ l (x l) j) (hθ : θ ≤ #yes)
    (y : L → α) : (tensor Φ * vote θ N) x y = tensor Φ x y := by
  conv_rhs => rw [← Matrix.mul_one (tensor Φ), ← sum_outcome N]
  simp only [vote, Matrix.mul_sum, Matrix.sum_apply]
  refine sum_subset (subset_univ _) fun T _ hT => ?_
  obtain ⟨l, hl, hlT⟩ := not_subset.1 fun hsub : yes ⊆ T => hT (by simpa using hθ.trans (card_le_card hsub))
  rw [outcome, tensor_mul, tensor_apply]
  exact prod_eq_zero (mem_univ l) (by simp [hlT, Matrix.mul_sub, h l hl])

/-- **Lemma 8.4**, for `v = 0`. The vote kills a product of row vectors if fewer than `θ` of its factors survive. -/
theorem vote_no (no : Finset L) (h : ∀ l ∈ no, ∀ j, (Φ l * N l) (x l) j = 0) (hθ : #noᶜ < θ) (y : L → α) :
    (tensor Φ * vote θ N) x y = 0 := by
  simp only [vote, Matrix.mul_sum, Matrix.sum_apply]
  refine sum_eq_zero fun T hT => ?_
  obtain ⟨l, hlT, hl⟩ := not_subset.1 fun hsub : T ⊆ noᶜ =>
    absurd ((mem_filter.1 hT).2.trans (card_le_card hsub)) (not_le.2 hθ)
  rw [outcome, tensor_mul, tensor_apply]
  exact prod_eq_zero (mem_univ l) (by simp [hlT, h l (by simpa using hl)])

end Vote

/-! ## Local matrices -/

/-- The row `i` of `H y` depends only on `address i y`. -/
def IsLocal (address : α → Y → A) (H : Y → Matrix α β R) : Prop :=
  ∀ i j, (H · i j).FactorsThrough (address i)

namespace IsLocal

variable {address : α → Y → A} {H H' : Y → Matrix α β R}

omit [CommRing R] in
theorem const (M : Matrix α β R) : IsLocal address fun _ => M := fun _ _ _ _ _ => rfl

theorem mul_const [Fintype β] (h : IsLocal address H) (M : Matrix β γ R) : IsLocal address fun y => H y * M :=
  fun i _ _ _ e => by simp only [Matrix.mul_apply, h i _ e]

theorem mulVec [Fintype β] (h : IsLocal address H) (w : β → R) {i : α} {y y' : Y} (e : address i y = address i y') :
    (H y *ᵥ w) i = (H y' *ᵥ w) i :=
  sum_congr rfl fun j _ => congrArg (· * w j) (h i j e)

/-- The address of a row of a tensor product is the list of the addresses of its factors. -/
theorem tensor [Fintype L] {address : L → α → Y → A} {H : L → Y → Matrix α β R} (h : ∀ l, IsLocal (address l) (H l)) :
    IsLocal (fun (x : L → α) y l => address l (x l) y) fun y => tensor fun l => H l y :=
  fun x j _ _ e => prod_congr rfl fun l _ => h l (x l) (j l) (congrFun e l)

theorem vote [Fintype L] [DecidableEq L] [DecidableEq α] {address : L → α → Y → A} {H : L → Y → Matrix α α R}
    (h : ∀ l, IsLocal (address l) (H l)) (θ : ℕ) :
    IsLocal (fun (x : L → α) y l => address l (x l) y) fun y => vote θ fun l => H l y := by
  intro x j y y' e
  simp only [Junk.vote, Matrix.sum_apply, outcome, tensor_apply]
  refine sum_congr rfl fun T _ => prod_congr rfl fun l _ => ?_
  split_ifs <;> simp [h l (x l) (j l) (congrFun e l)]

end IsLocal

end RandomizedEncodings.Junk
