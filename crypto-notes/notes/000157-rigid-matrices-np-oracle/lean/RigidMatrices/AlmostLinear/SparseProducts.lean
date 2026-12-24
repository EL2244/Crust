import RigidMatrices.AlmostLinear.Descriptions
import RigidMatrices.AlmostLinear.Tally

/-!
# Products of two sparse matrices

Such a product is a list of `N s² ≤ N r` terms. Once the terms at equal positions are added up, the verifier has access
to all its entries. So it costs no more than reading a thin matrix, and needs no multiplication gate.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix Pairing

variable {p ν w : ℕ}

/-- A listed square matrix, or its transpose. -/
def Listing.oriented (S : Listing p ν (2 ^ ν)) (transposed : Bool) : Square (2 ^ ν) ℕ :=
  if transposed then S.valueᵀ else S.value

/-- A term of a product is given by a row, and a place in the list of each factor. -/
abbrev Term (ν : ℕ) : Type := Fin (2 ^ ν) × Fin (2 ^ logSparsity ν) × Fin (2 ^ logSparsity ν)

/-- An `N × w` matrix that is given as a list of `N s²` terms. -/
structure Terms (ν w : ℕ) where
  row : Term ν → Fin (2 ^ ν)
  column : Term ν → Fin w
  weight : Term ν → ℕ

namespace Terms

instance : Data (Terms ν w) := .comap fun M => (M.row, M.column, M.weight)

/-- Terms at the same position add up. -/
def value (M : Terms ν w) : Matrix (Fin (2 ^ ν)) (Fin w) ℕ :=
  .of fun u v => ∑ x, if M.column x = v then if M.row x = u then M.weight x else 0 else 0

/-- The terms of `S D`, or of `Sᵀ D`. -/
def product (S : Listing p ν (2 ^ ν)) (transposed : Bool) (D : Listing p ν w) : Terms ν w where
  row x := if transposed then S.column x.1 x.2.1 else x.1
  column x := D.column (if transposed then x.1 else S.column x.1 x.2.1) x.2.2
  weight x := S.entry x.1 x.2.1 * D.entry (if transposed then x.1 else S.column x.1 x.2.1) x.2.2

theorem value_product (S : Listing p ν (2 ^ ν)) (transposed : Bool) (D : Listing p ν w) :
    (product S transposed D).value = S.oriented transposed * D.value := by
  have rows (t u' : Fin (2 ^ ν)) (c : ℕ) (u v) :
      (∑ j, if D.column t j = v then if u' = u then c * D.entry t j else 0 else 0) =
        if u' = u then c * D.value t v else 0 := by
    by_cases same : u' = u <;> simp [same, Listing.value, Finset.mul_sum]
  ext u v
  simp only [value, of_apply, Fintype.sum_prod_type]
  refine (sum_congr rfl fun t _ => sum_congr rfl fun i _ => rows (if transposed then t else S.column t i)
    (if transposed then S.column t i else t) (S.entry t i) u v).trans ?_
  generalize D.value = D
  cases transposed <;> simp only [Listing.oriented, Bool.false_eq_true, ite_false, ite_true, Matrix.mul_apply,
    transpose_apply, Listing.value, of_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin (2 ^ ν))))]
  simp

theorem pairing_value (M : Terms ν w) (X : Matrix (Fin (2 ^ ν)) (Fin w) ℕ) :
    pairing M.value X = ∑ x, M.weight x * X (M.row x) (M.column x) := by
  simp only [pairing, value, of_apply, Finset.sum_mul,
    sum_comm (t := (univ : Finset (Term ν))) (s := (univ : Finset (Fin _)))]
  simp

/-- The entries are totals, if the key of a term is its position. -/
theorem reduced_value {n : ℕ} (P : ℕ) [NeZero P] (M : Terms ν w) {nth : Fin n → Term ν} (onto : nth.Bijective) :
    reduced P M.value = .of fun u v =>
      tally (fun i => pair (M.row (nth i)) (M.column (nth i))) (fun i => M.weight (nth i)) P (pair u.val v.val) := by
  refine Matrix.ext fun u v => congrArg (Fin.ofNat P) (Fintype.sum_bijective _ onto _ _ fun i => ?_).symm
  simp only [Nat.pair_eq_pair, Fin.val_inj, and_comm (b := _ = v), ite_and]

variable [Fact p.Prime] {Γ : Type} [Context Γ] {a e w : Γ → ℕ} {M M' : ∀ γ, Terms (logOrder γ) (w γ)}
  (ha : Accessible a) (few : Polylog a) (hw : Accessible w) (hM : Accessible M)
  (budget : ∀ γ, logOrder γ + logRank (logOrder γ) ≤ e γ)
include ha few hw hM budget

/-- For the cost `N r`, the verifier gets access to all entries of the matrix. -/
theorem checkable_reduced (Q : ∀ γ, Matrix (Fin (2 ^ logOrder γ)) (Fin (w γ)) (Fin (p ^ a γ)) → Prop)
    (hQ : Checkable (fun x : Σ γ, Matrix (Fin (2 ^ logOrder γ)) (Fin (w γ)) (Fin (p ^ a γ)) => e x.1)
      fun x => Q x.1 x.2 := by checkable) : Checkable e fun γ => Q γ (reduced _ (M γ).value) := by
  have parameters := parameters_on Γ
  obtain ⟨_, nth, onto, hnth⟩ : Enumerated .polylog
    (fun γ : Γ => 2 ^ logOrder γ * (2 ^ logSparsity (logOrder γ) * 2 ^ logSparsity (logOrder γ)))
    fun γ => Term (logOrder γ) := by checkable
  simp only [fun γ => (M γ).reduced_value (p ^ a γ) (onto γ)]
  refine checkable_tally (fun γ i => pair ((M γ).row (nth γ i)) ((M γ).column (nth γ i)))
    (fun γ i => (M γ).weight (nth γ i)) (fun γ total => Q γ (.of fun u v => total (pair u.val v.val))) fun γ => ?_
  simp only [← Nat.pow_add]
  exact Nat.pow_le_pow_right Nat.two_pos (by have := parameters γ; omega)

/-- The verifier compares the matrix with a table of `2 ^ b` columns. -/
theorem checkable_agrees {b : Γ → ℕ} {E : ∀ γ, Matrix (Fin (2 ^ logOrder γ)) (Fin (w γ)) (Fin (p ^ a γ))}
    (hE : Accessible E) (columns : HasExponent b w) (le : ∀ γ, logOrder γ + b γ ≤ e γ) :
    Checkable e fun γ => Agrees (E γ) (M γ).value :=
  checkable_reduced ha few hw hM budget fun γ (R : Matrix _ _ (Fin (p ^ a γ))) => ∀ u v, (E γ u v).val = R u v

/-- The verifier finds the pairing of two such matrices, by looking up the terms of one in the other. -/
theorem checkable_pairing {g : Γ → ℕ} (hM' : Accessible M') (hg : Accessible g) :
    Checkable e fun γ => g γ = pairing (M' γ).value (M γ).value % p ^ a γ := by
  have := parameters_on Γ
  refine (checkable_reduced (p := p) ha few hw hM budget fun γ R =>
    g γ = (∑ x, (M' γ).weight x * R ((M' γ).row x) ((M' γ).column x)) % p ^ a γ).congr fun γ => Eq.congr_right ?_
  simp only [pairing_value, ← ZMod.natCast_eq_natCast_iff', reduced, map_apply, Fin.val_ofNat, Nat.cast_sum,
    Nat.cast_mul, ZMod.natCast_mod]

end Terms

end RigidMatrices.AlmostLinear
