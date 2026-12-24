import RigidMatrices.Claims.Jets
import RigidMatrices.Claims.Program

/-!
# Matrices of functions

A matrix over the large field is represented by a matrix of functions, which is stored as its first few coefficient
matrices. The point of this is `Represents.rank_le`: if the coefficient matrices have low rank at every place, then so
has the matrix of values. The loss is a constant factor, where an expansion in a basis would lose the number of places.
-/

noncomputable section

namespace RigidMatrices.Claims

open Finset PowerSeries Matrix

variable {K L : Type} [Field K] [Field L] {σ : CurveShape} {M N n j j' μ μ' ρ ρ' : ℕ} {J : Jets K σ M n L}
  {H H' : Square N (Series K n)} {y y' : Square N L}

/-- The `k`-th coefficient matrix. -/
def coefficient (k : ℕ) (H : Square N (Series K n)) : Square N (Fin n → K) := .of fun u v => coeff k (H u v)

@[simp] theorem coefficient_apply (k : ℕ) (u v : Fin N) : coefficient k H u v = coeff k (H u v) := rfl

theorem coefficient_mul (k : ℕ) (H H' : Square N (Series K n)) :
    coefficient k (H * H') = ∑ i ∈ range (k + 1), coefficient i H * coefficient (k - i) H' := Matrix.ext fun u v => by
  simp only [coefficient_apply, Matrix.mul_apply, Matrix.sum_apply, map_sum, coeff_mul_range]
  exact sum_comm

/-- The same, at one place. -/
def coefficientAt (k : ℕ) (P : Fin n) (H : Square N (Series K n)) : Square N K := (coefficient k H).map fun a => a P

theorem coefficientAt_mul (k : ℕ) (P : Fin n) (H H' : Square N (Series K n)) :
    coefficientAt k P (H * H') = ∑ i ∈ range (k + 1), coefficientAt i P H * coefficientAt (k - i) P H' :=
  Matrix.ext fun u v => by
    simp only [coefficientAt, coefficient_mul, Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_apply,
      Pi.mul_apply]

/-- The first `μ` coefficient matrices have rank at most `ρ` at every place. -/
def LowRank (μ ρ : ℕ) (H : Square N (Series K n)) : Prop := ∀ k < μ, ∀ P, (coefficientAt k P H).rank ≤ ρ

/-- A sum of at most `μ` matrices of rank `ρ`. -/
theorem rank_sum_range_le {A : ℕ → Square N K} {k : ℕ} (hk : k < μ) (h : ∀ i ≤ k, (A i).rank ≤ ρ) :
    (∑ i ∈ range (k + 1), A i).rank ≤ μ * ρ :=
  (rank_sum_le _ _).trans <| (sum_le_sum fun i hi => h i (Nat.le_of_lt_succ (mem_range.1 hi))).trans <| by
    simpa using Nat.mul_le_mul_right ρ hk

namespace LowRank

theorem mono (h : LowRank μ ρ H) (hμ : μ' ≤ μ) (hρ : ρ ≤ ρ') : LowRank μ' ρ' H :=
  fun k hk P => (h k (hk.trans_le hμ) P).trans hρ

theorem zero : LowRank μ ρ (0 : Square N (Series K n)) := fun _ _ _ => rank_zero.trans_le (Nat.zero_le ρ)

theorem add (h : LowRank μ ρ H) (h' : LowRank μ ρ' H') : LowRank μ (ρ + ρ') (H + H') := fun k hk P =>
  (rank_add_le (coefficientAt k P H) (coefficientAt k P H')).trans (Nat.add_le_add (h k hk P) (h' k hk P))

theorem mul_left (h : LowRank μ ρ H) (A : Square N (Series K n)) : LowRank μ (μ * ρ) (A * H) := fun k hk P => by
  rw [coefficientAt_mul]
  exact rank_sum_range_le hk fun i _ => (rank_mul_le_right _ _).trans (h _ (by omega) P)

theorem mul_right (h : LowRank μ ρ H) (A : Square N (Series K n)) : LowRank μ (μ * ρ) (H * A) := fun k hk P => by
  rw [coefficientAt_mul]
  exact rank_sum_range_le hk fun i _ => (rank_mul_le_left _ _).trans (h _ (by omega) P)

/-- Matrices whose difference has rank zero agree. -/
theorem agree (h : LowRank μ 0 (H - H')) (u v : Fin N) : Agree μ (H u v) (H' u v) := fun k hk => funext fun P =>
  sub_eq_zero.1 (congrFun₂ (rank_eq_zero_iff.1 (Nat.le_zero.1 (h k hk P))) u v)

end LowRank

/-- To the precision `μ`, `H` is a matrix of functions of level `j` whose values form the matrix `y`. -/
def Represents (J : Jets K σ M n L) (j μ : ℕ) (H : Square N (Series K n)) (y : Square N L) : Prop :=
  ∀ u v, IsJet J j μ (H u v) (y u v)

theorem exists_represents_iff : (∃ y, Represents J j μ H y) ↔ ∀ u v, ∃ y, IsJet J j μ (H u v) y :=
  ⟨fun ⟨_, h⟩ u v => ⟨_, h u v⟩, fun h => ⟨.of fun u v => (h u v).choose, fun u v => (h u v).choose_spec⟩⟩

theorem Represents.mono (h : Represents J j μ H y) (le : μ' ≤ μ) : Represents J j μ' H y := fun u v => (h u v).mono le

theorem Represents.unique (h : Represents J j μ H y) (h' : Represents J j μ H y') (lt : j < μ) : y = y' :=
  Matrix.ext fun u v => (h u v).unique (h' u v) lt

theorem Represents.mul (h : Represents J j μ H y) (h' : Represents J j' μ H' y') (room : j + j' ≤ M) :
    Represents J (j + j') μ (H * H') (y * y') := fun u v => by
  simp only [Matrix.mul_apply]
  exact .sum (fun w _ => (h u w).mul (h' w v) room) room (h u v).1

/-- The large field has at least `|K| ^ n` elements, because functions of low level are told apart by their values. -/
theorem Jets.card_le [Fintype K] [Fintype L] (J : Jets K σ M n L) (pos : 0 < M) :
    Fintype.card K ^ n ≤ Fintype.card L := by
  choose f y jet leading using IsJet.exists_leading J
  have : Function.Injective y := fun α β same => by
    have := (jet α).sub (jet β)
    rw [same, sub_self] at this
    simpa only [map_sub, leading, sub_eq_zero] using this.leading_eq_zero (by have := σ.slack_le; omega) pos
  simpa using Fintype.card_le_of_injective y this

/-- **Rank of the value.** The paper counts the zeros of minors. Here we lift a vector `w` to a vector of functions.
Then `y w` is determined by the products of its coefficient vectors with the coefficient matrices, and these products
have few values. -/
theorem Represents.rank_le [Fintype K] [Fintype L] (h : Represents J j μ H y) (low : LowRank μ ρ H)
    (precise : j + σ.full < μ) (room : μ ≤ M) : y.rank ≤ μ * μ * ρ := by
  classical
  choose lift hlift using IsJet.exists_series J
  let Image (i : (Fin μ × Fin μ) × Fin n) := LinearMap.range (coefficientAt i.1.1 i.2 H).mulVecLin
  let products (w : Fin N → L) (i) : Image i := ⟨_, fun v => coeff i.1.2 (lift (w v)) i.2, rfl⟩
  have determined (w w') (same : products w = products w') : y *ᵥ w = y *ᵥ w' := funext fun u => by
    have jet (w : Fin N → L) : IsJet J (j + σ.full) μ (∑ v, H u v * lift (w v)) ((y *ᵥ w) u) :=
      .sum (fun v _ => (h u v).mul ((hlift _).mono room) (by omega)) (by omega) room
    refine ((jet w).congr fun k hk => funext fun P => ?_).unique (jet w') precise
    simp only [map_sum, coeff_mul_range, Finset.sum_apply, Pi.mul_apply, sum_comm (s := (univ : Finset (Fin N)))]
    exact sum_congr rfl fun i hi => congrFun (congrArg Subtype.val
      (congrFun same ((⟨i, by have := mem_range.1 hi; omega⟩, ⟨k - i, by omega⟩), P))) u
  let _ (i) : Fintype (Image i) := .ofFinite _
  let _ : Fintype (LinearMap.range y.mulVecLin) := .ofFinite _
  refine (Nat.pow_le_pow_iff_right (Fintype.one_lt_card (α := L))).1 ?_
  calc Fintype.card L ^ y.rank
    _ = Fintype.card (LinearMap.range y.mulVecLin) := Module.card_eq_pow_finrank.symm
    _ ≤ Fintype.card (∀ i, Image i) := Fintype.card_le_of_injective (fun z => products z.2.choose) fun z z' same =>
        Subtype.ext (z.2.choose_spec.symm.trans ((determined _ _ same).trans z'.2.choose_spec))
    _ ≤ ∏ _i : (Fin μ × Fin μ) × Fin n, Fintype.card K ^ ρ := by
        rw [Fintype.card_pi]
        refine prod_le_prod fun i _ => ?_
        rw [Module.card_eq_pow_finrank (K := K)]
        exact Nat.pow_le_pow_right Fintype.card_pos (low _ i.1.1.2 _)
    _ = (Fintype.card K ^ n) ^ (μ * μ * ρ) := by
        simp only [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin]
        ring
    _ ≤ _ := Nat.pow_le_pow_left (J.card_le (by omega)) _

end RigidMatrices.Claims
