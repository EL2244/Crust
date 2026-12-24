import PlantedXor.IdentityFactor.RandomSubspace

/-!
# The identity behind the pad for tall matrices (Lemma 14.2)

Let `U ⊗ I = Z + E`, where `E` has low rank, and reveal `U` on a random subspace `V`. On the copies of `V` the error is then
known in terms of `Z`, and by Lemma 14.1 this determines it on half of all copies, up to a secret matrix with few rows. A
public random matrix `Ψ` selects `card H` of these copies. Taking different unrevealed columns of `U` from each, we get a
tall matrix that is expressed exactly through `Z`.

The rows of `U` are indexed by `A`, its columns by `T ⊕ B × H`, and the copies by `O`.
-/

noncomputable section
namespace PlantedXor.IdentityFactor
open Complexity Matrix
open scoped Kronecker
open Fintype (card)

variable {A B H T N O X Y : Type}

/-! ## The parts of `U` -/

/-- The matrix `U V`, which is published. -/
def revealed [Fintype T] [Fintype N] [DecidableEq T] (V : T → N → F2) (U : Matrix A (T ⊕ N) F2) : Matrix A T F2 :=
  U * frame V

/-- The pad `Π`: the last columns of `U` are cut into `card H` groups, and these are put on top of each other. -/
def stacked (U : Matrix A (T ⊕ B × H) F2) : Matrix (A × H) B F2 := of fun p i => U p.1 (.inr (i, p.2))

/-- For a uniform family, the pads are uniform and independent of what is published. -/
theorem revealed_stacked_bijective [Fintype B] [Fintype H] [Fintype T] [DecidableEq T] (J : Type) (V : T → B × H → F2) :
    Function.Bijective fun U : J → Matrix A (T ⊕ B × H) F2 => (fun j => revealed V (U j), fun j => stacked (U j)) := by
  have split (U : Matrix A (T ⊕ B × H) F2) : revealed V U = U.toCols₁ + U.toCols₂ * (of V)ᵀ := by
    simpa [revealed, frame] using fromCols_mul_fromRows U.toCols₁ U.toCols₂ 1 (of V)ᵀ
  let unstack (P : Matrix (A × H) B F2) : Matrix A (B × H) F2 := of fun y i => P (y, i.2) i.1
  have last (U : Matrix A (T ⊕ B × H) F2) : unstack (stacked U) = U.toCols₂ := rfl
  exact Function.bijective_iff_has_inverse.2 ⟨fun c j => fromCols (c.1 j - unstack (c.2 j) * (of V)ᵀ) (unstack (c.2 j)),
    fun U => by simp [split, last], fun c => Prod.ext (by simp [split]) rfl⟩

/-! ## The expression for the pad -/

/-- The matrix `I ⊗ x`, for a column vector `x`. -/
def spread (B : Type) [DecidableEq B] (x : X → F2) : Matrix (X × B) B F2 := of fun p i => if p.2 = i then x p.1 else 0

/-- The expression `G T' + G' (I ⊗ x)` in the factors `G`, `G'` and the secrets `T'`, `x`. -/
def evalPad [Fintype T] [Fintype X] [Fintype B] [DecidableEq B] (G : Matrix A T F2 × Matrix A (X × B) F2)
    (s : Matrix T B F2 × (X → F2)) : Matrix A B F2 := G.1 * s.1 + G.2 * spread B s.2

/-- All copies of the columns from which the pad is made. -/
def lastColumns (E : Matrix Y ((T ⊕ B × H) × O) F2) : Matrix Y ((H × O) × B) F2 :=
  of fun y p => E y (.inr (p.2, p.1.1), p.1.2)

/-- The two secrets `T'` and `x`, read from one vector. -/
def parts (σ : T × B ⊕ X → F2) : Matrix T B F2 × (X → F2) := (of fun t i => σ (.inl (t, i)), fun o => σ (.inr o))

variable [Fintype B] [Fintype H] [Fintype O] [DecidableEq B]

theorem lastColumns_mul_spread (E : Matrix Y ((T ⊕ B × H) × O) F2) (x : H × O → F2) (y : Y) (i : B) :
    (lastColumns E * spread B x) y i = ∑ h, ∑ o, E y (.inr (i, h), o) * x (h, o) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, lastColumns, spread]

/-- The public randomness: the subspace `V` and the matrix `Ψ`. -/
abbrev Seed (B H T O : Type) : Type := (T → B × H → F2) × Matrix H O F2

variable [Fintype T] [DecidableEq T] [DecidableEq O]

/-- The factors `G` and `G'`. They are linear in the published matrix `R = U V` and in `Z`. -/
def factors [Fintype A] [DecidableEq A] (ω : Seed B H T O) (R : Matrix A T F2)
    (Z : Matrix (A × O) ((T ⊕ B × H) × O) F2) : Matrix (A × H) (T × O) F2 × Matrix (A × H) ((H × O) × B) F2 :=
  ((1 : Matrix A A F2) ⊗ₖ ω.2 * (R ⊗ₖ (1 : Matrix O O F2) - onSubspace ω.1 Z), (1 : Matrix A A F2) ⊗ₖ ω.2 * lastColumns Z)

omit [DecidableEq B] in
theorem factors_add [Fintype A] [DecidableEq A] (ω : Seed B H T O) (R R' : Matrix A T F2)
    (Z Z' : Matrix (A × O) ((T ⊕ B × H) × O) F2) : factors ω (R + R') (Z + Z') = factors ω R Z + factors ω R' Z' := by
  have last : lastColumns (Z + Z') = lastColumns Z + lastColumns Z' := rfl
  rw [factors, add_kronecker, onSubspace, Matrix.add_mul, add_sub_add_comm, last, Matrix.mul_add, Matrix.mul_add]
  rfl

/-! ## The secrets solve a system of linear equations -/

/-- The left sides of the equations `E C - E (V ⊗ I) T' = 0` and `Ψ xʰ = eₕ`. -/
def equations (ω : Seed B H T O) (E : Matrix Y ((T ⊕ B × H) × O) F2) (σ : (T × O) × B ⊕ H × O → F2)
    (k : Y × B ⊕ H × H) : F2 :=
  Sum.elim (fun p => ∑ h, ∑ o, E p.1 (.inr (p.2, h), o) * σ (.inr (h, o)) - ∑ t, onSubspace ω.1 E p.1 t * σ (.inl (t, p.2)))
    (fun p => ∑ o, ω.2 p.1 o * σ (.inr (p.2, o))) k

/-- Their right sides. -/
def rightSides [DecidableEq H] (k : Y ⊕ H × H) : F2 := Sum.elim (fun _ => 0) (fun p => if p.1 = p.2 then 1 else 0) k

omit [DecidableEq B] in
theorem equations_add (ω : Seed B H T O) (E : Matrix Y ((T ⊕ B × H) × O) F2) (σ σ' : (T × O) × B ⊕ H × O → F2) :
    equations ω E (σ + σ') = equations ω E σ + equations ω E σ' := by
  funext k
  rcases k with p | p <;>
    simp only [equations, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, mul_add, Finset.sum_add_distrib, add_sub_add_comm]

variable [DecidableEq H]

omit [DecidableEq B] in
/-- A run is *good* if the equations can be solved. By Lemma 14.1 almost all runs are good. -/
theorem pr_unsolvable [Fintype Y] (E : Matrix Y ((T ⊕ B × H) × O) F2) {s n : ℕ} (pos : 0 < s)
    (low : 2 * E.rank ≤ s * card O) (wide : s + (card O * card O + n) ≤ card T) (many : 2 * (card H + n) ≤ card O) :
    ((unif (Seed B H T O)).pr fun ω => ¬∃ σ, equations ω E σ = rightSides) ≤ 2 / 2 ^ n := by
  obtain ⟨K, half, unabsorbed⟩ := random_subspace E pos low wide
  have missed := pr_not_onto (H := H) K (n := n) (by omega)
  rw [← pr_unif_fst (Ξ := Matrix H O F2)] at unabsorbed
  rw [← pr_unif_snd (Ξ := T → B × H → F2)] at missed
  refine (Law.pr_le_add _ fun ω bad => ?_).trans ((add_le_add unabsorbed missed).trans_eq (by ring))
  refine not_and_or.1 fun ⟨absorbed, onto⟩ => bad ?_
  choose x mem inverse using fun h => onto fun h' => if h' = h then 1 else 0
  choose c solves using fun (i : B) (h : H) => absorbed (x h) (mem h) (.inr (i, h))
  refine ⟨Sum.elim (fun p => ∑ h, c p.2 h p.1) fun p => x p.1 p.2, funext fun k => ?_⟩
  rcases k with ⟨y, i⟩ | ⟨h', h⟩
  · simp only [equations, rightSides, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, sub_eq_zero]
    exact (Finset.sum_congr rfl fun h _ => (congrFun (solves i h) y).symm).trans Finset.sum_comm
  · exact congrFun (inverse h) h'

/-- **The identity in a good run.** -/
theorem stacked_eq [Fintype A] [DecidableEq A] {ω : Seed B H T O} {U : Matrix A (T ⊕ B × H) F2}
    {Z : Matrix (A × O) ((T ⊕ B × H) × O) F2} {σ : (T × O) × B ⊕ H × O → F2}
    (solves : equations ω (U ⊗ₖ (1 : Matrix O O F2) - Z) σ = rightSides) :
    stacked U = evalPad (factors ω (revealed ω.1 U) Z) (parts σ) := by
  have restrict : onSubspace ω.1 (U ⊗ₖ (1 : Matrix O O F2) - Z) =
      revealed ω.1 U ⊗ₖ (1 : Matrix O O F2) - onSubspace ω.1 Z := by
    simp only [onSubspace, revealed, Matrix.sub_mul, ← mul_kronecker_mul, mul_one]
  -- On the chosen copies, the error is given by its restriction to the subspace.
  have absorbed : (lastColumns (U ⊗ₖ (1 : Matrix O O F2)) - lastColumns Z) * spread B (parts σ).2 =
      onSubspace ω.1 (U ⊗ₖ (1 : Matrix O O F2) - Z) * (parts σ).1 := Matrix.ext fun y i =>
    (lastColumns_mul_spread (U ⊗ₖ (1 : Matrix O O F2) - Z) _ y i).trans (sub_eq_zero.1 (congrFun solves (.inl (y, i))))
  rw [restrict, Matrix.sub_mul, sub_eq_iff_eq_add] at absorbed
  simp only [evalPad, factors]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, ← absorbed]
  -- The matrix `Ψ` takes each group of columns from its own copy.
  ext ⟨y, h⟩ i
  have inverse (h' : H) : ∑ o, ω.2 h o * (parts σ).2 (h', o) = if h = h' then 1 else 0 := congrFun solves (.inr (h, h'))
  have copy (o : O) : (lastColumns (U ⊗ₖ (1 : Matrix O O F2)) * spread B (parts σ).2) (y, o) i =
      ∑ h', U y (.inr (i, h')) * (parts σ).2 (h', o) := by
    simp [lastColumns_mul_spread, Matrix.one_apply]
  have select (M : Matrix (A × O) B F2) : ((1 : Matrix A A F2) ⊗ₖ ω.2 * M) (y, h) i = ∑ o, ω.2 h o * M (y, o) i := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp [Matrix.one_apply]
  simp only [select, copy, Finset.mul_sum, mul_left_comm (ω.2 h _)]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, inverse, stacked]

end PlantedXor.IdentityFactor
