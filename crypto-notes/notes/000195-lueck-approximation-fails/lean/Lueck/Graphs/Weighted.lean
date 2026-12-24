import Lueck.Graphs

/-!
# The graphs of a matrix over `Fₚ[Γ]`, with the coefficients on the edges
-/

noncomputable section

open Filter Topology Fintype

namespace Lueck

namespace LabelledGraph

variable {T Γ Q R : Type} [Group Γ] [Group Q] [AddCommMonoid R] (A : LabelledGraph T Γ) (κ : T → T → Γ → R)

open Classical in
/-- Give every label a coefficient, and add the coefficients of the labels that lead from `v` to `w` in a cover. -/
def entry (φ : Γ →* Q) (v w : T × Q) : R := ∑ γ ∈ A.labels v.1 w.1, if v.2 * φ γ = w.2 then κ v.1 w.1 γ else 0

theorem entry_eq_zero {φ : Γ →* Q} {v w : T × Q} (h : ¬(A.cover φ).Adj v w) : A.entry κ φ v w = 0 :=
  Finset.sum_eq_zero fun γ hγ => ite_eq_right fun e => h ⟨γ, hγ, e⟩

variable {κ} (symm : ∀ s t γ, κ t s γ⁻¹ = κ s t γ) (ι : R → ℤ)

include symm in
theorem entry_symm (φ : Γ →* Q) (v w : T × Q) : A.entry κ φ v w = A.entry κ φ w v :=
  Finset.sum_nbij' (·⁻¹) (·⁻¹) (fun _ => A.symm) (fun _ => A.symm) (by simp) (by simp) fun γ _ => by
    rw [symm, map_inv]
    congr 1
    exact propext (eq_comm.trans mul_inv_eq_iff_eq_mul.symm)

variable [Fintype T]

theorem eventually_sameWeightedBall (c : ResidualChain Γ) (r : ℕ) (t : T) : ∀ᶠ n in atTop, ∀ g,
    SameWeightedBall r (A.cover (.id Γ)) (fun v w => ι (A.entry κ (.id Γ) v w)) (t, 1)
      (A.cover (QuotientGroup.mk' (c.term n))) (fun v w => ι (A.entry κ (QuotientGroup.mk' (c.term n)) v w))
      (t, g) := by
  filter_upwards [A.eventually_iso c r t] with n h g
  obtain ⟨⟨e, he⟩, edges⟩ := h g
  refine ⟨e, Subtype.ext (by simp [he]), fun v w _ => congrArg ι ?_⟩
  rw [he, he]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  congr 1
  exact propext ⟨edges v v.2 w w.2 γ hγ, fun e => (mul_assoc ..).trans (congrArg (fun x : Γ => g * x) e)⟩

variable [Nonempty T]

/-- The finite cover that belongs to `N`, with its entries written as integers. -/
def weightedCover (N : Subgroup Γ) [N.Normal] [N.FiniteIndex] : WeightedGraph where
  toFiniteGraph := A.finiteCover N
  weight v w := ι (A.entry κ (QuotientGroup.mk' N) v w)
  weight_symm v w := congrArg ι (A.entry_symm symm _ v w)

theorem tendsto_weightedFrequency (c : ResidualChain Γ) (r : ℕ) {W : Type} (B : SimpleGraph W) (b : W → W → ℤ) (w : W) :
    Tendsto (fun n => (A.weightedCover symm ι (c.term n)).frequency r B b w) atTop
      (𝓝 ((Nat.card {t //
        SameWeightedBall r (A.cover (.id Γ)) (fun v w => ι (A.entry κ (.id Γ) v w)) (t, 1) B b w} : ℝ) / Nat.card T)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_all.2 (A.eventually_sameWeightedBall (κ := κ) ι c r)] with n same
  let G := A.weightedCover symm ι (c.term n)
  let split : {v // SameWeightedBall r G.graph G.weight v B b w} ≃
      {t // SameWeightedBall r (A.cover (.id Γ)) (fun v w => ι (A.entry κ (.id Γ) v w)) (t, 1) B b w} × Γ ⧸ c.term n :=
    { toFun v := (⟨v.1.1, (same v.1.1 v.1.2).trans v.2⟩, v.1.2)
      invFun z := ⟨(z.1.1, z.2), (same z.1 z.2).symm.trans z.1.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have vertices : Nat.card G.Vertex = Nat.card T * Nat.card (Γ ⧸ c.term n) := Nat.card_prod _ _
  rw [WeightedGraph.frequency, Nat.card_congr split, Nat.card_prod, vertices, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

end LabelledGraph

variable {Γ I J : Type} [Group Γ] {p : ℕ} [Fact p.Prime] (M : Matrix I J (MonoidAlgebra (ZMod p) Γ))

/-- The coefficient with which an unknown occurs in an equation. -/
def coefficient : I ⊕ J → I ⊕ J → Γ → ZMod p
  | .inl i, .inr j, γ => (M i j).coeff γ
  | .inr j, .inl i, γ => (M i j).coeff γ⁻¹
  | _, _, _ => 0

theorem coefficient_symm (s t : I ⊕ J) (γ : Γ) : coefficient M t s γ⁻¹ = coefficient M s t γ := by
  rcases s with i | j <;> rcases t with i' | j' <;> simp [coefficient]

variable [Fintype I] [Fintype J] [Nonempty J] (N : Subgroup Γ) [N.Normal] [N.FiniteIndex]

/-- The graph of equations and unknowns at `N`, with the coefficients as integers from `0` to `p - 1`. -/
def weightedIncidence : WeightedGraph := (incidence M).weightedCover (coefficient_symm M) (fun x => x.val) N

theorem abs_weight_le (v w) : |(weightedIncidence M N).weight v w| ≤ p :=
  (Nat.abs_cast _).trans_le (Nat.cast_le.2 (ZMod.val_lt _).le)

theorem normalizedRank_weightedIncidence :
    (weightedIncidence M N).normalizedRank p = 2 * (card J - normalizedNullity M N) / (card I + card J) := by
  classical
  let _ : Fintype ((I ⊕ J) × Γ ⧸ N) := (weightedIncidence M N).fintype
  let B := (incidence M).entry (coefficient M) (QuotientGroup.mk' N)
  refine .trans ?_ (rank_div_card M N (.of B) ((incidence M).entry_symm (coefficient_symm M) _)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun i j g g' => ?_)
  · refine congrArg (fun X : Matrix _ _ (ZMod p) => (X.rank : ℝ) / _) (Matrix.ext fun v w => ?_)
    by_cases h : (weightedIncidence M N).graph.Adj v w
    · exact (ite_eq_left h).trans ((Int.cast_natCast _).trans (ZMod.natCast_zmod_val _))
    · exact (ite_eq_right h).trans ((incidence M).entry_eq_zero _ h).symm
  · exact Finset.sum_congr rfl fun γ _ => by simp only [mul_boole]; congr

end Lueck
