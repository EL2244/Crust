import Shared.Probability.Entropy.Conditional

/-! # The entropy of sums in an abelian group -/

noncomputable section

namespace Law

variable {Ω G β : Type*} [AddCommGroup G] (μ : Law Ω) (X Y : Ω → G)

theorem entropy_neg : (μ.map fun ω => -X ω).entropy = (μ.map X).entropy :=
  (μ.map X).entropy_map_of_injective neg_injective
theorem entropy_add_const (c : G) : (μ.map fun ω => X ω + c).entropy = (μ.map X).entropy :=
  (μ.map X).entropy_map_of_injective (add_left_injective c)
theorem entropy_add_le : (μ.map fun ω => X ω + Y ω).entropy ≤ (μ.map X).entropy + (μ.map Y).entropy :=
  (μ.entropy_comp_le (fun ω => (X ω, Y ω)) fun w => w.1 + w.2).trans (μ.entropy_pair_le X Y)
theorem entropy_sub_le : (μ.map fun ω => X ω - Y ω).entropy ≤ (μ.map X).entropy + (μ.map Y).entropy :=
  (μ.entropy_comp_le (fun ω => (X ω, Y ω)) fun w => w.1 - w.2).trans (μ.entropy_pair_le X Y)
/-- Adding something known does not change the conditional entropy. -/
theorem condEntropy_add_known (Z : Ω → β) (f : β → G) : μ.condEntropy (fun ω => X ω + f (Z ω)) Z = μ.condEntropy X Z :=
  μ.condEntropy_congr _ _ _ _ (fun _ _ _ _ => Iff.rfl) fun _ _ _ _ e => by rw [e, add_left_inj]

variable {μ X Y} {Z : Ω → G}

/-- Adding an independent variable does not lower the entropy. -/
theorem Indep.entropy_left_le_add (h : μ.Indep X Y) : (μ.map X).entropy ≤ (μ.map fun ω => X ω + Y ω).entropy :=
  ((μ.condEntropy_add_known X Y fun y => y).trans h.condEntropy_eq).ge.trans (μ.condEntropy_le_entropy _ _)
theorem Indep.entropy_left_le_sub (h : μ.Indep X Y) : (μ.map X).entropy ≤ (μ.map fun ω => X ω - Y ω).entropy := by
  simp only [sub_eq_add_neg]
  exact ((μ.condEntropy_add_known X Y fun y => -y).trans h.condEntropy_eq).ge.trans (μ.condEntropy_le_entropy _ _)

private theorem swap (h : μ.Indep X Y) : μ.Indep Y X :=
  mutualInfo_eq_zero_iff.1 ((μ.mutualInfo_comm Y X).trans (mutualInfo_eq_zero_iff.2 h))

theorem Indep.entropy_right_le_add (h : μ.Indep X Y) : (μ.map Y).entropy ≤ (μ.map fun ω => X ω + Y ω).entropy :=
  (swap h).entropy_left_le_add.trans_eq (congrArg entropy (μ.map_congr fun _ => add_comm _ _))
theorem Indep.entropy_right_le_sub (h : μ.Indep X Y) : (μ.map Y).entropy ≤ (μ.map fun ω => X ω - Y ω).entropy := by
  rw [← μ.entropy_neg fun ω => X ω - Y ω]
  simpa only [neg_sub] using (swap h).entropy_left_le_sub

/-- Ruzsa's triangle inequality for entropy. -/
theorem ruzsa_triangle (h : μ.Indep (fun ω => (X ω, Y ω)) Z) :
    (μ.map fun ω => X ω - Y ω).entropy + (μ.map Z).entropy ≤
      (μ.map fun ω => X ω - Z ω).entropy + (μ.map fun ω => Z ω - Y ω).entropy := by
  have := μ.entropy_add_entropy_le (fun ω => (X ω - Z ω, Z ω - Y ω)) (fun ω => (X ω, Y ω))
    (fun ω => X ω - Y ω) (fun ω => ((X ω, Y ω), Z ω))
    (fun _ _ _ _ e => by simpa only [sub_add_sub_cancel] using congrArg (fun w => w.1 + w.2) e)
    (fun _ _ _ _ e => congrArg (fun w => w.1 - w.2) e)
    fun _ _ _ _ e e' => Prod.ext e' (by simpa only [(Prod.mk.inj e').2, sub_left_inj] using (Prod.mk.inj e).2)
  linarith [h.entropy_pair, μ.entropy_pair_le (fun ω => X ω - Z ω) fun ω => Z ω - Y ω]

/-- The Kaimanovich–Vershik inequality: for independent variables, adding `Z` raises the entropy of `X + Y` by no
more than it raises that of `Y`. -/
theorem kaimanovich_vershik (hXY : μ.Indep X Y) (h : μ.Indep (fun ω => (X ω, Y ω)) Z) :
    (μ.map fun ω => X ω + Y ω + Z ω).entropy + (μ.map Y).entropy ≤
      (μ.map fun ω => X ω + Y ω).entropy + (μ.map fun ω => Y ω + Z ω).entropy := by
  have := μ.entropy_add_entropy_le (fun ω => (X ω + Y ω, Z ω)) (fun ω => (X ω, Y ω + Z ω))
    (fun ω => X ω + Y ω + Z ω) (fun ω => ((X ω, Y ω), Z ω))
    (fun _ _ _ _ e => congrArg (fun w => w.1 + w.2) e)
    (fun _ _ _ _ e => by simpa only [add_assoc] using congrArg (fun w => w.1 + w.2) e)
    fun _ _ _ _ e e' => Prod.ext (Prod.ext (Prod.mk.inj e').1
      (by simpa only [(Prod.mk.inj e').1, add_right_inj] using (Prod.mk.inj e).1)) (Prod.mk.inj e).2
  linarith [h.entropy_pair, hXY.entropy_pair, μ.entropy_pair_le (fun ω => X ω + Y ω) Z,
    μ.entropy_pair_le X fun ω => Y ω + Z ω]

end Law
