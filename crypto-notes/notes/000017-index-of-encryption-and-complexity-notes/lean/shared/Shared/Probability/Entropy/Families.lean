import Shared.Probability.Entropy.Conditional

/-!
# The entropy of a family of random variables

For a family `X`, the joint variable is `fun ω i => X i ω`, and its restriction to a set `S` of indices is
`fun ω (i : S) => X i ω`.
-/

noncomputable section

namespace Law

variable {Ω β γ ι : Type*} {A : ι → Type*} (μ : Law Ω) (X : ∀ i, Ω → A i) (Y : Ω → β) (Z : Ω → γ)

theorem restrict_eq_restrict_iff (S : Finset ι) (ω ω' : Ω) :
    ((fun i : S => X i ω) = fun i : S => X i ω') ↔ ∀ i ∈ S, X i ω = X i ω' :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.2⟩

/-! ## Subfamilies -/

theorem condEntropy_restrict_empty : μ.condEntropy (fun ω (i : (∅ : Finset ι)) => X i ω) Z = 0 :=
  condEntropy_eq_zero_iff.2 fun _ _ _ _ _ => funext fun i => absurd i.2 (Finset.notMem_empty _)
theorem condEntropy_restrict_univ [Fintype ι] :
    μ.condEntropy (fun ω (i : (Finset.univ : Finset ι)) => X i ω) Z = μ.condEntropy (fun ω i => X i ω) Z :=
  μ.condEntropy_congr _ _ _ _ (fun _ _ _ _ => Iff.rfl) fun _ _ _ _ _ =>
    ⟨fun h => funext fun i => congrFun h ⟨i, Finset.mem_univ i⟩, fun h => funext fun i => congrFun h i.1⟩
theorem condEntropy_restrict_insert [DecidableEq ι] (j : ι) (S : Finset ι) :
    μ.condEntropy (fun ω (i : (insert j S : Finset ι)) => X i ω) Z =
      μ.condEntropy (fun ω (i : S) => X i ω) Z + μ.condEntropy (X j) fun ω => (fun i : S => X i ω, Z ω) := by
  rw [← condEntropy_pair']
  refine μ.condEntropy_congr _ _ _ _ (fun _ _ _ _ => Iff.rfl) fun ω _ ω' _ _ => ?_
  rw [Prod.mk.injEq, restrict_eq_restrict_iff X, restrict_eq_restrict_iff X, Finset.forall_mem_insert]
theorem condEntropy_restrict_mono {S T : Finset ι} (h : S ⊆ T) :
    μ.condEntropy (fun ω (i : S) => X i ω) Z ≤ μ.condEntropy (fun ω (i : T) => X i ω) Z :=
  μ.condEntropy_mono _ _ _ _ fun _ _ _ _ e => ⟨e, fun e => funext fun i => congrFun e ⟨i, h i.2⟩⟩
theorem condEntropy_given_restrict_anti {S T : Finset ι} (h : S ⊆ T) :
    (μ.condEntropy Y fun ω => (fun i : T => X i ω, Z ω)) ≤ μ.condEntropy Y fun ω => (fun i : S => X i ω, Z ω) :=
  μ.condEntropy_le_given_comp Y (fun ω => (fun i : T => X i ω, Z ω))
    fun w => ((fun i => w.1 ⟨i, h i.2⟩ : ∀ i : S, A i), w.2)
theorem entropy_restrict_mono {S T : Finset ι} (h : S ⊆ T) :
    (μ.map fun ω (i : S) => X i ω).entropy ≤ (μ.map fun ω (i : T) => X i ω).entropy :=
  μ.entropy_map_mono _ _ fun _ _ _ _ e => funext fun i => congrFun e ⟨i, h i.2⟩
theorem entropy_restrict_empty : (μ.map fun ω (i : (∅ : Finset ι)) => X i ω).entropy = 0 := by
  simpa only [condEntropy_const] using μ.condEntropy_restrict_empty X fun _ => ()
theorem entropy_restrict_univ [Fintype ι] :
    (μ.map fun ω (i : (Finset.univ : Finset ι)) => X i ω).entropy = (μ.map fun ω i => X i ω).entropy := by
  simpa only [condEntropy_const] using μ.condEntropy_restrict_univ X fun _ => ()
theorem entropy_restrict_singleton (j : ι) :
    (μ.map fun ω (i : ({j} : Finset ι)) => X i ω).entropy = (μ.map (X j)).entropy :=
  μ.entropy_map_congr _ _ fun _ _ _ _ => (restrict_eq_restrict_iff X _ _ _).trans (by simp)
/-- The entropy of a subfamily is a submodular function of the set of indices. -/
theorem condEntropy_restrict_submodular [DecidableEq ι] (S T : Finset ι) :
    μ.condEntropy (fun ω (i : (S ∪ T : Finset ι)) => X i ω) Z + μ.condEntropy (fun ω (i : (S ∩ T : Finset ι)) => X i ω) Z ≤
      μ.condEntropy (fun ω (i : S) => X i ω) Z + μ.condEntropy (fun ω (i : T) => X i ω) Z := by
  have := μ.entropy_add_entropy_le (fun ω => (fun i : S => X i ω, Z ω)) (fun ω => (fun i : T => X i ω, Z ω))
    (fun ω => (fun i : (S ∩ T : Finset ι) => X i ω, Z ω)) (fun ω => (fun i : (S ∪ T : Finset ι) => X i ω, Z ω))
    (fun _ _ _ _ e => Prod.ext (funext fun i => congrFun (Prod.mk.inj e).1 ⟨i, (Finset.mem_inter.1 i.2).1⟩) (Prod.mk.inj e).2)
    (fun _ _ _ _ e => Prod.ext (funext fun i => congrFun (Prod.mk.inj e).1 ⟨i, (Finset.mem_inter.1 i.2).2⟩) (Prod.mk.inj e).2)
    fun _ _ _ _ e e' => Prod.ext (funext fun i => (Finset.mem_union.1 i.2).elim
      (fun h => congrFun (Prod.mk.inj e).1 ⟨i, h⟩) fun h => congrFun (Prod.mk.inj e').1 ⟨i, h⟩) (Prod.mk.inj e).2
  simp only [condEntropy]
  linarith
theorem entropy_restrict_submodular [DecidableEq ι] (S T : Finset ι) :
    (μ.map fun ω (i : (S ∪ T : Finset ι)) => X i ω).entropy + (μ.map fun ω (i : (S ∩ T : Finset ι)) => X i ω).entropy ≤
      (μ.map fun ω (i : S) => X i ω).entropy + (μ.map fun ω (i : T) => X i ω).entropy := by
  simpa only [condEntropy_const] using μ.condEntropy_restrict_submodular X (fun _ => ()) S T

/-! ## Chain rules -/

theorem condEntropy_restrict_eq_sum [LinearOrder ι] (S : Finset ι) : μ.condEntropy (fun ω (i : S) => X i ω) Z =
    ∑ j ∈ S, μ.condEntropy (X j) fun ω => (fun i : (S.filter (· < j) : Finset ι) => X i ω, Z ω) := by
  suffices ∀ (F : Finset ι → ℝ) (G : ι → Finset ι → ℝ), F ∅ = 0 → (∀ j S, F (insert j S) = F S + G j S) →
      F S = ∑ j ∈ S, G j (S.filter (· < j)) from
    this (fun S => μ.condEntropy (fun ω (i : S) => X i ω) Z)
      (fun j S => μ.condEntropy (X j) fun ω => (fun i : S => X i ω, Z ω))
      (μ.condEntropy_restrict_empty X Z) (μ.condEntropy_restrict_insert X Z)
  intro F G empty step
  induction S using Finset.induction_on_max with
  | empty => exact empty
  | insert j S top ih =>
    rw [step, ih, Finset.sum_insert fun h => lt_irrefl _ (top j h), add_comm, Finset.filter_insert,
      ite_eq_right (lt_irrefl j), Finset.filter_true_of_mem top]
    exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [Finset.filter_insert, ite_eq_right (not_lt.2 (top i hi).le)])

/-- The chain rule: `H(X₁, …, Xₙ | Z) = ∑ H(Xⱼ | X₁, …, Xⱼ₋₁, Z)`. -/
theorem condEntropy_family [Fintype ι] [LinearOrder ι] : μ.condEntropy (fun ω i => X i ω) Z =
    ∑ j, μ.condEntropy (X j) fun ω => (fun i : {i // i < j} => X i ω, Z ω) := by
  rw [← condEntropy_restrict_univ, condEntropy_restrict_eq_sum]
  refine Finset.sum_congr rfl fun j _ => μ.condEntropy_congr _ _ _ _ (fun _ _ _ _ => ?_) fun _ _ _ _ _ => Iff.rfl
  simp [funext_iff]
/-- The chain rule: `H(X₁, …, Xₙ) = ∑ H(Xⱼ | X₁, …, Xⱼ₋₁)`. -/
theorem entropy_family [Fintype ι] [LinearOrder ι] :
    (μ.map fun ω i => X i ω).entropy = ∑ j, μ.condEntropy (X j) fun ω (i : {i // i < j}) => X i ω := by
  rw [← μ.condEntropy_const _ (), condEntropy_family]
  exact Finset.sum_congr rfl fun j _ => μ.condEntropy_congr _ _ _ _ (by simp) fun _ _ _ _ _ => Iff.rfl
/-- The chain rule: `I(X₁, …, Xₙ ; Y | Z) = ∑ I(Xⱼ ; Y | X₁, …, Xⱼ₋₁, Z)`. -/
theorem condMutualInfo_family [Fintype ι] [LinearOrder ι] : μ.condMutualInfo (fun ω i => X i ω) Y Z =
    ∑ j, μ.condMutualInfo (X j) Y fun ω => (fun i : {i // i < j} => X i ω, Z ω) := by
  rw [condMutualInfo, condEntropy_family, condEntropy_family, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ - ·) (μ.condEntropy_congr _ _ _ _
    (fun _ _ _ _ => by simp only [Prod.mk.injEq]; exact and_left_comm) fun _ _ _ _ _ => Iff.rfl)
theorem mutualInfo_family [Fintype ι] [LinearOrder ι] :
    μ.mutualInfo (fun ω i => X i ω) Y = ∑ j, μ.condMutualInfo (X j) Y fun ω (i : {i // i < j}) => X i ω := by
  rw [mutualInfo, entropy_family, condEntropy_family, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ - ·) (μ.condEntropy_given_pair_comm _ _ _)

/-- The chain rule for a growing transcript `T`: the information that its steps reveal about `Y` adds up. -/
theorem sum_condMutualInfo_succ {B : ℕ → Type*} (T : ∀ n, Ω → B n) (n : ℕ)
    (h : ∀ i < n, ∀ ω ∈ μ.support, ∀ ω' ∈ μ.support, T (i + 1) ω = T (i + 1) ω' → T i ω = T i ω') :
    ∑ i ∈ Finset.range n, μ.condMutualInfo Y (T (i + 1)) (T i) = μ.condEntropy Y (T 0) - μ.condEntropy Y (T n) := by
  rw [← Finset.sum_range_sub' fun i => μ.condEntropy Y (T i)]
  exact Finset.sum_congr rfl fun i hi => congrArg (_ - ·) (μ.condEntropy_congr _ _ _ _
    (fun ω a ω' b => ⟨congrArg Prod.fst, fun e => Prod.ext e (h i (Finset.mem_range.1 hi) ω a ω' b e)⟩)
    fun _ _ _ _ _ => Iff.rfl)

/-! ## Subadditivity -/

/-- The terms of the chain rule split the entropy of a family among its members, in such a way that every subfamily
has at least the sum of its shares. -/
theorem exists_entropy_shares [Fintype ι] : ∃ w : ι → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ μ.condEntropy (X i) Z) ∧
    ∑ i, w i = μ.condEntropy (fun ω i => X i ω) Z ∧
    ∀ S : Finset ι, ∑ i ∈ S, w i ≤ μ.condEntropy (fun ω (i : S) => X i ω) Z := by
  have : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Equiv.injective _)
  refine ⟨fun j => μ.condEntropy (X j) fun ω => (fun i : (Finset.univ.filter (· < j) : Finset ι) => X i ω, Z ω),
    fun j => ⟨μ.condEntropy_nonneg _ _, μ.condEntropy_given_pair_le_snd _ _ _⟩,
    (μ.condEntropy_restrict_eq_sum X Z _).symm.trans (μ.condEntropy_restrict_univ X Z), fun S => ?_⟩
  rw [condEntropy_restrict_eq_sum]
  exact Finset.sum_le_sum fun j _ =>
    μ.condEntropy_given_restrict_anti X (X j) Z (Finset.filter_subset_filter _ (Finset.subset_univ S))

theorem condEntropy_family_le_sum [Fintype ι] : μ.condEntropy (fun ω i => X i ω) Z ≤ ∑ i, μ.condEntropy (X i) Z := by
  obtain ⟨w, each, total, -⟩ := μ.exists_entropy_shares X Z
  exact total ▸ Finset.sum_le_sum fun i _ => (each i).2
theorem entropy_family_le_sum [Fintype ι] : (μ.map fun ω i => X i ω).entropy ≤ ∑ i, (μ.map (X i)).entropy := by
  simpa only [condEntropy_const] using μ.condEntropy_family_le_sum X fun _ => ()
theorem entropy_le_sum_marginals [Fintype ι] (μ : Law (∀ i, A i)) : μ.entropy ≤ ∑ i, (μ.map fun x => x i).entropy :=
  μ.entropy_family_le_sum fun i x => x i
theorem entropy_restrict_le_sum (S : Finset ι) : (μ.map fun ω (i : S) => X i ω).entropy ≤ ∑ i ∈ S, (μ.map (X i)).entropy :=
  (μ.entropy_family_le_sum fun i : S => X i).trans_eq (Finset.sum_coe_sort S fun i => (μ.map (X i)).entropy)

/-! ## Independent families -/

variable {μ X}

theorem MutuallyIndep.entropy_family [Fintype ι] (h : μ.MutuallyIndep X) :
    (μ.map fun ω i => X i ω).entropy = ∑ i, (μ.map (X i)).entropy := (congrArg entropy h).trans (entropy_pi _)
theorem MutuallyIndep.entropy_restrict [Finite ι] (h : μ.MutuallyIndep X) (S : Finset ι) :
    (μ.map fun ω (i : S) => X i ω).entropy = ∑ i ∈ S, (μ.map (X i)).entropy :=
  have part : μ.MutuallyIndep fun i : S => X i :=
    (congrArg (fun ν : Law (∀ i, A i) => ν.map fun x (i : S) => x i.1) h).trans
      (pi_map_comp (fun i => μ.map (X i)) Subtype.val_injective)
  part.entropy_family.trans (Finset.sum_coe_sort S fun i => (μ.map (X i)).entropy)
/-- Information about independent variables is superadditive. -/
theorem MutuallyIndep.sum_mutualInfo_le [Fintype ι] (h : μ.MutuallyIndep X) (Y : Ω → β) :
    ∑ i, μ.mutualInfo (X i) Y ≤ μ.mutualInfo (fun ω i => X i ω) Y := by
  simp only [mutualInfo, Finset.sum_sub_distrib, h.entropy_family]
  exact sub_le_sub_left (μ.condEntropy_family_le_sum X Y) _
/-- The same for variables that are independent given `Z`. -/
theorem sum_condMutualInfo_le [Fintype ι] (h : ∀ z, 0 < μ.pr (Z · = z) → (μ.cond (Z · = z)).MutuallyIndep X) :
    ∑ i, μ.condMutualInfo (X i) Y Z ≤ μ.condMutualInfo (fun ω i => X i ω) Y Z := by
  simp only [condMutualInfo_eq_ex, ← ex_sum]
  exact ex_mono_support _ fun z hz => (h z (mass_pos hz)).sum_mutualInfo_le Y

end Law
