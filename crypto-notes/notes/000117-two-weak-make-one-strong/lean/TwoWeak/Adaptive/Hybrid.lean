import TwoWeak.Adaptive.Isometry

/-!
# The four experiments

This is the proof of Theorem 4.2, for laws with finite support. Each factor is kept in superposition in a register of its own,
and is either real or ideal. The two experiments with one real factor stay close to the one with none, because a distinguisher
together with an ideal factor is equivariant. A call to a factor does not change the distance between the two experiments in
which that factor is real. So the experiment with two real factors drifts away only slowly.
-/

noncomputable section
namespace TwoWeak
open Matrix Shared.Quantum
open scoped Kronecker
variable {G X H W K₁ K₂ : Type} [Fintype X] [DecidableEq X] [Fintype H] [Fintype W] [DecidableEq W] [Fintype K₁] [Fintype K₂]
  {μ₁ μ₂ ν : Law G}

/-! ## Experiments -/

section Experiment
variable (V₁ : Matrix K₁ μ₁.support ℂ) (V₂ : Matrix K₂ μ₂.support ℂ) (u : G → G → Ket H)

/-- The state `u g₁ g₂` of the distinguisher, beside two registers that hold the factors. -/
def experiment : Ket ((H × K₂) × K₁) := purify V₁ fun g₁ => purify V₂ (u g₁)

omit [Fintype H] [Fintype K₁] [Fintype K₂] in
theorem experiment_flip (i : H) (k₁ : K₁) (k₂ : K₂) :
    experiment V₂ V₁ (flip u) ((i, k₁), k₂) = experiment V₁ V₂ u ((i, k₂), k₁) := by
  simp only [experiment, purify_apply, Finset.mul_sum, flip]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq G] {V₁ V₂} (h₁ : IsIsometry V₁) (h₂ : IsIsometry V₂)
include h₁ h₂

theorem normSq_experiment : normSq (experiment V₁ V₂ u) = μ₁.ex fun g₁ => μ₂.ex fun g₂ => normSq (u g₁ g₂) := by
  simp only [experiment, normSq_purify _ h₁, normSq_purify _ h₂]

theorem outcomeProb_experiment (E : H → Prop) :
    outcomeProb (experiment V₁ V₂ u) (fun p => E p.1.1) = μ₁.ex fun g₁ => μ₂.ex fun g₂ => outcomeProb (u g₁ g₂) E :=
  (outcomeProb_purify _ h₁ fun p : H × K₂ => E p.1).trans (μ₁.ex_congr fun g₁ => outcomeProb_purify (u g₁) h₂ E)

end Experiment

/-- The length of `u` when both factors are ideal. -/
def length (ν : Law G) (u : G → G → Ket H) : ℝ := √(ν.ex fun g₁ => ν.ex fun g₂ => normSq (u g₁ g₂))

theorem length_flip (u : G → G → Ket H) : length ν (flip u) = length ν u := congrArg Real.sqrt (ν.ex_comm ν _)

theorem length_sq (u : G → G → Ket H) : length ν u ^ 2 = ν.ex fun g₁ => ν.ex fun g₂ => normSq (u g₁ g₂) :=
  Real.sq_sqrt (ν.ex_nonneg _ fun _ => ν.ex_nonneg _ fun _ => normSq_nonneg _)

theorem length_mulVec [DecidableEq H] (u : G → G → Ket H) {M : G → G → Op H} (unitary : ∀ g₁ g₂, IsUnitary (M g₁ g₂)) :
    length ν (fun g₁ g₂ => M g₁ g₂ *ᵥ u g₁ g₂) = length ν u := by
  simp only [length, (unitary _ _).normSq_mulVec]

variable [Group G] [DecidableEq G] {σ : UnitaryRep G X} {Q t : ℕ} {η₁ η₂ : ℝ}
variable (R₁ : CommonRegister σ Q η₁ μ₁ ν) (R₂ : CommonRegister σ Q η₂ μ₂ ν)

/-- The distance between the experiment with two real factors and the one with two ideal factors. -/
def distance (u : G → G → Ket H) : ℝ := ‖experiment R₁.real R₂.real u - experiment R₁.ideal R₂.ideal u‖₂

theorem distance_flip (u : G → G → Ket H) : distance R₂ R₁ (flip u) = distance R₁ R₂ u := by
  simp only [distance, norm₂_eq_sqrt, normSq, Fintype.sum_prod_type, Pi.sub_apply, experiment_flip]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

variable [DecidableEq H]

/-- The distinguisher's own gates do not change the distance. -/
theorem distance_gate (u : G → G → Ket H) {U : Op H} (unitary : IsUnitary U) :
    distance R₁ R₂ (fun g₁ g₂ => U *ᵥ u g₁ g₂) = distance R₁ R₂ u := by
  simp only [distance, experiment, purify_mulVec, ← mulVec_sub]
  exact (IsIsometry.kronecker (IsIsometry.kronecker unitary isUnitary_one) isUnitary_one).norm₂_mulVec _

/-! ## One call to a factor -/

/-- `u` has degree at most `Q` in each factor, and can be brought up to date when both factors are relabelled in the same way. -/
structure JointlyEquivariant (σ : UnitaryRep G X) (Q : ℕ) (u : G → G → Ket H) : Prop where
  degree₁ : ∀ g₂, StateHasDegree σ Q fun g₁ => u g₁ g₂
  degree₂ : ∀ g₁, StateHasDegree σ Q fun g₂ => u g₁ g₂
  update : ∀ h, ∃ S : Op H, IsUnitary S ∧ ∀ g₁ g₂, u (h * g₁) (h * g₂) = S *ᵥ u g₁ g₂

variable {u : G → G → Ket H}

omit [DecidableEq G] in
protected theorem JointlyEquivariant.flip (hu : JointlyEquivariant σ Q u) : JointlyEquivariant σ Q (flip u) :=
  ⟨hu.degree₂, hu.degree₁, fun h => (hu.update h).imp fun _ hS => ⟨hS.1, fun g₂ g₁ => hS.2 g₁ g₂⟩⟩

omit [DecidableEq G] in
/-- The cascade does not change when both factors are relabelled. -/
theorem jointlyEquivariant_cascade {φ : G → Ket H} (degree : StateHasDegree σ Q φ) :
    JointlyEquivariant σ Q fun g₁ g₂ => φ (g₁⁻¹ * g₂) where
  degree₁ g₂ i := ((degree i).comp_mul_right g₂).comp_inv
  degree₂ g₁ i := (degree i).comp_mul_left g₁⁻¹
  update h := ⟨1, isUnitary_one, fun g₁ g₂ => by simp [mul_assoc]⟩

variable (design : IsDesign σ (2 * Q) ν)
include design

/-- As far as the first factor is concerned, the distinguisher and an ideal second factor together are non-adaptive. -/
theorem JointlyEquivariant.equivariant_purify (hu : JointlyEquivariant σ Q u) {V : Matrix K₂ ν.support ℂ} (isometry : IsIsometry V)
    [DecidableEq K₂] : Equivariant fun g₁ => purify V (u g₁) := by
  refine equivariant_iff.2 fun h g g' => ?_
  obtain ⟨S, unitary, update⟩ := hu.update h
  rw [braket_purify _ _ isometry, braket_purify _ _ isometry,
    ← design.cex_mul_left ((hu.degree₂ (h * g)).braket (hu.degree₂ (h * g'))) h]
  simp only [update, unitary.braket_mulVec]

/-- So the experiment in which only the first factor is real is close to the one in which neither is. -/
theorem one_real_factor (hu : JointlyEquivariant σ Q u) :
    ‖experiment R₁.real R₂.ideal u - experiment R₁.ideal R₂.ideal u‖₂ ≤ η₁ * length ν u := by
  rw [length, ← normSq_experiment u R₁.ideal_isIsometry R₂.ideal_isIsometry, ← norm₂_eq_sqrt]
  exact R₁.close (fun p => HasDegree.sum .univ fun g₂ => ((hu.degree₁ g₂.1 p.1).const_mul _).const_mul _)
    (hu.equivariant_purify design R₂.ideal_isIsometry)

/-- **Lemma 4.5.** A call to the first factor, between two equivariant states, adds at most `2 η₁` to the distance. -/
theorem distance_call_le {M : G → Op H} (unitary : ∀ g, IsUnitary (M g)) (before : JointlyEquivariant σ Q u)
    (after : JointlyEquivariant σ Q fun g₁ g₂ => M g₁ *ᵥ u g₁ g₂) :
    distance R₁ R₂ (fun g₁ g₂ => M g₁ *ᵥ u g₁ g₂) ≤ distance R₁ R₂ u + 2 * η₁ * length ν u := by
  have near := one_real_factor R₁ R₂ design before
  have near' := one_real_factor R₁ R₂ design after
  rw [length_mulVec u fun g₁ _ => unitary g₁] at near'
  -- The call is the same unitary in the two experiments where the first factor is real.
  have unchanged :
      ‖(experiment R₁.real R₂.real fun g₁ g₂ => M g₁ *ᵥ u g₁ g₂) - experiment R₁.real R₂.ideal fun g₁ g₂ => M g₁ *ᵥ u g₁ g₂‖₂ =
      ‖experiment R₁.real R₂.real u - experiment R₁.real R₂.ideal u‖₂ := by
    simp only [experiment, purify_sub R₁.real, norm₂_eq_sqrt, normSq_purify _ R₁.real_isIsometry]
    simp only [purify_mulVec, ← mulVec_sub, (IsIsometry.kronecker (unitary _) isUnitary_one).normSq_mulVec]
  have switch := norm₂_triangle (experiment R₁.real R₂.real u) (experiment R₁.ideal R₂.ideal u) (experiment R₁.real R₂.ideal u)
  rw [norm₂_sub_comm (experiment R₁.ideal R₂.ideal u)] at switch
  refine (norm₂_triangle _ (experiment R₁.real R₂.ideal fun g₁ g₂ => M g₁ *ᵥ u g₁ g₂) _).trans ?_
  rw [unchanged, distance]
  linarith

/-! ## One query to the cascade -/

/-- A forward query is a call to the second factor followed by a call to the inverse of the first. -/
theorem distance_forward_le {φ : G → Ket (X × W)} (degree : StateHasDegree σ t φ) (few : t < Q) :
    distance R₁ R₂ (fun g₁ g₂ => withWorkspace σ W (g₁⁻¹ * g₂) *ᵥ φ (g₁⁻¹ * g₂)) ≤
      distance R₁ R₂ (fun g₁ g₂ => φ (g₁⁻¹ * g₂)) + 2 * (η₁ + η₂) * length ν fun g₁ g₂ => φ (g₁⁻¹ * g₂) := by
  have start := jointlyEquivariant_cascade degree
  -- Halfway through the query, a register holds the middle value, and a relabelling is applied to that register.
  have halfway : JointlyEquivariant σ Q fun g₁ g₂ => withWorkspace σ W g₂ *ᵥ φ (g₁⁻¹ * g₂) :=
    { degree₁ g₂ := ((start.degree₁ g₂).gate _).mono few.le
      degree₂ g₁ := ((start.degree₂ g₁).query (HasDegree.entry σ)).mono few
      update h := ⟨withWorkspace σ W h, isUnitary_rep _ h, fun g₁ g₂ => by simp [mul_assoc]⟩ }
  have finish : JointlyEquivariant σ Q fun g₁ g₂ => withWorkspace σ W (g₁⁻¹ * g₂) *ᵥ φ (g₁⁻¹ * g₂) :=
    jointlyEquivariant_cascade ((degree.query (HasDegree.entry σ)).mono few)
  simp only [map_mul, ← mulVec_mulVec] at finish ⊢
  have first := (distance_flip R₁ R₂ fun g₁ g₂ => withWorkspace σ W g₂ *ᵥ φ (g₁⁻¹ * g₂)).ge.trans <|
    distance_call_le R₂ R₁ design (u := flip fun g₁ g₂ => φ (g₁⁻¹ * g₂)) (isUnitary_rep (withWorkspace σ W))
      (jointlyEquivariant_cascade (degree.mono few.le)).flip halfway.flip
  have second := distance_call_le R₁ R₂ design (fun g => isUnitary_rep (withWorkspace σ W) g⁻¹) halfway finish
  rw [distance_flip, length_flip] at first
  rw [length_mulVec _ fun _ g₂ => isUnitary_rep (withWorkspace σ W) g₂] at second
  linarith

/-- A backward query is a forward query with the factors exchanged. -/
theorem distance_backward_le {φ : G → Ket (X × W)} (degree : StateHasDegree σ t φ) (few : t < Q) :
    distance R₁ R₂ (fun g₁ g₂ => withWorkspace σ W (g₁⁻¹ * g₂)⁻¹ *ᵥ φ (g₁⁻¹ * g₂)) ≤
      distance R₁ R₂ (fun g₁ g₂ => φ (g₁⁻¹ * g₂)) + 2 * (η₁ + η₂) * length ν fun g₁ g₂ => φ (g₁⁻¹ * g₂) := by
  have exchanged := distance_forward_le R₂ R₁ design (φ := fun g => φ g⁻¹) (fun i => (degree i).comp_inv) few
  rw [← distance_flip R₂ R₁, ← distance_flip R₂ R₁, ← length_flip, add_comm η₂] at exchanged
  unfold flip at exchanged
  simpa only [_root_.mul_inv_rev, inv_inv] using exchanged

omit design in
/-- Bounds for two orthogonal parts give the same bound for the whole. -/
theorem le_of_orthogonal_parts {x x₁ x₂ d d₁ d₂ l l₁ l₂ c : ℝ} (hx : x ^ 2 = x₁ ^ 2 + x₂ ^ 2) (hd : d ^ 2 = d₁ ^ 2 + d₂ ^ 2)
    (hl : l ^ 2 = l₁ ^ 2 + l₂ ^ 2) (le₁ : x₁ ≤ d₁ + c * l₁) (le₂ : x₂ ≤ d₂ + c * l₂) (x₁0 : 0 ≤ x₁) (x₂0 : 0 ≤ x₂) (d0 : 0 ≤ d)
    (l0 : 0 ≤ l) (c0 : 0 ≤ c) : x ≤ d + c * l := by
  have cauchy : d₁ * l₁ + d₂ * l₂ ≤ d * l :=
    le_of_sq_le_sq (by rw [mul_pow, hd, hl]; linarith [sq_nonneg (d₁ * l₂ - d₂ * l₁)]) (by positivity)
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith [pow_le_pow_left₀ x₁0 le₁ 2, pow_le_pow_left₀ x₂0 le₂ 2, mul_le_mul_of_nonneg_left cauchy c0, congrArg (c ^ 2 * ·) hl]

/-- A query whose direction is in superposition adds at most `2 (η₁ + η₂)` to the distance. -/
theorem distance_query_le (nonneg : 0 ≤ η₁ + η₂) {φ : G → Ket ((X ⊕ X) × W)} (degree : StateHasDegree σ t φ) (few : t < Q) :
    distance R₁ R₂ (fun g₁ g₂ => withInverse (σ (g₁⁻¹ * g₂)) ⊗ₖ (1 : Op W) *ᵥ φ (g₁⁻¹ * g₂)) ≤
      distance R₁ R₂ (fun g₁ g₂ => φ (g₁⁻¹ * g₂)) + 2 * (η₁ + η₂) * length ν fun g₁ g₂ => φ (g₁⁻¹ * g₂) := by
  let forward (ψ : Ket ((X ⊕ X) × W)) : Ket (X × W) := fun p => ψ (.inl p.1, p.2)
  let backward (ψ : Ket ((X ⊕ X) × W)) : Ket (X × W) := fun p => ψ (.inr p.1, p.2)
  have split (f : (X ⊕ X) × W → ℝ) : ∑ p, f p = ∑ p : X × W, f (.inl p.1, p.2) + ∑ p : X × W, f (.inr p.1, p.2) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have distances (u : G → G → Ket ((X ⊕ X) × W)) : distance R₁ R₂ u ^ 2 =
      distance R₁ R₂ (fun g₁ g₂ => forward (u g₁ g₂)) ^ 2 + distance R₁ R₂ (fun g₁ g₂ => backward (u g₁ g₂)) ^ 2 := by
    have coordinates {H : Type} [Fintype H] (u : G → G → Ket H) : distance R₁ R₂ u ^ 2 =
        ∑ i, ∑ k₂, ∑ k₁, ‖(experiment R₁.real R₂.real u - experiment R₁.ideal R₂.ideal u) ((i, k₂), k₁)‖ ^ 2 := by
      rw [distance, norm₂_sq, normSq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [coordinates, coordinates, coordinates]
    exact split _
  have lengths (u : G → G → Ket ((X ⊕ X) × W)) : length ν u ^ 2 =
      length ν (fun g₁ g₂ => forward (u g₁ g₂)) ^ 2 + length ν (fun g₁ g₂ => backward (u g₁ g₂)) ^ 2 := by
    simp only [length_sq, ← Law.ex_add]
    exact ν.ex_congr fun _ => ν.ex_congr fun _ => split _
  have onForward (g : G) (ψ) : forward (withInverse (σ g) ⊗ₖ (1 : Op W) *ᵥ ψ) = withWorkspace σ W g *ᵥ forward ψ :=
    funext fun p => (kronecker_one_mulVec _ _ _).trans <| Eq.trans (by simp [withInverse, either, mulVec, dotProduct, forward])
      (kronecker_one_mulVec (σ g) _ p).symm
  have onBackward (g : G) (ψ) : backward (withInverse (σ g) ⊗ₖ (1 : Op W) *ᵥ ψ) = withWorkspace σ W g⁻¹ *ᵥ backward ψ :=
    funext fun p => (kronecker_one_mulVec _ _ _).trans <|
      Eq.trans (by simp [withInverse, either, mulVec, dotProduct, backward, σ.apply_inv]) (kronecker_one_mulVec (σ g⁻¹) _ p).symm
  refine le_of_orthogonal_parts (distances _) (distances _) (lengths _) ?_ ?_ (norm₂_nonneg _) (norm₂_nonneg _) (norm₂_nonneg _)
    (Real.sqrt_nonneg _) (by linarith)
  · simp only [onForward]
    exact distance_forward_le R₁ R₂ design (φ := fun g => forward (φ g)) (fun _ => degree _) few
  · simp only [onBackward]
    exact distance_backward_le R₁ R₂ design (φ := fun g => backward (φ g)) (fun _ => degree _) few

/-! ## The whole run -/

/-- Before the first query, the distance is at most `η₁ + η₂`. -/
theorem distance_start_le {ψ : Ket H} (unit : IsState ψ) : distance R₁ R₂ (fun _ _ => ψ) ≤ η₁ + η₂ := by
  have constant : StateHasDegree σ Q fun _ => ψ := fun i => .const Q (ψ i)
  have first := one_real_factor R₁ R₂ design (jointlyEquivariant_cascade constant)
  have second : ‖experiment R₁.real R₂.real (fun _ _ => ψ) - experiment R₁.real R₂.ideal fun _ _ => ψ‖₂ ≤ η₂ := by
    simpa only [experiment, purify_sub R₁.real, norm₂_eq_sqrt, normSq_purify _ R₁.real_isIsometry,
      normSq_purify _ R₂.ideal_isIsometry, Law.ex_const, unit.normSq_eq, Real.sqrt_one, mul_one] using
      R₂.close constant (equivariant_iff.2 fun _ _ _ => rfl)
  simp only [length, Law.ex_const, unit.normSq_eq, Real.sqrt_one, mul_one] at first
  exact (norm₂_triangle _ _ _).trans ((add_le_add second first).trans_eq (add_comm ..))

theorem distance_state_le (nonneg : 0 ≤ η₁ + η₂) (D : QueryAlgorithm (X ⊕ X) Bool) (few : t ≤ Q) :
    distance R₁ R₂ (fun g₁ g₂ => D.state (withInverse (σ (g₁⁻¹ * g₂))) t) ≤ (2 * t + 1) * (η₁ + η₂) := by
  induction t with
  | zero => simpa [D.state_zero] using distance_start_le R₁ R₂ design D.start_isState
  | succ t ih =>
    have unit (g : G) : normSq (D.state (withInverse (σ g)) t) = 1 :=
      D.state_isState (IsIsometry.either (isUnitary_rep σ g) (isUnitary_rep σ g).conjTranspose) t
    have query := distance_query_le R₁ R₂ design nonneg (stateHasDegree_state (hasDegree_withInverse σ) D t) (by omega)
    simp only [length, unit, Law.ex_const, Real.sqrt_one] at query
    simp only [D.state_succ, distance_gate R₁ R₂ _ (D.step_isUnitary t), Nat.cast_succ]
    linarith [ih (Nat.le_of_succ_le few)]

omit [DecidableEq G] in
/-- **Theorem 4.2 for laws with finite support,** with a design `ν` in place of the uniform distribution. -/
theorem cascade_looksLike (hσ : IsSelfContained σ) {ε₁ ε₂ : ℝ} (secure₁ : LooksLike (tensorPower σ Q) 1 ε₁ μ₁.ex ν.ex)
    (secure₂ : LooksLike (tensorPower σ Q) 1 ε₂ μ₂.ex ν.ex) :
    LooksLike (fun g => withInverse (σ g)) Q ((2 * Q + 1) * (√(2 * ε₁) + √(2 * ε₂))) (cascade μ₁ μ₂).ex ν.ex := by
  classical
  intro D few
  obtain ⟨R₁⟩ := exists_commonRegister hσ secure₁
  obtain ⟨R₂⟩ := exists_commonRegister hσ secure₂
  let u (g₁ g₂ : G) := D.state (withInverse (σ (g₁⁻¹ * g₂))) D.queries
  have unit (g₁ g₂ : G) : normSq (u g₁ g₂) = 1 :=
    D.state_isState (IsIsometry.either (isUnitary_rep σ _) (isUnitary_rep σ _).conjTranspose) _
  have advantage := abs_outcomeProb_sub_le (φ := experiment R₁.real R₂.real u) (ψ := experiment R₁.ideal R₂.ideal u)
    (by simp only [IsState, normSq_experiment u R₁.real_isIsometry R₂.real_isIsometry, unit, Law.ex_const])
    (by simp only [IsState, normSq_experiment u R₁.ideal_isIsometry R₂.ideal_isIsometry, unit, Law.ex_const])
    fun p => D.output p.1.1 = true
  rw [outcomeProb_experiment u R₁.real_isIsometry R₂.real_isIsometry (D.output · = true),
    outcomeProb_experiment u R₁.ideal_isIsometry R₂.ideal_isIsometry (D.output · = true)] at advantage
  -- With an ideal second factor, the cascade is ideal.
  have ideal (g₁ : G) :
      (ν.ex fun g₂ => outcomeProb (u g₁ g₂) (D.output · = true)) = ν.ex fun g => D.acceptance (withInverse (σ g)) :=
    design.mul_left (hasDegree_acceptance (hasDegree_withInverse σ) D (by omega)) g₁⁻¹
  simp only [ideal, Law.ex_const] at advantage
  exact advantage.trans ((distance_state_le R₁ R₂ design (by positivity) D few).trans (by gcongr))

end TwoWeak
