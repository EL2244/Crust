import QuantumEntropy.Definitions
import QuantumEntropy.Systems.Doubling

/-!
# From vectors to states and back

The entropy vector of a state obeys the basic inequalities, systems can be renamed or discarded, every state has a purification,
and bounds on the Schmidt coefficients of a vector are bounds on the entropies of the state that it defines.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
variable {β : Type} [Fintype β] [DecidableEq β]

/-- The theorem of Lieb and Ruskai, which the shared library proves. -/
theorem State.basic (ρ : State α) : Basic ρ.entropy where
  empty := vonNeumannEntropy_marginal_empty ρ.isDensity
  strong_subadditivity X Y Z _ _ _ := by
    have : ρ.entropy _ + ρ.entropy _ ≤ ρ.entropy _ + ρ.entropy _ :=
      marginal_strong_subadditivity ρ.isDensity.posSemidef (X ∪ Z) (Y ∪ Z)
    rw [show X ∪ Z ∪ (Y ∪ Z) = X ∪ (Y ∪ Z) by sets, show (X ∪ Z) ∩ (Y ∪ Z) = Z by sets] at this
    unfold condInfo condEntropy
    linarith
  weak_monotonicity X Y Z _ _ _ := by
    have : ρ.entropy _ + ρ.entropy _ ≤ ρ.entropy _ + ρ.entropy _ :=
      marginal_weak_monotonicity ρ.isDensity.posSemidef (X ∪ Y) (X ∪ Z)
    rw [show (X ∪ Y) \ (X ∪ Z) = Y by sets, show (X ∪ Z) \ (X ∪ Y) = Z by sets] at this
    unfold condEntropy
    linarith

instance State.nonempty (ρ : State α) (a : α) : Nonempty (Fin (ρ.dim a)) := ρ.isDensity.nonempty.map fun x => x a

/-! ## Renaming and discarding systems -/

/-- Keep the systems `name b`, with their bases relabelled by `keep`, and discard the others. No entropy changes. -/
private theorem entropy_reduce {d' : β → Type} [∀ b, Fintype (d' b)] [∀ b, DecidableEq (d' b)] {E : Type} {ρ : Op (Config d)}
    (hρ : ρ.PosSemidef) {name : β → α} (inj : name.Injective) {keep : Config d → Config d'} {drop : Config d → E}
    (hkeep : ∀ x y b, keep x b = keep y b ↔ x (name b) = y (name b)) (hdrop : Reads drop (univ.image name)ᶜ) (X : Finset β) :
    vonNeumannEntropy (marginal (reduce keep drop ρ) X) = vonNeumannEntropy (marginal ρ (X.image name)) := by
  rw [marginal_eq_reduce, reduce_reduce]
  refine vonNeumannEntropy_reduce_eq_marginal hρ (K := X.image name) (fun x y => by simp [funext_iff, hkeep])
    (ReadsSystems.pair (X := Xᶜ.image name) (fun x y => by simp [funext_iff, hkeep]) hdrop.eq_iff) _ fun a => ?_
  have : ∀ b b', name b = name b' → b = b' := inj
  sets

/-- Some of the systems of a density matrix form a `State`, whatever types index their bases. -/
theorem exists_state {ρ : Op (Config d)} (hρ : IsDensity ρ) {name : β → α} (inj : name.Injective) :
    ∃ ω : State β, ∀ X, ω.entropy X = vonNeumannEntropy (marginal ρ (X.image name)) := by
  let dim (b : β) := Fintype.card (d (name b))
  let keep (x : Config d) (b : β) : Fin (dim b) := Fintype.equivFin _ (x (name b))
  have hkeep (x y b) : keep x b = keep y b ↔ x (name b) = y (name b) := Equiv.apply_eq_iff_eq _
  obtain ⟨_, _, _, drop, hdrop⟩ := exists_reads d (univ.image name)ᶜ
  suffices density : IsDensity (reduce keep drop ρ) from
    ⟨⟨dim, _, density⟩, fun X => by rw [State.entropy, entropy_reduce hρ.posSemidef inj hkeep hdrop]⟩
  refine hρ.reduce fun x y kept dropped => funext fun a => ?_
  by_cases named : ∃ b, name b = a
  · obtain ⟨b, rfl⟩ := named
    exact (hkeep x y b).1 (congrFun kept b)
  · exact (hdrop.eq_iff x y).1 dropped a (by simpa using named)

omit [∀ a, Nonempty (d a)] in
theorem exists_state_of_density {ρ : Op (Config d)} (hρ : IsDensity ρ) :
    ∃ ω : State α, ∀ X, ω.entropy X = vonNeumannEntropy (marginal ρ X) := by
  have := Classical.nonempty_pi.1 hρ.nonempty
  obtain ⟨ω, hω⟩ := exists_state hρ Function.injective_id
  exact ⟨ω, fun X => by rw [hω, image_id]⟩

theorem State.exists_restriction (ρ : State α) {name : β → α} (inj : name.Injective) :
    ∃ ω : State β, ∀ X, ω.entropy X = ρ.entropy (X.image name) := exists_state ρ.isDensity inj

/-! ## Pure states -/

/-- The entropy vector of a unit vector. -/
def pureEntropy (φ : Ket (Config d)) (J : Finset α) : ℝ := vonNeumannEntropy (marginal (ketbra φ φ) J)

theorem exists_state_of_pure {φ : Ket (Config d)} (unit : IsState φ) : ∃ ω : State α, ω.entropy = pureEntropy φ :=
  (exists_state_of_density unit.isDensity).imp fun _ => funext

section
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {f : Config d → A} {g : Config d → B} {J : Finset α}

theorem IsCut.reduce_ketbra (h : IsCut J f g) (M : Matrix A B ℂ) :
    reduce f g (ketbra (ofMatrix f g M) (ofMatrix f g M)) = M * Mᴴ :=
  (reduce_submatrix f g (ketbra (fun p : A × B => M p.1 p.2) fun p => M p.1 p.2) h.equiv).trans (by
    simp only [h.left_symm, h.right_symm]
    exact (traceRight_eq_reduce _).symm)

theorem IsCut.pureEntropy_eq (h : IsCut J f g) (M : Matrix A B ℂ) :
    pureEntropy (ofMatrix f g M) J = vonNeumannEntropy (M * Mᴴ) := by
  rw [← h.reduce_ketbra, pureEntropy,
    vonNeumannEntropy_reduce_eq_marginal (posSemidef_ketbra _) h.left.eq_iff h.right.eq_iff J (by simp)]

theorem IsCut.isState_iff (h : IsCut J f g) (M : Matrix A B ℂ) : IsState (ofMatrix f g M) ↔ IsDensity (M * Mᴴ) := by
  have trace : (M * Mᴴ).trace = (Shared.Quantum.normSq (ofMatrix f g M) : ℝ) := by
    rw [trace_mul_comm, ← h.braket_ofMatrix, braket_self]
  exact ⟨fun unit => ⟨posSemidef_self_mul_conjTranspose M, by rw [trace, unit.normSq_eq]; rfl⟩,
    fun density => Complex.ofReal_eq_one.1 (trace.symm.trans density.trace_eq_one)⟩

end

/-- The square root of a state, read as a vector, purifies it. -/
theorem State.exists_purification (ρ : State α) : ∃ Ω : Ket (Config (Double fun a => Fin (ρ.dim a))),
    IsState Ω ∧ ∀ X, pureEntropy Ω (X.image (·, false)) = ρ.entropy X := by
  have h := isCut (sides univ ∅) (reads_id (d := fun a => Fin (ρ.dim a))).first reads_id.second
  have square : ρ.matrix.sqrt * ρ.matrix.sqrtᴴ = ρ.matrix := by rw [conjTranspose_sqrt, ρ.isDensity.posSemidef.sqrt_mul_self]
  refine ⟨h.vector ρ.matrix.sqrt, (h.isState_iff _).2 (square.symm ▸ ρ.isDensity), fun X => ?_⟩
  have := entropy_reduce (posSemidef_ketbra (h.vector ρ.matrix.sqrt)) (name := fun a : α => (a, false))
    (keep := fun z => half false z) (fun _ _ => congrArg Prod.fst) (fun _ _ _ => Iff.rfl)
    (h.right.congr (by ext ⟨a, b⟩; simp [mem_sides])) X
  rw [h.reduce_ketbra, square] at this
  exact this.symm

/-- **Equation (4.4).** Normalizing a vector of squared length at least 2⁻ⁿ gives a state whose entropies obey the bounds on the
vector, with a loss of `n` bits. -/
theorem exists_normalized {ξ : Ket (Config d)} {n : ℝ} (long : 1 ≤ 2 ^ n * ‖ξ‖₂ ^ 2) : ∃ ω : State α,
    (∀ {J k}, MinEntropyGE ξ J k → k - n ≤ ω.entropy J) ∧ ∀ {J k}, MaxEntropyLE ξ J k → ω.entropy J ≤ k + n := by
  have pos : 0 < ‖ξ‖₂ := (norm₂_nonneg ξ).lt_of_ne' fun zero => by norm_num [zero] at long
  obtain ⟨c, unit, small⟩ : ∃ c : ℂ, IsState (c • ξ) ∧ ‖c‖ ^ 2 ≤ 2 ^ n := by
    have norm : ‖((‖ξ‖₂⁻¹ : ℝ) : ℂ)‖ = ‖ξ‖₂⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 pos).le]
    refine ⟨(‖ξ‖₂⁻¹ : ℝ), by rw [isState_iff_norm₂, norm₂_smul, norm, inv_mul_cancel₀ pos.ne'], ?_⟩
    rwa [norm, inv_pow, inv_eq_one_div, div_le_iff₀ (pow_pos pos 2)]
  obtain ⟨ω, hω⟩ := exists_state_of_pure unit
  refine ⟨ω, fun {J k} bound => ?_, fun {J k} bound => ?_⟩
  all_goals
    have h := isCut_restrict d J
    obtain ⟨M, rfl⟩ := h.exists_matrix ξ
    have density := (h.isState_iff (c • M)).1 unit
    rw [hω, show c • ofMatrix _ _ M = h.vector (c • M) from rfl, h.pureEntropy_eq]
  · exact le_entropy_of_opNorm_sq_le density (sq_le_two_rpow_of_le_mul (opNorm_nonneg _) (opNorm_smul c M).le small
      ((h.minEntropyGE_iff M).1 bound) (by linarith))
  · rw [MaxEntropyLE, h.sumSchmidt_eq] at bound
    exact entropy_le_of_traceNorm_sq_le density
      (sq_le_two_rpow_of_le_mul (traceNorm_nonneg _) (traceNorm_smul c M).le small bound (by linarith))

end QuantumEntropy
