import Shared.Quantum.Mixed.Channels

/-! # The theorems of Choi, Stinespring and Naimark

Choi's theorem shows that the definition of a channel by Kraus operators is the usual one. The other two show that every
operation is an isometry followed by measuring or discarding, so that measurements can be deferred. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker ComplexOrder
variable {ι κ α ε : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {Φ : Op ι → Op κ}

/-! ## Choi's theorem -/

/-- The vector ∑ |i⟩|i⟩, a multiple of the maximally entangled state. -/
def entangledKet (ι : Type) [DecidableEq ι] : Ket (ι × ι) := fun p => ket p.2 p.1

/-- The Choi matrix of a map. -/
def choi (Φ : Op ι → Op κ) : Op (κ × ι) := onLeft Φ (ketbra (entangledKet ι) (entangledKet ι))

/-- A linear map with a positive semidefinite Choi matrix has Kraus operators, one for each row of that matrix. -/
theorem exists_kraus_of_choi (Φ : Op ι →ₗ[ℂ] Op κ) (h : (choi Φ).PosSemidef) :
    ∃ K : κ × ι → Matrix κ ι ℂ, ∀ ρ, Φ ρ = ∑ e, K e * ρ * (K e)ᴴ := by
  obtain ⟨v, hv⟩ := exists_eq_sum_ketbra h
  let K (e : κ × ι) : Matrix κ ι ℂ := of fun k i => v e (k, i)
  have hK : HasKraus fun ρ : Op ι => ∑ e, K e * ρ * (K e)ᴴ := .sum fun _ => hasKraus_conj _
  have basis (i j : ι) : Φ (ketbra (ket i) (ket j)) = ∑ e, K e * ketbra (ket i) (ket j) * (K e)ᴴ := by
    ext k l
    refine (congrFun₂ hv (k, i) (l, j)).trans ?_
    simp only [Matrix.sum_apply, conj_ketbra, mulVec_ket]; rfl
  refine ⟨K, fun ρ => ?_⟩
  have expand : ρ = ∑ i, ∑ j, ρ i j • ketbra (ket i) (ket j) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, ketbra_apply, Complex.star_def, star_ket_apply]
    simp [ket_def]
  refine (congrArg Φ expand).trans (Eq.trans ?_ (congrArg (fun ρ : Op ι => ∑ e, K e * ρ * (K e)ᴴ) expand.symm))
  refine ((map_sum Φ _ _).trans (sum_congr rfl fun i _ => ?_)).trans (hK.map_sum _ _).symm
  refine ((map_sum Φ _ _).trans (sum_congr rfl fun j _ => ?_)).trans (hK.map_sum _ _).symm
  rw [Φ.map_smul, basis]; exact (hK.map_smul _ _).symm

/-- As many Kraus operators as the product of the two dimensions always suffice. -/
theorem HasKraus.exists_kraus (h : HasKraus Φ) : ∃ K : κ × ι → Matrix κ ι ℂ, ∀ ρ, Φ ρ = ∑ e, K e * ρ * (K e)ᴴ :=
  exists_kraus_of_choi { toFun := Φ, map_add' := h.map_add, map_smul' := h.map_smul } (h.onLeft.posSemidef (posSemidef_ketbra _))

/-- The channels are exactly the linear maps that are completely positive and preserve the trace. -/
theorem isChannel_iff_completelyPositive (Φ : Op ι →ₗ[ℂ] Op κ) : IsChannel Φ ↔
    (∀ (R : Type) [Fintype R] (ρ : Op (ι × R)), ρ.PosSemidef → (onLeft Φ ρ).PosSemidef) ∧ ∀ ρ, (Φ ρ).trace = ρ.trace := by
  refine isChannel_iff.trans (and_congr_left' ⟨fun h R _ ρ => h.onLeft.posSemidef, fun h => ?_⟩)
  exact ⟨_, _, exists_kraus_of_choi Φ (h ι _ (posSemidef_ketbra _))⟩

/-! ## Stinespring's theorem -/

/-- The operator ψ ↦ ∑ (K e ψ) ⊗ |e⟩. -/
def dilation (K : ε → Matrix κ ι ℂ) : Matrix (κ × ε) ι ℂ := of fun p i => K p.2 p.1 i

omit [DecidableEq ι] [Fintype κ] in
theorem traceRight_dilation [Fintype ε] (K : ε → Matrix κ ι ℂ) (ρ : Op ι) :
    traceRight (dilation K * ρ * (dilation K)ᴴ) = ∑ e, K e * ρ * (K e)ᴴ := by ext; rw [Matrix.sum_apply]; rfl

theorem isIsometry_of_trace_conj {V : Matrix κ ι ℂ} (h : ∀ ρ : Op ι, (V * ρ * Vᴴ).trace = ρ.trace) : IsIsometry V :=
  ext_iff_trace_mul_right.2 fun ρ => by rw [← trace_mul_cycle, h, Matrix.one_mul]

/-- Every channel is an isometry followed by discarding a register. -/
theorem IsChannel.exists_isometry (h : IsChannel Φ) :
    ∃ V : Matrix (κ × κ × ι) ι ℂ, IsIsometry V ∧ ∀ ρ, Φ ρ = traceRight (V * ρ * Vᴴ) := by
  obtain ⟨K, hK⟩ := h.hasKraus.exists_kraus
  have e (ρ) := (hK ρ).trans (traceRight_dilation K ρ).symm
  exact ⟨_, isIsometry_of_trace_conj fun ρ => by rw [← trace_traceRight, ← e, h.trace_eq], e⟩

theorem IsIsometry.isChannel_traceRight [Fintype ε] {V : Matrix (κ × ε) ι ℂ} (h : IsIsometry V) :
    IsChannel fun ρ : Op ι => traceRight (V * ρ * Vᴴ) := by classical exact Quantum.isChannel_traceRight.comp h.isChannel

/-! ## Measurements -/

variable [Fintype α]

/-- An instrument is a channel that writes its outcome in a register. -/
theorem IsInstrument.isChannel_controlled [DecidableEq α] {Φ : α → Op ι → Op κ} (h : IsInstrument Φ) :
    IsChannel fun ρ => controlled fun a => Φ a ρ := by
  classical
  refine isChannel_iff.2 ⟨?_, fun ρ => (trace_controlled _).trans (h.sum_trace ρ)⟩
  refine (HasKraus.sum fun a => ((hasKraus_conj (diagonal fun p : α × κ => ket a p.1)).comp
    (hasKraus_submatrix Prod.snd)).comp (h.hasKraus a)).congr fun ρ => ?_
  ext p q
  simp only [Matrix.sum_apply, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply, Complex.star_def, star_ket_apply]
  rw [sum_eq_single p.1 (fun a _ ha => by simp [ket_of_ne ha.symm]) (by simp)]
  by_cases e : p.1 = q.1
  · simp [controlled_apply, e]
  · simp [controlled_apply, e, ket_of_ne (Ne.symm e)]

/-- Every instrument is an isometry, after which one register is measured and another discarded. -/
theorem IsInstrument.exists_isometry {Φ : α → Op ι → Op κ} (h : IsInstrument Φ) :
    ∃ V : Matrix ((α × κ) × (α × κ) × ι) ι ℂ, IsIsometry V ∧ ∀ a ρ, Φ a ρ = branch (traceRight (V * ρ * Vᴴ)) a := by
  classical
  obtain ⟨V, hV, e⟩ := h.isChannel_controlled.exists_isometry
  exact ⟨V, hV, fun a ρ => by rw [← e, branch_controlled]⟩

variable {M : α → Op ι}

/-- The instrument of Lüders, which performs a given measurement. -/
theorem IsPOVM.isInstrument_sqrt (h : IsPOVM M) : IsInstrument fun a ρ => (M a).sqrt * ρ * (M a).sqrt := by
  simpa only [conjTranspose_sqrt] using isInstrument_kraus (K := fun a => (M a).sqrt)
    (by simp only [conjTranspose_sqrt, (h.posSemidef _).sqrt_mul_self, h.sum_eq_one])

theorem trace_sqrt_conj {M : Op ι} (h : M.PosSemidef) (ρ : Op ι) : (M.sqrt * ρ * M.sqrt).trace = (M * ρ).trace := by
  rw [trace_mul_cycle, h.sqrt_mul_self]

/-- A measurement is a channel whose output is classical. -/
theorem IsPOVM.isChannel [DecidableEq α] (h : IsPOVM M) : IsChannel fun ρ => diagonal fun a => (M a * ρ).trace :=
  (isChannel_traceRight.comp h.isInstrument_sqrt.isChannel_controlled).congr fun ρ => by
    simp only [traceRight_controlled, trace_sqrt_conj (h.posSemidef _)]

/-- Naimark's theorem: every measurement is an isometry followed by measuring a register in the computational basis. -/
theorem IsPOVM.exists_isometry [DecidableEq α] (h : IsPOVM M) :
    ∃ V : Matrix (ι × α) ι ℂ, IsIsometry V ∧ ∀ a, Vᴴ * proj (fun p : ι × α => p.2 = a) * V = M a := by
  let V := dilation fun a => (M a).sqrt
  have e (a) : Vᴴ * proj (fun p : ι × α => p.2 = a) * V = M a := by
    refine Eq.trans (b := (M a).sqrtᴴ * (M a).sqrt) ?_ (by rw [conjTranspose_sqrt, (h.posSemidef a).sqrt_mul_self])
    ext i j
    rw [mul_apply, mul_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single a (fun b _ hb => by simp [proj, hb]) (by simp), proj, mul_diagonal, ite_eq_left rfl, mul_one]; rfl
  refine ⟨V, ?_, e⟩
  rw [IsIsometry, ← h.sum_eq_one]
  simp only [← e]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, (isPOVM_proj Prod.snd).sum_eq_one, Matrix.mul_one]

end Shared.Quantum
