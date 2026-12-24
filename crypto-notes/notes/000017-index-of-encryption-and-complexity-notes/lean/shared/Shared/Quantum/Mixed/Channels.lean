import Shared.Quantum.Mixed.PartialTrace

/-! # Channels and instruments

A channel is a completely positive map that preserves the trace, and an instrument is a family of completely positive maps
whose sum preserves it. So both are built with the closure properties of completely positive maps. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker ComplexOrder
variable {ι κ μ ν α β ε R : Type}

/-! ## Maps on one of two registers -/

theorem onLeft_comp (Ψ : Op κ → Op μ) (Φ : Op ι → Op κ) (ρ : Op (ι × R)) :
    onLeft (fun σ => Ψ (Φ σ)) ρ = onLeft Ψ (onLeft Φ ρ) := rfl

theorem onRight_comp (Ψ : Op κ → Op μ) (Φ : Op ι → Op κ) (ρ : Op (R × ι)) :
    onRight (fun σ => Ψ (Φ σ)) ρ = onRight Ψ (onRight Φ ρ) := rfl

@[simp] theorem onLeft_id (ρ : Op (ι × R)) : onLeft (fun σ => σ) ρ = ρ := rfl

@[simp] theorem onRight_id (ρ : Op (R × ι)) : onRight (fun σ => σ) ρ = ρ := rfl

theorem onRight_eq_onLeft (Φ : Op ι → Op κ) (ρ : Op (R × ι)) :
    onRight Φ ρ = (onLeft Φ (ρ.submatrix Prod.swap Prod.swap)).submatrix Prod.swap Prod.swap := rfl

theorem branch_onRight (Φ : Op ι → Op κ) (ρ : Op (α × ι)) (a : α) : branch (onRight Φ ρ) a = Φ (branch ρ a) := rfl

theorem onLeft_sum (s : Finset α) (Φ : α → Op ι → Op κ) (ρ : Op (ι × R)) :
    onLeft (fun σ => ∑ a ∈ s, Φ a σ) ρ = ∑ a ∈ s, onLeft (Φ a) ρ := by ext; simp [onLeft, Matrix.sum_apply]

theorem onRight_sum (s : Finset α) (Φ : α → Op ι → Op κ) (ρ : Op (R × ι)) :
    onRight (fun σ => ∑ a ∈ s, Φ a σ) ρ = ∑ a ∈ s, onRight (Φ a) ρ := by ext; simp [onRight, Matrix.sum_apply]

variable [Fintype ι]

theorem onLeft_conj [Fintype R] [DecidableEq R] (K : Matrix κ ι ℂ) (ρ : Op (ι × R)) :
    onLeft (fun σ : Op ι => K * σ * Kᴴ) ρ = K ⊗ₖ (1 : Op R) * ρ * (K ⊗ₖ (1 : Op R))ᴴ := by
  ext p q
  simp only [conjTranspose_kronecker, conjTranspose_one, mul_kronecker_one_apply, kronecker_one_mul_apply]; rfl

theorem onRight_conj [Fintype R] [DecidableEq R] (K : Matrix κ ι ℂ) (ρ : Op (R × ι)) :
    onRight (fun σ : Op ι => K * σ * Kᴴ) ρ = (1 : Op R) ⊗ₖ K * ρ * ((1 : Op R) ⊗ₖ K)ᴴ := by
  ext p q
  simp only [conjTranspose_kronecker, conjTranspose_one, mul_one_kronecker_apply, one_kronecker_mul_apply]; rfl

/-! ## Completely positive maps -/

/-- `Φ` is given by Kraus operators. By Choi's theorem, these are exactly the completely positive linear maps. -/
def HasKraus (Φ : Op ι → Op κ) : Prop :=
  ∃ (ε : Type) (_ : Fintype ε) (K : ε → Matrix κ ι ℂ), ∀ ρ, Φ ρ = ∑ e, K e * ρ * (K e)ᴴ

theorem hasKraus_conj (K : Matrix κ ι ℂ) : HasKraus fun ρ : Op ι => K * ρ * Kᴴ := ⟨Unit, inferInstance, fun _ => K, by simp⟩

namespace HasKraus
variable {Φ Φ' : Op ι → Op κ}

theorem congr (h : HasKraus Φ) (e : ∀ ρ, Φ ρ = Φ' ρ) : HasKraus Φ' := funext e ▸ h

theorem map_sum (h : HasKraus Φ) (s : Finset α) (ρ : α → Op ι) : Φ (∑ a ∈ s, ρ a) = ∑ a ∈ s, Φ (ρ a) := by
  obtain ⟨ε, _, K, h⟩ := h
  simp only [h, Matrix.mul_sum, Matrix.sum_mul]; exact sum_comm

theorem map_zero (h : HasKraus Φ) : Φ 0 = 0 := by obtain ⟨ε, _, K, h⟩ := h; simp [h]

theorem map_add (h : HasKraus Φ) (ρ σ : Op ι) : Φ (ρ + σ) = Φ ρ + Φ σ := by
  obtain ⟨ε, _, K, h⟩ := h
  simp only [h, Matrix.mul_add, Matrix.add_mul, sum_add_distrib]

theorem map_sub (h : HasKraus Φ) (ρ σ : Op ι) : Φ (ρ - σ) = Φ ρ - Φ σ := by
  rw [eq_sub_iff_add_eq, ← h.map_add, sub_add_cancel]

theorem map_smul (h : HasKraus Φ) (c : ℂ) (ρ : Op ι) : Φ (c • ρ) = c • Φ ρ := by
  obtain ⟨ε, _, K, h⟩ := h
  simp only [h, Matrix.mul_smul, Matrix.smul_mul, smul_sum]

theorem map_real_smul (h : HasKraus Φ) (c : ℝ) (ρ : Op ι) : Φ (c • ρ) = c • Φ ρ := by
  obtain ⟨ε, _, K, h⟩ := h
  simp only [h, Matrix.mul_smul, Matrix.smul_mul, smul_sum]

theorem posSemidef [Fintype κ] (h : HasKraus Φ) {ρ : Op ι} (hρ : ρ.PosSemidef) : (Φ ρ).PosSemidef := by
  obtain ⟨ε, _, K, h⟩ := h
  exact h ρ ▸ posSemidef_sum _ fun e _ => hρ.mul_mul_conjTranspose_same _

theorem sum [Fintype α] {Φ : α → Op ι → Op κ} (h : ∀ a, HasKraus (Φ a)) : HasKraus fun ρ => ∑ a, Φ a ρ := by
  choose ε fin K h using h
  exact ⟨Σ a, ε a, inferInstance, fun e => K e.1 e.2, fun ρ => by simp only [h, Fintype.sum_sigma]⟩

theorem add (h : HasKraus Φ) (h' : HasKraus Φ') : HasKraus fun ρ => Φ ρ + Φ' ρ :=
  (sum (Φ := fun b => cond b Φ Φ') (Bool.rec h' h)).congr (by simp)

theorem comp [Fintype κ] {Ψ : Op κ → Op μ} (hΨ : HasKraus Ψ) (hΦ : HasKraus Φ) : HasKraus fun ρ => Ψ (Φ ρ) := by
  obtain ⟨_, _, L, hL⟩ := hΨ
  obtain ⟨_, _, K, hK⟩ := hΦ
  refine (sum fun f => sum fun e => hasKraus_conj (L f * K e)).congr fun ρ => ?_
  simp only [hL, hK, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem smul (h : HasKraus Φ) {c : ℝ} (hc : 0 ≤ c) : HasKraus fun ρ => c • Φ ρ := by
  classical
  refine (h.comp (hasKraus_conj (√c • (1 : Op ι)))).congr fun ρ => ?_
  simp [smul_smul, Real.mul_self_sqrt hc, h.map_real_smul]

theorem onLeft [Fintype R] (h : HasKraus Φ) : HasKraus (onLeft (R := R) Φ) := by
  classical
  obtain ⟨_, _, K, hK⟩ := h
  refine (sum fun e => hasKraus_conj (K e ⊗ₖ (1 : Op R))).congr fun ρ => ?_
  simp only [funext hK, onLeft_sum, onLeft_conj]

theorem onRight [Fintype R] (h : HasKraus Φ) : HasKraus (onRight (R := R) Φ) := by
  classical
  obtain ⟨_, _, K, hK⟩ := h
  refine (sum fun e => hasKraus_conj ((1 : Op R) ⊗ₖ K e)).congr fun ρ => ?_
  simp only [funext hK, onRight_sum, onRight_conj]

theorem onRight_kronecker (h : HasKraus Φ) (σ : Op R) (ρ : Op ι) : Quantum.onRight Φ (σ ⊗ₖ ρ) = σ ⊗ₖ Φ ρ := by
  ext p q; exact congrFun₂ (h.map_smul (σ p.1 q.1) ρ) p.2 q.2

theorem onLeft_kronecker (h : HasKraus Φ) (ρ : Op ι) (σ : Op R) : Quantum.onLeft Φ (ρ ⊗ₖ σ) = Φ ρ ⊗ₖ σ := by
  ext p q
  have : (of fun i j => (ρ ⊗ₖ σ) (i, p.2) (j, q.2)) = σ p.2 q.2 • ρ := by ext; exact mul_comm _ _
  rw [Quantum.onLeft, of_apply, this, h.map_smul]; exact mul_comm _ _

theorem traceRight_onLeft [Fintype R] (h : HasKraus Φ) (ρ : Op (ι × R)) : traceRight (Quantum.onLeft Φ ρ) = Φ (traceRight ρ) := by
  have : traceRight ρ = ∑ r, of fun i j => ρ (i, r) (j, r) := by ext; simp [traceRight_apply, Matrix.sum_apply]
  rw [this, h.map_sum]; ext; rw [Matrix.sum_apply]; rfl

theorem traceLeft_onRight [Fintype R] (h : HasKraus Φ) (ρ : Op (R × ι)) : traceLeft (Quantum.onRight Φ ρ) = Φ (traceLeft ρ) :=
  h.traceRight_onLeft (ρ.submatrix Prod.swap Prod.swap)

theorem onRight_controlled [DecidableEq α] (h : HasKraus Φ) (ρ : α → Op ι) :
    Quantum.onRight Φ (controlled ρ) = controlled fun a => Φ (ρ a) := by
  ext p q
  by_cases e : p.1 = q.1 <;> simp only [Quantum.onRight, of_apply, controlled_apply, e, ite_true, ite_false]
  · rfl
  · exact congrFun₂ h.map_zero _ _

/-- The adjoint map, which moves an operation from the state to the measurement. -/
theorem exists_adjoint [Fintype κ] (h : HasKraus Φ) :
    ∃ Ψ : Op κ → Op ι, HasKraus Ψ ∧ ∀ M ρ, (M * Φ ρ).trace = (Ψ M * ρ).trace := by
  obtain ⟨_, _, K, hK⟩ := h
  refine ⟨_, sum fun e => hasKraus_conj (K e)ᴴ, fun M ρ => ?_⟩
  simp only [hK, Matrix.mul_sum, Matrix.sum_mul, trace_sum, conjTranspose_conjTranspose]
  exact sum_congr rfl fun e _ => by rw [← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]

end HasKraus

theorem hasKraus_submatrix (f : κ → ι) : HasKraus fun ρ : Op ι => ρ.submatrix f f := by
  classical
  refine (hasKraus_conj (basisMap f)ᴴ).congr fun ρ => ?_
  rw [conjTranspose_conjTranspose, mul_basisMap, ← conjTranspose_conjTranspose ρ, ← Matrix.conjTranspose_mul, mul_basisMap]; rfl

theorem hasKraus_branch [Fintype α] (a : α) : HasKraus fun ρ : Op (α × ι) => branch ρ a := hasKraus_submatrix fun i => (a, i)

variable [Fintype κ] [DecidableEq ι]

theorem sum_trace_conj_iff [Fintype ε] (K : ε → Matrix κ ι ℂ) :
    (∀ ρ : Op ι, ∑ e, (K e * ρ * (K e)ᴴ).trace = ρ.trace) ↔ ∑ e, (K e)ᴴ * K e = 1 := by
  rw [ext_iff_trace_mul_right]
  simp only [Matrix.sum_mul, trace_sum, Matrix.one_mul, trace_mul_cycle (K _)]

/-! ## Channels -/

section Channels
variable {Φ Φ' : Op ι → Op κ}

theorem isChannel_iff : IsChannel Φ ↔ HasKraus Φ ∧ ∀ ρ, (Φ ρ).trace = ρ.trace := by
  constructor
  · rintro ⟨n, K, total, h⟩
    exact ⟨⟨_, _, K, h⟩, fun ρ => by rw [h, trace_sum, (sum_trace_conj_iff K).2 total]⟩
  · rintro ⟨⟨ε, _, K, h⟩, tr⟩
    have h' (ρ) := (h ρ).trans ((Fintype.equivFin ε).symm.sum_comp _).symm
    exact ⟨_, _, (sum_trace_conj_iff _).1 fun ρ => by rw [← trace_sum, ← h', tr], h'⟩

theorem isChannel_kraus [Fintype ε] {K : ε → Matrix κ ι ℂ} (h : ∑ e, (K e)ᴴ * K e = 1) :
    IsChannel fun ρ : Op ι => ∑ e, K e * ρ * (K e)ᴴ :=
  isChannel_iff.2 ⟨.sum fun _ => hasKraus_conj _, fun ρ => by rw [trace_sum, (sum_trace_conj_iff K).2 h]⟩

theorem IsIsometry.isChannel {V : Matrix κ ι ℂ} (h : IsIsometry V) : IsChannel fun ρ : Op ι => V * ρ * Vᴴ :=
  isChannel_iff.2 ⟨hasKraus_conj V, h.trace_conj⟩

theorem isChannel_submatrix (e : κ ≃ ι) : IsChannel fun ρ : Op ι => ρ.submatrix e e :=
  isChannel_iff.2 ⟨hasKraus_submatrix e, fun ρ => trace_submatrix_equiv ρ e⟩

theorem isChannel_id : IsChannel fun ρ : Op ι => ρ := isChannel_submatrix (.refl ι)

theorem isChannel_traceLeft [DecidableEq κ] : IsChannel (traceLeft : Op (ι × κ) → Op κ) :=
  isChannel_iff.2 ⟨(HasKraus.sum hasKraus_branch).congr fun ρ => (traceLeft_eq_sum_branch ρ).symm, trace_traceLeft⟩

namespace IsChannel

theorem hasKraus (h : IsChannel Φ) : HasKraus Φ := (isChannel_iff.1 h).1

theorem trace_eq (h : IsChannel Φ) (ρ : Op ι) : (Φ ρ).trace = ρ.trace := (isChannel_iff.1 h).2 ρ

theorem congr (h : IsChannel Φ) (e : ∀ ρ, Φ ρ = Φ' ρ) : IsChannel Φ' := funext e ▸ h

theorem isDensity (h : IsChannel Φ) {ρ : Op ι} (hρ : IsDensity ρ) : IsDensity (Φ ρ) :=
  ⟨h.hasKraus.posSemidef hρ.posSemidef, (h.trace_eq ρ).trans hρ.trace_eq_one⟩

theorem comp [DecidableEq κ] [Fintype μ] {Ψ : Op κ → Op μ} (hΨ : IsChannel Ψ) (hΦ : IsChannel Φ) : IsChannel fun ρ => Ψ (Φ ρ) :=
  isChannel_iff.2 ⟨hΨ.hasKraus.comp hΦ.hasKraus, fun ρ => (hΨ.trace_eq _).trans (hΦ.trace_eq ρ)⟩

/-- No signalling: a channel on one register does not change the state of the other. -/
theorem traceLeft_onLeft (h : IsChannel Φ) (ρ : Op (ι × R)) : traceLeft (Quantum.onLeft Φ ρ) = traceLeft ρ := by
  ext r s; exact h.trace_eq (of fun i j => ρ (i, r) (j, s))

theorem traceRight_onRight (h : IsChannel Φ) (ρ : Op (R × ι)) : traceRight (Quantum.onRight Φ ρ) = traceRight ρ := by
  ext r s; exact h.trace_eq (of fun i j => ρ (r, i) (s, j))

theorem onLeft [Fintype R] [DecidableEq R] (h : IsChannel Φ) : IsChannel (onLeft (R := R) Φ) :=
  isChannel_iff.2 ⟨h.hasKraus.onLeft, fun ρ => by rw [← trace_traceLeft, h.traceLeft_onLeft, trace_traceLeft]⟩

theorem onRight [Fintype R] [DecidableEq R] (h : IsChannel Φ) : IsChannel (onRight (R := R) Φ) :=
  isChannel_iff.2 ⟨h.hasKraus.onRight, fun ρ => by rw [← trace_traceRight, h.traceRight_onRight, trace_traceRight]⟩

theorem exists_adjoint [DecidableEq κ] (h : IsChannel Φ) :
    ∃ Ψ : Op κ → Op ι, HasKraus Ψ ∧ Ψ 1 = 1 ∧ ∀ M ρ, (M * Φ ρ).trace = (Ψ M * ρ).trace := by
  obtain ⟨Ψ, hΨ, e⟩ := h.hasKraus.exists_adjoint
  exact ⟨Ψ, hΨ, ext_iff_trace_mul_right.2 fun ρ => by rw [← e, Matrix.one_mul, Matrix.one_mul, h.trace_eq], e⟩

/-- A channel followed by a test is a test. -/
theorem exists_effect [DecidableEq κ] (h : IsChannel Φ) {M : Op κ} (hM : IsEffect M) :
    ∃ N, IsEffect N ∧ ∀ ρ, expectation M (Φ ρ) = expectation N ρ := by
  obtain ⟨Ψ, hΨ, one, e⟩ := h.exists_adjoint
  exact ⟨Ψ M, ⟨hΨ.posSemidef hM.posSemidef, by simpa only [hΨ.map_sub, one] using hΨ.posSemidef hM.le_one⟩,
    fun ρ => congrArg Complex.re (e M ρ)⟩

theorem exists_povm [DecidableEq κ] [Fintype α] (h : IsChannel Φ) {M : α → Op κ} (hM : IsPOVM M) :
    ∃ N : α → Op ι, IsPOVM N ∧ ∀ a ρ, expectation (M a) (Φ ρ) = expectation (N a) ρ := by
  obtain ⟨Ψ, hΨ, one, e⟩ := h.exists_adjoint
  exact ⟨fun a => Ψ (M a), ⟨fun a => hΨ.posSemidef (hM.posSemidef a), by rw [← hΨ.map_sum, hM.sum_eq_one, one]⟩,
    fun a ρ => congrArg Complex.re (e _ ρ)⟩

end IsChannel

theorem isChannel_traceRight [DecidableEq κ] : IsChannel (traceRight : Op (ι × κ) → Op ι) :=
  isChannel_traceLeft.comp (isChannel_submatrix (Equiv.prodComm κ ι))

/-- A random choice of channel is a channel. -/
theorem isChannel_sum [Fintype α] {p : α → ℝ} {Φ : α → Op ι → Op κ} (hp : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1)
    (h : ∀ a, IsChannel (Φ a)) : IsChannel fun ρ => ∑ a, p a • Φ a ρ :=
  isChannel_iff.2 ⟨.sum fun a => (h a).hasKraus.smul (hp a), fun ρ => by
    simp only [trace_sum, trace_smul, (h _).trace_eq, ← sum_smul, total, one_smul]⟩

/-- Adding a register in a fixed state. -/
theorem IsDensity.isChannel_kronecker {σ : Op κ} (h : IsDensity σ) : IsChannel fun ρ : Op ι => ρ ⊗ₖ σ := by
  refine isChannel_iff.2 ⟨?_, fun ρ => by rw [trace_kronecker, h.trace_eq_one, mul_one]⟩
  obtain ⟨v, rfl⟩ := exists_eq_sum_ketbra h.posSemidef
  classical
  refine (HasKraus.sum fun e =>
    (hasKraus_conj (diagonal fun p : ι × κ => v e p.2)).comp (hasKraus_submatrix Prod.fst)).congr fun ρ => ?_
  ext p q
  simp only [Matrix.sum_apply, diagonal_conjTranspose, mul_diagonal, diagonal_mul, kroneckerMap_apply, Finset.mul_sum,
    ketbra_apply, submatrix_apply, Pi.star_apply]
  exact sum_congr rfl fun _ _ => by ring

end Channels

/-! ## Instruments -/

variable [Fintype α] {Φ : α → Op ι → Op κ}

theorem isInstrument_iff : IsInstrument Φ ↔ (∀ a, HasKraus (Φ a)) ∧ ∀ ρ, ∑ a, (Φ a ρ).trace = ρ.trace := by
  have key {n} (K : α → Fin n → Matrix κ ι ℂ) (h : ∀ a ρ, Φ a ρ = ∑ e, K a e * ρ * (K a e)ᴴ) :
      (∀ ρ, ∑ a, (Φ a ρ).trace = ρ.trace) ↔ ∑ a, ∑ e, (K a e)ᴴ * K a e = 1 := by
    simpa only [h, trace_sum, Fintype.sum_prod_type] using sum_trace_conj_iff fun p : α × Fin n => K p.1 p.2
  constructor
  · rintro ⟨n, K, total, h⟩
    exact ⟨fun a => ⟨_, _, K a, h a⟩, (key K h).2 total⟩
  · rintro ⟨h, tr⟩
    classical
    choose ε fin K h using h
    -- Pad the families of Kraus operators with zeros, so that they have one index set.
    let L (a : α) (e : Σ b, ε b) : Matrix κ ι ℂ := if e.1 = a then K e.1 e.2 else 0
    have hL (a ρ) : Φ a ρ = ∑ e, L a e * ρ * (L a e)ᴴ := by
      rw [h, Fintype.sum_sigma, sum_eq_single a (fun b _ hb => by simp [L, hb]) (by simp)]
      simp [L]
    have h' (a ρ) := (hL a ρ).trans ((Fintype.equivFin (Σ b, ε b)).symm.sum_comp _).symm
    exact ⟨_, _, (key _ h').1 tr, h'⟩

/-- The measurement with the operators `K a`. -/
theorem isInstrument_kraus {K : α → Matrix κ ι ℂ} (h : ∑ a, (K a)ᴴ * K a = 1) :
    IsInstrument fun a (ρ : Op ι) => K a * ρ * (K a)ᴴ :=
  isInstrument_iff.2 ⟨fun _ => hasKraus_conj _, (sum_trace_conj_iff K).2 h⟩

theorem isInstrument_branch [DecidableEq α] : IsInstrument fun a (ρ : Op (α × ι)) => branch ρ a :=
  isInstrument_iff.2 ⟨hasKraus_branch, sum_trace_branch⟩

namespace IsInstrument

theorem hasKraus (h : IsInstrument Φ) (a : α) : HasKraus (Φ a) := (isInstrument_iff.1 h).1 a

theorem sum_trace (h : IsInstrument Φ) (ρ : Op ι) : ∑ a, (Φ a ρ).trace = ρ.trace := (isInstrument_iff.1 h).2 ρ

/-- Forgetting the outcome. -/
theorem isChannel_sum (h : IsInstrument Φ) : IsChannel fun ρ => ∑ a, Φ a ρ :=
  isChannel_iff.2 ⟨.sum h.hasKraus, fun ρ => by rw [trace_sum, h.sum_trace]⟩

/-- A second instrument that depends on the outcome of the first. -/
theorem bind [DecidableEq κ] [Fintype β] [Fintype μ] {Ψ : α → β → Op κ → Op μ} (h : IsInstrument Φ) (hΨ : ∀ a, IsInstrument (Ψ a)) :
    IsInstrument fun (p : α × β) ρ => Ψ p.1 p.2 (Φ p.1 ρ) :=
  isInstrument_iff.2 ⟨fun p => ((hΨ p.1).hasKraus p.2).comp (h.hasKraus p.1), fun ρ => by
    simp only [Fintype.sum_prod_type, (hΨ _).sum_trace, h.sum_trace]⟩

theorem channel_comp [DecidableEq κ] [Fintype μ] {Ψ : α → Op κ → Op μ} (h : IsInstrument Φ) (hΨ : ∀ a, IsChannel (Ψ a)) :
    IsInstrument fun a ρ => Ψ a (Φ a ρ) :=
  isInstrument_iff.2 ⟨fun a => (hΨ a).hasKraus.comp (h.hasKraus a), fun ρ => by simp only [(hΨ _).trace_eq, h.sum_trace]⟩

theorem comp_channel [Fintype μ] [DecidableEq μ] {Ψ : Op μ → Op ι} (h : IsInstrument Φ) (hΨ : IsChannel Ψ) :
    IsInstrument fun a ρ => Φ a (Ψ ρ) :=
  isInstrument_iff.2 ⟨fun a => (h.hasKraus a).comp hΨ.hasKraus, fun ρ => by rw [h.sum_trace, hΨ.trace_eq]⟩

theorem onLeft [Fintype R] [DecidableEq R] (h : IsInstrument Φ) : IsInstrument fun a => onLeft (R := R) (Φ a) :=
  isInstrument_iff.2 ⟨fun a => (h.hasKraus a).onLeft, fun ρ => by
    rw [← trace_sum, ← onLeft_sum, h.isChannel_sum.onLeft.trace_eq]⟩

theorem onRight [Fintype R] [DecidableEq R] (h : IsInstrument Φ) : IsInstrument fun a => onRight (R := R) (Φ a) :=
  isInstrument_iff.2 ⟨fun a => (h.hasKraus a).onRight, fun ρ => by
    rw [← trace_sum, ← onRight_sum, h.isChannel_sum.onRight.trace_eq]⟩

/-- The outcomes of an instrument are those of a general measurement. -/
theorem exists_povm (h : IsInstrument Φ) : ∃ M : α → Op ι, IsPOVM M ∧ ∀ a ρ, (Φ a ρ).trace = (M a * ρ).trace := by
  classical
  choose Ψ hΨ e using fun a => (h.hasKraus a).exists_adjoint
  have e' (a ρ) : (Φ a ρ).trace = (Ψ a 1 * ρ).trace := by rw [← e, Matrix.one_mul]
  refine ⟨fun a => Ψ a 1, ⟨fun a => (hΨ a).posSemidef .one, ext_iff_trace_mul_right.2 fun ρ => ?_⟩, e'⟩
  simp only [Matrix.sum_mul, trace_sum, ← e', h.sum_trace, Matrix.one_mul]

end IsInstrument

end Shared.Quantum
