import Shared.Quantum.Algorithms.Realization
import Shared.Quantum.Definitions.QueryCost
import Shared.Quantum.Mixed.Dilation

/-! # Query algorithms with quantum inputs and outputs

Such an algorithm is a channel for every oracle. These algorithms compose, act on parts of a system, and give algorithms with a
classical output. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker
variable {K J Q R In Mid Out D : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] [Fintype In] [DecidableEq In]
  [Fintype Mid] [DecidableEq Mid] [Fintype Out] [Fintype D] {O : K → Op Q} {q r : ℕ}

namespace QueryChannel
variable (A : QueryChannel Q In Out)

theorem queryImplements (O : K → Op Q) : QueryImplements O (fun k => A.isometry (O k)) A.queries :=
  (((QueryImplements.evolve (U := fun k s => A.step s * O k ⊗ₖ (1 : Op A.Work))
    (fun s => ((QueryImplements.oracle O).kronecker_one A.Work).const_mul (A.step_isUnitary s)) A.queries).const_mul
      A.finish_isIsometry).mul_const A.prepare_isIsometry).cast (by simp)

theorem isIsometry_isometry {O : Op Q} (hO : IsUnitary O) : IsIsometry (A.isometry O) :=
  (A.queryImplements fun _ : Unit => O).isIsometry (k := ()) hO

theorem isChannel_run {O : Op Q} (hO : IsUnitary O) : IsChannel (A.run O) := by
  classical exact (A.isIsometry_isometry hO).isChannel_traceRight

theorem prob_nonneg [DecidableEq Out] {O : Op Q} (hO : IsUnitary O) {ρ : Op In} (hρ : IsDensity ρ) (E : Out → Prop) :
    0 ≤ A.prob O ρ E := expectation_nonneg (isEffect_proj E).posSemidef ((A.isChannel_run hO).isDensity hρ).posSemidef

theorem prob_le_one [DecidableEq Out] {O : Op Q} (hO : IsUnitary O) {ρ : Op In} (hρ : IsDensity ρ) (E : Out → Prop) :
    A.prob O ρ E ≤ 1 := (isEffect_proj E).expectation_le_one ((A.isChannel_run hO).isDensity hρ)

theorem hasQueryChannel (O : K → Op Q) : HasQueryChannel O (fun k => A.run (O k)) A.queries := ⟨A, le_rfl, fun _ _ => rfl⟩

theorem nonempty [Nonempty In] (A : QueryChannel Q In Out) : Nonempty Q ∧ Nonempty Out ∧ Nonempty A.Discarded :=
  have first := A.prepare_isIsometry.isState_mulVec isState_uniformKet
  ⟨first.nonempty.map Prod.fst, nonempty_prod.1 (A.finish_isIsometry.isState_mulVec first).nonempty⟩

end QueryChannel

omit [DecidableEq In] [DecidableEq Mid] [Fintype Out] in
private theorem conj_mul (U : Matrix Out Mid ℂ) (V : Matrix Mid In ℂ) (ρ : Op In) : U * V * ρ * (U * V)ᴴ = U * (V * ρ * Vᴴ) * Uᴴ := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- An algorithm may apply `V k` and discard the second register. -/
theorem QueryImplements.hasQueryChannel_traceRight [Nonempty Q] [Nonempty Out] [Nonempty D] {V : K → Matrix (Out × D) In ℂ}
    (h : QueryImplements O V q) : HasQueryChannel O (fun k ρ => traceRight (V k * ρ * (V k)ᴴ)) q := by
  classical
  obtain ⟨n, run⟩ := QuerySteps.exists_run (h (K × In) Prod.fst fun j => ket j.2)
  obtain ⟨x, z⟩ := Classical.arbitrary (Q × Out × D)
  let e : Q × ((Out × D) × Option In) × Fin (n + 1) ≃ Out × D × Q × Option In × Fin (n + 1) :=
    ⟨fun (x, ((o, d), i), m) => (o, d, x, i, m), fun (o, d, x, i, m) => (x, ((o, d), i), m), fun _ => rfl, fun _ => rfl⟩
  have into : IsIsometry (basisMap fun i : In => (x, (z, some i), (0 : Fin (n + 1)))) := isIsometry_basisMap fun _ _ => by simp
  obtain ⟨P, hP⟩ : ∃ P : Matrix (D × Q × Option In × Fin (n + 1)) D ℂ, IsIsometry P :=
    ⟨basisMap fun d => (d, x, none, 0), isIsometry_basisMap fun _ _ => congrArg Prod.fst⟩
  have back := (isIsometry_basisMap e.symm.injective).mul ((isUnitary_one (ι := Out)).kronecker hP)
  obtain ⟨U₀, U, hU₀, hU, result⟩ := run (((Out × D) × Option In) × Fin (n + 1))
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact n.le_succ.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos))
    (fun j => (basisMap fun i : In => (x, (z, some i), (0 : Fin (n + 1)))) *ᵥ ket j.2)
    (fun j => (basisMap e.symm * (1 : Op Out) ⊗ₖ P) *ᵥ V j.1 *ᵥ ket j.2)
    (funext fun _ => funext fun _ => into.braket_mulVec _ _) (funext fun _ => funext fun _ => back.braket_mulVec _ _)
  refine ⟨⟨_, _, q, _, hU₀.mul into, U, hU, _, isIsometry_basisMap e.injective⟩, le_rfl, fun k ρ => ?_⟩
  have whole : basisMap e * Quantum.evolve (fun s => U s * O k ⊗ₖ (1 : Op (((Out × D) × Option In) × Fin (n + 1)))) q *
      (U₀ * basisMap fun i : In => (x, (z, some i), (0 : Fin (n + 1)))) = (1 : Op Out) ⊗ₖ P * V k := ext_ket fun i => by
    have := result (k, i)
    simp only [← mulVec_mulVec] at this ⊢
    rw [this, mulVec_mulVec _ (basisMap e), basisMap_mul_basisMap, e.self_comp_symm, basisMap_id, one_mulVec]
  exact (congrArg (fun M => traceRight (M * ρ * Mᴴ)) whole).trans (by simp only [conj_mul, hP.traceRight_conj])

theorem QueryImplements.hasQueryChannel [Nonempty Q] [Nonempty Out] {V : K → Matrix Out In ℂ} (h : QueryImplements O V q) :
    HasQueryChannel O (fun k ρ => V k * ρ * (V k)ᴴ) q :=
  (h.submatrix (Equiv.prodPUnit Out) (.refl In)).hasQueryChannel_traceRight.imp fun _ h =>
    ⟨h.1, fun k ρ => (h.2 k ρ).trans (Matrix.ext fun i j => Fintype.sum_unique fun _ : Unit => (V k * ρ * (V k)ᴴ) i j)⟩

namespace HasQueryChannel
variable {Φ : K → Op In → Op Out}

theorem mono (h : HasQueryChannel O Φ q) (hqr : q ≤ r) : HasQueryChannel O Φ r := h.imp fun _ h => ⟨h.1.trans hqr, h.2⟩

theorem congr {Ψ : K → Op In → Op Out} (h : HasQueryChannel O Φ q) (e : ∀ k ρ, Φ k ρ = Ψ k ρ) : HasQueryChannel O Ψ q :=
  h.imp fun _ h => ⟨h.1, fun k ρ => (h.2 k ρ).trans (e k ρ)⟩

/-- The family of oracles may be restricted or renamed. -/
theorem comp (h : HasQueryChannel O Φ q) (f : J → K) : HasQueryChannel (fun j => O (f j)) (fun j => Φ (f j)) q :=
  h.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩

variable [Nonempty In]

/-- A channel that does not depend on the oracle is free. -/
theorem const [Nonempty Q] {Ψ : Op In → Op Out} (h : IsChannel Ψ) : HasQueryChannel O (fun _ => Ψ) 0 := by
  classical
  obtain ⟨V, hV, e⟩ := h.exists_isometry
  have := (hV.isState_mulVec isState_uniformKet).nonempty.map Prod.fst
  exact (QueryImplements.const hV).hasQueryChannel_traceRight.congr fun _ ρ => (e ρ).symm

/-- First `Φ`, then `Ψ`. -/
theorem trans {Φ : K → Op In → Op Mid} {Ψ : K → Op Mid → Op Out} (h : HasQueryChannel O Φ q) (h' : HasQueryChannel O Ψ r) :
    HasQueryChannel O (fun k ρ => Ψ k (Φ k ρ)) (q + r) := by
  classical
  obtain ⟨A, hA, e⟩ := h
  obtain ⟨B, hB, e'⟩ := h'
  obtain ⟨_, _, _⟩ := A.nonempty
  obtain ⟨-, _, _⟩ := B.nonempty
  refine (((((B.queryImplements O).kronecker_one A.Discarded).mul (A.queryImplements O)).submatrix
    (Equiv.prodAssoc _ _ _).symm (.refl In)).hasQueryChannel_traceRight.mono (by omega)).congr fun k ρ => ?_
  rw [← e, ← e', QueryChannel.run, QueryChannel.run, ← traceRight_conj_kronecker_one, ← conj_mul]
  exact Matrix.ext fun _ _ => Fintype.sum_prod_type _

/-- The algorithm may act on the first of two registers. -/
theorem onLeft (h : HasQueryChannel O Φ q) (R : Type) [Fintype R] [DecidableEq R] [Nonempty R] :
    HasQueryChannel O (fun k => Quantum.onLeft (R := R) (Φ k)) q := by
  obtain ⟨A, hA, e⟩ := h
  obtain ⟨_, _, _⟩ := A.nonempty
  refine ((((A.queryImplements O).kronecker_one R).submatrix (ν := (Out × R) × A.Discarded)
    ⟨fun z => ((z.1.1, z.2), z.1.2), fun z => ((z.1.1, z.2), z.1.2), fun _ => rfl, fun _ => rfl⟩
    (.refl _)).hasQueryChannel_traceRight.mono hA).congr fun k ρ => ?_
  rw [← show (fun σ => traceRight (A.isometry (O k) * σ * (A.isometry (O k))ᴴ)) = Φ k from funext (e k), onLeft_comp traceRight,
    onLeft_conj]
  rfl

theorem onRight (h : HasQueryChannel O Φ q) (R : Type) [Fintype R] [DecidableEq R] [Nonempty R] :
    HasQueryChannel O (fun k => Quantum.onRight (R := R) (Φ k)) q := by
  classical
  obtain ⟨_, _, -⟩ := h.choose.nonempty
  exact (((const (isChannel_submatrix (Equiv.prodComm In R))).trans (h.onLeft R)).trans
    (const (isChannel_submatrix (Equiv.prodComm R Out)))).mono (by omega)

/-- Each query to `O` is replaced by `c` queries to `P`. -/
theorem substitute [Nonempty R] {P : K → Op R} {c : ℕ} (h : HasQueryChannel O Φ q) (hO : QueryImplements P O c) :
    HasQueryChannel P Φ (c * q) := by
  obtain ⟨A, hA, e⟩ := h
  obtain ⟨-, _, _⟩ := A.nonempty
  exact (((A.queryImplements O).substitute hO).hasQueryChannel_traceRight.mono (Nat.mul_le_mul_left c hA)).congr e

omit [Nonempty In] in
/-- With a fixed input and a measured output, it is an algorithm with a classical output. -/
theorem exists_algorithm [DecidableEq Out] (h : HasQueryChannel O Φ q) {ρ : Op In} (hρ : IsDensity ρ) :
    ∃ A : QueryAlgorithm Q Out, A.queries ≤ q ∧ ∀ k E, A.prob (O k) E = expectation (proj E) (Φ k ρ) := by
  classical
  have := hρ.nonempty
  have := h.choose.nonempty.1
  obtain ⟨B, hB, e⟩ := (const (isChannel_traceLeft.comp (hρ.isChannel_kronecker (ι := Unit)))).trans h
  obtain ⟨-, _, _⟩ := B.nonempty
  obtain ⟨A, hA, e'⟩ := (B.queryImplements O).exists_algorithm (isState_ket ()) Prod.fst
  refine ⟨A, by omega, fun k E => ?_⟩
  rw [e', ← expectation_proj_ketbra, ← expectation_proj_traceRight, ← conj_ketbra]
  refine congrArg _ ((e k _).trans (congrArg (Φ k) ?_))
  ext i j
  simp [traceLeft, ketbra_apply]

end HasQueryChannel

end Shared.Quantum
