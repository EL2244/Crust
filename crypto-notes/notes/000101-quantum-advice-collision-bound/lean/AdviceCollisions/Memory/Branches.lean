import Shared.Quantum.Operators
import Shared.Quantum.Definitions.Queries
import Shared.LinearAlgebra.OperatorNormBounds

/-!
# Branches of a computation (Section 3.3)

To give the advice back, we follow one branch of a computation: the one in which a collision is found and the workspace ends up
blank. Between two queries, a branch applies some unitaries and projects on the outcomes that it keeps. All that matters about
such an operator is that it is a contraction. So a branch is a product of queries and contractions, and this file has the rules
for building one.

The oracle is `O k`, for an unknown input `k`. It acts on the query register `Q`, and everything else is the workspace.
-/

noncomputable section
namespace AdviceCollisions.Memory
open Matrix Shared.Quantum
open scoped Kronecker
variable {K Q In Mid Out α : Type} [Fintype Q] [Fintype In] [Fintype Mid] [Fintype Out] [Fintype α]

/-! ## Branches with a bounded workspace -/

/-- `E k` is a branch of a computation with `t` queries to `O k`, and at each query the workspace has dimension at most `D`. -/
inductive Fits (O : K → Op Q) (D : ℕ) : (t : ℕ) → {In : Type} → [Fintype In] → (E : K → Matrix Out In ℂ) → Prop
  | const {In : Type} [Fintype In] {C : Matrix Out In ℂ} : C.opNorm ≤ 1 → Fits O D 0 fun _ => C
  | query {t : ℕ} {In Work : Type} [Fintype In] [Fintype Work] [DecidableEq Work] {C : Matrix (Q × Work) In ℂ}
      {rest : K → Matrix Out (Q × Work) ℂ} : Fintype.card Work ≤ D → C.opNorm ≤ 1 → Fits O D t rest →
      Fits O D (t + 1) fun k => rest k * O k ⊗ₖ (1 : Op Work) * C

/-- A query ignores the workspace. So the workspace may be moved to another register by `Jᴴ` just before the query, and moved
back just after it, if that loses nothing of what `C` has prepared. -/
theorem move_workspace [DecidableEq Q] {In Out Work Work' : Type} [Fintype Work] [DecidableEq Work] [Fintype Work']
    [DecidableEq Work'] (rest : Matrix Out (Q × Work) ℂ) (U : Op Q) {C : Matrix (Q × Work) In ℂ} {J : Matrix Work Work' ℂ}
    (lossless : (1 : Op Q) ⊗ₖ (J * Jᴴ) * C = C) :
    rest * (1 : Op Q) ⊗ₖ J * U ⊗ₖ (1 : Op Work') * ((1 : Op Q) ⊗ₖ Jᴴ * C) = rest * U ⊗ₖ (1 : Op Work) * C := by
  have commute : (1 : Op Q) ⊗ₖ J * U ⊗ₖ (1 : Op Work') * (1 : Op Q) ⊗ₖ Jᴴ = U ⊗ₖ (1 : Op Work) * (1 : Op Q) ⊗ₖ (J * Jᴴ) := by
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  simpa only [Matrix.mul_assoc, lossless] using congrArg (fun middle : Op (Q × Work) => rest * middle * C) commute

variable {O : K → Op Q} {D D' s t : ℕ}

namespace Fits

theorem congr {E E' : K → Matrix Out In ℂ} (h : Fits O D t E) (eq : ∀ k, E k = E' k) : Fits O D t E' := funext eq ▸ h

theorem mono {E : K → Matrix Out In ℂ} (h : Fits O D t E) (le : D ≤ D') : Fits O D' t E := by
  induction h with
  | const hC => exact const hC
  | query small hC _ ih => exact query (small.trans le) hC ih

theorem mul_const {E : K → Matrix Out Mid ℂ} (h : Fits O D t E) {C : Matrix Mid In ℂ} (hC : C.opNorm ≤ 1) :
    Fits O D t fun k => E k * C := by
  cases h with
  | const hB => exact const (opNorm_mul_le_one hB hC)
  | query small hB later => exact (query small (opNorm_mul_le_one hB hC) later).congr fun _ => (Matrix.mul_assoc _ _ _).symm

/-- When one branch follows another, the queries add up, but the workspace is used again. -/
theorem mul {E : K → Matrix Out Mid ℂ} {F : K → Matrix Mid In ℂ} (hE : Fits O D s E) (hF : Fits O D t F) :
    Fits O D (s + t) fun k => E k * F k := by
  induction hF with
  | const hC => exact hE.mul_const hC
  | query small hC _ ih => exact (query small hC ih).congr fun _ => by simp only [Matrix.mul_assoc]

theorem prod [DecidableEq In] {n : ℕ} {E : Fin n → K → Op In} (h : ∀ i, Fits O D t (E i)) :
    Fits O D (n * t) fun k => (List.ofFn fun i => E i k).prod := by
  induction n with
  | zero => simpa only [Nat.zero_mul, List.ofFn_zero, List.prod_nil] using const opNorm_one_le
  | succ n ih => simpa only [List.ofFn_succ, List.prod_cons, Nat.succ_mul, Nat.add_comm t] using (h 0).mul (ih fun i => h i.succ)

theorem exists_const {E : K → Matrix Out In ℂ} (h : Fits O D 0 E) : ∃ C : Matrix Out In ℂ, C.opNorm ≤ 1 ∧ ∀ k, E k = C := by
  cases h with
  | const hC => exact ⟨_, hC, fun _ => rfl⟩

/-- The first query may be made with any workspace that is large enough. -/
theorem exists_first [DecidableEq Q] {E : K → Matrix Out In ℂ} (h : Fits O D (t + 1) E) (le : D ≤ D') :
    ∃ (C : Matrix (Q × Fin D') In ℂ) (rest : K → Matrix Out (Q × Fin D') ℂ),
      C.opNorm ≤ 1 ∧ Fits O D t rest ∧ ∀ k, E k = rest k * O k ⊗ₖ (1 : Op (Fin D')) * C := by
  cases h with
  | query small hC later =>
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((small.trans le).trans (Fintype.card_fin D').ge)
    have isometry := isIsometry_basisMap e.injective
    have hJ := (opNorm_conjTranspose _).trans_le (opNorm_le_one_of_isometry isometry)
    refine ⟨_, _, opNorm_mul_le_one ((opNorm_one_kronecker_le _).trans ((opNorm_conjTranspose _).trans_le hJ)) hC,
      later.mul_const ((opNorm_one_kronecker_le _).trans hJ), fun k => (move_workspace _ _ ?_).symm⟩
    rw [conjTranspose_conjTranspose, isometry.conjTranspose_mul, one_kronecker_one, Matrix.one_mul]

end Fits

/-! ## Branches with any workspace -/

/-- `E k` is a branch of a computation with `t` queries to `O k`. -/
def IsBranch (O : K → Op Q) (t : ℕ) (E : K → Matrix Out In ℂ) : Prop := ∃ D, Fits O D t E

theorem opNorm_controlled_le [DecidableEq α] {C : α → Matrix Out In ℂ} (h : ∀ a, (C a).opNorm ≤ 1) :
    (controlled C).opNorm ≤ 1 := by
  simp only [opNorm_le_one_iff, norm₂_le_norm₂] at h ⊢
  intro ψ
  simp only [normSq_eq_sum_fst, controlled_mulVec]
  exact Finset.sum_le_sum fun a _ => h a _

namespace IsBranch

theorem congr {E E' : K → Matrix Out In ℂ} (h : IsBranch O t E) (eq : ∀ k, E k = E' k) : IsBranch O t E' := funext eq ▸ h

theorem const {C : Matrix Out In ℂ} (hC : C.opNorm ≤ 1) : IsBranch O 0 fun _ => C := ⟨0, .const hC⟩

theorem mul {E : K → Matrix Out Mid ℂ} {F : K → Matrix Mid In ℂ} (hE : IsBranch O s E) (hF : IsBranch O t F) :
    IsBranch O (s + t) fun k => E k * F k :=
  let ⟨⟨D, hE⟩, D', hF⟩ := And.intro hE hF
  ⟨_, (hE.mono (le_max_left D D')).mul (hF.mono (le_max_right D D'))⟩

/-- We may start from some of the basis states only, and keep only some at the end. -/
theorem submatrix {E : K → Matrix Out In ℂ} (h : IsBranch O t E) {row : α → Out} {column : Mid → In} (rows : row.Injective)
    (columns : column.Injective) : IsBranch O t fun k => (E k).submatrix row column := by
  classical
  have product := (const ((opNorm_conjTranspose _).trans_le (opNorm_le_one_of_isometry (isIsometry_basisMap rows)))).mul
    (h.mul (const (opNorm_le_one_of_isometry (isIsometry_basisMap columns))))
  rw [Nat.zero_add] at product
  exact product.congr fun k => by ext a b; simp [Matrix.mul_apply, basisMap_apply]

variable [DecidableEq Q]

theorem query (Work : Type) [Fintype Work] [DecidableEq Work] : IsBranch O 1 fun k => O k ⊗ₖ (1 : Op Work) :=
  ⟨_, (Fits.query (Work := Work) le_rfl opNorm_one_le (.const opNorm_one_le)).congr fun _ => by
    rw [Matrix.one_mul, Matrix.mul_one]⟩

/-- A branch can be run backward, if the oracle is its own adjoint. -/
theorem conjTranspose (hermitian : ∀ k, (O k)ᴴ = O k) {E : K → Matrix Out In ℂ} (h : IsBranch O t E) :
    IsBranch O t fun k => (E k)ᴴ := by
  obtain ⟨D, h⟩ := h
  induction h with
  | const hC => exact const ((opNorm_conjTranspose _).trans_le hC)
  | query _ hC _ ih =>
    rw [Nat.add_comm]
    exact (((const ((opNorm_conjTranspose _).trans_le hC)).mul (query _)).mul ih).congr fun k => by
      simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hermitian, Matrix.mul_assoc]

/-- A register may choose among branches in superposition. They share their queries. -/
theorem controlled [DecidableEq α] {E : α → K → Matrix Out In ℂ} (h : ∀ a, IsBranch O t (E a)) :
    IsBranch O t fun k => Shared.Quantum.controlled fun a => E a k := by
  induction t generalizing In with
  | zero =>
    choose D fits using h
    choose C hC eq using fun a => (fits a).exists_const
    simpa only [eq] using const (opNorm_controlled_le hC)
  | succ t ih =>
    choose D fits using h
    obtain ⟨D', le⟩ : ∃ D', ∀ a, D a ≤ D' := ⟨Finset.univ.sup D, fun a => Finset.le_sup (Finset.mem_univ a)⟩
    choose C rest hC later eq using fun a => (fits a).exists_first (le a)
    -- During the query, the register that chooses is part of the workspace.
    have reorder : Function.Injective fun p : α × Q × Fin D' => (p.2.1, p.1, p.2.2) :=
      Function.LeftInverse.injective (g := fun p => (p.2.1, p.1, p.2.2)) fun _ => rfl
    have shared : IsBranch O 1 fun k => Shared.Quantum.controlled fun _ : α => O k ⊗ₖ (1 : Op (Fin D')) :=
      ((query _).submatrix reorder reorder).congr fun k => by
        ext p q
        by_cases same : p.1 = q.1 <;> simp [controlled_apply, Matrix.one_apply, same]
    exact (((ih fun a => ⟨_, later a⟩).mul shared).mul (const (opNorm_controlled_le hC))).congr fun k => by
      simp only [controlled_mul, eq]

theorem kronecker_one [DecidableEq α] {E : K → Matrix Out In ℂ} (h : IsBranch O t E) : IsBranch O t fun k => E k ⊗ₖ (1 : Op α) :=
  ((controlled fun _ : α => h).submatrix Prod.swap_injective Prod.swap_injective).congr fun k => by
    ext p q
    simp [controlled_apply, Matrix.one_apply]

/-- An algorithm can be run with an oracle that is itself a branch. -/
theorem simulate [DecidableEq In] [DecidableEq Mid] {U : K → Op Mid} (h : IsBranch O t U) (A : QueryChannel Mid In Out) :
    IsBranch O (A.queries * t) fun k => A.isometry (U k) := by
  have steps (n : ℕ) : IsBranch O (n * t) fun k => evolve (fun s => A.step s * U k ⊗ₖ (1 : Op A.Work)) n := by
    induction n with
    | zero => simpa only [Nat.zero_mul, evolve_zero] using const opNorm_one_le
    | succ n ih =>
      rw [show (n + 1) * t = 0 + t + n * t by ring]
      exact ((const (opNorm_le_one_of_isometry (A.step_isUnitary n))).mul h.kronecker_one).mul ih
  rw [← Nat.zero_add (A.queries * t)]
  exact ((const (opNorm_le_one_of_isometry A.finish_isIsometry)).mul (steps A.queries)).mul
    (const (opNorm_le_one_of_isometry A.prepare_isIsometry))

end IsBranch
end AdviceCollisions.Memory
