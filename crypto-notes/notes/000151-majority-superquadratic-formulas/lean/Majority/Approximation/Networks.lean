import Mathlib

/-!
# Series-parallel networks

Steps 1 to 3 of the proof of Theorem 3.2. The functions on the edges of an electrical network with two terminals split
into three orthogonal parts: the circulations, the tensions with equal potentials at the terminals, and the line spanned
by the electrical flow from one terminal to the other. We keep only this splitting, and never draw the graph. Two
networks are connected by a rotation in the plane of their two flows, and the angle sets the ratio of their resistances.
-/

namespace Majority.Approximation
open Finset Matrix

variable {V W : Type} [Fintype V] [Fintype W]

/-- A network with the edges `V`. The matrix `R` is 1 on the circulations, -1 on the tensions, and 0 on the flow. -/
structure Network (V : Type) [Fintype V] where
  R : Matrix V V ℝ
  flow : V → ℝ
  flow_nonneg : 0 ≤ flow
  flow_unit : flow ⬝ᵥ flow = 1
  symm : R.IsSymm
  R_flow : R *ᵥ flow = 0
  R_R : ∀ x, R *ᵥ R *ᵥ x = x - (flow ⬝ᵥ x) • flow

/-- An acute angle, given by its cosine and its sine. -/
structure Angle where
  c : ℝ
  s : ℝ
  c_pos : 0 < c
  s_pos : 0 < s
  unit : c ^ 2 + s ^ 2 = 1

theorem exists_angle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ θ : Angle, θ.c ^ 2 = a / (a + b) ∧ θ.s ^ 2 = b / (a + b) := by
  have hc := Real.sq_sqrt (show 0 ≤ a / (a + b) by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ b / (a + b) by positivity)
  exact ⟨⟨√(a / (a + b)), √(b / (a + b)), by positivity, by positivity, by rw [hc, hs]; field_simp⟩, hc, hs⟩

/-- 1 for `true` and -1 for `false`. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sign_true : sign true = 1 := rfl
@[simp] theorem sign_false : sign false = -1 := rfl

namespace Network
variable (N : Network V) (M : Network W) (θ : Angle)

theorem flow_dot_R (x : V → ℝ) : N.flow ⬝ᵥ N.R *ᵥ x = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, N.symm.eq, N.R_flow, zero_dotProduct]

/-- A single edge. -/
def edge : Network Unit where
  R := 0
  flow _ := 1
  flow_nonneg _ := zero_le_one
  flow_unit := by simp [dotProduct]
  symm := isSymm_zero
  R_flow := zero_mulVec _
  R_R x := by funext i; simp [dotProduct]

/-- The matrix of two connected networks. The direction orthogonal to the common flow becomes a circulation in a
parallel connection and a tension in a series connection. -/
def connectMatrix (parallel : Bool) : Matrix (V ⊕ W) (V ⊕ W) ℝ :=
  let ω := Sum.elim (θ.s • N.flow) (-θ.c • M.flow)
  fromBlocks N.R 0 0 M.R + sign parallel • vecMulVec ω ω

theorem connectMatrix_mulVec (b : Bool) (x : V → ℝ) (y : W → ℝ) :
    connectMatrix N M θ b *ᵥ Sum.elim x y =
      let k := sign b * (θ.s * (N.flow ⬝ᵥ x) - θ.c * (M.flow ⬝ᵥ y))
      Sum.elim (N.R *ᵥ x + (k * θ.s) • N.flow) (M.R *ᵥ y - (k * θ.c) • M.flow) := by
  simp only [connectMatrix, add_mulVec, smul_mulVec, vecMulVec_mulVec, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    smul_dotProduct]
  funext i
  cases i <;> simp <;> ring

/-- Two networks in parallel, as for an OR gate, or in series, as for an AND gate. -/
def connect (parallel : Bool) : Network (V ⊕ W) where
  R := connectMatrix N M θ parallel
  flow := Sum.elim (θ.c • N.flow) (θ.s • M.flow)
  flow_nonneg
    | .inl i => mul_nonneg θ.c_pos.le (N.flow_nonneg i)
    | .inr i => mul_nonneg θ.s_pos.le (M.flow_nonneg i)
  flow_unit := by
    simp only [sumElim_dotProduct_sumElim, smul_dotProduct, dotProduct_smul, flow_unit, smul_eq_mul]
    linear_combination θ.unit
  symm := (N.symm.fromBlocks transpose_zero M.symm).add (.smul (transpose_vecMulVec ..) _)
  R_flow := by
    simp only [connectMatrix_mulVec, mulVec_smul, R_flow, dotProduct_smul, flow_unit]
    funext i
    cases i <;> simp [mul_comm]
  R_R v := by
    obtain ⟨x, y, rfl⟩ : ∃ x y, Sum.elim x y = v := ⟨_, _, Sum.elim_comp_inl_inr v⟩
    simp only [connectMatrix_mulVec, mulVec_add, mulVec_sub, mulVec_smul, R_flow, R_R, dotProduct_add, dotProduct_sub,
      dotProduct_smul, smul_dotProduct, flow_unit, flow_dot_R, sumElim_dotProduct_sumElim]
    have unit := θ.unit
    have square : sign parallel ^ 2 = 1 := by cases parallel <;> simp
    funext i
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] <;> grind only

/-! ## Closing a network -/

/-- The matrix `R`, with the eigenvalue `τ` on the flow. This is what becomes of it inside any larger network. -/
def load (τ : ℝ) : Matrix V V ℝ := N.R + τ • vecMulVec N.flow N.flow

theorem load_apply (τ : ℝ) (i j : V) : N.load τ i j = N.R i j + τ * (N.flow i * N.flow j) := rfl

theorem isSymm_load (τ : ℝ) : (N.load τ).IsSymm := N.symm.add (.smul (transpose_vecMulVec ..) τ)

theorem load_one_mulVec (x : V → ℝ) : N.load 1 *ᵥ x = N.R *ᵥ x + (N.flow ⬝ᵥ x) • N.flow := by
  rw [load, one_smul, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

/-- If the terminals are joined, the flow becomes a circulation and we get a reflection. -/
theorem load_one_load_one (x : V → ℝ) : N.load 1 *ᵥ N.load 1 *ᵥ x = x := by
  simp only [load_one_mulVec _ x]
  rw [load_one_mulVec, mulVec_add, mulVec_smul, R_R, R_flow, dotProduct_add, flow_dot_R, dotProduct_smul, flow_unit]
  simp

/-- The reflection in the circulations of the network together with a return edge. This is the paper's 2Λ - I. -/
def loop : Matrix (V ⊕ Unit) (V ⊕ Unit) ℝ := (N.connect edge θ false).load 1

/-- The network is closed by a return edge and set aside, and a new edge takes its place. Only the projection that reads
the input will link these two edges. -/
def detach : Network ((V ⊕ Unit) ⊕ Unit) where
  R := fromBlocks (N.loop θ) 0 0 0
  flow := Sum.elim 0 1
  flow_nonneg i := by cases i <;> simp
  flow_unit := by simp [dotProduct, Fintype.sum_sum_type]
  symm := (isSymm_load _ 1).fromBlocks transpose_zero isSymm_zero
  R_flow := by simp [fromBlocks_mulVec]
  R_R x := by
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, zero_mulVec, add_zero, loop, load_one_load_one]
    funext i
    cases i <;> simp [dotProduct, Fintype.sum_sum_type]

end Network
end Majority.Approximation
