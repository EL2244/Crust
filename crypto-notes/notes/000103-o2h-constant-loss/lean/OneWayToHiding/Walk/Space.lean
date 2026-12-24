import OneWayToHiding.Definitions.Walk
import OneWayToHiding.Walk.LeastSquares
import Shared.Quantum.Operators

/-! # The space of histories

The states of a walk along `n` blocks form a Euclidean space. We use the real part of the inner product, summed over the 2n
positions of the clock. -/

noncomputable section
namespace OneWayToHiding

def Clock.block : Clock → ℕ
  | .startOf i | .endOf i => i

namespace Walk
open Matrix Shared.Quantum Finset
open scoped RealInnerProductSpace
variable {ι : Type} {n : ℕ}

/-- A history is a state of the walk that vanishes beyond the last of `n` blocks. -/
def History (ι : Type) (n : ℕ) : Type := (Submodule.pi {c | n ≤ c.block} fun _ => ⊥ : Submodule ℝ (WalkState ι))
deriving AddCommGroup, Module ℝ

namespace History

instance : FunLike (History ι n) Clock (Bool × Bool → Ket ι) := ⟨Subtype.val, Subtype.val_injective⟩

def mk (Ψ : WalkState ι) (beyond : ∀ c : Clock, n ≤ c.block → ∀ x, Ψ c x = 0) : History ι n :=
  ⟨Ψ, fun c hc => funext (beyond c hc)⟩

theorem beyond (Ψ : History ι n) {c : Clock} (hc : n ≤ c.block) : Ψ c = 0 := Ψ.2 c hc

@[ext] theorem ext {Ψ Φ : History ι n} (h : ∀ c z f, Ψ c (z, f) = Φ c (z, f)) : Ψ = Φ :=
  DFunLike.ext _ _ fun c => funext fun x => h c x.1 x.2

variable (Ψ Φ : History ι n) (c : Clock)

@[simp] theorem mk_apply (Ψ : WalkState ι) (h) : (mk Ψ h : History ι n) c = Ψ c := rfl
@[simp] theorem zero_apply : (0 : History ι n) c = 0 := rfl
@[simp] theorem add_apply : (Ψ + Φ) c = Ψ c + Φ c := rfl
@[simp] theorem neg_apply : (-Ψ) c = -Ψ c := rfl
@[simp] theorem sub_apply : (Ψ - Φ) c = Ψ c - Φ c := rfl
@[simp] theorem smul_apply (r : ℝ) : (r • Ψ) c = r • Ψ c := rfl

end History

/-- Prove that two histories are equal, for each kind of position and for active and inactive states. -/
macro "by_entries" i:ident f:ident : tactic =>
  `(tactic| (refine History.ext fun c z $f:ident => ?_; rcases c with (_ | $i:ident) | $i:ident <;> cases z))

/-! ## Operators on the two qubits -/

/-- A real matrix on the qubit that is active or inactive. -/
def mix (α β γ δ : ℝ) : Module.End ℝ (History ι n) where
  toFun Ψ := .mk (fun c x => (if x.1 then γ else α) • Ψ c (false, x.2) + (if x.1 then δ else β) • Ψ c (true, x.2))
    fun c hc x => by simp [Ψ.beyond hc]
  map_add' Ψ Φ := by ext1 c z f; cases z <;> simp <;> module
  map_smul' r Ψ := by ext1 c z f; cases z <;> simp <;> module

@[simp] theorem mix_apply (α β γ δ : ℝ) (Ψ : History ι n) (c x) :
    mix α β γ δ Ψ c x = (if x.1 then γ else α) • Ψ c (false, x.2) + (if x.1 then δ else β) • Ψ c (true, x.2) := rfl

/-- The reflection that fixes |active⟩ + u |inactive⟩. -/
abbrev turn (u : ℝ) : Module.End ℝ (History ι n) :=
  mix ((1 - u ^ 2) / (1 + u ^ 2)) (2 * u / (1 + u ^ 2)) (2 * u / (1 + u ^ 2)) (-((1 - u ^ 2) / (1 + u ^ 2)))

theorem mix_mix (α β γ δ α' β' γ' δ' : ℝ) (Ψ : History ι n) : mix α β γ δ (mix α' β' γ' δ' Ψ) =
    mix (α * α' + β * γ') (α * β' + β * δ') (γ * α' + δ * γ') (γ * β' + δ * δ') Ψ := by
  ext1 c z f
  cases z <;> simp only [mix_apply, ite_true, Bool.false_eq_true, ite_false] <;> module

theorem turn_turn (u : ℝ) (Ψ : History ι n) : turn u (turn u Ψ) = Ψ := by
  ext1 c z f
  cases z <;> simp only [mix_apply, ite_true, Bool.false_eq_true, ite_false] <;> match_scalars <;> field

open scoped Kronecker in
theorem onQubits_reflection (u : ℝ) (Ψ : History ι n) (c : Clock) : onQubits (reflection u ⊗ₖ 1) (Ψ c) = turn u Ψ c := by
  have : (1 + u ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + u ^ 2 : ℝ) ≠ 0)
  funext ⟨z, f⟩ k
  cases z <;> cases f <;> simp [onQubits, Fintype.sum_prod_type, reflection, ketbra_apply, Matrix.one_apply] <;> field

/-- The mirror of the walk that detects. -/
def flipFlag : Module.End ℝ (History ι n) where
  toFun Ψ := .mk (fun c x => if x.1 then -Ψ c x else Ψ c (false, !x.2)) fun c hc x => by simp [Ψ.beyond hc]
  map_add' Ψ Φ := by ext1; simp only [History.mk_apply, History.add_apply, Pi.add_apply]; split_ifs <;> module
  map_smul' r Ψ := by
    ext1; simp only [History.mk_apply, History.smul_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> module

@[simp] theorem flipFlag_apply (Ψ : History ι n) (c x) : flipFlag Ψ c x = if x.1 then -Ψ c x else Ψ c (false, !x.2) := rfl

theorem onQubits_flagMirror (Ψ : History ι n) (c : Clock) : onQubits flagMirror (Ψ c) = flipFlag Ψ c := by
  funext ⟨z, f⟩ k
  cases z <;> cases f <;> simp [onQubits, Fintype.sum_prod_type, flagMirror, controlled_apply, basisMap_apply, Matrix.one_apply]

/-! ## The inner product -/

def sumClock (n : ℕ) (g : Clock → ℝ) : ℝ := ∑ i ∈ range n, (g (.startOf i) + g (.endOf i))

/-- The same positions, grouped by the query that they are next to. -/
theorem sumClock_succ (m : ℕ) (g : Clock → ℝ) :
    sumClock (m + 1) g = g (.startOf 0) + ∑ i ∈ range m, (g (.endOf i) + g (.startOf (i + 1))) + g (.endOf m) := by
  rw [sumClock, sum_add_distrib, sum_range_succ', sum_range_succ, sum_add_distrib]; ring

theorem sumClock_mono (n : ℕ) {g g' : Clock → ℝ} (h : ∀ c, g c ≤ g' c) : sumClock n g ≤ sumClock n g' :=
  sum_le_sum fun _ _ => add_le_add (h _) (h _)

/-- A history is determined by its entries at the two ends of each block. -/
def entries : History ι n →ₗ[ℝ] PiLp 2 fun _ : Fin n × Bool × Bool × Bool => EuclideanSpace ℂ ι where
  toFun Ψ := .toLp 2 fun p => .toLp 2 (Ψ (if p.2.1 then .startOf p.1 else .endOf p.1) p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entries_injective : Function.Injective (entries (ι := ι) (n := n)) := fun Ψ Φ h => History.ext fun c z f => by
  rcases lt_or_ge c.block n with hc | hc
  · rcases c with i | i
    exacts [congrArg (fun v => (v (⟨i, hc⟩, true, z, f)).ofLp) h, congrArg (fun v => (v (⟨i, hc⟩, false, z, f)).ofLp) h]
  · rw [Ψ.beyond hc, Φ.beyond hc]

variable [Fintype ι]

instance : NormedAddCommGroup (History ι n) := .induced _ _ entries entries_injective
instance : InnerProductSpace ℝ (History ι n) := .induced entries
instance : FiniteDimensional ℝ (History ι n) := .of_injective entries entries_injective

/-- The real part of the inner product of her register. -/
def reBraket : LinearMap.BilinForm ℝ (Ket ι) :=
  LinearMap.BilinForm.congr (WithLp.linearEquiv 2 ℝ _) (innerₗ (EuclideanSpace ℂ ι))

theorem reBraket_eq_inner (φ ψ : Ket ι) : reBraket φ ψ = ⟪WithLp.toLp 2 φ, WithLp.toLp 2 ψ⟫ := rfl

theorem reBraket_apply (φ ψ : Ket ι) : reBraket φ ψ = (braket φ ψ).re := by
  simp [reBraket_eq_inner, PiLp.inner_apply, braket_def, mul_comm]

theorem reBraket_comm (φ ψ : Ket ι) : reBraket φ ψ = reBraket ψ φ := by simp only [reBraket_apply, re_braket_comm]

theorem reBraket_self (ψ : Ket ι) : reBraket ψ ψ = normSq ψ := by rw [reBraket_apply, normSq_eq_re]

theorem reBraket_mulVec (A : Op ι) (φ ψ : Ket ι) : reBraket (A *ᵥ φ) ψ = reBraket φ (Aᴴ *ᵥ ψ) := by
  simp only [reBraket_apply, braket_mulVec_left]

theorem History.inner_eq (Ψ Φ : History ι n) : ⟪Ψ, Φ⟫ = sumClock n fun c => ∑ x, reBraket (Ψ c x) (Φ c x) := by
  refine (PiLp.inner_apply (entries Ψ) (entries Φ)).trans ?_
  rw [sumClock, sum_range, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => (Fintype.sum_prod_type _).trans (Fintype.sum_bool _)

theorem History.norm_sq (Ψ : History ι n) : ‖Ψ‖ ^ 2 = sumClock n fun c => ∑ x, normSq (Ψ c x) := by
  simp only [← real_inner_self_eq_norm_sq, inner_eq, reBraket_self]

theorem inner_mix (α β γ δ : ℝ) (Ψ Φ : History ι n) : ⟪mix α β γ δ Ψ, Φ⟫ = ⟪Ψ, mix α γ β δ Φ⟫ := by
  simp only [History.inner_eq]
  exact congrArg _ (funext fun c => by simp [Fintype.sum_prod_type]; ring)

theorem isReflection_turn (u : ℝ) : IsReflection (V := History ι n) (turn u) := ⟨turn_turn u, inner_mix _ _ _ _⟩

theorem isReflection_flipFlag : IsReflection (V := History ι n) flipFlag where
  twice Ψ := by ext1 c z f; cases z <;> simp
  symm Ψ Φ := by
    simp only [History.inner_eq]
    exact congrArg _ (funext fun c => by simp [Fintype.sum_prod_type]; ring)

end Walk
end OneWayToHiding
