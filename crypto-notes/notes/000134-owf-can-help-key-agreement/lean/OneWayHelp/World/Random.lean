import OneWayHelp.World.Implementation
import Shared.Probability.Distance

/-!
# The random world

The paper draws infinitely many layers at once. We only ever draw finitely many, and pass to the limit by compactness.
-/

noncomputable section
namespace OneWayHelp
open Function

/-! ## Finite sets of parameters -/

open Classical in
/-- The security parameters up to `N`. -/
def Param.upTo (N : ℕ) : Finset Param := (Finset.Ioc 0 N).subtype _

@[simp] theorem Param.mem_upTo {N : ℕ} {κ : Param} : κ ∈ Param.upTo N ↔ κ.val ≤ N := by
  simp [Param.upTo, NeZero.pos κ.val]

theorem Param.card_upTo_le (N : ℕ) : (Param.upTo N).card ≤ N := by
  classical
  grw [upTo, Finset.card_subtype, Finset.card_filter_le, Nat.card_Ioc, Nat.sub_zero]

/-! ## The law of the world -/

/-- Under `ν`, the layer `κ` is uniform and independent of the other layers. -/
def UniformAt (κ : Param) (ν : Law World) : Prop :=
  ∀ φ : World → ℝ, ν.ex φ = ν.ex fun Z => (unif (Layer κ)).ex fun L => φ (update Z κ L)

/-- To bound an expectation, we may fix all the other layers. -/
theorem UniformAt.ex_le {κ : Param} {ν : Law World} (h : UniformAt κ ν) {φ : World → ℝ} {c : ℝ}
    (le : ∀ Z : World, ((unif (Layer κ)).ex fun L => φ (update Z κ L)) ≤ c) : ν.ex φ ≤ c :=
  (h φ).trans_le (ν.ex_le_const le)

theorem UniformAt.pr_le {κ : Param} {ν : Law World} (h : UniformAt κ ν) {E : World → Prop} {c : ℝ}
    (le : ∀ Z : World, ((unif (Layer κ)).pr fun L => E (update Z κ L)) ≤ c) : ν.pr E ≤ c := h.ex_le le

/-- The layers up to `N` are uniform and independent, and the others are fixed. -/
def randomWorld (N : ℕ) : Law World :=
  (Law.pi fun κ : Param.upTo N => unif (Layer κ.val)).map (updateFinset (Classical.arbitrary World) (Param.upTo N))

theorem randomWorld_uniformAt {N : ℕ} {κ : Param} (h : κ.val ≤ N) : UniformAt κ (randomWorld N) := fun φ => by
  simp only [randomWorld, Law.ex_map]
  rw [Law.ex_pi_update _ ⟨κ, Param.mem_upTo.2 h⟩]
  refine Law.ex_congr _ fun Z => Law.ex_congr _ fun L => congrArg φ (funext fun κ' => ?_)
  obtain rfl | ne := eq_or_ne κ' κ <;> simp [updateFinset, *]

/-! ## Stable answers -/

variable {κ : Param} {R R' : Type} {δ δ' : ℝ} {μ : World → Law R}

/-- A random answer is stable in the layer `κ`, whatever the other layers are. -/
def StableAt (κ : Param) (δ : ℝ) (μ : World → Law R) : Prop := ∀ Z : World, Stable δ fun L => μ (update Z κ L)

theorem StableAt.mono (h : StableAt κ δ μ) (le : δ ≤ δ') : StableAt κ δ' μ :=
  fun Z L σ act fresh => (h Z L σ act fresh).trans le

/-- An answer that does not depend on the layer. -/
theorem StableAt.of_eq (nonneg : 0 ≤ δ) (h : ∀ Z L, μ (update Z κ L) = μ Z) : StableAt κ δ μ :=
  fun Z L σ act _ => Law.ex_le_const _ fun o => by simpa only [h, statDist_self] using nonneg

/-- An operation that stretches statistical distance by at most `c` does the same to stability. -/
theorem StableAt.comp (h : StableAt κ δ μ) {F : Law R → Law R'} {c : ℝ} (nonneg : 0 ≤ c)
    (le : ∀ ρ ρ', statDist (F ρ) (F ρ') ≤ c * statDist ρ ρ') : StableAt κ (c * δ) fun Z => F (μ Z) :=
  fun Z L σ act fresh => (Law.ex_mono _ fun _ => le _ _).trans <|
    (Law.ex_const_mul ..).trans_le (mul_le_mul_of_nonneg_left (h Z L σ act fresh) nonneg)

theorem StableAt.map (h : StableAt κ δ μ) (f : R → R') : StableAt κ δ fun Z => (μ Z).map f :=
  fun Z L σ act fresh => (Law.ex_mono _ fun _ => statDist_map_le _ _ f).trans (h Z L σ act fresh)

theorem StableAt.iid (h : StableAt κ δ μ) (n : ℕ) : StableAt κ (n * δ) fun Z => (μ Z).iid (Fin n) :=
  h.comp (F := fun ρ => ρ.iid (Fin n)) n.cast_nonneg fun ρ ρ' => by
    simpa using ((close_statDist ρ ρ').iid (Fin n)).statDist_le

end OneWayHelp
