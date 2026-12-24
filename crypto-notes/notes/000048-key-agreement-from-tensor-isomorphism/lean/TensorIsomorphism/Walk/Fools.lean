import TensorIsomorphism.Basic.Adversaries

/-!
# Reductions that run Eve once

The security proof treats Eve as a fixed randomized function, about which nothing is assumed. Each reduction is a
Boolean circuit whose output is handed to her. That is why the proof holds for classical and quantum eavesdroppers
alike.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Function

variable {V X Y Ω ι : Type} [Bits V] [Bits X] [Bits Y]

/-- No circuit of size `w` that runs Eve once, on its output, tells `μ` from `ν` with advantage above `ε`. -/
def Fools (Eve : V → Law F2) (w : ℕ) (ε : ℝ) (μ ν : Law X) : Prop :=
  ∀ R : X → V, HasCirc R w → advantage (fun x => Eve (R x)) μ ν ≤ ε

variable {Eve : V → Law F2} {w t : ℕ} {ε δ : ℝ} {μ ν π : Law X}

theorem Adversaries.CannotTell.fools {𝒜 : Adversaries} {S : ℕ} (h : μ ≈[𝒜, S + 𝒜.cost w (len V), ε] ν)
    (small : 𝒜.Computes Eve S) : Fools Eve w ε μ ν :=
  fun _ circuit => Adversaries.cannotTell_iff.1 h _ (small.comp circuit)

namespace Fools

theorem advantage_le {μ ν : Law V} (h : Fools Eve w ε μ ν) : advantage Eve μ ν ≤ ε := h _ IsProj.id.hasCirc

theorem of_close (h : Close ε μ ν) : Fools Eve w ε μ ν := fun _ _ => h.bind_left _ _

theorem mono (h : Fools Eve w ε μ ν) (hw : t ≤ w) (hε : ε ≤ δ) : Fools Eve t δ μ ν :=
  fun R circuit => (h R (circuit.mono hw)).trans hε

protected theorem symm (h : Fools Eve w ε μ ν) : Fools Eve w ε ν μ := fun R circuit =>
  (abs_sub_comm _ _).trans_le (h R circuit)

protected theorem trans (h : Fools Eve w ε μ ν) (h' : Fools Eve w δ ν π) : Fools Eve w (ε + δ) μ π := fun R circuit =>
  (abs_sub_le _ _ _).trans (add_le_add (h R circuit) (h' R circuit))

/-- Coins that are the same on both sides can be wired into the circuit. -/
protected theorem bind (ω : Law Ω) {f g : Ω → Law X} (h : ∀ a ∈ ω.support, Fools Eve w ε (f a) (g a)) :
    Fools Eve w ε (ω.bind f) (ω.bind g) := fun R circuit =>
  (congrArg abs (ω.ex_sub _ _).symm).trans_le
    ((ω.abs_ex_le _).trans (ω.ex_le_const_support fun a ha => h a ha R circuit))

protected theorem map (h : Fools Eve (t + w) ε μ ν) {f : X → Y} (hf : HasCirc f t) :
    Fools Eve w ε (μ.map f) (ν.map f) :=
  fun _ circuit => h _ ((circuit.comp hf).mono (Nat.add_comm ..).le)

theorem map_proj (h : Fools Eve w ε μ ν) {f : X → Y} (hf : IsProj f) : Fools Eve w ε (μ.map f) (ν.map f) :=
  fun _ circuit => h _ (circuit.comp_proj hf)

/-- The hybrid argument: make finitely many changes, one at a time. -/
theorem hybrid [Fintype ι] [DecidableEq ι] (H : Finset ι → Law X) {e : ι → ℝ}
    (step : ∀ i U, i ∉ U → Fools Eve w (e i) (H (insert i U)) (H U)) : Fools Eve w (∑ i, e i) (H .univ) (H ∅) := by
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact of_close (.refl _)
  | insert i U new ih => rw [Finset.sum_insert new]; exact (step i U new).trans ih

protected theorem pi [Fintype ι] {Z : ι → Type} [∀ i, Bits (Z i)] {μ ν : ∀ i, Law (Z i)} {e : ι → ℝ}
    (h : ∀ i, Fools Eve w (e i) (μ i) (ν i)) : Fools Eve w (∑ i, e i) (Law.pi μ) (Law.pi ν) := by
  classical
  let mixed (U : Finset ι) (i : ι) := if i ∈ U then μ i else ν i
  suffices Fools Eve w (∑ i, e i) (Law.pi (mixed .univ)) (Law.pi (mixed ∅)) by simpa [mixed] using this
  refine hybrid (fun U => Law.pi (mixed U)) fun i U new => ?_
  have after : mixed (insert i U) = update (mixed U) i (μ i) := eq_update_iff.2 (by simp +contextual [mixed])
  have before : Law.pi (mixed U) = Law.pi (update (mixed U) i (ν i)) :=
    congrArg _ (eq_update_iff.2 (by simp [mixed, new]))
  rw [before, after, Law.pi_update, Law.pi_update]
  exact .bind _ fun x _ => (h i).map_proj (.update i (.const x) .id)

/-- If Eve's views for the two keys look alike, then the key looks like a fresh bit, with half the advantage. -/
theorem key {view : F2 → Law X} (h : Fools Eve w ε (view 0) (view 1)) {session : Law (X × F2)}
    (eq : session = (unif F2).bind fun κ => (view κ).map (·, κ)) :
    Fools Eve w (ε / 2) session ((session.map Prod.fst).prod (unif F2)) := by
  intro R circuit
  have zero := h.map_proj (IsProj.id.prodMk (.const (0 : F2))) R circuit
  have one := h.map_proj (IsProj.id.prodMk (.const (1 : F2))) R circuit
  simp only [advantage, eq, Law.pr_bind, Law.ex_prod, Law.ex_map, Law.ex_bind, ex_unif_F2, Law.ex_div_const, Law.ex_add,
    abs_le] at zero one ⊢
  constructor <;> linarith [zero.1, zero.2, one.1, one.2]

end Fools
end TensorIsomorphism
