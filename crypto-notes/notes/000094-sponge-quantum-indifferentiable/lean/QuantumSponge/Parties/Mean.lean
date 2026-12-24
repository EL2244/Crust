import QuantumSponge.Parties.Queries
import Shared.Probability.Uniform

/-! # The mean over a random oracle

A run touches finitely many bits of the oracle, so its mean is a mean over a finite set. -/

noncomputable section
namespace QuantumSponge
open Finset MeasureTheory ProbabilityTheory Shared.Quantum
open Function (updateFinset)
open scoped Matrix Kronecker
variable {Q Msg : Type} [Fintype Q] [DecidableEq Q] [DecidableEq Msg] {g : Hash Msg → ℝ} {s : Finset (Msg × ℕ)}

/-- A surjective additive map takes the uniform distribution to the uniform distribution. -/
theorem ex_comp_of_additive {A B : Type} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B] (f : A → B)
    (add : ∀ x y, f (x + y) = f x + f y) (onto : f.Surjective) (g : B → ℝ) : (unif A).ex (fun a => g (f a)) = (unif B).ex g := by
  rw [← law_of_surjective (AddMonoidHom.mk' f add) onto]
  exact (Law.ex_map _ _ _).symm

/-- The bits on which `g` does not depend may be set to zero. -/
theorem eq_comp_restrict (h : DependsOn g s) : g = (fun H => g (updateFinset 0 s H)) ∘ s.restrict :=
  funext fun H => h fun i hi => by simp [updateFinset, mem_coe.1 hi]

theorem integral_randomOracle (h : DependsOn g s) :
    ∫ H, g H ∂randomOracle Msg = (unif (s → Bit)).ex fun H => g (updateFinset 0 s H) := by
  conv_lhs => rw [eq_comp_restrict h]
  refine (integral_restrict_infinitePi (X := fun _ => Bit) _ (f := fun H : s → Bit => g (updateFinset 0 s H)) .of_discrete).trans ?_
  rw [← uniformOn_pi, Set.pi_univ, integral_fintype .of_finite, ex_unif, sum_div]
  simp [Measure.real, uniformOn_univ, div_eq_inv_mul]

/-! ## What reads finitely many bits -/

/-- `f H` depends on finitely many bits of `H`. -/
abbrev ReadsFinitely {α : Type*} (f : Hash Msg → α) : Prop := ∃ s : Finset (Msg × ℕ), DependsOn f s

namespace ReadsFinitely
variable {α β γ ι : Type*} {f : Hash Msg → α} {f' : Hash Msg → β}

omit [DecidableEq Msg] in
theorem const (a : α) : ReadsFinitely fun _ : Hash Msg => a := ⟨∅, fun _ _ _ => rfl⟩

omit [DecidableEq Msg] in
theorem map (h : ReadsFinitely f) (op : α → β) : ReadsFinitely fun H => op (f H) := h.imp fun _ h _ _ same => congrArg op (h same)

theorem map₂ (h : ReadsFinitely f) (h' : ReadsFinitely f') (op : α → β → γ) : ReadsFinitely fun H => op (f H) (f' H) := by
  obtain ⟨s, h⟩ := h
  obtain ⟨s', h'⟩ := h'
  exact ⟨s ∪ s', fun _ _ same => congrArg₂ op (h.mono subset_union_left same) (h'.mono subset_union_right same)⟩

theorem pi [Fintype ι] {f : ι → Hash Msg → α} (h : ∀ i, ReadsFinitely (f i)) : ReadsFinitely fun H i => f i H := by
  choose s h using h
  exact ⟨univ.biUnion s, fun _ _ same => funext fun i => (h i).mono (subset_biUnion_of_mem s (mem_univ i)) same⟩

theorem integrable (h : ReadsFinitely g) : Integrable g (randomOracle Msg) := by
  obtain ⟨s, h⟩ := h
  rw [eq_comp_restrict h]
  exact Integrable.of_finite.comp_measurable s.measurable_restrict

end ReadsFinitely

theorem readsFinitely_hashQuery (length : Msg → ℕ∞) (T : Finset (Msg × ℕ)) : ReadsFinitely fun H => hashQuery length H T := by
  refine ⟨T.image Prod.fst ×ˢ range (T.sup Prod.snd), fun H H' same => congrArg standardOracle (funext₂ fun u i => ?_)⟩
  rw [same (u.val.1, i) (mem_product.2 ⟨mem_image.2 ⟨u, u.2, rfl⟩, mem_range.2 i.2⟩)]

omit [DecidableEq Q] in
/-- A run touches finitely many bits if each call does. -/
theorem Distinguisher.readsFinitely_probFrom {S : Party (Hash Msg) Q} (hS : ∀ t, ReadsFinitely (S.call · t)) (length : Msg → ℕ∞)
    (b : Bool) {W : Type} [Fintype W] (D : Distinguisher Q (HashRegister (Msg := Msg)) W) (t : ℕ) :
    ReadsFinitely fun H ψ => D.probFrom S H (hashQuery length H) b t ψ := by
  induction D generalizing t with
  | output b' => exact .const fun ψ => if b' = b then normSq ψ else 0
  | measure M _ next ih => exact (ReadsFinitely.pi (ih · t)).map fun p ψ => ∑ i, p i (M i ⊗ₖ 1 *ᵥ ψ)
  | call next ih => exact (ih (t + 1)).map₂ (hS t) fun p V ψ => p (applyOuter V ψ)
  | hash T next ih => exact (ih t).map₂ (readsFinitely_hashQuery length T) fun p O ψ => p (applyOuter (O ⊗ₖ 1) ψ)

theorem Simulator.exists_bits {length : Msg → ℕ∞} (S : Simulator Q length) (D : HashDistinguisher Q Msg) :
    ∃ s : Finset (Msg × ℕ), DependsOn (fun H => D.acceptance S.toParty H (hashQuery length H)) s :=
  have calls (t : ℕ) : ReadsFinitely (S.call · t) := (readsFinitely_hashQuery length (S.requests t)).imp fun _ h _ _ same =>
    (S.usesQueries t).eq_of_oracle_eq (congrArg (either 1) (h same))
  (D.readsFinitely_probFrom calls length true 0).map (· (ket ((), S.start)))

end QuantumSponge
