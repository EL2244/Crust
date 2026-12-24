import QuantumEntropy.Inequality
import Shared.Quantum.Entropy.Holevo
import Shared.Quantum.Mixed.Laws

/-!
# Classical states and entangled states

For classical states with exact copies, our inequality is the theorem of Zhang and Yeung. For a maximally entangled pair of
qubits, their proof fails at its first step.
-/

namespace QuantumEntropy
open Shared.Quantum Matrix Finset

/-- A marginal of a diagonal state is the diagonal state of the marginal distribution. -/
theorem reduce_classicalState {X A E : Type} [Fintype X] [DecidableEq X] [DecidableEq A] [DecidableEq E] (f : X → A) (g : X → E)
    (ν : Law X) : reduce f g (classicalState ν) = classicalState (ν.map f) := by
  ext a b
  have row (x : X) : ∑ y, (if f x = a ∧ f y = b ∧ g x = g y then classicalState ν x y else 0) =
      if a = b then (if f x = a then (ν.mass x : ℂ) else 0) else 0 := by
    rw [sum_eq_single x (fun y _ ne => by simp [classicalState, ne.symm]) (by simp), classicalState, diagonal_apply_eq]
    grind only
  rw [reduce_apply, sum_congr rfl fun x _ => row x, classicalState, diagonal_apply, Law.mass_map, Law.pr_eq_sum, sum_filter]
  split_ifs <;> simp [apply_ite]

/-- The entropies of a diagonal state are Shannon's. -/
theorem entropy_marginal_classicalState {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)]
    [∀ a, DecidableEq (d a)] (ν : Law (Config d)) (J : Finset α) :
    vonNeumannEntropy (marginal (classicalState ν) J) = (ν.map J.restrict).entropy := by
  rw [marginal_eq_reduce, reduce_classicalState, classicalState, vonNeumannEntropy_diagonal_mass]
  rfl

open scoped ComplexOrder in
/-- The diagonal of a density matrix is a probability distribution. -/
theorem exists_eq_classicalState {X : Type} [Fintype X] [DecidableEq X] {ρ : Op X} (density : IsDensity ρ) (diag : ρ.IsDiag) :
    ∃ ν : Law X, ρ = classicalState ν := by
  refine ⟨.ofMass (fun x => (ρ x x).re) (fun x => (Complex.nonneg_iff.1 density.posSemidef.diag_nonneg).1)
    ((Complex.re_sum _ _).symm.trans density.re_trace), diag.diagonal_diag.symm.trans (congrArg _ (funext fun x => ?_))⟩
  rw [Law.mass_ofMass]
  exact (density.isHermitian.coe_re_apply_self x).symm

theorem classical_copies_have_no_penalty : ClassicalCopiesHaveNoPenalty := by
  intro V _ _ n ρ diag agree
  obtain ⟨ν, eq⟩ := exists_eq_classicalState ρ.isDensity diag
  replace agree (z) (hz : z ∈ ν.support) := agree z (by simpa [eq, classicalState] using Law.mem_support.1 hz)
  refine sum_eq_zero fun v _ => sum_eq_zero fun i _ => sum_eq_zero fun j _ => sub_eq_zero.2 ?_
  simp only [State.entropy, eq, entropy_marginal_classicalState]
  refine ν.entropy_map_congr _ _ fun z hz w hw => ?_
  simp only [funext_iff, restrict, Subtype.forall, forall_mem_union, mem_singleton, forall_eq, Fin.ext_iff, agree z hz v i j,
    agree w hw v i j, and_self]

theorem shared_classical_values : SharedClassicalValues := by
  intro V _ _ n Ω T _ μ x
  have := Classical.decEq T
  obtain ⟨ρ, hρ⟩ := exists_state_of_density (isDensity_classicalState (μ.map fun ω (y : Families n) => x y.1 ω))
  have entropy (J : Finset (Families n)) (W : Finset V) (labels : J.image Sigma.fst = W) :
      ρ.entropy J = (μ.map fun ω (v : W) => x v ω).entropy := by
    rw [hρ, entropy_marginal_classicalState, Law.map_map]
    refine μ.entropy_map_congr _ _ fun ω _ ω' _ => ?_
    simp only [funext_iff, restrict, Subtype.forall, ← labels, forall_mem_image]
  refine ⟨ρ, sum_eq_zero fun v _ => sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_, fun J => entropy J _ rfl⟩
  rw [condEntropy, entropy _ {v} (by simp), entropy _ {v} (by simp), sub_self]

theorem classical_zhang_yeung : ClassicalZhangYeung := by
  intro Ω T _ μ a b c d
  obtain ⟨x, rfl, rfl, rfl, rfl⟩ : ∃ x : Label → Ω → T, x .a = a ∧ x .b = b ∧ x .c = c ∧ x .d = d :=
    ⟨fun | .a => a | .b => b | .c => c | .d => d, rfl, rfl, rfl, rfl⟩
  obtain ⟨ρ, no_penalty, entropy⟩ := shared_classical_values Label familySize Ω T μ x
  have shannon {U : Type} (X : Ω → U) (J : Finset System) (same : ∀ ω ω', X ω = X ω' ↔ ∀ y ∈ J, x y.1 ω = x y.1 ω') :
      (μ.map X).entropy = ρ.entropy J :=
    (μ.entropy_map_congr _ _ fun ω _ ω' _ => by simp only [same, funext_iff, Subtype.forall, forall_mem_image]).trans
      (entropy J).symm
  have one (u) := shannon (x u) {original u} (by simp [original])
  have two (u v) := shannon (fun ω => (x u ω, x v ω)) ({original u} ∪ {original v}) (by simp [original])
  have three (u v w) := shannon (fun ω => (x u ω, x v ω, x w ω)) ({original u} ∪ ({original v} ∪ {original w}))
    (by simp only [forall_mem_union, mem_singleton, forall_eq, original, Prod.mk.injEq, implies_true])
  have ours := inequality_holds ρ
  simp only [penalizedZY, no_penalty, ZY, info, condInfo, condEntropy, union_empty, ρ.basic.empty] at ours
  simp only [Law.mutualInfo, Law.condMutualInfo, Law.condEntropy, one, two, three]
  linarith

theorem no_second_sample_of_entanglement : NoSecondSampleOfEntanglement := by
  refine ⟨?_, fun ⟨ω, first, second⟩ => ?_⟩
  · -- Purify a maximally mixed qubit.
    have qubit (i : Fin 2) : Reads (fun x : Fin 2 → Bool => x i) {i} := ⟨by simp, fun b => ⟨fun _ => b, rfl⟩⟩
    have cut := isCut {1} (qubit 1) (qubit 0) rfl (by decide)
    have mixed := isDensity_maximallyMixed (ι := Bool)
    obtain ⟨M, square⟩ : ∃ M : Op Bool, M * Mᴴ = (Fintype.card Bool : ℝ)⁻¹ • 1 :=
      ⟨_, (congrArg _ (conjTranspose_sqrt _)).trans mixed.posSemidef.sqrt_mul_self⟩
    have unit := (cut.isState_iff M).2 (square ▸ mixed)
    obtain ⟨ρ, hρ⟩ := exists_state_of_pure unit
    refine ⟨ρ, ?_⟩
    rw [condEntropy, hρ, show ({0} ∪ {1} : Finset (Fin 2)) = univ by decide, cut.pureEntropy_eq, square,
      vonNeumannEntropy_inv_card_smul_one, pureEntropy, vonNeumannEntropy_marginal_univ (posSemidef_ketbra (cut.vector M)),
      unit.vonNeumannEntropy_ketbra]
    simp
  · linarith [ω.basic.weak_monotonicity {0} {1} {2} (by decide) (by decide) (by decide)]

end QuantumEntropy
