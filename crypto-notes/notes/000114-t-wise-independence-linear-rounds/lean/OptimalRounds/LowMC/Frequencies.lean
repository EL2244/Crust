import AESIndependence.Angles.Characters
import OptimalRounds.LowMC.Gates

/-!
# The Fourier transform in the target bits

The gates with a given target commute, so a vector splits into frequencies for them. A frequency is a linear functional
for each target bit, that is, a set of points to sum over. The average over `gates T Ψ` keeps exactly the frequencies
that annihilate `Ψ`. This turns a bound on a probability into a bound on a length, and it is how Lemma 8.3 is used here.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Finset AESIndependence

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : OrthRep (Pair ι) E) (T : Finset ι)

open Classical in
/-- The squared length of `v` is shared among the frequencies `W k`, and the average over `gates T Ψ` keeps the shares
of those that annihilate `Ψ`. -/
theorem exists_frequencies (v : E) :
    ∃ (K : Type) (_ : Fintype K) (share : K → ℝ) (W : K → ι → Functional (Point ι)), (∀ k, 0 ≤ share k) ∧
      ∀ Ψ, ‖ρ.avg (gates T Ψ) v‖ ^ 2 = ∑ k, share k * if ∀ i, Annihilates (W k i) Ψ then 1 else 0 := by
  let N : Involutions (ι → Point ι → ZMod 2) (Pair ι) := ⟨addTo T, fun _ _ => addTo_add, ZModModule.add_self⟩
  let W (χ : Character (ι → Point ι → ZMod 2)) (i : ι) : Functional (Point ι) :=
    (χ.comp (AddMonoidHom.single (fun _ => Point ι → ZMod 2) i)).toZModLinearMap 2
  refine ⟨_, inferInstance, fun χ => ‖ρ.component N χ v‖ ^ 2, W, fun _ => sq_nonneg _, fun Ψ => ?_⟩
  have generated : gates T Ψ = N.span {h | ∀ i, h i ∈ Ψ} :=
    le_antisymm (by rintro _ ⟨h, mem, rfl⟩; exact N.mem_span mem) (N.span_le.2 fun _ mem => addTo_mem mem)
  rw [generated, ρ.sq_norm_avg_span]
  refine sum_congr rfl fun χ _ => ?_
  rw [mul_ite, mul_one, mul_zero]
  refine if_congr ⟨fun all i φ hφ => all (Pi.single i φ) fun j => ?_, fun all h mem => ?_⟩ rfl rfl
  · by_cases same : j = i <;> simp [same, hφ]
  · rw [← univ_sum_single h, map_sum]
    exact sum_eq_zero fun i _ => (all i).eq_zero (mem i)

/-- **Lemma 8.3, orbit by orbit.** Let `Ψ` be a random space of functions. Suppose that a functional annihilates it with
probability at most `p₁` unless it annihilates `Ψ₁`, and then at most `p₂` unless it annihilates `Ψ₂`. -/
theorem ex_sq_norm_avg_gates_le {α : Type} (ν : Law α) (Ψ : α → Space (Point ι)) {Ψ₁ Ψ₂ : Space (Point ι)} {p₁ p₂ : ℝ}
    (nonneg₁ : 0 ≤ p₁) (nonneg₂ : 0 ≤ p₂)
    (rare₁ : ∀ W, ¬Annihilates W Ψ₁ → (ν.pr fun a => Annihilates W (Ψ a)) ≤ p₁)
    (rare₂ : ∀ W, Annihilates W Ψ₁ → ¬Annihilates W Ψ₂ → (ν.pr fun a => Annihilates W (Ψ a)) ≤ p₂) (v : E) :
    (ν.ex fun a => ‖ρ.avg (gates T (Ψ a)) v‖ ^ 2) ≤
      p₁ * ‖v‖ ^ 2 + p₂ * ‖ρ.avg (gates T Ψ₁) v‖ ^ 2 + ‖ρ.avg (gates T Ψ₂) v‖ ^ 2 := by
  classical
  obtain ⟨K, _, share, W, nonneg, kept⟩ := exists_frequencies ρ T v
  have total : ∑ k, share k ≤ ‖v‖ ^ 2 := by
    simpa [kept, Annihilates] using (ρ.isProjection (gates T ⊥)).sq_norm_le v
  have survives (k : K) : (ν.pr fun a => ∀ i, Annihilates (W k i) (Ψ a)) ≤
      p₁ + p₂ * (if ∀ i, Annihilates (W k i) Ψ₁ then 1 else 0) + if ∀ i, Annihilates (W k i) Ψ₂ then 1 else 0 := by
    have one (i : ι) := ν.pr_mono fun a (all : ∀ i, Annihilates (W k i) (Ψ a)) => all i
    by_cases first : ∀ i, Annihilates (W k i) Ψ₁
    · rw [ite_eq_left first]
      split_ifs with second
      · linarith [ν.pr_le_one fun a => ∀ i, Annihilates (W k i) (Ψ a)]
      · obtain ⟨i, hi⟩ := not_forall.1 second
        linarith [one i, rare₂ _ (first i) hi]
    · obtain ⟨i, hi⟩ := not_forall.1 first
      split_ifs <;> linarith [one i, rare₁ _ hi]
  have mean : (ν.ex fun a => ‖ρ.avg (gates T (Ψ a)) v‖ ^ 2) ≤
      p₁ * ∑ k, share k + p₂ * ‖ρ.avg (gates T Ψ₁) v‖ ^ 2 + ‖ρ.avg (gates T Ψ₂) v‖ ^ 2 := by
    simp only [kept, Law.ex_sum, Law.ex_const_mul, mul_sum, ← sum_add_distrib, ← Law.pr_eq]
    exact sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left (survives k) (nonneg k)).trans_eq (by ring)
  exact mean.trans (by gcongr)

/-- Averaging after `η` is averaging over the gates whose functions are read through `η`. -/
theorem norm_avg_gates_map {η : Pair ι} (hη : ActsOn Tᶜ η) (Ψ : Space (Point ι)) (v : E) :
    ‖ρ.avg (gates T (Ψ.map (pull η))) v‖ = ‖ρ.avg (gates T Ψ) (ρ η v)‖ := by
  rw [ρ.avg_conj fun _ => mem_gates_map_iff hη, OrthRep.norm_map]

/-- The averages over two groups of gates with the same target commute. -/
theorem avg_gates_comm (Ψ Ψ' : Space (Point ι)) (v : E) :
    ρ.avg (gates T Ψ) (ρ.avg (gates T Ψ') v) = ρ.avg (gates T Ψ') (ρ.avg (gates T Ψ) v) := by
  refine ρ.map_avg ρ _ ?_ v
  rintro _ ⟨h', -, rfl⟩ v
  refine (ρ.map_avg ρ _ ?_ v).symm
  rintro _ ⟨h, -, rfl⟩ v
  rw [← ρ.mul_apply, ← addTo_add, add_comm, addTo_add, ρ.mul_apply]

end OptimalRounds.LowMC
