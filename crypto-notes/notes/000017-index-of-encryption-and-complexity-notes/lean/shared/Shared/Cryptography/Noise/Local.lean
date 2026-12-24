import Shared.Cryptography.Noise.Basic
import Shared.Cryptography.Noise.Rates
import Shared.Probability.Birthday

/-!
# Goldreich's function and sparse LPN: first properties

The tuples are usually independent, `τ.iid (Fin m)`. This covers `distinctTuples` by definition, and uniform tuples by
`unif_fun`.
-/

noncomputable section
namespace Cryptography
open Complexity Matrix Function

variable {n m m' k S T : ℕ} {ε η η' : ℝ}

/-! ## Other ways to write the problem -/

theorem plantedLocal_pure (tuples : Law (Tuples n m k)) (P : Str k → F2) :
    plantedLocal tuples (fun z => .pure (P z)) = tuples.bind fun G => law fun x => ((G, localFunction P G x), x) := by
  simp only [plantedLocal, Law.pi_pure]
  rfl

/-- The sparse matrix of the tuples. A position that occurs twice in a tuple cancels. -/
def incidence (G : Tuples n m k) : Matrix (Fin m) (Fin n) F2 := of fun i v => ∑ j, if G i j = v then 1 else 0

theorem incidence_mulVec (G : Tuples n m k) (x : Str n) : incidence G *ᵥ x = fun i => ∑ j, x (G i j) := by
  ext i
  simp only [incidence, mulVec, dotProduct, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem plantedLocal_noisyXor (tuples : Law (Tuples n m k)) (η : ℝ) : plantedLocal tuples (noisyXor η) =
    tuples.bind fun G => (unif (Str n)).bind fun x => (bernoulliBits (Fin m) η).map fun e => ((G, incidence G *ᵥ x + e), x) := by
  simp only [plantedLocal, noisyXor, Law.pi_map, incidence_mulVec]
  rfl

/-- One tuple with its output, under the key `x`. -/
def localSample (τ : Law (Fin k → Fin n)) (P : Str k → Law F2) (x : Str n) : Law ((Fin k → Fin n) × F2) :=
  τ.bind fun t => (P fun j => x (t j)).map fun y => (t, y)

variable {τ : Law (Fin k → Fin n)} {P : Str k → Law F2} {tuples : Law (Tuples n m k)}

/-- Given the key, the samples are independent. -/
theorem plantedLocal_iid : plantedLocal (τ.iid (Fin m)) P =
    (unif (Str n)).bind fun x => ((localSample τ P x).iid (Fin m)).map fun w => ((fun i => (w i).1, fun i => (w i).2), x) := by
  simp only [localSample, Law.iid, Law.pi_bind, Law.pi_map]
  exact Law.bind_comm _ _ _

@[simp] theorem plantedLocal_map_tuples : ((plantedLocal tuples P).map fun p => p.1.1) = tuples := by simp [plantedLocal]

/-- The decision problem, with the tuples written out. -/
theorem pseudorandomGiven_plantedLocal : PseudorandomGiven ((plantedLocal tuples P).map Prod.fst) S ε ↔
    (plantedLocal tuples P).map Prod.fst ≈[S, ε] tuples.prod (unif _) := by
  rw [PseudorandomGiven, Law.map_map, plantedLocal_map_tuples]

/-! ## Distinct positions -/

theorem mem_support_distinctTuples [NeZero n] (le : k ≤ n) {G : Tuples n m k} :
    G ∈ (distinctTuples n m k).support ↔ ∀ i, Injective (G i) := by
  simp [distinctTuples, Law.mem_support_pi, Law.mem_support_cond (pr_unif_pos ⟨_, Fin.castLE_injective le⟩), mem_support_unif]

theorem close_distinctTuples [NeZero n] : Close (m * (k ^ 2 / n)) (unif (Tuples n m k)) (distinctTuples n m k) := by
  rw [unif_fun]
  simpa [distinctTuples] using ((close_cond (unif (Fin k → Fin n)) Injective).mono pr_not_injective).iid (Fin m)

/-! ## Fewer outputs -/

theorem plantedLocal_take (le : m' ≤ m) : plantedLocal (τ.iid (Fin m')) P = (plantedLocal (τ.iid (Fin m)) P).map fun p =>
    ((fun i => p.1.1 (i.castLE le), fun i => p.1.2 (i.castLE le)), p.2) := by
  rw [plantedLocal_iid, plantedLocal_iid, Law.bind_map]
  refine Law.bind_congr _ fun x => ?_
  rw [Law.iid, ← Law.pi_map_comp (fun _ => localSample τ P x) (Fin.castLE_injective le)]
  rfl

theorem plantedLocal_search_fewer (h : Unpredictable (plantedLocal (τ.iid (Fin m)) P) S ε) (le : m' ≤ m) :
    Unpredictable (plantedLocal (τ.iid (Fin m')) P) S ε := by
  rw [plantedLocal_take le]
  exact fun D hD => h (fun p => D (fun i => p.1 (i.castLE le), fun i => p.2 (i.castLE le))) (hD.comp_proj (by fun_prop))

theorem plantedLocal_decision_fewer (h : PseudorandomGiven ((plantedLocal (τ.iid (Fin m)) P).map Prod.fst) S ε) (le : m' ≤ m) :
    PseudorandomGiven ((plantedLocal (τ.iid (Fin m')) P).map Prod.fst) S ε := by
  rw [pseudorandomGiven_plantedLocal] at h ⊢
  rw [plantedLocal_take le, ← Noise.law_subvector (Fin.castLE_injective le),
    show τ.iid (Fin m') = _ from (Law.pi_map_comp (fun _ => τ) (Fin.castLE_injective le)).symm]
  exact h.map_proj (f := fun p => (fun i => p.1 (Fin.castLE le i), fun i => p.2 (Fin.castLE le i))) (by fun_prop)

/-! ## More noise -/

theorem exists_plantedLocal_more_noise (tuples : Law (Tuples n m k)) (le : η ≤ η') (half : η' ≤ 1 / 2) : ∃ ν : Law (Str m),
    plantedLocal tuples (noisyXor η') =
      ν.bind fun d => (plantedLocal tuples (noisyXor η)).map fun p => ((p.1.1, p.1.2 + d), p.2) := by
  obtain ⟨ν, hν⟩ := Noise.exists_extra_noise le half
  have sum : bernoulliBits (Fin m) η' = (ν.iid (Fin m)).bind fun d => (bernoulliBits (Fin m) η).map (· + d) := by
    simp only [bernoulliBits, ← hν, Law.iid, Law.pi_bind, Law.pi_map]
    rfl
  refine ⟨ν.iid (Fin m), Law.ext' fun φ => ?_⟩
  simp only [plantedLocal_noisyXor, sum, Law.ex_bind, Law.ex_map, Law.ex_comm _ (ν.iid (Fin m)), add_assoc]

theorem sparseLpn_search_more_noise (h : Unpredictable (plantedLocal tuples (noisyXor η)) T ε) (le : η ≤ η')
    (half : η' ≤ 1 / 2) (size : S + m ≤ T) : Unpredictable (plantedLocal tuples (noisyXor η')) S ε := by
  obtain ⟨ν, eq⟩ := exists_plantedLocal_more_noise tuples le half
  rw [eq]
  exact fun D hD => ν.ex_le_const fun d => h (fun p => D (p.1, p.2 + d)) ((hD.comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk
    ((IsProj.id.snd.hasCirc (s := 0)).add ((IsProj.const d).hasCirc (s := 0))))).mono (by simpa using size))

theorem sparseLpn_decision_more_noise (h : PseudorandomGiven ((plantedLocal tuples (noisyXor η)).map Prod.fst) S ε)
    (le : η ≤ η') (half : η' ≤ 1 / 2) : PseudorandomGiven ((plantedLocal tuples (noisyXor η')).map Prod.fst) S ε := by
  obtain ⟨ν, eq⟩ := exists_plantedLocal_more_noise tuples le half
  rw [pseudorandomGiven_plantedLocal] at h ⊢
  have key := Indist.bind ν fun d => h.map_shift (f := fun p => (p.1, p.2 + d)) (by fun_prop)
  simpa only [eq, Law.prod, Law.bind_map, Law.map_map, unif_map, law_map, Law.bind_const,
    fun (G : Tuples n m k) (d : Str m) => law_comp (law_add_right d) (Prod.mk G)] using key

end Cryptography
