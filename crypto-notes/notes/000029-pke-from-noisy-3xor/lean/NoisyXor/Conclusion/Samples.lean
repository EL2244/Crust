import NoisyXor.Generator.Given

/-! # Dropping samples and adding noise

An attacker can forget samples, and can pass the outputs through a channel. So a predicate that is hard stays hard with fewer
samples and more noise. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography

variable {G : GateSet} {k n m m' s : ℕ} {P : Predicate k} {η η' p : ℝ}

/-! ## The experiment of the statements, one sample at a time -/

section
variable [NeZero n] {model : Positions}

theorem Positions.tuples_eq (model : Positions) : model.tuples n m k = (model.tuple k (Fin n)).iid (Fin m) := by
  cases model
  exacts [unif_fun _ _, rfl]

theorem plantedLocal_eq : plantedLocal (model.tuples n m k) P =
    (unif (Str n)).bind fun x => (((sample (model.tuple k (Fin n)) P x).iid (Fin m)).map unzip).map (·, x) := by
  simp only [sample, joint_iid, model.tuples_eq]
  exact Law.bind_comm _ _ _

theorem keyHiddenWith_of_planted (h : ∀ A : Tuples n m k × Str m → Str n, HasCircWith G A s →
    ((plantedLocal (model.tuples n m k) P).pr fun q => SameKey P (A q.1) q.2) ≤ p) :
    KeyHiddenWith G (model.tuple k (Fin n)) P m s p := fun A hA => by
  have hidden := h (fun q => A fun i => (q.1 i, q.2 i)) (hA.comp_proj (by fun_prop))
  rwa [plantedLocal_eq] at hidden

theorem looksIndependentWith_of_planted {ν : Law F2}
    (h : (plantedLocal (model.tuples n m k) P).map Prod.fst ≈[G; s, p] (model.tuples n m k).prod (ν.iid (Fin m))) :
    LooksIndependentWith G (model.tuple k (Fin n)) P m s ν p := by
  have independent : (model.tuples n m k).prod (ν.iid (Fin m)) =
      (((model.tuple k (Fin n)).prod ν).iid (Fin m)).map unzip := by
    rw [model.tuples_eq]
    exact (joint_iid _ (fun _ => ν) _).symm
  rw [plantedLocal_eq, independent] at h
  exact h.map_proj (f := fun q i => (q.1 i, q.2 i)) (by fun_prop)

end

/-! ## Weakening the samples -/

variable {X : Type} [Bits X] [Finite X] {tuple : Law (Fin k → X)}

theorem HardWith.weaken (h : HardWith G tuple P m s η) {s' : ℕ} (channel : F2 → Law F2) (fewer : m' ≤ m)
    (size : s' + m' * 6 ≤ s) (rarer : η' ≤ η)
    (even : (∀ z, (P (z + 1)).bind channel = (P z).bind channel) → ∀ z, P (z + 1) = P z) :
    HardWith G tuple (fun z => (P z).bind channel) m' s' η' := by
  let pass (q : (Fin k → X) × F2) := (channel q.2).map (Prod.mk q.1)
  let weaken (v : Fin m → (Fin k → X) × F2) := Law.pi fun i : Fin m' => pass (v (i.castLE fewer))
  have circ : HasProbCirc G weaken (m' * 6) :=
    (HasProbCirc.pi fun i : Fin m' => ((hasProbCirc_table channel).comp_proj
      (f := fun v : Fin m → (Fin k → X) × F2 => (v (i.castLE fewer)).2) (by fun_prop)).map_proj
      (g := fun v y => ((v (i.castLE fewer)).1, y)) (by fun_prop)).mono (by simp [tableSize])
  have effect (ρ : Law ((Fin k → X) × F2)) : (ρ.iid (Fin m)).bind weaken = (ρ.bind pass).iid (Fin m') :=
    (congrArg (Law.bind · fun v : Fin m' → (Fin k → X) × F2 => Law.pi fun i => pass (v i))
      (Law.pi_map_comp (fun _ : Fin m => ρ) (Fin.castLE_injective fewer))).trans
      (Law.pi_bind (fun _ : Fin m' => ρ) fun _ => pass).symm
  rcases h with hidden | ⟨ν, looks⟩
  · refine .inl fun A hA => ?_
    classical
    obtain ⟨f, hf, best⟩ := (circ.map hA).exists_best (joint (unif (X → F2)) fun x => (sample tuple P x).iid (Fin m))
      Prod.snd fun q x' => if SameKey P x' q.1 then 1 else 0
    simp only [← Law.pr_eq] at best
    refine le_trans (Law.ex_mono _ fun x => ?_) (best.trans ((hidden f (hf.mono (by omega))).trans (by linarith)))
    exact (Law.pr_mono _ fun v same => Or.imp_right (And.imp_left even) same).trans_eq
      (congrArg (Law.pr · fun v => SameKey P (A v) x) (effect (sample tuple P x)).symm)
  · have passed := IndistWith.bind_circ looks circ size
    simp only [Law.bind_bind, effect] at passed
    exact .inr ⟨ν.bind channel, passed.mono le_rfl (by linarith)⟩

/-! ## Noisy predicates -/

variable {Q : Str k → F2} {μ μ' : ℝ}

/-- Below the rate 1/2, noise does not hide the value of a predicate completely. -/
theorem withNoise_eq_iff (nonneg : 0 ≤ μ) (rate : μ < 1 / 2) (z z' : Str k) :
    withNoise μ Q z = withNoise μ Q z' ↔ Q z = Q z' := by
  refine ⟨fun h => ?_, fun h => by rw [withNoise, withNoise, h]⟩
  have ones := congrArg (Law.ex · fun y => if y = 1 then 1 else 0) h
  simp only [withNoise, Law.ex_map, ex_bernoulliBit nonneg (show μ ≤ 1 by linarith), F2.add_one_eq_one_iff, add_zero] at ones
  rw [F2.eq_ite (Q z), F2.eq_ite (Q z')]
  split_ifs at ones ⊢ <;> first | rfl | (exfalso; linarith)

theorem exists_more_noise (nonneg : 0 ≤ μ) (le : μ ≤ μ') (rate : μ' < 1 / 2) :
    ∃ channel : F2 → Law F2, ∀ z, (withNoise μ Q z).bind channel = withNoise μ' Q z := by
  have bias : 0 < 1 - 2 * μ := by linarith
  obtain ⟨q, q0, q1, rfl⟩ : ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ μ' = μ + q * (1 - 2 * μ) :=
    ⟨(μ' - μ) / (1 - 2 * μ), div_nonneg (by linarith) bias.le, (div_le_one bias).2 (by linarith),
      by rw [div_mul_cancel₀ _ bias.ne']; ring⟩
  refine ⟨fun y => (bernoulliBit q).map (y + ·), fun z => Law.ext' fun φ => ?_⟩
  simp only [withNoise, Law.ex_bind, Law.ex_map, ex_bernoulliBit q0 q1, ex_bernoulliBit nonneg (by linarith),
    ex_bernoulliBit (nonneg.trans le) (by linarith), add_zero, LinearBits.add_add_cancel_right]
  ring

end NoisyXor
