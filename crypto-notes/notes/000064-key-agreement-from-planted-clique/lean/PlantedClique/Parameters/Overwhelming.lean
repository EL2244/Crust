import PlantedClique.Parameters.Crude

/-!
# Overwhelming probability

The proof of correctness computes means as if nothing exceptional ever happened. This is safe because sums of signs are
bounded: every quantity that it averages on one edge is at most K′², whereas each exceptional event has a probability of
at most K′⁻⁴.
-/

noncomputable section

namespace PlantedClique.Params

variable {Ω Ω' : Type} {j k : ℕ}

/-- Our form of the paper's "with overwhelming probability" (Definition 8.1). The property `good` holds apart from `k`
exceptional events, each of which is allowed the probability K′⁻⁴. -/
structure Overwhelming (L : Params) (k : ℕ) (μ : Law Ω) (good : Ω → Prop) : Prop where
  pr_not_le : μ.pr (¬good ·) ≤ k * (1 / (L.K' : ℝ) ^ 4)

namespace Overwhelming

variable {L : Params} {μ : Law Ω} {E F : Ω → Prop} {f g : Ω → ℝ}

theorem of_pr_le (rare : μ.pr (¬E ·) ≤ 1 / (L.K' : ℝ) ^ 4) : L.Overwhelming 1 μ E := ⟨by rwa [Nat.cast_one, one_mul]⟩

theorem mono (h : L.Overwhelming j μ E) (imp : ∀ ω, E ω → F ω) (le : j ≤ k := by decide) : L.Overwhelming k μ F :=
  ⟨(μ.pr_mono fun ω => mt (imp ω)).trans (h.pr_not_le.trans (by gcongr))⟩

theorem and (hE : L.Overwhelming j μ E) (hF : L.Overwhelming k μ F) : L.Overwhelming (j + k) μ fun ω => E ω ∧ F ω :=
  ⟨(pr_not_and_le hE.pr_not_le hF.pr_not_le).trans_eq (by rw [Nat.cast_add, add_mul])⟩

theorem map {φ : Ω → Ω'} {F : Ω' → Prop} (h : L.Overwhelming k μ fun ω => F (φ ω)) : L.Overwhelming k (μ.map φ) F :=
  ⟨h.pr_not_le⟩

/-- A property of one part of an outcome. -/
theorem of_map {ν : Law Ω'} (h : L.Overwhelming k μ E) {part : Ω' → Ω} (law : ν.map part = μ) :
    L.Overwhelming k ν fun ω => E (part ω) := ⟨(law ▸ h).pr_not_le⟩

/-- In an experiment of two steps, the second step need only go well if the first did. -/
theorem bind (h : L.Overwhelming j μ E) {next : Ω → Law Ω'} {F : Ω' → Prop}
    (usual : ∀ ω, E ω → L.Overwhelming k (next ω) F) : L.Overwhelming (k + j) (μ.bind next) F := by
  constructor
  calc _ ≤ k * (1 / (L.K' : ℝ) ^ 4) + μ.pr (¬E ·) :=
        μ.ex_le_add_pr (by positivity) (fun _ => Law.pr_le_one _ _) fun ω good => (usual ω (not_not.1 good)).pr_not_le
    _ ≤ _ := by grw [h.pr_not_le, Nat.cast_add, add_mul]

/-- A few exceptional events do not spoil an inequality between means. -/
theorem ex_le (h : L.Overwhelming k μ E) (usual : ∀ ω, E ω → f ω ≤ g ω) (always : ∀ ω ∈ μ.support, f ω ≤ (L.K' : ℝ) ^ 2)
    (nonneg : ∀ ω, 0 ≤ g ω) (few : k ≤ 100 := by decide) : μ.ex f ≤ μ.ex g + 1 / (L.m : ℝ) ^ 70 :=
  calc μ.ex f ≤ μ.ex g + (L.K' : ℝ) ^ 2 * μ.pr (¬E ·) :=
        ex_le_add_mul_pr (fun ω _ => usual ω) fun ω mem => (sub_le_self _ (nonneg ω)).trans (always ω mem)
    _ ≤ μ.ex g + (L.K' : ℝ) ^ 2 * (100 * (1 / (L.K' : ℝ) ^ 4)) := by gcongr; exact (h.mono (fun _ => id) few).pr_not_le
    _ ≤ μ.ex g + 1 / (L.m : ℝ) ^ 70 := add_le_add le_rfl (by crude)

/-- Nor do they spoil an approximation. -/
theorem abs_ex_sub_le {ε : ℝ} (h : L.Overwhelming k μ E) (nonneg : 0 ≤ ε) (usual : ∀ ω, E ω → |f ω - g ω| ≤ ε)
    (always : ∀ ω ∈ μ.support, |f ω - g ω| ≤ (L.K' : ℝ) ^ 2) (few : k ≤ 100 := by decide) :
    |μ.ex f - μ.ex g| ≤ ε + 1 / (L.m : ℝ) ^ 70 :=
  (μ.abs_ex_sub_le fun _ => le_rfl).trans (μ.ex_const ε ▸ h.ex_le usual always (fun _ => nonneg) few)

end Overwhelming

end PlantedClique.Params
