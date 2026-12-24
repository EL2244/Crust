import Shared.Probability.Basic

/-!
# Making random choices one after another

The family of zeros is drawn from its last argument to its first, and each choice depends on the earlier ones. All that
is used about the resulting distribution is the conditional law of each choice.
-/

namespace PartitionRank

open Function

variable {Ω α β γ : Type} {μ : Law Ω} {X : Ω → α} {Y : Ω → β} {κ : β → Law α}

/-- Given `Y`, the random variable `X` has the law `κ Y`. -/
def HasCondLaw (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (κ : β → Law α) : Prop :=
  ∀ φ : β → α → ℝ, (μ.ex fun ω => φ (Y ω) (X ω)) = μ.ex fun ω => (κ (Y ω)).ex (φ (Y ω))

theorem HasCondLaw.joint_eq (h : HasCondLaw μ X Y κ) :
    (μ.map fun ω => (Y ω, X ω)) = (μ.map Y).bind fun y => (κ y).map (y, ·) :=
  Law.ext' fun φ => h fun y x => φ (y, x)

theorem HasCondLaw.mem_support (h : HasCondLaw μ X Y κ) {ω : Ω} (hω : ω ∈ μ.support) : X ω ∈ (κ (Y ω)).support := by
  have : (Y ω, X ω) ∈ (μ.map fun ω => (Y ω, X ω)).support := Law.mem_support_map.2 ⟨ω, hω, rfl⟩
  simp only [h.joint_eq, Law.mem_support_bind, Law.mem_support_map, Prod.mk.injEq] at this
  obtain ⟨_, -, _, mem, rfl, rfl⟩ := this
  exact mem

/-- Conditioning on an independent sample as well changes nothing. -/
theorem HasCondLaw.prod (h : HasCondLaw μ X Y κ) (ν : Law γ) :
    HasCondLaw (μ.prod ν) (fun ω => X ω.1) (fun ω => (Y ω.1, ω.2)) fun y => κ y.1 := fun φ => by
  rw [Law.ex_prod', Law.ex_prod']
  exact Law.ex_congr _ fun c => h fun y => φ (y, c)

variable {d : ℕ} {M : Type} [Zero M]

/-- The entries `x_{≥i}` of a tuple. The others are blanked out. -/
def tailFrom (i : ℕ) (x : Fin d → M) : Fin d → M := fun j => if i ≤ j then x j else 0

theorem tailFrom_eq_iff {i : ℕ} {x y : Fin d → M} : tailFrom i x = tailFrom i y ↔ ∀ j : Fin d, i ≤ j → x j = y j := by
  simp only [funext_iff, tailFrom]
  grind

/-- Draw `u` from `μ`, and then `f_i` from `κ i (u, f_{>i})`, for `i` from last to first. -/
theorem exists_sequential (μ : Law Ω) (κ : Fin d → Ω × (Fin d → M) → Law M) :
    ∃ ν : Law (Ω × (Fin d → M)), ν.map Prod.fst = μ ∧
      ∀ i : Fin d, HasCondLaw ν (·.2 i) (fun ω => (ω.1, tailFrom (i + 1) ω.2)) (κ i) := by
  suffices ∀ m, ∃ ν : Law (Ω × (Fin d → M)), ν.map Prod.fst = μ ∧
      ∀ i : Fin d, d ≤ i + m → HasCondLaw ν (·.2 i) (fun ω => (ω.1, tailFrom (i + 1) ω.2)) (κ i) from
    (this d).imp fun ν h => ⟨h.1, fun i => h.2 i (by omega)⟩
  intro m
  induction m with
  | zero => exact ⟨μ.map (·, 0), rfl, fun i hi => absurd i.2 (by omega)⟩
  | succ m ih =>
    obtain ⟨ν, first, drawn⟩ := ih
    by_cases finished : d ≤ m
    · exact ⟨ν, first, fun i _ => drawn i (by omega)⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin d, j + m + 1 = d := ⟨⟨d - m - 1, by omega⟩, by simp only; omega⟩
    refine ⟨ν.bind fun ω => (κ j (ω.1, tailFrom (j + 1) ω.2)).map fun v => (ω.1, update ω.2 j v),
      Law.ext' fun φ => by simp [← first], fun i hi φ => ?_⟩
    have unchanged (x : Fin d → M) (v : M) : tailFrom (i + 1) (update x j v) = tailFrom (i + 1) x :=
      tailFrom_eq_iff.2 fun l hl => update_of_ne (by omega) _ _
    obtain rfl | ne := eq_or_ne i j
    · simp [unchanged]
    · simpa [unchanged, ne] using drawn i (by omega) φ

end PartitionRank
