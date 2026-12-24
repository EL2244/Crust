import SubgroupMembership.Background.ArtinGroups
import SubgroupMembership.Background.Drawings
import SubgroupMembership.Cycles.Maps

/-!
# The subgroup that iterates a map (Section 6.2)

The cycle of length `r + 5` has the vertices `a₀, a₁ = b₀, b₁, …, bᵣ, a₂, a₃, a₄`. The pentagon is the case `r = 0`.
The drawing has lines `0, …, m`, and the generators have the following jobs.

* `a₁` adds 1 on every line, and the `bₗ` copy it.
* `a₂` has its own speed on each line.
* `a₃` takes `N` on line 0 to `g N` on another line.
* `a₀` leads from each line to the next.
* `a₄` has a loop at the target, and the loop spreads to every number that leads there.

This file proves that it does spread. `Action.lean` proves that it spreads no further.
-/

namespace SubgroupMembership.Cycle

open SimpleGraph (cycleGraph)

variable {r : ℕ} {Ω : Type}

/-- The group of the cycle of length `r + 5`. -/
abbrev A (r : ℕ) : Type := ArtinGroup (cycleGraph (r + 5))

def a₀ : A r := .of ⟨0, by omega⟩
def b (l : Fin (r + 1)) : A r := .of ⟨l + 1, by omega⟩
def a₁ : A r := b 0
def a₂ : A r := .of ⟨r + 2, by omega⟩
def a₃ : A r := .of ⟨r + 3, by omega⟩
def a₄ : A r := .of ⟨r + 4, by omega⟩

theorem commute₀₁ : Commute (a₀ : A r) a₁ := ArtinGroup.commute (by simp [cycle_adj])
theorem commute_b (l : Fin r) : Commute (b l.castSucc) (b l.succ) := ArtinGroup.commute (by simp [cycle_adj])
theorem commute_b₂ : Commute (b (Fin.last r)) a₂ := ArtinGroup.commute (by simp [cycle_adj])
theorem commute₂₃ : Commute (a₂ : A r) a₃ := ArtinGroup.commute (by simp [cycle_adj])
theorem commute₃₄ : Commute (a₃ : A r) a₄ := ArtinGroup.commute (by simp [cycle_adj])
theorem commute₀₄ : Commute (a₀ : A r) a₄ := ArtinGroup.commute (by simp [cycle_adj])

/-- The word that leads from the base point to the point `N` of the line `j`. -/
def way (j : ℕ) (N : ℤ) : A r := a₀ ^ j * a₁ ^ N

/-- The word that walks to `N`, looks for a loop there and walks back. -/
def test (N : ℤ) : A r := a₁ ^ N * a₄ * (a₁ ^ N)⁻¹

variable (M : CollatzMap)

variable (r) in
/-- The elements (6.4), (6.5) and (6.6), and those that are added for longer cycles. -/
def generators : Set (A r) :=
  (fun j => way j 0 * a₂ * (way j (M.speed j))⁻¹) '' {j | j ≤ M.m} ∪
  (fun i : ℕ => way 0 i * a₃ * (way i (M.g i))⁻¹) '' {i | 1 ≤ i ∧ i ≤ M.m} ∪
  {test M.target} ∪
  ⋃ l : Fin r, (fun j => way j 0 * b l.succ * (way j 1)⁻¹) '' {j | j ≤ M.m}

variable (r) in
/-- The subgroup `H`. -/
def subgroup : Subgroup (A r) := .closure (generators r M)

theorem subgroup_fg : (subgroup r M).FG :=
  have lines : {j | j ≤ M.m}.Finite := Set.finite_le_nat _
  fg_closure <| (((lines.image _).union ((lines.subset fun _ h => h.2).image _)).union (Set.finite_singleton _)).union
    (Set.finite_iUnion fun _ => lines.image _)

variable {M} {ρ : RightAction (A r) Ω} {ω : Ω}

variable (ρ ω) in
/-- The point `N` of the line `j`, in an action with the base point `ω`. -/
def point (j : ℕ) (N : ℤ) : Ω := act ρ ω (way j N)

theorem test_mem_stabilizer {N : ℤ} : test N ∈ stabilizer ρ ω ↔ act ρ (point ρ ω 0 N) a₄ = point ρ ω 0 N := by
  simp [test, point, way, act_mul, act_inv_eq_iff]

variable (M ρ ω) in
/-- The action contains the finitely many arrows of the drawing. -/
structure Contains : Prop where
  speed : ∀ j ≤ M.m, act ρ (point ρ ω j 0) a₂ = point ρ ω j (M.speed j)
  step : ∀ i, 1 ≤ i ∧ i ≤ M.m → act ρ (point ρ ω 0 i) a₃ = point ρ ω i (M.g i)
  mark : act ρ (point ρ ω 0 M.target) a₄ = point ρ ω 0 M.target
  copy : ∀ (l : Fin r), ∀ j ≤ M.m, act ρ (point ρ ω j 0) (b l.succ) = point ρ ω j 1

/-- The generators of `H` say just that. -/
theorem subgroup_le_stabilizer : subgroup r M ≤ stabilizer ρ ω ↔ Contains M ρ ω := by
  simp only [subgroup, generators, Subgroup.closure_le, Set.union_subset_iff, Set.iUnion_subset_iff,
    Set.image_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, test_mem_stabilizer]
  simp only [Set.subset_def, Set.mem_preimage, SetLike.mem_coe, mem_stabilizer, act_mul, act_inv_eq_iff]
  exact ⟨fun ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩⟩

/-! ## What the relations add to the drawing -/

/-- An arrow slides along a line on which an element that commutes with its label adds 1. -/
theorem slide {line : ℤ → Ω} {x z : A r} {d : ℤ} (commute : Commute x z) (adds : ∀ N, act ρ (line N) x = line (N + 1))
    (arrow : act ρ (line 0) z = line d) (N : ℤ) : act ρ (line N) z = line (N + d) := by
  simpa [act_zpow adds, add_comm] using act_repeat commute.eq arrow N

namespace Contains

variable (h : Contains M ρ ω)
include h

/-- Every `bₗ` adds 1. -/
theorem act_b {j : ℕ} (hj : j ≤ M.m) (l : Fin (r + 1)) : ∀ N, act ρ (point ρ ω j N) (b l) = point ρ ω j (N + 1) := by
  induction l using Fin.induction with
  | zero => simp [point, way, a₁, zpow_add_one, act_mul]
  | succ l ih => exact slide (commute_b l) ih (h.copy l j hj)

/-- Equation (6.7): `a₂` moves along each line at the speed of that line. -/
theorem act_a₂ {j : ℕ} (hj : j ≤ M.m) : ∀ N, act ρ (point ρ ω j N) a₂ = point ρ ω j (N + M.speed j) :=
  slide commute_b₂ (h.act_b hj _) (h.speed j hj)

/-- The two ends of an `a₃`-arrow move at different speeds, so that its repeats perform one case of the map. -/
theorem act_a₃ {i : ℕ} (lower : 1 ≤ i) (upper : i ≤ M.m) (k : ℤ) :
    act ρ (point ρ ω 0 (i + M.m * k)) a₃ = point ρ ω i (M.g (i + M.m * k)) := by
  have := act_repeat commute₂₃.eq (h.step i ⟨lower, upper⟩) k
  rwa [act_zpow (h.act_a₂ M.m.zero_le), act_zpow (h.act_a₂ upper), ← M.affine i lower upper] at this

/-- Each step of the iteration is performed by an element that commutes with `a₄`. -/
theorem exists_step (N : ℤ) : ∃ x : A r, Commute x a₄ ∧ act ρ (point ρ ω 0 N) x = point ρ ω 0 (M.g N) := by
  obtain ⟨i, k, lower, upper, rfl⟩ := M.exists_case N
  refine ⟨a₃ * (a₀ ^ i)⁻¹, commute₃₄.mul_left (commute₀₄.pow_left i).inv_left, ?_⟩
  rw [act_mul, h.act_a₃ lower upper, point, way, ((commute₀₁.pow_left i).zpow_right _).eq]
  simp [point, way, act_mul]

/-- So the loop at the target slides back to every number that leads there. -/
theorem act_a₄ {N : ℤ} (leads : M.Leads N) : act ρ (point ρ ω 0 N) a₄ = point ρ ω 0 N := by
  obtain ⟨k, hk⟩ := leads
  induction k generalizing N with
  | zero => exact (show N = M.target from hk) ▸ h.mark
  | succ k ih =>
    obtain ⟨x, commute, step⟩ := h.exists_step N
    simpa [← step] using act_repeat commute.eq (ih (N := M.g N) hk) (-1)

end Contains

/-- **Membership.** -/
theorem test_mem {N : ℤ} (leads : M.Leads N) : test N ∈ subgroup r M := by
  obtain ⟨Ω, ρ, ω, eq⟩ := exists_stabilizer_eq (subgroup r M)
  exact eq ▸ test_mem_stabilizer.2 ((subgroup_le_stabilizer.1 eq.ge).act_a₄ leads)

end SubgroupMembership.Cycle
