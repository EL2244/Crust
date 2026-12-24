import AnyHardCode.Advice.Derivation.Claims.Products

/-! # The commutator of two claims

Let one symmetry lie in `a U` and another in `b U'`. If their unknown factors commute with everything else modulo a group `W`,
then these cancel in the commutator, which lies in `⁅a, b⁆ W`. So the conclusion can have a smaller group than both premises. -/

noncomputable section
namespace AnyHardCode.Advice.Claim
open Complexity Equiv PermGroups
open scoped Pointwise commutatorElement

section
variable {G : Type} [Group G] {W : Subgroup G} {v g k : G}

/-- The elements that normalize `W` and commute with `v` modulo `W`. -/
def commuting (W : Subgroup G) (v : G) : Subgroup G where
  carrier := {g | g ∈ Subgroup.normalizer (W : Set G) ∧ ⁅v, g⁆ ∈ W}
  one_mem' := by simp
  mul_mem' hg hh := ⟨mul_mem hg.1 hh.1, by simpa [commutatorElement_def, mul_assoc] using W.mul_mem hg.2 ((hg.1 _).1 hh.2)⟩
  inv_mem' hg := ⟨inv_mem hg.1, (hg.1 _).2 (by simpa [commutatorElement_def, mul_assoc] using W.inv_mem hg.2)⟩

theorem mem_commuting (normal : g ∈ Subgroup.normalizer (W : Set G)) (commutes : ⁅g, v⁆ ∈ W) : g ∈ commuting W v :=
  ⟨normal, commutatorElement_inv g v ▸ W.inv_mem commutes⟩

/-- Conjugation by `v` preserves the coset of such an element. -/
theorem conj_mem (normal : v ∈ Subgroup.normalizer (W : Set G)) (commutes : g ∈ commuting W v) (mem : k * g⁻¹ ∈ W) :
    v * k * v⁻¹ * g⁻¹ ∈ W := by
  simpa [commutatorElement_def, mul_assoc] using W.mul_mem ((normal _).1 mem) commutes.2

/-- Modulo `W`, which all of them normalize, the groups `U` and `U'` commute with each other, with `a` and with `b`. -/
structure CommuteModulo (a b : G) (U U' W : Subgroup G) : Prop where
  normal : ∀ g, g ∈ U ∨ g ∈ U' ∨ g = a ∨ g = b → g ∈ Subgroup.normalizer (W : Set G)
  groups : ⁅U, U'⁆ ≤ W
  labels : ∀ g, g ∈ U ∨ g ∈ U' → ⁅a, g⁆ ∈ W ∧ ⁅b, g⁆ ∈ W

variable {a b g' : G} {U U' : Subgroup G} (h : CommuteModulo a b U U' W)
include h

theorem CommuteModulo.mem (hv : v ∈ U ∨ v ∈ U') : a ∈ commuting W v ∧ b ∈ commuting W v :=
  ⟨mem_commuting (h.normal a (by simp)) (h.labels v hv).1, mem_commuting (h.normal b (by simp)) (h.labels v hv).2⟩

/-- The first group does not disturb the second coset. -/
theorem CommuteModulo.first (hv : v ∈ U) (hg : g * b ∈ U') (mem : k * g⁻¹ ∈ W) : v * k * v⁻¹ * g⁻¹ ∈ W :=
  conj_mem (h.normal v (.inl hv)) ((mul_mem_cancel_right (h.mem (.inl hv)).2).1
    ⟨h.normal _ (.inr (.inl hg)), h.groups (Subgroup.commutator_mem_commutator hv hg)⟩) mem

/-- The second group does not disturb the commutator. -/
theorem CommuteModulo.second (hv : v ∈ U') (mem : k * ⁅a, b⁻¹⁆⁻¹ ∈ W) : v * k * v⁻¹ * ⁅a, b⁻¹⁆⁻¹ ∈ W := by
  obtain ⟨ha, hb⟩ := h.mem (.inr hv)
  exact conj_mem (h.normal v (.inr (.inl hv))) (by simp [commutatorElement_def, mul_mem_cancel_right, ha, hb]) mem

/-- So the commutator does not depend on the members of the two cosets. -/
theorem CommuteModulo.known (hg' : g' * a ∈ U) (hg : g * b ∈ U') (mem : k * g⁻¹ ∈ W) :
    g'⁻¹ * k * g' * g⁻¹ * ⁅a, b⁻¹⁆⁻¹ ∈ W := by
  have conjugated := (h.normal a (by simp) _).1 (h.first (U.inv_mem hg') hg mem)
  simpa [commutatorElement_def, mul_assoc] using
    W.mul_mem (W.mul_mem conjugated (h.labels _ (.inr hg)).1) (h.second hg (k := ⁅a, b⁻¹⁆) (by simp [-commutatorElement_inv]))

/-- Nor does its conjugate by the second member. -/
theorem CommuteModulo.conjugate (hg : g * b ∈ U') (mem : k * ⁅a, b⁻¹⁆⁻¹ ∈ W) : g⁻¹ * k * g * ⁅a, b⁆ ∈ W := by
  simpa [commutatorElement_def, mul_assoc] using (h.normal b (by simp) _).1 (h.second (U'.inv_mem hg) mem)

end

@[ptime] theorem ptime_bracket {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
    {g h : ∀ a, Perm (V a)} (hg : PTime e g) (hh : PTime e h) : PTime e fun a => ⁅g a, h a⁆ :=
  ((hg.permMul hh).permMul hg.permInv).permMul hh.permInv

variable {V X : Type} [Fintype V] [DecidableEq V] [Coded V] [MulAction (Perm V) X] [Finite X] [Coded X]

theorem mem_inverses_smul {a g : Perm V} {U : Subgroup (Perm V)} : g ∈ inverses (a • (U : Set (Perm V))) ↔ g * a ∈ U := by
  rw [mem_inverses (by simp), ((isCoset_coe U).smul a).hull_eq, mem_smul_iff, ← mul_inv_rev]
  exact U.inv_mem_iff

/-- **The commutator rule.** -/
@[efficient] def commutator (x : X) (a b : Perm V) (U U' W : Subgroup (Perm V))
    (normal : ∀ g, g ∈ U ∨ g ∈ U' ∨ g = a ∨ g = b → g ∈ Subgroup.normalizer (W : Set (Perm V))) (commute : ⁅U, U'⁆ ≤ W)
    (labels : ∀ g, g ∈ U ∨ g ∈ U' → ⁅a, g⁆ ∈ W ∧ ⁅b, g⁆ ∈ W) :
    claim x (a • (U : Set (Perm V))) ⋏ claim x (b • (U' : Set (Perm V))) ⊢ claim x (⁅a, b⁆ • (W : Set (Perm V))) :=
  have h : CommuteModulo a b U U' W := ⟨normal, commute, labels⟩
  .cast (Coset.commutator (inverses (b • (U' : Set (Perm V)))) (inverses (a • (U : Set (Perm V)))) ⟨W, ⁅a, b⁻¹⁆⟩
      (inverses (⁅a, b⁆ • (W : Set (Perm V)))) x (fun _ hv _ => h.second (by simpa [inverses] using hv))
      (fun _ hv _ hg _ => h.first (by simpa [inverses] using hv) (mem_inverses_smul.1 hg))
      (fun _ hg' _ hg _ => h.known (mem_inverses_smul.1 hg') (mem_inverses_smul.1 hg))
      fun _ hg _ mem => mem_inverses_smul.2 (h.conjugate (mem_inverses_smul.1 hg) mem))
    (by simp [line_inverses]) (by simp [line_inverses])

end AnyHardCode.Advice.Claim
