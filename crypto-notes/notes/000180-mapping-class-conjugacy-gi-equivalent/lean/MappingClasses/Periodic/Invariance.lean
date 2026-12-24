import MappingClasses.Periodic.Order
import MappingClasses.Cover.Turns
import MappingClasses.Circle.Rotation
import MappingClasses.Groups.DehnNielsenBaer

/-!
# Conjugate classes have the same invariants

The rotation types, the order and the numbers of centres are defined on the circle at infinity, so a conjugator carries
them along. This is the remark after Definition 7.1.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T T' : Triangulation} {g g' ψ : Perm Cusp} {x : Cusp} {j j' : ℕ} {θ θ' : ℚ}

open Triangulation

/-- A puncture has only one rotation type, since two lifts that fix a cusp differ by whole turns. -/
theorem Triangulation.HasRotationType.unique (h : T.HasRotationType g x j θ) (h' : T.HasRotationType g x j' θ')
    (hg : IsLift T T g) : (j, θ) = (j', θ') := by
  obtain rfl : j = j' := h.isLeast.unique h'.isLeast
  obtain ⟨δ, mem, turns⟩ := h.turns
  obtain ⟨δ', mem', turns'⟩ := h'.turns
  obtain ⟨k, eq⟩ := exists_eq_zpow_loop (p := x) (mul_mem mem' (inv_mem mem)) <| by
    conv_lhs => rw [← turns.apply_eq]
    simpa using turns'.apply_eq
  have shifted := turns.loop_mul ((hg.pow j).deck_mul mem) k
  rw [← eq, mul_assoc, inv_mul_cancel_left] at shifted
  obtain rfl := shifted.unique turns'
  have below : k < 1 := by exact_mod_cast (by linarith [h.nonneg, h'.lt_one] : (k : ℚ) < 1)
  have above : -1 < k := by exact_mod_cast (by linarith [h'.nonneg, h.lt_one] : -1 < (k : ℚ))
  simp [show k = 0 by omega]

theorem Triangulation.HasRotationType.rotationType_eq (h : T.HasRotationType g x j θ) (hg : IsLift T T g) :
    T.rotationType g x = (j, θ) :=
  (Classical.epsilon_spec (p := fun t : ℕ × ℚ => T.HasRotationType g x t.1 t.2) ⟨(j, θ), h⟩).unique h hg

/-- A conjugator takes the lifts of a power of one class to the lifts of that power of the other. -/
theorem Conjugates.conj_mul_inv_pow_mem (h : Conjugates T T' ψ g g') (hg : IsLift T T g) {φ : Perm Cusp}
    (mem : φ * (g ^ j)⁻¹ ∈ T.deck) : ψ * φ * ψ⁻¹ * (g' ^ j)⁻¹ ∈ T'.deck :=
  ((h.pow hg j).congr mem (by simp)).mem

theorem Conjugates.hasRotationType (h : Conjugates T T' ψ g g') (hg : IsLift T T g) (type : T.HasRotationType g x j θ) :
    T'.HasRotationType g' (ψ x) j θ := by
  obtain ⟨δ, mem, turns⟩ := type.turns
  refine ⟨?_, type.nonneg, type.lt_one, _, h.conj_mul_inv_pow_mem hg (φ := δ * g ^ j) (j := j) (by simpa), ?_⟩
  · simpa only [← (h.pow hg _).puncture_apply, h.isLift.puncture_eq_iff] using type.isLeast
  · simpa using turns.conj h.isLift

/-- A conjugator preserves the rotation types of the punctures. -/
theorem Conjugates.rotationType_eq (h : Conjugates T T' ψ g g') (hg : IsLift T T g) (x : Cusp) :
    T'.rotationType g' (ψ x) = T.rotationType g x :=
  congrArg Classical.epsilon <| funext fun _ => propext
    ⟨fun type => by simpa using h.symm.hasRotationType (h.isLift_right hg) type, h.hasRotationType hg⟩

theorem Conjugates.order_eq (h : Conjugates T T' ψ g g') (hg : IsLift T T g) : T'.order g' = T.order g :=
  orderMod_congr fun _ => by rw [h.pow_mem_iff hg]

/-- The conjugates of `φ` by deck transformations. If `φ` is a rotation, they stand for its centre on the surface. -/
def Triangulation.conjClass (T : Triangulation) (φ : Perm Cusp) : Set (Perm Cusp) :=
  {φ' | ∃ δ ∈ T.deck, δ * φ * δ⁻¹ = φ'}

/-- The lifts of `g ^ j` that turn by the least angle that their order allows. -/
def Triangulation.rotationLifts (T : Triangulation) (g : Perm Cusp) (j : ℕ) : Set (Perm Cusp) :=
  {φ | φ * (g ^ j)⁻¹ ∈ T.deck ∧ ∃ n, IsRotation φ n}

theorem Triangulation.centres_eq_ncard : T.centres g j = (T.conjClass '' T.rotationLifts g j).ncard :=
  congrArg Set.ncard <| Set.ext fun _ =>
    ⟨fun ⟨φ, n, mem, r, eq⟩ => ⟨φ, ⟨mem, n, r⟩, eq.symm⟩, fun ⟨φ, ⟨mem, n, r⟩, eq⟩ => ⟨φ, n, mem, r, eq.symm⟩⟩

/-- A trivial power has no centres. -/
theorem Triangulation.centres_eq_zero (mem : g ^ j ∈ T.deck) : T.centres g j = 0 := by
  refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem ?_)).trans (Set.ncard_empty _)
  rintro _ ⟨ψ, k, hψ, r, -⟩
  exact r.ne_one (eq_one_of_pow_eq_one (by simpa using mul_mem hψ mem) (Nat.zero_lt_of_lt r.two_le) r.pow_eq_one)

theorem Triangulation.conjClass_eq_iff {φ : Perm Cusp} :
    T.conjClass φ = T.conjClass ψ ↔ ∃ δ ∈ T.deck, δ * φ * δ⁻¹ = ψ := by
  refine ⟨fun eq => eq.ge ⟨1, one_mem _, by simp⟩, ?_⟩
  rintro ⟨δ, mem, rfl⟩
  refine Set.ext fun _ => ⟨?_, ?_⟩ <;> rintro ⟨γ, mem', rfl⟩
  exacts [⟨γ * δ⁻¹, mul_mem mem' (inv_mem mem), by simp [mul_assoc]⟩, ⟨γ * δ, mul_mem mem' mem, by simp [mul_assoc]⟩]

theorem IsLift.image_conjClass (h : IsLift T T' ψ) (φ : Perm Cusp) :
    (ψ * · * ψ⁻¹) '' T.conjClass φ = T'.conjClass (ψ * φ * ψ⁻¹) := by
  refine Set.ext fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨δ, mem, rfl⟩, rfl⟩
    exact ⟨_, h.conj_mem mem, by simp [mul_assoc]⟩
  · rintro ⟨δ, mem, rfl⟩
    exact ⟨_, ⟨_, h.inv_conj_mem mem, rfl⟩, by simp [mul_assoc]⟩

theorem Conjugates.conj_mem_rotationLifts (h : Conjugates T T' ψ g g') (hg : IsLift T T g) {φ : Perm Cusp}
    (mem : φ ∈ T.rotationLifts g j) : ψ * φ * ψ⁻¹ ∈ T'.rotationLifts g' j :=
  ⟨h.conj_mul_inv_pow_mem hg mem.1, mem.2.imp fun _ r => r.conj h.isLift.preservesOrder⟩

theorem Conjugates.centres_eq (h : Conjugates T T' ψ g g') (hg : IsLift T T g) : T'.centres g' = T.centres g := by
  funext j
  have image : T'.rotationLifts g' j = (ψ * · * ψ⁻¹) '' T.rotationLifts g j := Set.ext fun φ =>
    ⟨fun mem => ⟨_, h.symm.conj_mem_rotationLifts (h.isLift_right hg) mem, by simp [mul_assoc]⟩,
      fun ⟨_, mem, eq⟩ => eq ▸ h.conj_mem_rotationLifts hg mem⟩
  rw [centres_eq_ncard, centres_eq_ncard,
    ← Set.ncard_image_of_injective (T.conjClass '' _) (conj_injective (x := ψ)).image_injective, image]
  simp only [Set.image_image, h.isLift.image_conjClass]

/-- Conjugate classes have the same invariants. -/
theorem Conjugates.invariants_eq (h : Conjugates T T' ψ g g') (hg : IsLift T T g) :
    T'.invariants g' = T.invariants g := by
  simp only [invariants, h.isLift.size_eq, h.order_eq hg, h.centres_eq hg]

end MappingClasses
