import MappingClasses.Cover.Loops

/-!
# Lifts of mapping classes

Lifts can be composed and inverted, and they take peripheral loops to peripheral loops. Two lifts of one class differ by
a deck transformation, and conjugacy of classes does not depend on the choice. The Alexander method (Section 6.2) holds
because a lift that takes edges to edges is a symmetry of the tessellation.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T T' T'' : Triangulation} {φ ψ f f' f'' γ δ : Perm Cusp} {a b c d x y z : Cusp}

open Triangulation

namespace IsLift

theorem preservesOrder (h : IsLift T T' φ) : PreservesOrder φ := fun _ _ _ => h.ccw
theorem ccw_iff (h : IsLift T T' φ) : Ccw (φ x) (φ y) (φ z) ↔ Ccw x y z := h.preservesOrder.ccw_iff

theorem linked_iff (h : IsLift T T' φ) : Linked (φ a) (φ b) (φ c) (φ d) ↔ Linked a b c d :=
  h.preservesOrder.linked_iff

theorem conj_mem (h : IsLift T T' φ) (hγ : γ ∈ T.deck) : φ * γ * φ⁻¹ ∈ T'.deck := (h.conj_mem_iff γ).2 hγ

theorem of_mem (h : γ ∈ T.deck) : IsLift T T γ :=
  ⟨(preservesOrder_of_mem h ·), fun _ => by
    rw [Subgroup.mul_mem_cancel_right _ (inv_mem h), Subgroup.mul_mem_cancel_left _ h]⟩

theorem one (T : Triangulation) : IsLift T T 1 := of_mem (one_mem _)

theorem mul (hψ : IsLift T' T'' ψ) (hφ : IsLift T T' φ) : IsLift T T'' (ψ * φ) :=
  ⟨fun k => hψ.ccw (hφ.ccw k), fun γ => by rw [← hφ.conj_mem_iff, ← hψ.conj_mem_iff]; simp [mul_assoc]⟩

theorem inv (h : IsLift T T' φ) : IsLift T' T φ⁻¹ :=
  ⟨(h.preservesOrder.inv ·), fun γ => by rw [← h.conj_mem_iff]; simp [mul_assoc]⟩

theorem inv_conj_mem (h : IsLift T T' φ) (hγ : γ ∈ T'.deck) : φ⁻¹ * γ * φ ∈ T.deck := by simpa using h.inv.conj_mem hγ

theorem pow (h : IsLift T T f) (n : ℕ) : IsLift T T (f ^ n) :=
  n.rec (pow_zero f ▸ one T) fun n ih => pow_succ f n ▸ ih.mul h

theorem zpow (h : IsLift T T f) (n : ℤ) : IsLift T T (f ^ n) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using h.pow n
  · simpa using (h.pow n).inv

theorem conj (hφ : IsLift T T' φ) (h : IsLift T T f) : IsLift T' T' (φ * f * φ⁻¹) := (hφ.mul h).mul hφ.inv
theorem deck_mul (h : IsLift T T' φ) (hγ : γ ∈ T'.deck) : IsLift T T' (γ * φ) := (of_mem hγ).mul h
theorem mul_deck (h : IsLift T T' φ) (hγ : γ ∈ T.deck) : IsLift T T' (φ * γ) := h.mul (of_mem hγ)
theorem mem_lifts (h : IsLift T T' φ) : φ ∈ lifts := Subgroup.subset_closure ⟨T, T', h⟩

theorem loop_apply (h : IsLift T T' φ) (p : Cusp) : T'.loop (φ p) = φ * T.loop p * φ⁻¹ :=
  ((T.isLoop_loop p).conj h).loop_eq

theorem puncture_eq_iff (h : IsLift T T' φ) : T'.puncture (φ x) = T'.puncture (φ y) ↔ T.puncture x = T.puncture y := by
  simp only [Triangulation.puncture_eq_iff]
  exact ⟨fun ⟨_, mem, eq⟩ => ⟨_, h.inv_conj_mem mem, by simp [eq]⟩,
    fun ⟨_, mem, eq⟩ => ⟨_, h.conj_mem mem, by simp [eq]⟩⟩

/-- Lifts of the same class have powers that are lifts of the same class. -/
theorem pow_mul_inv_mem (h : IsLift T T f) (same : f' * f⁻¹ ∈ T.deck) (n : ℕ) : f' ^ n * (f ^ n)⁻¹ ∈ T.deck := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ, mul_assoc] using mul_mem ih ((h.pow n).conj_mem same)

theorem zpow_mul_inv_mem (h : IsLift T T f) (same : f' * f⁻¹ ∈ T.deck) (n : ℤ) : f' ^ n * (f ^ n)⁻¹ ∈ T.deck := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using h.pow_mul_inv_mem same n
  · simpa [mul_assoc] using (h.pow n).inv_conj_mem (inv_mem (h.pow_mul_inv_mem same n))

/-- A small power of a class has a lift that fixes a given cusp. -/
theorem exists_pow_fixes (h : IsLift T T f) (p : Cusp) : ∃ n, 0 < n ∧ n ≤ T.size ∧ ∃ δ ∈ T.deck, δ ((f ^ n) p) = p := by
  obtain ⟨i, n, pos, le, eq⟩ := exists_repetition fun i => ⟨_, T.puncture_lt ((f ^ i) p)⟩
  rw [Fin.mk.injEq, add_comm, pow_add, Perm.mul_apply, (h.pow i).puncture_eq_iff] at eq
  exact ⟨n, pos, le, Triangulation.puncture_eq_iff.1 eq⟩

/-- A lift that takes one lift of each edge to an edge is a symmetry of the tessellation. -/
theorem mem_modular (h : IsLift T T' φ) (edges : ∀ e, ∃ x y, T.Over x y e ∧ Farey (φ x) (φ y)) : φ ∈ modular := by
  refine MappingClasses.mem_modular h.preservesOrder fun u v uv => ?_
  obtain ⟨x, y, lies, e⟩ := edges (T.under u v)
  obtain ⟨γ, mem, rfl, rfl⟩ := lies.exists_deck (T.over_under uv)
  simpa using e.map (deck_le_modular (h.conj_mem mem))

/-- **The Alexander method.** A class that fixes every oriented edge is trivial. -/
theorem mem_deck_of_forall_over (h : IsLift T T f) (fixed : ∀ e, ∃ x y, T.Over x y e ∧ T.Over (f x) (f y) e) :
    f ∈ T.deck :=
  let ⟨_, _, lies, lies'⟩ := fixed ⟨0, T.size_pos⟩
  mem_deck_of_over (h.mem_modular fun e => let ⟨x, y, k, k'⟩ := fixed e; ⟨x, y, k, k'.farey⟩) lies lies'

end IsLift

/-- A permutation of the cusps is determined by how it conjugates the deck group. -/
theorem Triangulation.eq_of_conj_eq (T : Triangulation) (h : ∀ γ ∈ T.deck, φ * γ * φ⁻¹ = ψ * γ * ψ⁻¹) : φ = ψ := by
  refine Equiv.ext fun p => ?_
  have fixed : ψ⁻¹ (φ p) = T.loop p (ψ⁻¹ (φ p)) := by simpa using congrArg (fun γ => ψ⁻¹ (γ (φ p))) (h _ (T.loop_mem p))
  simpa using congrArg ψ (not_not.1 fun ne => (T.ccw_loop ne).ne₂₃ fixed)

theorem Triangulation.deck_le_lifts : T.deck ≤ lifts := fun _ h => (IsLift.of_mem h).mem_lifts

namespace Conjugates

theorem of_isLift (h : IsLift T T' ψ) (f : Perm Cusp) : Conjugates T T' ψ f (ψ * f * ψ⁻¹) :=
  ⟨h, mul_inv_cancel (ψ * f * ψ⁻¹) ▸ one_mem _⟩

theorem refl (T : Triangulation) (f : Perm Cusp) : Conjugates T T 1 f f := by simpa using of_isLift (.one T) f

theorem symm (h : Conjugates T T' ψ f f') : Conjugates T' T ψ⁻¹ f' f :=
  ⟨h.isLift.inv, by simpa [mul_assoc] using h.isLift.inv_conj_mem (inv_mem h.mem)⟩

theorem trans (h : Conjugates T T' φ f f') (h' : Conjugates T' T'' ψ f' f'') : Conjugates T T'' (ψ * φ) f f'' :=
  ⟨h'.isLift.mul h.isLift, by simpa [mul_assoc] using mul_mem (h'.isLift.conj_mem h.mem) h'.mem⟩

theorem isLift_right (h : Conjugates T T' ψ f f') (hf : IsLift T T f) : IsLift T' T' f' := by
  simpa [mul_assoc] using (h.isLift.conj hf).deck_mul (inv_mem h.mem)

theorem zpow (h : Conjugates T T' ψ f f') (hf : IsLift T T f) (n : ℤ) : Conjugates T T' ψ (f ^ n) (f' ^ n) :=
  ⟨h.isLift, by simpa only [conj_zpow] using (h.isLift_right hf).zpow_mul_inv_mem h.mem n⟩

theorem pow (h : Conjugates T T' ψ f f') (hf : IsLift T T f) (n : ℕ) : Conjugates T T' ψ (f ^ n) (f' ^ n) := by
  simpa using h.zpow hf n

theorem mul_zpow (h : Conjugates T T' ψ f f') (hf : IsLift T T f) (t : ℤ) : Conjugates T T' (ψ * f ^ t) f f' :=
  trans ⟨hf.zpow t, by simp [((Commute.refl f).zpow_left t).eq]⟩ h

/-- The lift that represents the conjugator does not matter. -/
theorem deck_mul (h : Conjugates T T' ψ f f') (hf : IsLift T T f) (hδ : δ ∈ T'.deck) : Conjugates T T' (δ * ψ) f f' :=
  h.trans ⟨.of_mem hδ, by simpa only [mul_assoc] using mul_mem hδ ((h.isLift_right hf).conj_mem (inv_mem hδ))⟩

/-- Nor do the lifts that represent the two classes. -/
theorem congr {g g' : Perm Cusp} (h : Conjugates T T' ψ f f') (same : g * f⁻¹ ∈ T.deck) (same' : g' * f'⁻¹ ∈ T'.deck) :
    Conjugates T T' ψ g g' :=
  ⟨h.isLift, by simpa [mul_assoc] using mul_mem (mul_mem (h.isLift.conj_mem same) h.mem) (inv_mem same')⟩

theorem puncture_apply (h : Conjugates T T' ψ f f') (x : Cusp) : T'.puncture (ψ (f x)) = T'.puncture (f' (ψ x)) := by
  simpa using puncture_deck_apply h.mem (f' (ψ x))

theorem pow_mem_iff (h : Conjugates T T' ψ f f') (hf : IsLift T T f) (n : ℕ) : f' ^ n ∈ T'.deck ↔ f ^ n ∈ T.deck := by
  rw [← Subgroup.mul_mem_cancel_left _ (h.pow hf n).mem, inv_mul_cancel_right, h.isLift.conj_mem_iff]

theorem isPeriodic_iff (h : Conjugates T T' ψ f f') (hf : IsLift T T f) : T'.IsPeriodic f' ↔ T.IsPeriodic f := by
  simp only [Triangulation.IsPeriodic, h.pow_mem_iff hf]

end Conjugates

end MappingClasses
