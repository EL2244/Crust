import MappingClasses.Closed.Periodic.Branched.Counting
import MappingClasses.Closed.Realization.Main

/-!
# Nielsen's classification on a closed surface

This is Fact 7.2, for mapping classes in genus at least two. A conjugator matches the two circles, so it preserves the
invariants. Conversely, realize both classes by branched covers (`Closed/Realization`). If the invariants agree, then
the classes are conjugate once the vertices of the covers are removed (`Branched/Counting`), and we fill the vertices in
again. So we deduce this fact from Lemma 7.3, whereas the paper quotes it and deduces the lemma.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation Branched

variable {T T' : Triangulation} [T.IsClosed] [T'.IsClosed] {f f' ψ : Perm Cusp}

/-- Conjugate classes are both periodic or both not, and have the same invariants. -/
theorem ClosedConjugates.closedInvariants_eq (h : ClosedConjugates T T' ψ f f') (hf : IsLift T T f)
    (hf' : IsLift T' T' f') :
    (T.ClosedPeriodic f ↔ T'.ClosedPeriodic f') ∧ T.closedInvariants f = T'.closedInvariants f' := by
  have hψ := h.isLift
  -- Conjugation by `ψ` respects the fundamental group, the powers of the class, and the rotations.
  let θ : Perm T.Circle ≃* Perm T'.Circle := hψ.circle.permCongrHom
  have square (p x) : θ p (hψ.circle x) = hψ.circle (p x) := congrArg (hψ.circle ∘ p) (symm_apply_apply ..)
  have acts {φ} (hφ : IsLift T T φ) : θ (T.act φ) = T'.act (ψ * φ * ψ⁻¹) :=
    Equiv.ext (hψ.circle.surjective.forall.2 fun x => (square _ x).trans (hψ.circle_act hφ x))
  clear_value θ
  have pi (p) : θ p ∈ T'.pi ↔ p ∈ T.pi := by
    constructor <;> intro mem <;> obtain ⟨φ, hφ, -, eq⟩ := mem_mod_iff.1 (pi_le_mod mem)
    · rw [show p = T.act (ψ⁻¹ * φ * ψ⁻¹⁻¹) from θ.injective (by rw [acts (hψ.inv.conj hφ), ← eq]; simp [mul_assoc])]
      exact hψ.inv.act_conj_mem_pi hφ (eq ▸ mem)
    · exact eq ▸ acts hφ ▸ hψ.act_conj_mem_pi hφ (eq ▸ mem)
  have powers (j : ℕ) : θ (T.act f) ^ j * (T'.act f' ^ j)⁻¹ ∈ T'.pi := by
    have step := h.mem
    rw [act_mul (hψ.conj hf) hf'.inv, act_inv hf', ← acts hf] at step
    induction j with
    | zero => simp
    | succ j ih => simpa [pow_succ', mul_assoc] using mul_mem step (conj_mem_pi (act_mem_mod hf') ih)
  have coset (p) (j : ℕ) : θ p * (T'.act f' ^ j)⁻¹ ∈ T'.pi ↔ p * (T.act f ^ j)⁻¹ ∈ T.pi := by
    rw [← pi, ← T'.pi.mul_mem_cancel_right (powers j) (y := θ _)]
    simp [mul_assoc]
  have trivial (j : ℕ) : T'.act f' ^ j ∈ T'.pi ↔ T.act f ^ j ∈ T.pi := by simpa using coset 1 j
  have rotation (p n) : IsRotation (θ p) n ↔ IsRotation p n := by
    have order : orderOf (θ p) = orderOf p := θ.orderOf_eq p
    have next : (∀ x (k : ℕ), ¬ Ccw x ((θ p ^ k) x) (θ p x)) ↔ ∀ x (k : ℕ), ¬ Ccw x ((p ^ k) x) (p x) := by
      simp only [hψ.circle.surjective.forall, ← map_pow, square, hψ.preservesOrder_circle.ccw_iff]
    exact ⟨fun r => ⟨r.two_le, order ▸ r.orderOf_eq, next.1 r.next⟩,
      fun r => ⟨r.two_le, order ▸ r.orderOf_eq, next.2 r.next⟩⟩
  -- So it matches the centres.
  have centres (j) : T'.closedCentres f' j = T.closedCentres f j := by
    have rotations : T'.rotations f' j = θ '' T.rotations f j := Set.ext <| θ.surjective.forall.2 fun p => by
      simp only [θ.injective.mem_set_image]
      simp only [rotations, Set.mem_ofPred_eq, coset, rotation]
    have centre (p) : T'.centre (θ p) = θ '' T.centre p := Set.ext <| θ.surjective.forall.2 fun r => by
      rw [θ.injective.mem_set_image]
      exact θ.surjective.exists.trans (by simp only [pi, ← map_inv, ← map_mul, θ.injective.eq_iff]; rfl)
    rw [closedCentres, closedCentres, ← Set.ncard_image_of_injective (T.centre '' _) θ.injective.image_injective]
    simp only [rotations, Set.image_image, centre]
  simp only [ClosedPeriodic, closedInvariants, closedOrder, orderMod_congr trivial, trivial, funext centres,
    hψ.size_eq, and_self]

/-- A conjugator between two covers becomes one between the closed surfaces when the vertices are filled in. -/
theorem Branched.Cover.exists_closedConjugates (B : Cover T (T.act f)) (B' : Cover T' (T'.act f')) (hf : IsLift T T f)
    (hf' : IsLift T' T' f') (h : Conjugates B.S B'.S ψ B.g B'.g) : ∃ χ, ClosedConjugates T T' χ f f' := by
  -- Keep one vertex and its image as the punctures. Then `ψ` descends to a class `χ`.
  obtain ⟨m, based⟩ := B.exists_isBasedAt ⊤
  obtain ⟨m', based'⟩ := B'.exists_isBasedAt (ψ ⊤)
  obtain ⟨χ, hχ, square⟩ := based.keeps.exists_descent h.isLift based'.keeps T.exists_deck_apply
  have top : χ ⊤ = ⊤ := by
    have := square (around B.S ⊤)
    rw [based.around, deckEquiv_around, deckEquiv_around, based'.around] at this
    exact T'.loop_injective (Subtype.mk.inj this)
  have loops (γ x) : closeUp T' (m' (h.isLift.deckEquiv γ)) (hχ.circle x) = hχ.circle (closeUp T (m γ) x) :=
    square γ ▸ (hχ.circle_push top (m γ).2 x).symm
  -- The conjugate of `B.g` by `ψ` descends to that of `f` by `χ`, and also to a lift of `f'`.
  have descends : Descends ((closeUp T').comp m') (ψ * B.g * ψ⁻¹) (T'.act (χ * f * χ⁻¹)) := by
    refine ⟨h.isLift.conj B.isLift, h.isLift.deckEquiv.surjective.forall.2 fun γ =>
      eq_mul_inv_of_mul_eq (Equiv.ext (hχ.circle.surjective.forall.2 fun x => ?_))⟩
    have own := (based.descends ⟨B.g, self_mem_overgroup⟩).conj γ
    rw [show (h.isLift.conj B.isLift).deckEquiv (h.isLift.deckEquiv γ) = h.isLift.deckEquiv (B.isLift.deckEquiv γ) from
      Subtype.ext (by simp [mul_assoc])]
    simp only [MonoidHom.comp_apply, B.map_self] at own
    simp [loops, ← hχ.circle_act hf, own]
  let κ : B'.G := ⟨ψ * B.g * ψ⁻¹, (mem_overgroup B'.isLift).2 ⟨1, by simpa using h.mem⟩⟩
  refine ⟨χ, hχ, ?_⟩
  rw [act_mul (hχ.conj hf) hf'.inv, act_inv hf',
    descends.unique_closed (based'.descends κ) based'.keeps.surjective (act_mem_mod (hχ.conj hf)) (B'.mem_mod κ)]
  simpa using (Cover.map_mul_inv_pow_mem_iff (κ := κ) (j := 1)).2 (by simpa using h.mem)

/-- **Fact 7.2.** Periodic classes of closed surfaces are conjugate if and only if they have the same invariants. -/
theorem exists_closedConjugates_iff_of_periodic (hf : IsLift T T f) (hf' : IsLift T' T' f')
    (periodic : T.ClosedPeriodic f) :
    (∃ ψ, ClosedConjugates T T' ψ f f') ↔ T'.ClosedPeriodic f' ∧ T.closedInvariants f = T'.closedInvariants f' := by
  refine ⟨fun ⟨ψ, h⟩ => (h.closedInvariants_eq hf hf').imp_left (·.1 periodic), fun ⟨periodic', same⟩ => ?_⟩
  obtain ⟨B⟩ := periodic.nonempty_cover hf
  obtain ⟨B'⟩ := periodic'.nonempty_cover hf'
  obtain ⟨ψ, h⟩ := B.exists_conjugates B' same
  exact B.exists_closedConjugates B' hf hf' h

end MappingClasses
