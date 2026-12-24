import MappingClasses.Gluing.Screws
import MappingClasses.Gluing.Orbits

/-!
# The criterion for conjugacy

This is Lemma 7.7 for any fundamental group with an atlas. Given a matching of the ends, we carry conjugators around the
orbits of the pieces, and lift them at each end. They then conjugate the seams of the two classes up to some turns. As
the screw numbers agree, the turns sum to zero along each orbit of curves, so that a better choice of the lifts removes
them. Any class that is glued from these lifts is a conjugator.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- The class of a product depends only on the classes of the factors. -/
private theorem mul_congr {Y Y' : Triangulation} {u u' v v' : Perm Cusp} (hu : IsLift Y Y' u)
    (left : u' * u⁻¹ ∈ Y'.deck) (right : v' * v⁻¹ ∈ Y.deck) : u' * v' * (u * v)⁻¹ ∈ Y'.deck := by
  simpa [mul_assoc] using mul_mem left (hu.conj_mem right)

namespace Dissection.Describes

variable {D D' : Dissection} {π π' : Type} [Group π] [Group π'] {A : D.Charts π} {A' : D'.Charts π'} {F : π ≃* π}
  {F' : π' ≃* π'}

theorem restricts_iterate (h : D.Describes A F) (i : Fin D.count) :
    ∀ n, ∃ c, A.Restricts A F^[n] i ((D.next ^ n) i) (D.iterate i n).1 c
  | 0 => ⟨1, .id A i⟩
  | n + 1 => by
    obtain ⟨c, r⟩ := h.restricts_iterate i n
    obtain ⟨d, r'⟩ := h.restricts ((D.next ^ n) i)
    rw [Function.iterate_succ', pow_succ']
    exact ⟨_, .comp (Ψ := F.toMonoidHom) r' r⟩

/-- **Lemma 7.7, necessity.** A conjugator that takes pieces to pieces matches the ends. -/
theorem matches_of_conj (h : D.Describes A F) (h' : D'.Describes A' F') {Ψ : π ≃* π'} {z : π'}
    (conj : ∀ a, Ψ (F a) = z * F' (Ψ a) * z⁻¹) (forth : ∀ i, ∃ j u c, A.Restricts A' Ψ i j u c)
    (back : ∀ j, ∃ i u c, A'.Restricts A Ψ.symm j i u c) : D.Matches D' := by
  obtain ⟨η, side⟩ := Atlas.exists_equiv_ends forth back
  have opp := Atlas.map_opp_of_isConj Ψ side
  have act (x) : η (D.act x) = D'.act (η x) := A'.eq_of_isConj <|
    (((side _).trans (Ψ.toMonoidHom.map_isConj (h.isConj_side x))).trans (isConj_iff.2 ⟨z, (conj _).symm⟩).symm).trans
      ((h'.isConj_side _).trans (F'.toMonoidHom.map_isConj (side x))).symm
  obtain ⟨P, seams⟩ := Atlas.exists_hasSeams (Φ := Ψ.toMonoidHom) forth side opp η.injective
  refine ⟨η, act, opp, h.screw_eq h' (Ψ := Ψ.toMonoidHom) conj seams act, fun i => ?_⟩
  have induces {i j u c} (r : A.Restricts A' Ψ i j u c) : InducesOnEnds D D' η i j u := by
    refine ⟨r.isLift, ?_⟩
    rintro x rfl
    obtain ⟨rfl, near⟩ := r.map_end (side x)
    exact ⟨rfl, (Triangulation.puncture_eq_iff.2 near).symm⟩
  obtain ⟨j, u, c, r⟩ := forth i
  refine ⟨j, u, ⟨r.isLift, ?_⟩, (induces r).ends⟩
  -- The restriction of `Ψ ∘ F ^ n` to the piece `i` can be found on either surface.
  have after (n : ℕ) : ∃ c, A.Restricts A' (Ψ ∘ F^[n]) i ((D'.next ^ n) j) ((D'.iterate j n).1 * u) c := by
    induction n with
    | zero => exact ⟨c, r⟩
    | succ n ih =>
      obtain ⟨c, r⟩ := ih
      obtain ⟨d, r'⟩ := h'.restricts ((D'.next ^ n) j)
      rw [Function.iterate_succ', pow_succ']
      exact ⟨_, (r'.comp (Ψ := F'.toMonoidHom) r).inner fun a => conj _⟩
  have period : D'.period j = D.period i := (induces r).period_eq h.valid h'.valid act
  obtain ⟨_, r₁⟩ := after (D.period i)
  obtain ⟨_, r₂⟩ := h.restricts_iterate i (D.period i)
  rw [D.next_pow_period] at r₂
  rw [show (D'.next ^ D.period i) j = j from period ▸ D'.next_pow_period j] at r₁
  simpa [firstReturn, period, mul_assoc] using (r₁.unique (r.comp (Ψ := Ψ.toMonoidHom) r₂)).2.1

/-- **Lemma 7.7, sufficiency.** If the ends can be matched, then classes between the pieces can be chosen, and lifted at
the ends, so that gluing them gives a conjugator. -/
theorem exists_isGluing (h : D.Describes A F) (h' : D'.Describes A' F') {η : Fin D.ends ≃ Fin D'.ends}
    (matching : D.IsMatching D' η) : ∃ σ ψ P, A.IsGluing A' σ ψ η P ∧
      ∀ Ψ : π →* π', A.HasSeams A' Ψ η P → ∃ z, ∀ a, Ψ (F a) = z * F' (Ψ a) * z⁻¹ := by
  classical
  obtain ⟨G, seams⟩ := h.exists_hasSeams
  obtain ⟨G', seams'⟩ := h'.exists_hasSeams
  -- Conjugate the restrictions, and lift the conjugators at the ends in any way.
  obtain ⟨σ, ψ, hψ⟩ := matching.exists_conjugators h.valid h'.valid
  have ends (x) := (hψ (D.pieceOf x)).1.ends x rfl
  obtain ⟨P, glue⟩ := Atlas.exists_isGluing A A' (fun i => (hψ i).1.isLift) matching.opp (fun x => (ends x).1)
    fun x => by rw [← (ends x).2, puncture, (ends x).1]
  -- These lifts conjugate the seams up to `n x` turns at the end `x`.
  have (x : Fin D.ends) : ∃ n : ℤ, P (D.act x) * G x = A'.loop (D'.act (η x)) ^ n * (G' (η x) * P x) := by
    have piece : σ (D.next (D.pieceOf x)) = D'.next (σ (D.pieceOf x)) := by
      rw [← h.pieceOf_act, ← glue.map_piece, matching.act, h'.pieceOf_act, glue.map_piece]
    have left := mul_congr (glue.isLift _) (h.pieceOf_act x ▸ glue.mem (D.act x))
      (seams.mem (h.restricts _).choose_spec)
    have right := mul_congr (h'.valid.isLift _) (glue.map_piece x ▸ seams'.mem (h'.restricts _).choose_spec)
      (glue.mem x)
    have same := mul_mem (mul_mem left (hψ _).2) (piece ▸ inv_mem right)
    rw [piece, ← glue.map_piece, ← h'.pieceOf_act] at same
    obtain ⟨n, hn⟩ := Triangulation.exists_eq_zpow_loop (p := D'.cusp (D'.act (η x)))
      (γ := P (D.act x) * G x * (G' (η x) * P x)⁻¹) (by simpa [mul_assoc] using same) (by
        conv_lhs => rw [← seams'.map_cusp, ← glue.map_cusp]
        simp [seams.map_cusp, glue.map_cusp (D.act x), matching.act])
    exact ⟨n, eq_mul_of_mul_inv_eq hn⟩
  choose n turns using this
  -- The screw numbers agree, so the turns sum to zero along each orbit of curves.
  obtain ⟨z, hz⟩ := exists_potential_of_sum_eq_zero (τ := D.act) (opp := D.opp)
    (d := fun x => if D.opp x = x then 0 else n x + n (D.opp x)) h.act_pow_opp
    (fun x => by simp only [A.opp_opp, eq_comm, add_comm]) fun x => by
      simp only [← h.act_pow_opp, (Equiv.injective _).eq_iff]
      by_cases ne : D.opp x = x
      · exact ⟨orderOf D.act, orderOf_pos _, by simp [pow_orderOf_eq_one], by simp [ne]⟩
      obtain ⟨q, pos, back, eq⟩ :=
        h.screw_eq_add h' seams seams' matching.act matching.opp glue.isLift_end glue.map_cusp turns ne
      rw [matching.screw, left_eq_add, Int.cast_eq_zero] at eq
      exact ⟨q, pos, back, by simpa only [ne, ite_false, h.act_pow_opp] using eq⟩
  -- Twist `z x` times about the curve at `x`, by turning on one of its sides.
  obtain ⟨S, hS⟩ := A.exists_orientation
  let m (x : Fin D.ends) : ℤ := if S x then z x else 0
  have total (x) (ne : D.opp x ≠ x) : m x + m (D.opp x) = z x := by
    by_cases s : S x <;> simp [m, hS x ne, s, (hz x).1]
  refine ⟨σ, ψ, _, glue.loop_mul m, fun Ψ hΨ => ?_⟩
  -- Now `Ψ F` and `F' Ψ` have the same seams, so they are the same class.
  have : Nonempty (Fin D.count) := ⟨⟨0, h.count_pos⟩⟩
  have second := (seams'.comp (Ψ := F'.toMonoidHom) hΨ).move_turns (n := fun x => m (D.act x) + n x - m x)
    fun x ne => by
      have here := total x ne
      have there := total (D.act x) (h.act_opp x ▸ D.act.injective.ne ne)
      have step := (hz x).2
      simp only [ne, ite_false, h.act_opp] at step ⊢
      omega
  refine second.exists_inner (Φ := F'.toMonoidHom.comp Ψ) (Φ' := Ψ.comp F.toMonoidHom)
    ((hΨ.comp seams).congr matching.act fun x => ?_)
  rw [mul_assoc, turns, ← mul_assoc (G' _), seams'.mul_loop_zpow, matching.act, Function.comp_apply]
  simp only [← mul_assoc, ← zpow_add, sub_add_cancel]

end Dissection.Describes

end MappingClasses
