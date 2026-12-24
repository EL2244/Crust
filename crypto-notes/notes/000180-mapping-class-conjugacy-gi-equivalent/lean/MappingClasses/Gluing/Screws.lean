import MappingClasses.Gluing.Seams
import MappingClasses.Cover.Turns
import MappingClasses.Pieces.Dissection

/-!
# Screw numbers in an atlas

A lift of a class that fixes a lift of a curve restricts to the regions on both sides, and in each it turns about the
cusp to which the curve has been collapsed. The twist coefficient is minus the sum of the two angles. Here we take that
as the definition, since it makes sense in any atlas. `Dissects` derives it from the paper's definition.

The main result, `screw_eq_add`, says how screw numbers change when turns are added at the seams. It follows that
conjugation preserves them.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Atlas

variable {I I' I'' E E' E'' π π' π'' : Type} [Group π] [Group π'] [Group π'']
  {piece : I → Triangulation} {pieceOf : E → I} {cusp : E → Cusp} {opp : E → E}
  {piece' : I' → Triangulation} {pieceOf' : E' → I'} {cusp' : E' → Cusp} {opp' : E' → E'}
  {piece'' : I'' → Triangulation} {pieceOf'' : E'' → I''} {cusp'' : E'' → Cusp} {opp'' : E'' → E''}
  {A : Atlas piece pieceOf cusp opp π} {A' : Atlas piece' pieceOf' cusp' opp' π'}

/-- The map `Φ` fixes the end `x` and has twist coefficient `θ` about its curve. The region across the curve is the
translate of a chart by `e`. -/
def TwistsBy (A : Atlas piece pieceOf cusp opp π) (Φ : π → π) (x : E) (θ : ℚ) : Prop :=
  ∃ e u v c d θ₁ θ₂, e * A.side (opp x) * e⁻¹ = (A.side x)⁻¹ ∧ Φ e * d = c * e ∧
    A.Restricts A Φ (pieceOf x) (pieceOf x) u c ∧ A.Restricts A Φ (pieceOf (opp x)) (pieceOf (opp x)) v d ∧
    (piece (pieceOf x)).Turns u (cusp x) θ₁ ∧ (piece (pieceOf (opp x))).Turns v (cusp (opp x)) θ₂ ∧ θ = -(θ₁ + θ₂)

/-- The twist coefficient can be read off any seams. -/
theorem TwistsBy.exists_turns {Φ : π →* π} {η : E → E} {G : E → Perm Cusp} {x : E} {θ : ℚ} (h : A.TwistsBy Φ x θ)
    (seams : A.HasSeams A Φ η G) (fixed : η x = x) : ∃ θ₁ θ₂, (piece (pieceOf x)).Turns (G x) (cusp x) θ₁ ∧
      (piece (pieceOf (opp x))).Turns (G (opp x)) (cusp (opp x)) θ₂ ∧ θ = -(θ₁ + θ₂) := by
  obtain ⟨e, u, v, c, d, θ₁, θ₂, he, across, hu, hv, tu, tv, rfl⟩ := h
  obtain ⟨ne, k, rfl⟩ := A.eq_zpow_mul_door he
  obtain ⟨b, r, door⟩ := seams.restricts
  have fixed' : η (opp x) = opp x := by rw [seams.map_opp, fixed]
  obtain ⟨m, Gu, bu⟩ := hu.exists_turns tu.apply_eq (by simpa only [fixed] using r x) (by rw [seams.map_cusp, fixed])
  obtain ⟨n, Gv, bv⟩ :=
    hv.exists_turns tv.apply_eq (by simpa only [fixed'] using r (opp x)) (by rw [seams.map_cusp, fixed'])
  refine ⟨_, _, Gu ▸ tu.loop_mul hu.isLift m, Gv ▸ tv.loop_mul hv.isLift n, ?_⟩
  rw [map_mul, map_zpow, hu.map_side tu.apply_eq, conj_zpow] at across
  simp only [mul_assoc, mul_right_inj, inv_mul_eq_iff_eq_mul] at across
  have eq := (door x ne).2
  rw [bu, bv, fixed, ← mul_assoc, across, mul_assoc, mul_assoc, A.door_mul_zpow ne] at eq
  obtain rfl : n = -m := by simpa using A.side_zpow_injective x (mul_right_cancel (mul_left_cancel eq))
  push_cast
  ring

/-- An isomorphism that takes ends to ends takes the two sides of a curve to the two sides of a curve. -/
theorem map_opp_of_isConj (Ψ : π ≃* π') {η : E ≃ E'} (side : ∀ x, IsConj (A'.side (η x)) (Ψ (A.side x))) (x : E) :
    η (opp x) = opp' (η x) := by
  have (y : E) : η y = opp' (η x) ∧ η y ≠ η x ↔ y = opp x ∧ y ≠ x := by
    obtain ⟨a, ha⟩ := isConj_iff.1 (side x).symm
    obtain ⟨b, hb⟩ := isConj_iff.1 (side y).symm
    rw [← A.isConj_inv_iff, ← A'.isConj_inv_iff, isConj_iff, isConj_iff, ← ha, ← hb]
    refine ⟨fun ⟨c, hc⟩ => ⟨Ψ.symm (a⁻¹ * c * b), Ψ.injective ?_⟩, fun ⟨c, hc⟩ => ⟨a * Ψ c * b⁻¹, ?_⟩⟩
    · simpa [mul_assoc] using congrArg (a⁻¹ * · * a) hc
    · simpa [mul_assoc] using congrArg (a * Ψ · * a⁻¹) hc
  have back := this (η.symm (opp' (η x)))
  have forth := this (opp x)
  simp only [Equiv.apply_symm_apply] at back
  grind

end Atlas

/-- The group `π` is the fundamental group of a surface that is glued from the pieces of `D`. -/
abbrev Dissection.Charts (D : Dissection) (π : Type) [Group π] : Type := Atlas D.piece D.pieceOf D.cusp D.opp π

namespace Dissection

variable {D D' : Dissection} {π π' : Type} [Group π] [Group π'] {A : D.Charts π} {A' : D'.Charts π'} {F : π ≃* π}
  {F' : π' ≃* π'}

/-- `D` is the dissection of the class that acts on the fundamental group as `F`. -/
structure Describes (D : Dissection) (A : D.Charts π) (F : π ≃* π) : Prop where
  count_pos : 0 < D.count
  restricts : ∀ i, ∃ c, A.Restricts A F i (D.next i) (D.map i).1 c
  pieceOf_act : ∀ x, D.pieceOf (D.act x) = D.next (D.pieceOf x)
  puncture_act :
    ∀ x, D.puncture (D.act x) = (D.piece (D.next (D.pieceOf x))).puncture ((D.map (D.pieceOf x)).1 (D.cusp x))
  screw_eq_zero : ∀ x, D.opp x = x → (D.screw x).val = 0
  screw : ∀ x, D.opp x ≠ x → ∃ q, IsLeast {n | 0 < n ∧ (D.act ^ n) x = x} q ∧ A.TwistsBy F^[q] x (D.screw x).val

/-- The seams of the `n`-th power of a class that has the seams `G`. -/
def seamsPow (D : Dissection) (G : Fin D.ends → Perm Cusp) : ℕ → Fin D.ends → Perm Cusp
  | 0, _ => 1
  | n + 1, x => G ((D.act ^ n) x) * seamsPow D G n x

theorem hasSeams_seamsPow {G : Fin D.ends → Perm Cusp} (h : A.HasSeams A F D.act G) :
    ∀ n, ∃ Φ : π →* π, ⇑Φ = F^[n] ∧ A.HasSeams A Φ ⇑(D.act ^ n) (D.seamsPow G n)
  | 0 => ⟨.id π, rfl, .id A⟩
  | n + 1 => by
    obtain ⟨Φ, eq, seams⟩ := hasSeams_seamsPow h n
    rw [Function.iterate_succ', ← eq, pow_succ']
    exact ⟨F.toMonoidHom.comp Φ, rfl, h.comp (Ψ := F.toMonoidHom) seams⟩

namespace Describes

theorem isConj_side (h : D.Describes A F) (x : Fin D.ends) : IsConj (A.side (D.act x)) (F (A.side x)) :=
  let ⟨_, r⟩ := h.restricts (D.pieceOf x)
  r.isConj_side (h.pieceOf_act x) (by rw [← h.puncture_act, puncture, h.pieceOf_act])

theorem act_opp (h : D.Describes A F) (x : Fin D.ends) : D.act (D.opp x) = D.opp (D.act x) :=
  Atlas.map_opp_of_isConj F h.isConj_side x

theorem act_pow_opp (h : D.Describes A F) (x : Fin D.ends) (n : ℕ) : (D.act ^ n) (D.opp x) = D.opp ((D.act ^ n) x) :=
  Function.Commute.iterate_left h.act_opp n x

theorem exists_hasSeams (h : D.Describes A F) : ∃ G, A.HasSeams A F D.act G :=
  Atlas.exists_hasSeams (Φ := F.toMonoidHom) (fun i => ⟨_, _, h.restricts i⟩) h.isConj_side h.act_opp D.act.injective

/-- **Lemma 6.6, summed over an orbit** as in the proof of Lemma 7.7. Let the lifts `P` conjugate the seams of one class
to those of another, up to `n x` turns at each end `x`. Then the screw numbers differ by the turns on both sides of the
curves in the orbit. -/
theorem screw_eq_add (h : D.Describes A F) (h' : D'.Describes A' F') {G P : Fin D.ends → Perm Cusp}
    {G' : Fin D'.ends → Perm Cusp} (seams : A.HasSeams A F D.act G) (seams' : A'.HasSeams A' F' D'.act G')
    {η : Fin D.ends ≃ Fin D'.ends} (act : ∀ x, η (D.act x) = D'.act (η x)) (opp : ∀ x, η (D.opp x) = D'.opp (η x))
    (isLift : ∀ x, IsLift (D.piece (D.pieceOf x)) (D'.piece (D'.pieceOf (η x))) (P x))
    (cusp : ∀ x, P x (D.cusp x) = D'.cusp (η x)) {n : Fin D.ends → ℤ}
    (conj : ∀ x, P (D.act x) * G x = A'.loop (D'.act (η x)) ^ n x * (G' (η x) * P x)) {x : Fin D.ends}
    (ne : D.opp x ≠ x) : ∃ q, 0 < q ∧ (D.act ^ q) x = x ∧ (D'.screw (η x)).val =
      (D.screw x).val + (∑ j ∈ Finset.range q, (n ((D.act ^ j) x) + n (D.opp ((D.act ^ j) x))) : ℤ) := by
  have act_pow (y) (k : ℕ) : (D'.act ^ k) (η y) = η ((D.act ^ k) y) := (Function.Semiconj.iterate_right act k y).symm
  -- For a power of the classes, the turns add up along the orbit.
  have conj_pow (y) (k : ℕ) : P ((D.act ^ k) y) * D.seamsPow G k y =
      A'.loop (η ((D.act ^ k) y)) ^ (∑ j ∈ Finset.range k, n ((D.act ^ j) y)) * (D'.seamsPow G' k (η y) * P y) := by
    induction k with
    | zero => simp [seamsPow]
    | succ k ih =>
      rw [seamsPow, seamsPow, pow_succ', Perm.mul_apply, ← mul_assoc, conj, mul_assoc, mul_assoc, ih,
        ← mul_assoc (G' _), seams'.mul_loop_zpow, Finset.sum_range_succ, add_comm, zpow_add, act, act_pow]
      simp only [mul_assoc]
  obtain ⟨q, least, twists⟩ := h.screw x ne
  obtain ⟨q', least', twists'⟩ := h'.screw (η x) (opp x ▸ η.injective.ne ne)
  obtain rfl : q = q' := least.unique (by simpa only [act_pow, η.injective.eq_iff] using least')
  -- When the end returns, the angle on each side of the curve has changed by this sum.
  have angle {y θ θ'} (fixed : (D.act ^ q) y = y) (t : (D.piece (D.pieceOf y)).Turns (D.seamsPow G q y) (D.cusp y) θ)
      (t' : (D'.piece (D'.pieceOf (η y))).Turns (D'.seamsPow G' q (η y)) (D'.cusp (η y)) θ') :
      θ = θ' + (∑ j ∈ Finset.range q, n ((D.act ^ j) y) : ℤ) := by
    obtain ⟨_, -, pow'⟩ := hasSeams_seamsPow seams' q
    have eq := conj_pow y q
    rw [fixed, ← mul_assoc] at eq
    have t := t.conj (isLift y)
    rw [eq, mul_inv_cancel_right, cusp] at t
    exact t.unique (t'.loop_mul (by simpa only [act_pow, fixed] using pow'.isLift (η y)) _)
  obtain ⟨Φ, eq, pow⟩ := hasSeams_seamsPow seams q
  obtain ⟨Φ', eq', pow'⟩ := hasSeams_seamsPow seams' q
  obtain ⟨θ₁, θ₂, t₁, t₂, sum⟩ := (eq ▸ twists).exists_turns pow least.1.2
  obtain ⟨θ₁', θ₂', t₁', t₂', sum'⟩ := (eq' ▸ twists').exists_turns pow' least'.1.2
  refine ⟨q, least.1.1, least.1.2, ?_⟩
  rw [sum, sum', angle least.1.2 t₁ t₁', angle (by rw [h.act_pow_opp, least.1.2]) t₂ (opp x ▸ t₂'),
    Finset.sum_add_distrib, Int.cast_add]
  simp only [h.act_pow_opp]
  ring

/-- An isomorphism that conjugates two classes and takes pieces to pieces preserves the screw numbers. -/
theorem screw_eq (h : D.Describes A F) (h' : D'.Describes A' F') {Ψ : π →* π'} {z : π'}
    (conj : ∀ a, Ψ (F a) = z * F' (Ψ a) * z⁻¹) {η : Fin D.ends ≃ Fin D'.ends} {P : Fin D.ends → Perm Cusp}
    (hΨ : A.HasSeams A' Ψ η P) (act : ∀ x, η (D.act x) = D'.act (η x)) (x : Fin D.ends) :
    D'.screw (η x) = D.screw x := by
  suffices (D'.screw (η x)).val = (D.screw x).val from congrArg Complexity.Binary.mk this
  by_cases ne : D.opp x = x
  · rw [h.screw_eq_zero x ne, h'.screw_eq_zero _ (by rw [← hΨ.map_opp, ne])]
  obtain ⟨G, seams⟩ := h.exists_hasSeams
  obtain ⟨G', seams'⟩ := h'.exists_hasSeams
  have first := hΨ.comp seams
  rw [show η ∘ D.act = D'.act ∘ η from funext act] at first
  obtain ⟨n, turns, balanced⟩ := ((seams'.comp (Ψ := F'.toMonoidHom) hΨ).inner conj).exists_turns first
  obtain ⟨q, -, -, eq⟩ := h.screw_eq_add h' seams seams' act hΨ.map_opp hΨ.isLift hΨ.map_cusp turns ne
  rw [eq, Finset.sum_eq_zero fun j _ => balanced _ (h.act_pow_opp x j ▸ (D.act ^ j).injective.ne ne)]
  simp

/-- The dissection of a class is consistent. In particular, the screw number is the same on both sides of a curve and
along its orbit. -/
theorem valid (h : D.Describes A F) : D.Valid where
  isLift i := (h.restricts i).choose_spec.isLift
  existsUnique_end i p := by
    obtain ⟨x, rfl, near⟩ := A.exists_end i p
    have name := Triangulation.puncture_eq_iff.2 near
    refine ⟨x, ⟨rfl, name.symm⟩, fun y ⟨same, name'⟩ => A.eq_of_isConj ((Atlas.Restricts.id A _).isConj_side same ?_)⟩
    rw [puncture, same] at name'
    exact (name'.trans name).symm
  pieceOf_act := h.pieceOf_act
  puncture_act := h.puncture_act
  opp_opp := A.opp_opp
  opp_act x := (h.act_opp x).symm
  screw_opp x := by
    by_cases ne : D.opp x = x
    · rw [ne]
    suffices (D.screw (D.opp x)).val = (D.screw x).val from congrArg Complexity.Binary.mk this
    obtain ⟨q, least, twists⟩ := h.screw x ne
    obtain ⟨q', least', twists'⟩ := h.screw (D.opp x) (by rwa [A.opp_opp, ne_comm])
    obtain rfl : q = q' := least.unique <| by
      simpa only [h.act_pow_opp, (Function.Involutive.injective A.opp_opp).eq_iff] using least'
    obtain ⟨G, seams⟩ := h.exists_hasSeams
    obtain ⟨Φ, eq, pow⟩ := hasSeams_seamsPow seams q
    obtain ⟨θ₁, θ₂, t₁, t₂, sum⟩ := (eq ▸ twists).exists_turns pow least.1.2
    obtain ⟨θ₂', θ₁', t₂', t₁', sum'⟩ := (eq ▸ twists').exists_turns pow least'.1.2
    rw [A.opp_opp] at t₁'
    rw [sum, sum', t₁.unique t₁', t₂.unique t₂', add_comm]
  screw_act x :=
    let ⟨_, seams⟩ := h.exists_hasSeams
    h.screw_eq h (Ψ := F.toMonoidHom) (z := 1) (by simp) seams (fun _ => rfl) x
  screw_eq_zero := h.screw_eq_zero
  count_pos := h.count_pos
  connected i j := A.connected (fun j _ => Relation.ReflTransGen _ i j) (fun _ _ _ _ h => h)
    (fun x _ _ _ h => h.tail ⟨x, rfl, rfl⟩) i 1 j 1 .refl

end Describes

end Dissection

end MappingClasses
