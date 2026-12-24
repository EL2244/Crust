import MappingClasses.Closed.Realization.Descent.Lifting
import MappingClasses.Closed.Realization.Descent.Faithful

/-!
# Descending to the quotient by a rotation

Let some lift of a power of `f` be a rotation, which we may take to have prime order. Form the quotient by it, and
puncture this at its cone points (`Descent/Quotient`). Then `f` descends to a class of the quotient (`Descent/Lifting`),
and to only one (`Descent/Folding`, `Descent/Faithful`). Being unique, that class is periodic, and so the lifts of its
powers form the group of a punctured orbifold. Filling in the punctures gives the group of all lifts of the powers of
`f`.
-/

noncomputable section

namespace MappingClasses

namespace Orbifold

open Equiv Triangulation Branched

variable {T : Triangulation} [T.IsClosed] {f g Φ : Perm Cusp} {p q : ℕ}

namespace Descent.Quotient

variable (O : Quotient T g p) (period : Lines.HasPeriod T f q) (descends : Descends O.act Φ (T.act f))
include period descends

/-- The class of the quotient is periodic. -/
theorem isPeriodic : O.Q.IsPeriodic Φ := by
  obtain ⟨γ, eq⟩ := O.exists_act_eq period.mem
  exact ⟨q, period.pos, (mul_mem_cancel_left (inv_mem γ.2)).1 <|
    O.mem_deck_of_descends (by simpa [eq] using (Descends.of_deck O.act γ).inv.mul (descends.pow q))⟩

/-- The lifts of its powers map onto the lifts of the powers of `f`. -/
theorem exists_surjective (le : T.extended g ≤ T.extended f) :
    ∃ Θ : O.Q.overgroup Φ →* T.extended f, Function.Surjective Θ ∧ ∀ κ, Descends O.act κ.1 (Θ κ).1 := by
  have deck (γ : O.Q.deck) : O.act γ ∈ T.extended f := le (O.toClosed γ).2
  have self : T.act f ∈ T.extended f := Subgroup.subset_closure (.inl rfl)
  let K : Subgroup (Perm Cusp) :=
    { carrier := {κ | ∃ ψ : T.extended f, Descends O.act κ ψ.1}
      one_mem' := ⟨⟨_, deck 1⟩, .of_deck O.act 1⟩
      mul_mem' := fun ⟨ψ, h⟩ ⟨ψ', h'⟩ => ⟨ψ * ψ', h.mul h'⟩
      inv_mem' := fun ⟨ψ, h⟩ => ⟨ψ⁻¹, h.inv⟩ }
  have all : O.Q.overgroup Φ ≤ K :=
    sup_le (fun γ hγ => ⟨⟨_, deck ⟨γ, hγ⟩⟩, .of_deck O.act ⟨γ, hγ⟩⟩) (Subgroup.zpowers_le.2 ⟨⟨_, self⟩, descends⟩)
  choose Θ hΘ using fun κ : O.Q.overgroup Φ => (all κ.2 : ∃ ψ : T.extended f, Descends O.act κ.1 ψ.1)
  have value {κ : O.Q.overgroup Φ} {ψ : Perm T.Circle} (mem : ψ ∈ T.extended f) (h : Descends O.act κ.1 ψ) :
      (Θ κ).1 = ψ :=
    O.descends_unique (hΘ κ) h (period.le_mod (Θ κ).2) (period.le_mod mem)
  let hom := MonoidHom.mk' Θ fun κ κ' => Subtype.ext (value (Θ κ * Θ κ').2 ((hΘ κ).mul (hΘ κ')))
  have onto : T.extended f ≤ ((T.extended f).subtype.comp hom).range :=
    (Subgroup.closure_le _).2 <| Set.insert_subset ⟨⟨Φ, self_mem_overgroup⟩, value self descends⟩ fun ψ mem => by
      obtain ⟨γ, rfl⟩ := O.exists_act_eq mem
      exact ⟨⟨γ.1, deck_le_overgroup γ.2⟩, value (deck γ) (.of_deck O.act γ)⟩
  exact ⟨hom, fun ψ => (onto ψ.2).imp fun _ => Subtype.ext, hΘ⟩

/-- That map only fills in the punctures, so it takes a standard presentation to a standard presentation. -/
theorem isOrbifoldGroup (le : T.extended g ≤ T.extended f) : IsOrbifoldGroup (T.extended f) := by
  obtain ⟨Θ, onto, hΘ⟩ := O.exists_surjective period descends le
  obtain ⟨σ, S, presents, holes, unique, -⟩ := exists_presents_overgroup descends.isLift (O.isPeriodic period descends)
  obtain ⟨up, same⟩ : ∃ up : O.Q.deck →* O.Q.overgroup Φ, ∀ γ, (up γ).1 = γ.1 :=
    ⟨_, Subgroup.coe_inclusion deck_le_overgroup⟩
  have ker (γ : O.Q.deck) : Θ (up γ) = 1 ↔ O.toClosed γ = 1 := by
    rw [Subtype.ext_iff, Subtype.ext_iff, O.descends_unique (same γ ▸ hΘ (up γ)) (.of_deck O.act γ)
      (period.le_mod (Θ _).2) (period.le_mod (le (O.toClosed γ).2)), act_apply, Subgroup.coe_one, Subgroup.coe_one]
  refine ⟨σ, _, presents.map onto fun χ orders κ one => ?_, fun j hj => (holes j hj).2.elim Θ.isOfFinOrder ?_⟩
  · -- The kernel lies in the deck group of `Q`, where powers of the holes generate it.
    obtain ⟨χ', eq⟩ := O.std.exists_factor (φ := O.toClosed) O.closed.toPresents (χ.comp up) fun i hi => by
      obtain ⟨j, ⟨hj, δ, hδ, root⟩, -⟩ := unique (O.cusp i)
      obtain ⟨e, loop⟩ := root.exists_pow
      have conj : S (.x j) ^ (e * orderOf (O.toClosed (O.S (.x i)))) =
          ⟨δ, hδ⟩ * up (O.S (.x i) ^ orderOf (O.toClosed (O.S (.x i)))) * ⟨δ, hδ⟩⁻¹ := by
        rw [pow_mul, map_pow, ← conj_pow, O.std.hole_eq_around hi]
        congr 1
        exact Subtype.ext (by simp [loop, same, around, (isLift_of_mem_overgroup descends.isLift hδ).loop_apply])
      have := orders j hj (e * orderOf (O.toClosed (O.S (.x i))) : ℕ) <| by
        rw [zpow_natCast, ← map_pow, conj, map_mul, map_mul, (ker _).2 (by rw [map_pow, pow_orderOf_eq_one]),
          mul_one, map_inv, mul_inv_cancel]
      rwa [zpow_natCast, ← map_pow, conj, map_mul, map_mul, map_inv, conj_eq_one_iff, map_pow, map_pow] at this
    have mem := O.mem_deck_of_descends (show Descends O.act κ.1 (1 : T.extended f).1 from one ▸ hΘ κ)
    obtain ⟨γ, rfl⟩ : ∃ γ, up γ = κ := ⟨⟨κ.1, mem⟩, Subtype.ext ((same _).trans (Subtype.coe_mk _ mem))⟩
    exact (eq γ).symm.trans (by rw [(ker γ).1 one, map_one])
  · -- Every puncture becomes a cone point.
    rintro ⟨x, root⟩
    obtain ⟨e, loop⟩ := root.exists_pow
    obtain ⟨i, hi, δ, -, conj⟩ := exists_conj_hole O.std x
    refine .of_pow (n := e) (isOfFinOrder_iff_pow_eq_one.2 ⟨p, O.prime.pos, ?_⟩)
      fun zero => O.Q.loop_ne_one x (by simp [← loop, zero])
    rw [← map_pow, show S (.x j) ^ e = up (around O.Q x) from Subtype.ext (by simp [loop, same, around]), ← map_pow,
      ← map_pow, ker]
    simp [conj, conj_pow, orderOf_dvd_iff_pow_eq_one.1 (O.orderOf_hole hi).dvd]

end Descent.Quotient

/-- If some lift of a power of a periodic class is a rotation, then the lifts form an orbifold group. -/
theorem isOrbifoldGroup_of_torsion (hf : IsLift T T f) (periodic : T.ClosedPeriodic f) {ψ : Perm T.Circle}
    (mem : ψ ∈ T.extended f) (finite : IsOfFinOrder ψ) (ne : ψ ≠ 1) : IsOrbifoldGroup (T.extended f) := by
  obtain ⟨q, pos, pow⟩ := periodic
  have period : Lines.HasPeriod T f q := ⟨hf, pos, pow⟩
  -- Pass to a power `g` of prime order, and form its quotient.
  obtain ⟨p, prime, dvd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 ne)
  have : Fact p.Prime := ⟨prime⟩
  have order := orderOf_eq_prime_iff.1 (orderOf_pow_orderOf_div finite.orderOf_pos.ne' dvd)
  replace mem := pow_mem mem (orderOf ψ / p)
  obtain ⟨g, hg, -, eq⟩ := mem_mod_iff.1 (period.le_mod mem)
  rw [← eq] at order mem
  obtain ⟨O⟩ := Descent.HasPrimeOrder.nonempty_quotient
    ⟨hg, prime, (act_eq_one_iff (hg.pow p)).1 ((act_pow hg p).trans order.1), mt act_of_mem order.2⟩
  have le : T.extended g ≤ T.extended f := (Subgroup.closure_le _).2 (Set.insert_subset mem Lines.pi_le_extended)
  -- The lifts of the powers of `f` commute up to the fundamental group.
  have normal (k : ℤ) {φ : Perm T.Circle} (mem : φ ∈ T.extended g) :
      T.act f ^ k * φ * (T.act f ^ k)⁻¹ ∈ T.extended g := by
    obtain ⟨j, -, π, hπ, rfl⟩ := period.exists_eq_mul_pow (le mem)
    have := mul_mem (Lines.pi_le_extended (mul_mem (conj_mem_pi (zpow_mem (act_mem_mod hf) k) hπ) (inv_mem hπ))) mem
    simpa [mul_assoc, ((Commute.pow_self (T.act f) j).zpow_right k).inv_right.eq] using this
  obtain ⟨Φ, descends⟩ := O.exists_descends (act_mem_mod hf) fun φ =>
    ⟨fun h => by simpa [mul_assoc] using normal (-1) h, fun h => by simpa using normal 1 h⟩
  exact O.isOrbifoldGroup period descends le

end Orbifold

end MappingClasses
