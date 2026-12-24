import MappingClasses.Graphs.Diagram
import MappingClasses.Cover.Lifts
import MappingClasses.Growth.Main
import MappingClasses.Periodic.Algorithm
import MappingClasses.Periodic.Classification
import MappingClasses.Periodic.Invariance

/-!
# Describing the sets `Iso(Y, Z)`

This is the end of Section 7.3. We are given some pieces with their first-return maps, and ask which bijections between
the ends of two pieces are induced by conjugators. For a periodic piece the answer is Lemma 7.3, in terms of the
invariants that Lemma 7.4 computes. For a pseudo-Anosov piece we list the conjugators up to powers. So the finite
description `Diagram.Iso` agrees with the topological one (`Diagram.Describes.iso_iff`).
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- Ends that are numbered from `0` to `n - 1`. For each we know the number, the triangulation and the first-return map
of its piece, and a cusp that lies over it. -/
structure Ends (n : ℕ) where
  piece : Fin n → ℕ
  surface : Fin n → Triangulation
  map : Fin n → Lift
  cusp : Fin n → Cusp

instance {n : ℕ} : Coded (Ends n) :=
  .comap (fun E => (E.piece, E.surface, E.map, E.cusp)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

namespace Ends

/-- On the punctures, a negative power of a class acts like a positive one. -/
private theorem exists_pow_puncture {T : Triangulation} {f : Perm Cusp} (h : IsLift T T f) (t : ℤ) :
    ∃ n : ℕ, ∀ p, T.puncture ((f ^ t) p) = T.puncture ((f ^ n) p) := by
  refine ⟨(t % T.size.factorial).toNat, fun p => ?_⟩
  obtain ⟨k, pos, le, δ, mem, back⟩ := h.exists_pow_fixes p
  have periodic : Function.Periodic (fun j : ℤ => T.puncture ((f ^ j) p)) k := fun j => by
    simp only [zpow_add, Perm.mul_apply, (h.zpow _).puncture_eq_iff, zpow_natCast]
    exact Triangulation.puncture_eq_iff.2 ⟨δ, mem, back⟩
  obtain ⟨j, eq⟩ : (k : ℤ) ∣ t - t % T.size.factorial :=
    (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial pos le)).trans Int.dvd_self_sub_emod
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  simpa only [Int.cast_id, mul_comm j, ← eq, sub_sub_cancel] using (periodic.sub_int_mul_eq (x := t) j).symm

section
variable {n : ℕ} (E : Ends n)

/-- In the piece of `y`, the end under the cusp `p` is `x`. -/
def Under (y : Fin n) (p : Cusp) (x : Fin n) : Prop :=
  E.piece x = E.piece y ∧ (E.surface y).puncture (E.cusp x) = (E.surface y).puncture p

open Classical in
/-- That end, as a function of the cusp. -/
def endAt (y : Fin n) (p : Cusp) : Fin n := ((List.finRange n).find? fun x => E.Under y p x).getD y

/-- From the piece of `y` to that of `z`, the map `ω` is induced by a class that conjugates the first-return maps. -/
def Iso (y z : Fin n) (ω : Fin n → Fin n) : Prop :=
  ∃ ψ, Conjugates (E.surface y) (E.surface z) ψ (E.map y).1 (E.map z).1 ∧ ∀ p, ω (E.endAt y p) = E.endAt z (ψ p)

/-- The type of an end, as the algorithms for periodic classes find it. -/
def type (x : Fin n) : Option EndType :=
  if canFind_isPeriodic.run (E.surface x, E.map x) then
    some (canFind_invariants.run (E.surface x, E.map x), canFind_rotationType.run (E.surface x, E.map x, E.cusp x))
  else none

/-- The action on the ends of the conjugators that we list from the piece of `y` to each of the pieces. -/
def cosets (y : Fin n) : List (Fin n → Fin n) :=
  (List.finRange n).flatMap fun z =>
    (canFind_conjugators.run (E.surface y, E.map y, E.surface z, E.map z)).map fun φ x => E.endAt z (φ.1 (E.cusp x))

/-- Each end of each piece occurs once, and each piece is periodic or pseudo-Anosov. -/
structure Valid : Prop where
  surface_eq : ∀ {x y}, E.piece x = E.piece y → E.surface x = E.surface y
  map_eq : ∀ {x y}, E.piece x = E.piece y → E.map x = E.map y
  isLift : ∀ x, IsLift (E.surface x) (E.surface x) (E.map x).1
  types : ∀ x, (E.surface x).IsPeriodic (E.map x).1 ∨ (E.surface x).IsPseudoAnosov (E.map x).1
  existsUnique : ∀ y p, ∃! x, E.Under y p x

end

namespace Valid

variable {n : ℕ} {E : Ends n} {x y z : Fin n} {p q : Cusp} {ω ω' : Fin n → Fin n} (h : E.Valid)
include h

/-! ## Ends and cusps -/

theorem under_endAt (y : Fin n) (p : Cusp) : E.Under y p (E.endAt y p) := by
  obtain ⟨x, under, -⟩ := h.existsUnique y p
  rw [endAt]
  generalize found : List.find? _ _ = o
  cases o
  · simpa [under] using List.find?_eq_none.1 found x (List.mem_finRange x)
  · simpa using List.find?_some found

theorem under_iff : E.Under y p x ↔ x = E.endAt y p :=
  ⟨fun under => (h.existsUnique y p).unique under (h.under_endAt y p), fun eq => eq ▸ h.under_endAt y p⟩

theorem piece_endAt (y : Fin n) (p : Cusp) : E.piece (E.endAt y p) = E.piece y := (h.under_endAt y p).1

theorem endAt_cusp (same : E.piece x = E.piece y) : E.endAt y (E.cusp x) = x := (h.under_iff.1 ⟨same, rfl⟩).symm

theorem exists_endAt (same : E.piece x = E.piece y) : ∃ p, x = E.endAt y p := ⟨_, (h.endAt_cusp same).symm⟩

theorem endAt_eq_iff : E.endAt y p = E.endAt y q ↔ (E.surface y).puncture p = (E.surface y).puncture q := by
  rw [← h.under_iff, Under, (h.under_endAt y p).2, and_iff_right (h.piece_endAt y p)]

theorem endAt_eq (same : E.piece x = E.piece y) : E.endAt x = E.endAt y :=
  funext fun p => h.under_iff.1 (by simpa only [Under, same, h.surface_eq same] using h.under_endAt x p)

/-- It is enough to follow one cusp over each end. -/
theorem induces_iff {ψ : Perm Cusp} (lift : IsLift (E.surface y) (E.surface z) ψ) :
    (∀ p, ω (E.endAt y p) = E.endAt z (ψ p)) ↔ ∀ x, E.piece x = E.piece y → E.Under z (ψ (E.cusp x)) (ω x) := by
  simp only [h.under_iff]
  refine ⟨fun all x same => by rw [← all, h.endAt_cusp same], fun all p => ?_⟩
  rw [all _ (h.piece_endAt y p), h.endAt_eq_iff, lift.puncture_eq_iff, (h.under_endAt y p).2]

/-! ## The groupoid -/

theorem iso_congr {y' z' : Fin n} (left : E.piece y = E.piece y') (right : E.piece z = E.piece z') :
    E.Iso y z ω ↔ E.Iso y' z' ω := by
  rw [Iso, Iso, h.surface_eq left, h.map_eq left, h.endAt_eq left, h.surface_eq right, h.map_eq right, h.endAt_eq right]

omit h in
theorem _root_.MappingClasses.Ends.Iso.trans : E.Iso x y ω → E.Iso y z ω' → E.Iso x z (ω' ∘ ω) :=
  fun ⟨_, first, eq⟩ ⟨_, second, eq'⟩ => ⟨_, first.trans second, fun p => (congrArg ω' (eq p)).trans (eq' _)⟩

theorem iso_inv (iso : E.Iso y z ω) : ∃ ω', E.Iso z y ω' ∧ ∀ x, E.piece x = E.piece y → ω' (ω x) = x := by
  obtain ⟨ψ, conj, eq⟩ := iso
  have back := (h.induces_iff conj.symm.isLift).2 fun x _ => h.under_endAt y (ψ⁻¹ (E.cusp x))
  refine ⟨fun x => E.endAt y (ψ⁻¹ (E.cusp x)), ⟨_, conj.symm, back⟩, fun x same => ?_⟩
  obtain ⟨p, rfl⟩ := h.exists_endAt same
  rw [eq]
  exact (back _).trans (by simp)

theorem bijOn (iso : E.Iso y z ω) : Set.BijOn ω {x | E.piece x = E.piece y} {x | E.piece x = E.piece z} := by
  obtain ⟨ω', -, inverse⟩ := h.iso_inv iso
  obtain ⟨ψ, -, eq⟩ := iso
  refine ⟨fun x same => ?_, Set.LeftInvOn.injOn (f₁' := ω') inverse, fun x same => ?_⟩ <;>
    obtain ⟨p, rfl⟩ := h.exists_endAt same
  · exact eq p ▸ h.piece_endAt z _
  · exact ⟨_, h.piece_endAt y (ψ⁻¹ p), by simp [eq]⟩

/-! ## Periodic pieces -/

open Classical in
/-- The algorithms do find the Nielsen invariants and the rotation type. -/
theorem type_endAt (y : Fin n) (p : Cusp) : E.type (E.endAt y p) =
    if (E.surface y).IsPeriodic (E.map y).1 then
      some (Prod.map id (List.map Binary.mk) ((E.surface y).invariants (E.map y).1),
        Prod.map id Binary.mk ((E.surface y).rotationType (E.map y).1 p))
    else none := by
  obtain ⟨same, name⟩ := h.under_endAt y p
  have test : _ ↔ (E.surface y).IsPeriodic (E.map y).1 := canFind_isPeriodic.spec (E.surface y, E.map y) (h.isLift y)
  simp only [type, h.surface_eq same, h.map_eq same, test]
  split_ifs with periodic
  · obtain ⟨δ, mem, moved⟩ := Triangulation.puncture_eq_iff.1 name.symm
    have turn := ((Conjugates.refl _ _).deck_mul (h.isLift y) mem).rotationType_eq (h.isLift y) p
    have invariants := canFind_invariants.spec (E.surface y, E.map y) ⟨h.isLift y, periodic⟩
    have rotation := canFind_rotationType.spec (E.surface y, E.map y, δ p) (h.isLift y)
    dsimp only at invariants rotation
    rw [← turn, mul_one, ← moved, ← rotation, invariants]
    rfl
  · rfl

theorem type_eq_none_iff : E.type y = none ↔ ¬ (E.surface y).IsPeriodic (E.map y).1 := by
  have := h.type_endAt y (E.cusp y)
  rw [h.endAt_cusp rfl] at this
  simp [this]

/-- Conjugators keep the types. -/
theorem type_eq (iso : E.Iso y z ω) (same : E.piece x = E.piece y) : E.type (ω x) = E.type x := by
  obtain ⟨ψ, conj, eq⟩ := iso
  obtain ⟨p, rfl⟩ := h.exists_endAt same
  rw [eq, h.type_endAt, h.type_endAt, conj.isPeriodic_iff (h.isLift y), conj.invariants_eq (h.isLift y),
    conj.rotationType_eq (h.isLift y)]

/-- **Periodic pieces allow all that they could.** This is Lemma 7.3, with ends in place of punctures. -/
theorem iso_of_isPeriodic (periodic : (E.surface y).IsPeriodic (E.map y).1)
    (bij : Set.BijOn ω {x | E.piece x = E.piece y} {x | E.piece x = E.piece z})
    (types : ∀ p, E.type (ω (E.endAt y p)) = E.type (E.endAt y p))
    (commutes : ∀ p q, ω (E.endAt y p) = E.endAt z q → ω (E.endAt y ((E.map y).1 p)) = E.endAt z ((E.map z).1 q)) :
    E.Iso y z ω := by
  choose image eq using fun p => h.exists_endAt (bij.mapsTo (h.piece_endAt y p))
  obtain ⟨ν, key⟩ : ∃ ν : ℕ → ℕ,
      ∀ {p q}, (E.surface z).puncture q = ν ((E.surface y).puncture p) ↔ ω (E.endAt y p) = E.endAt z q :=
    ⟨fun k => (E.surface z).puncture (image (Function.invFun (E.surface y).puncture k)), fun {p q} => by
      rw [← h.endAt_eq_iff, ← eq, h.endAt_eq_iff.2 (Function.invFun_eq ⟨p, rfl⟩), eq_comm]⟩
  have same {p q} (e : ω (E.endAt y p) = E.endAt z q) : (E.surface z).IsPeriodic (E.map z).1 ∧
      (E.surface z).invariants (E.map z).1 = (E.surface y).invariants (E.map y).1 ∧
      (E.surface z).rotationType (E.map z).1 q = (E.surface y).rotationType (E.map y).1 p := by
    have binary := List.map_injective_iff.2 fun _ _ => Binary.mk.inj (α := ℕ)
    simpa [e, h.type_endAt, periodic, Prod.ext_iff, binary.eq_iff] using types p
  obtain ⟨periodic', invariants, -⟩ := same (eq ⊤)
  have names : Set.BijOn ν (Set.range (E.surface y).puncture) (Set.range (E.surface z).puncture) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, key.2 (eq p)⟩
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ e
      exact h.endAt_eq_iff.1 <| bij.injOn (h.piece_endAt y p) (h.piece_endAt y q) <|
        (eq p).trans (key.1 ((key.2 (eq p)).trans e)).symm
    · rintro _ ⟨q, rfl⟩
      obtain ⟨x, hx, e⟩ := bij.surjOn (h.piece_endAt z q)
      obtain ⟨p, rfl⟩ := h.exists_endAt hx
      exact ⟨_, ⟨p, rfl⟩, (key.2 e).symm⟩
  obtain ⟨ψ, conj, induces⟩ :=
    (exists_conjugates_iff_of_isPeriodic (h.isLift y) (h.isLift z) periodic periodic' names).2
      ⟨invariants.symm, fun p q e => ⟨key.2 (commutes p q (key.1 e)), (same (key.1 e)).2.2⟩⟩
  exact ⟨ψ, conj, fun p => key.1 (induces p)⟩

/-! ## Pseudo-Anosov pieces -/

/-- Every listed bijection is induced by a conjugator. -/
theorem iso_of_mem_cosets (rigid : E.type y = none) (mem : ω ∈ E.cosets y) : E.Iso y (ω y) ω := by
  obtain ⟨z, -, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨φ, listed, eq⟩ := List.mem_map.1 mem
  have conj := (canFind_conjugators.spec (E.surface y, E.map y, E.surface z, E.map z)
    ⟨h.isLift y, h.isLift z, (h.types y).resolve_left (h.type_eq_none_iff.1 rigid)⟩).1 φ listed
  have iso : E.Iso y z ω := ⟨_, conj, (h.induces_iff conj.isLift).2 fun x _ => eq ▸ h.under_endAt z _⟩
  exact (h.iso_congr rfl ((h.bijOn iso).mapsTo rfl)).2 iso

/-- Every conjugator acts on the ends as a power of the first-return map followed by a listed bijection. -/
theorem exists_mem_cosets (rigid : E.type y = none) (iso : E.Iso y z ω) :
    ∃ σ ∈ E.cosets y, ∃ t : ℕ, ∀ p, ω (E.endAt y p) = σ (E.endAt y (((E.map y).1 ^ t) p)) := by
  obtain ⟨ψ, conj, eq⟩ := iso
  obtain ⟨sound, complete⟩ := canFind_conjugators.spec (E.surface y, E.map y, E.surface z, E.map z)
    ⟨h.isLift y, h.isLift z, (h.types y).resolve_left (h.type_eq_none_iff.1 rigid)⟩
  obtain ⟨φ, listed, s, mem⟩ := complete ψ conj
  obtain ⟨t, positive⟩ := exists_pow_puncture (h.isLift y) s
  refine ⟨_, List.mem_flatMap.2 ⟨z, List.mem_finRange z, List.mem_map_of_mem listed⟩, t, fun p => ?_⟩
  rw [eq, ← h.endAt_eq_iff.2 (positive p), h.endAt_eq_iff,
    (sound φ listed).isLift.puncture_eq_iff.2 (h.under_endAt y _).2]
  simpa using Triangulation.puncture_deck_apply mem (φ.1 (((E.map y).1 ^ s) p))

end Valid

end Ends

/-- The diagram `Δ` has the pieces of `E`, their types and cosets, and the action of their first-return maps. -/
structure Diagram.Describes (Δ : Diagram) (E : Ends Δ.size) : Prop where
  valid : E.Valid
  piece : Δ.piece = E.piece
  type : Δ.type = E.type
  cosets : Δ.cosets = E.cosets
  ret : ∀ x, E.Under x ((E.map x).1 (E.cusp x)) (Δ.ret x)

/-- The bijections that the diagram allows are exactly those that conjugators induce. -/
theorem Diagram.Describes.iso_iff {Δ : Diagram} {E : Ends Δ.size} (describes : Δ.Describes E) {y : Fin Δ.size}
    {ω : Fin Δ.size → Fin Δ.size} : Δ.Iso y ω ↔ E.Iso y (ω y) ω := by
  obtain ⟨h, piece, type, cosets, under⟩ := describes
  have ends (y) : Δ.ends y = {x | E.piece x = E.piece y} := piece ▸ rfl
  have all {P : Fin Δ.size → Prop} : (∀ x ∈ Δ.ends y, P x) ↔ ∀ p, P (E.endAt y p) :=
    ends y ▸ ⟨fun k p => k _ (h.piece_endAt y p), fun k x same => h.endAt_cusp same ▸ k _⟩
  have ret (y) : ∀ p, Δ.ret (E.endAt y p) = E.endAt y ((E.map y).1 p) := (h.induces_iff (h.isLift y)).2 fun x same => by
    simpa only [h.under_iff, h.endAt_eq same, h.map_eq same] using under x
  have iterate (t : ℕ) (p : Cusp) : Δ.ret^[t] (E.endAt y p) = E.endAt y (((E.map y).1 ^ t) p) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, ret, pow_succ', Perm.mul_apply]
  refine ⟨fun iso => ?_, fun iso => ⟨?_, ?_, all.2 fun p => ?_, fun rigid => ?_⟩⟩
  · by_cases rigid : E.type y = none
    · obtain ⟨σ, mem, t, eq⟩ := iso.coset (type ▸ rigid)
      simp only [all, iterate] at eq
      obtain ⟨φ, conj, induces⟩ := h.iso_of_mem_cosets rigid (cosets ▸ mem)
      have found : E.Iso y (σ y) ω := ⟨_, conj.mul_zpow (h.isLift y) t, fun p => by simp [eq, induces]⟩
      exact (h.iso_congr rfl ((h.bijOn found).mapsTo rfl)).2 found
    · refine h.iso_of_isPeriodic (by simpa [h.type_eq_none_iff] using rigid) (by simpa only [ends] using iso.bijOn)
        (type ▸ all.1 iso.type) fun p q e => ?_
      rw [← ret, ← ret, ← e, all.1 iso.ret]
  · simpa only [ends] using h.bijOn iso
  · exact type ▸ all.2 fun p => h.type_eq iso (h.piece_endAt y p)
  · obtain ⟨ψ, conj, eq⟩ := iso
    rw [ret, eq, eq, ret, h.endAt_eq_iff, conj.puncture_apply]
  · simpa only [all, iterate, cosets] using h.exists_mem_cosets (type ▸ rigid) iso

end MappingClasses
