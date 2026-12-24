import MappingClasses.Graphs.Diagram
import MappingClasses.Graphs.Dials

/-!
# First facts about diagrams

On each piece the first-return map is a power of the action, so it belongs to the groupoid `Iso`. Its powers can be
recognized on pairs of ends (`exists_iterate_ret`), and the orbits of pairs can be found in polynomial time. A matching
and its inverse together form a symmetry of the whole diagram that exchanges the two classes (`matches_iff`).
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Diagram

variable {Δ : Diagram} {x y : Fin Δ.size} {η ω ω' : Fin Δ.size → Fin Δ.size}

@[simp] theorem mem_ends : x ∈ Δ.ends y ↔ Δ.piece x = Δ.piece y := Iff.rfl

/-- Some power of the first-return maps takes the pair `p` to the pair `q`. -/
def SameOrbit (Δ : Diagram) (p q : Fin Δ.size × Fin Δ.size) : Prop := ∃ t, Δ.ret^[t] p.1 = q.1 ∧ Δ.ret^[t] p.2 = q.2

theorem SameOrbit.refl (p : Fin Δ.size × Fin Δ.size) : Δ.SameOrbit p p := ⟨0, rfl, rfl⟩

theorem SameOrbit.trans {p q r : Fin Δ.size × Fin Δ.size} : Δ.SameOrbit p q → Δ.SameOrbit q r → Δ.SameOrbit p r :=
  fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨t + s, by simp only [Function.iterate_add_apply, a, b, c, d, and_self]⟩

theorem sameOrbit_iff_reflTransGen {p q : Fin Δ.size × Fin Δ.size} :
    Δ.SameOrbit p q ↔ Relation.ReflTransGen (fun p q => Δ.ret p.1 = q.1 ∧ Δ.ret p.2 = q.2) p q := by
  refine ⟨fun ⟨t, a, b⟩ => ?_, fun h => ?_⟩
  · induction t generalizing p with
    | zero => exact (Prod.ext a b : p = q) ▸ .refl
    | succ t ih => exact .head (b := (Δ.ret p.1, Δ.ret p.2)) ⟨rfl, rfl⟩ (ih ⟨t, a, b⟩ a b)
  · induction h with
    | refl => exact .refl p
    | tail _ step ih => exact ih.trans ⟨1, step⟩

@[ptime] theorem pdec_sameOrbit {A : Type} {e : A → Tree} {Δ : A → Diagram} {p q : ∀ a, Fin (Δ a).size × Fin (Δ a).size}
    (hΔ : PTime e Δ) (hp : PTime e p) (hq : PTime e q) : PDec e fun a => (Δ a).SameOrbit (p a) (q a) := by
  simp only [sameOrbit_iff_reflTransGen]
  polytime

namespace Valid

variable (h : Δ.Valid)
include h

/-! ## The first-return maps -/

theorem piece_pow (n : ℕ) : Δ.piece ((Δ.act ^ n) x) = Δ.piece ((Δ.act ^ n) y) ↔ Δ.piece x = Δ.piece y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, Perm.mul_apply, h.piece_act, ih]

theorem period_eq (same : Δ.piece x = Δ.piece y) : Δ.period x = Δ.period y :=
  (h.isLeast_period x).unique (by simpa only [same, (h.piece_pow _).2 same] using h.isLeast_period y)

theorem piece_ret (x : Fin Δ.size) : Δ.piece (Δ.ret x) = Δ.piece x := (h.isLeast_period x).1.2

theorem piece_iterate_ret (t : ℕ) (x : Fin Δ.size) : Δ.piece (Δ.ret^[t] x) = Δ.piece x :=
  congrFun (Function.iterate_invariant (g := Δ.piece) (funext h.piece_ret) t) x

theorem iterate_ret (same : Δ.piece x = Δ.piece y) (t : ℕ) : Δ.ret^[t] x = (Δ.act ^ (Δ.period y * t)) x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih ((h.piece_ret x).trans same), Nat.mul_succ, pow_add, ret, h.period_eq same]
    rfl

theorem sameOrbit_symm {p q : Fin Δ.size × Fin Δ.size} : Δ.SameOrbit p q → Δ.SameOrbit q p := fun ⟨t, a, b⟩ => by
  have back (x : Fin Δ.size) : Δ.ret^[(orderOf Δ.act - 1) * t] (Δ.ret^[t] x) = x := by
    rw [← Function.iterate_add_apply, ← Nat.add_one_mul, Nat.sub_add_cancel (orderOf_pos _), h.iterate_ret rfl,
      Nat.mul_left_comm, pow_mul, pow_orderOf_eq_one, one_pow, Perm.one_apply]
  exact ⟨_, a ▸ back p.1, b ▸ back p.2⟩

/-- A map of some ends of one piece is a power of the first-return map if it is so on every two of them. -/
theorem exists_iterate_ret {s : Set (Fin Δ.size)} (hs : s ⊆ Δ.ends y)
    (pairs : ∀ x ∈ s, ∀ z ∈ s, Δ.SameOrbit (x, z) (ω x, ω z)) : ∃ t, ∀ x ∈ s, Δ.ret^[t] x = ω x := by
  have pow {x} (hx : x ∈ s) (t : ℕ) : Δ.ret^[t] x = ((Δ.act ^ Δ.period y) ^ t) x := by
    rw [h.iterate_ret (hs hx), pow_mul]
  obtain ⟨t, all⟩ := exists_pow_of_pairwise (Δ.act ^ Δ.period y) s ω fun x hx z hz => by
    simpa only [SameOrbit, pow hx, pow hz] using pairs x hx z hz
  exact ⟨t, fun x hx => (pow hx t).trans (all x hx)⟩

/-- A map that commutes with the action and respects the pieces also commutes with the first-return maps. -/
theorem map_ret (act : ∀ x, η (Δ.act x) = Δ.act (η x))
    (piece : ∀ x y, Δ.piece (η x) = Δ.piece (η y) ↔ Δ.piece x = Δ.piece y) (x : Fin Δ.size) :
    η (Δ.ret x) = Δ.ret (η x) := by
  have pow (n : ℕ) : (Δ.act ^ n) (η x) = η ((Δ.act ^ n) x) := (Function.Semiconj.iterate_right act n x).symm
  have period : Δ.period (η x) = Δ.period x :=
    (h.isLeast_period _).unique (by simpa only [pow, piece] using h.isLeast_period x)
  rw [ret, ret, period, pow]

/-! ## The groupoid -/

/-- Only the values on the piece matter. -/
theorem iso_congr (iso : Δ.Iso y ω) (eq : ∀ x ∈ Δ.ends y, ω x = ω' x) : Δ.Iso y ω' where
  bijOn := eq y rfl ▸ iso.bijOn.congr eq
  type x hx := eq x hx ▸ iso.type x hx
  ret x hx := eq x hx ▸ eq _ ((h.piece_ret x).trans hx) ▸ iso.ret x hx
  coset rigid :=
    let ⟨σ, mem, t, all⟩ := iso.coset rigid
    ⟨σ, mem, t, fun x hx => eq x hx ▸ all x hx⟩

theorem iso_id (y : Fin Δ.size) : Δ.Iso y id :=
  let ⟨_, iso, inverse⟩ := h.iso_inv (h.iso_act y)
  h.iso_congr (h.iso_comp (h.iso_act y) iso) inverse

theorem iso_pow (y : Fin Δ.size) (n : ℕ) : Δ.Iso y ⇑(Δ.act ^ n) := by
  induction n with
  | zero => exact h.iso_id y
  | succ n ih => rw [pow_succ']; exact (h.iso_comp ih (h.iso_act _) :)

theorem iso_iterate_ret (y : Fin Δ.size) (t : ℕ) : Δ.Iso y Δ.ret^[t] :=
  h.iso_congr (h.iso_pow y _) fun _ hx => (h.iterate_ret hx t).symm

theorem map_iterate_ret (iso : Δ.Iso y ω) (hx : x ∈ Δ.ends y) (t : ℕ) : ω (Δ.ret^[t] x) = Δ.ret^[t] (ω x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, ih ((h.piece_ret x).trans hx), iso.ret x hx]; rfl

/-- The two classes match if and only if some symmetry of the diagram exchanges them. -/
theorem matches_iff : Δ.Matches ↔ ∃ η : Perm (Fin Δ.size), ∀ x, Δ.first (η x) = (!Δ.first x) ∧ Δ.Fits η x := by
  refine ⟨fun ⟨η, bij, fits⟩ => ?_,
    fun ⟨η, all⟩ => ⟨η, ⟨fun x hx => ?_, η.injective.injOn, fun y hy => ?_⟩, fun x _ => (all x).2⟩⟩
  rotate_left
  · simpa [(all x).1] using hx
  · obtain ⟨x, rfl⟩ := η.surjective y
    exact ⟨x, by simpa [(all x).1] using hy, rfl⟩
  -- The symmetry `θ` is `η` on the first class, and its inverse on the second.
  have second (y) (hy : ¬ Δ.first y = true) : ∃ x, Δ.first x = true ∧ η x = y := bij.surjOn (by simpa using hy)
  have out {x} (hx : Δ.first x = true) : Δ.first (η x) = false := bij.mapsTo hx
  obtain ⟨θ, there, back⟩ : ∃ θ : Fin Δ.size → Fin Δ.size,
      (∀ {x}, Δ.first x = true → θ x = η x) ∧ ∀ {x}, Δ.first x = true → θ (η x) = x := by
    choose inv first inverse using second
    refine ⟨fun x => if hx : Δ.first x = true then η x else inv x hx, fun hx => dite_eq_left hx, fun {x} hx => ?_⟩
    have ne : ¬ Δ.first (η x) = true := by simp [out hx]
    exact (dite_eq_right ne).trans (bij.injOn (first _ ne) hx (inverse _ ne))
  have involutive : Function.Involutive θ := fun y => by
    by_cases hy : Δ.first y = true
    · rw [there hy, back hy]
    · obtain ⟨x, hx, rfl⟩ := second y hy
      rw [back hx, there hx]
  suffices ∀ y, Δ.first (θ y) = (!Δ.first y) ∧ Δ.Fits θ y from ⟨involutive.toPerm, this⟩
  intro y
  by_cases hy : Δ.first y = true
  · obtain ⟨act, opp, screw, iso⟩ := fits y hy
    refine ⟨by simp [there hy, out hy, hy], ?_, ?_, ?_,
      h.iso_congr iso fun z hz => (there ((h.first_eq hz).trans hy)).symm⟩
    · rw [there ((h.first_act y).trans hy), there hy, act]
    · rw [there ((h.first_opp y).trans hy), there hy, opp]
    · rw [there hy, screw]
  obtain ⟨x, hx, rfl⟩ := second y hy
  obtain ⟨act, opp, screw, iso⟩ := fits x hx
  obtain ⟨ω, iso', inverse⟩ := h.iso_inv iso
  refine ⟨by simp [back hx, out hx, hx], ?_, ?_, ?_, h.iso_congr iso' fun w hw => ?_⟩
  · rw [← act, back ((h.first_act x).trans hx), back hx]
  · rw [← opp, back ((h.first_opp x).trans hx), back hx]
  · rw [back hx, screw]
  · obtain ⟨z, hz, rfl⟩ := iso.bijOn.surjOn hw
    rw [inverse z hz, back ((h.first_eq hz).trans hx)]

end Valid

end Diagram

end MappingClasses
