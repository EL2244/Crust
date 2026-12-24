import MappingClasses.Groups.Stokes

/-!
# The degree of a map between surfaces

We call a homomorphism between deck groups *peripheral* if it takes peripheral loops to peripheral loops. Such a
homomorphism induces a map of the cusps. Every puncture has the same number `d` of preimages, and the triangles, counted
with the orientations of their images, cover the target `d` times. The proof applies Stokes's theorem to both surfaces.
We measure *area* by `size`, which is three times the number of triangles.
-/

noncomputable section

namespace MappingClasses

open Equiv Finset

/-- `h` is a homomorphism between the deck groups that takes peripheral loops to peripheral loops, with their
direction. -/
structure IsPeripheralHom (T T' : Triangulation) (h : Perm Cusp → Perm Cusp) : Prop where
  mem : ∀ γ ∈ T.deck, h γ ∈ T'.deck
  mul : ∀ γ ∈ T.deck, ∀ δ ∈ T.deck, h (γ * δ) = h γ * h δ
  loop : ∀ p, ∃ p', h (T.loop p) = T'.loop p'

variable {T T' : Triangulation} {h : Perm Cusp → Perm Cusp} {γ : Perm Cusp} {s s' : Finset Cusp}

open Classical in
/-- The orientation of the image under `φ` of the triangle on the left of `e`. -/
def Domain.orientation (D : Domain T) (φ : Cusp → Cusp) (e : Fin T.size) : ℤ :=
  if Ccw (φ (D.corner e)) (φ (D.corner (T.next e))) (φ (D.corner (T.next (T.next e)))) then 1
  else if Ccw (φ (D.corner (T.next e))) (φ (D.corner e)) (φ (D.corner (T.next (T.next e)))) then -1 else 0

theorem Domain.orientation_le (D : Domain T) (φ : Cusp → Cusp) (e : Fin T.size) : D.orientation φ e ≤ 1 := by
  unfold orientation
  split_ifs <;> omega

/-- The signed area is a sum over the sides of the triangles. -/
theorem Domain.sum_orientation (D : Domain T) (φ : Cusp → Cusp) :
    ∑ e, D.orientation φ e = 3 * ∑ e, ascent (φ (D.corner e)) (φ (D.corner (T.next e))) := by
  have once := Equiv.sum_comp T.next fun e => ascent (φ (D.corner e)) (φ (D.corner (T.next e)))
  have twice := Equiv.sum_comp T.next fun e => ascent (φ (D.corner (T.next e))) (φ (D.corner (T.next (T.next e))))
  simp only [T.next_next_next] at twice
  simp only [orientation, ← sum_ascent, sum_add_distrib]
  omega

namespace IsPeripheralHom

private theorem loop_apply (mem : ∀ γ ∈ T.deck, h γ ∈ T'.deck) (mul : ∀ γ ∈ T.deck, ∀ δ ∈ T.deck, h (γ * δ) = h γ * h δ)
    (hγ : γ ∈ T.deck) {p p' : Cusp} (eq : h (T.loop p) = T'.loop p') : h (T.loop (γ p)) = T'.loop (h γ p') := by
  rw [T'.loop_deck_apply (mem γ hγ), eq_mul_inv_iff_mul_eq, ← eq, ← mul _ (T.loop_mem _) _ hγ,
    ← mul _ hγ _ (T.loop_mem _), T.loop_deck_apply hγ, inv_mul_cancel_right]

/-- It is enough to look at one cusp over each puncture. -/
theorem of_orbits (mem : ∀ γ ∈ T.deck, h γ ∈ T'.deck) (mul : ∀ γ ∈ T.deck, ∀ δ ∈ T.deck, h (γ * δ) = h γ * h δ)
    (loop : ∀ p, ∃ γ ∈ T.deck, ∃ p', h (T.loop (γ p)) = T'.loop p') : IsPeripheralHom T T' h :=
  ⟨mem, mul, fun p =>
    let ⟨γ, hγ, p', eq⟩ := loop p
    ⟨h γ⁻¹ p', by simpa using loop_apply mem mul (inv_mem hγ) eq⟩⟩

/-- The map of the cusps. -/
def onCusps (hh : IsPeripheralHom T T' h) (p : Cusp) : Cusp := (hh.loop p).choose

theorem map_loop (hh : IsPeripheralHom T T' h) (p : Cusp) : h (T.loop p) = T'.loop (hh.onCusps p) :=
  (hh.loop p).choose_spec

theorem onCusps_apply (hh : IsPeripheralHom T T' h) (hγ : γ ∈ T.deck) (p : Cusp) :
    hh.onCusps (γ p) = h γ (hh.onCusps p) :=
  T'.loop_injective ((hh.map_loop _).symm.trans (loop_apply hh.mem hh.mul hγ (hh.map_loop p)))

/-- All punctures have the same number of preimages, because the only relation between their loops in homology is that
the sum is zero. -/
theorem exists_degree (hh : IsPeripheralHom T T' h) (hs : T.IsTransversal s) :
    ∃ d, 0 < d ∧ ∀ x, (s.filter fun p => T'.puncture (hh.onCusps p) = T'.puncture x).card = d := by
  obtain ⟨q, ⟨mem, -⟩, -⟩ := hs ⊤
  refine ⟨(s.filter fun p => T'.puncture (hh.onCusps p) = T'.puncture (hh.onCusps q)).card,
    card_pos.2 ⟨q, mem_filter.2 ⟨mem, rfl⟩⟩, fun x => ?_⟩
  induction farey_connected (hh.onCusps q) x with
  | refl => rfl
  | tail _ edge ih =>
    obtain ⟨χ, mul, loop⟩ := T'.exists_count_crossings edge
    have := hs.sum_loop_eq_zero (χ := fun γ => χ (h γ)) fun γ hγ δ hδ => by
      simp only [hh.mul γ hγ δ hδ, mul _ (hh.mem γ hγ) _ (hh.mem δ hδ)]
    simp only [hh.map_loop, loop, sum_sub_distrib, sum_boole] at this
    omega

/-- The signed area of the image is the degree times the area of the target. -/
theorem sum_orientation (hh : IsPeripheralHom T T' h) (hs : T.IsTransversal s) {d : ℕ}
    (degree : ∀ x, (s.filter fun p => T'.puncture (hh.onCusps p) = T'.puncture x).card = d) (D : Domain T) :
    ∑ e, D.orientation hh.onCusps e = d * T'.size := by
  obtain ⟨D', -⟩ := T'.exists_isPolygon
  obtain ⟨s', hs'⟩ := T'.exists_isTransversal
  obtain ⟨k, hk, change⟩ := T'.exists_isCharge_ascent
  have target : T'.size = 3 * -∑ p ∈ s', k (T'.loop p) p := by
    rw [← hk.stokes D' hs' ascent_swap change, ← D'.sum_orientation fun x => x]
    simp [Domain.orientation, (D'.triangle _).ccw]
  have pulled : T.IsCharge fun γ x => k (h γ) (hh.onCusps x) := fun γ hγ δ hδ x => by
    simp only [hh.mul γ hγ δ hδ, hk _ (hh.mem γ hγ) _ (hh.mem δ hδ), hh.onCusps_apply hδ]
  have source := pulled.stokes D hs (ρ := fun x y => ascent (hh.onCusps x) (hh.onCusps y)) (fun _ _ => ascent_swap _ _)
    fun γ hγ x y => by simp only [hh.onCusps_apply hγ, change _ (hh.mem γ hγ)]
  have count : ∑ p ∈ s, k (h (T.loop p)) (hh.onCusps p) = d * ∑ p ∈ s', k (T'.loop p) p := by
    simp only [hh.map_loop]
    rw [sum_congr rfl fun p _ =>
        (hs'.sum_ite (f := fun q => k (T'.loop q) q) (x := hh.onCusps p) fun _ => hk.loop_eq).symm,
      sum_comm, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    simp only [eq_comm (a := T'.puncture q)]
    rw [← sum_filter, sum_const, degree, nsmul_eq_mul]
  rw [D.sum_orientation, source, count, target]
  ring

end IsPeripheralHom

end MappingClasses
