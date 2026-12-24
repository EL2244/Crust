import MappingClasses.Gluing.Atlas

/-!
# Describing a class by what it does at the ends

The restrictions of a class to the pieces determine it only up to a multitwist (Fact 7.6). The paper keeps track of that
multitwist. We instead record the twisting in the choice of lifts of the restrictions.

For each curve, take one lift of the class that maps the chosen lift of the curve to the chosen lift of its image, and
restrict it to the regions on both sides. This gives a lift `G x` of a restriction for each end `x`. We call these lifts
the *seams* of the class. They compose as the classes do, and they determine the class. To add a *turn* at an end is to
multiply `G x` by the loop around the image of that end. Seams are unique, except that one can add turns on one side of
a curve and take as many away on the other, and can add any number at a puncture of the surface.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Atlas

variable {I I' I'' E E' E'' π π' π'' : Type} [Group π] [Group π'] [Group π'']
  {piece : I → Triangulation} {pieceOf : E → I} {cusp : E → Cusp} {opp : E → E}
  {piece' : I' → Triangulation} {pieceOf' : E' → I'} {cusp' : E' → Cusp} {opp' : E' → E'}
  {piece'' : I'' → Triangulation} {pieceOf'' : E'' → I''} {cusp'' : E'' → Cusp} {opp'' : E'' → E''}

/-- The map `Φ` has the seams `G`. It takes each end `x` to the end `η x`, and one of its lifts acts as `G x` and as
`G (opp x)` on the two sides of the curve. -/
structure HasSeams (A : Atlas piece pieceOf cusp opp π) (A' : Atlas piece' pieceOf' cusp' opp' π') (Φ : π → π')
    (η : E → E') (G : E → Perm Cusp) : Prop where
  map_opp : ∀ x, η (opp x) = opp' (η x)
  map_cusp : ∀ x, G x (cusp x) = cusp' (η x)
  restricts : ∃ c : E → π', (∀ x, A.Restricts A' Φ (pieceOf x) (pieceOf' (η x)) (G x) (c x)) ∧
    ∀ x, opp x ≠ x → opp' (η x) ≠ η x ∧ Φ (A.door x) * c (opp x) = c x * A'.door (η x)

/-- The loop of a piece around one of its ends. -/
abbrev loop (_ : Atlas piece pieceOf cusp opp π) (x : E) : Perm Cusp := (piece (pieceOf x)).loop (cusp x)

variable {A : Atlas piece pieceOf cusp opp π} {A' : Atlas piece' pieceOf' cusp' opp' π'}
  {A'' : Atlas piece'' pieceOf'' cusp'' opp'' π''} {η : E → E'} {η' : E' → E''} {G H : E → Perm Cusp}
  {G' : E' → Perm Cusp}

/-- A map that takes pieces to pieces has seams. -/
theorem exists_hasSeams {Φ : π →* π'} (restricts : ∀ i, ∃ j u c, A.Restricts A' Φ i j u c)
    (side : ∀ x, IsConj (A'.side (η x)) (Φ (A.side x))) (map_opp : ∀ x, η (opp x) = opp' (η x))
    (inj : Function.Injective η) : ∃ G, A.HasSeams A' Φ η G := by
  classical
  -- Lift the restriction at each end separately.
  have (x : E) : ∃ u c, A.Restricts A' Φ (pieceOf x) (pieceOf' (η x)) u c ∧ u (cusp x) = cusp' (η x) := by
    obtain ⟨j, u, c, h⟩ := restricts (pieceOf x)
    obtain ⟨rfl, δ, hδ, hu⟩ := h.map_end (side x)
    exact ⟨_, _, h.deck_mul hδ, hu⟩
  choose u c h hu using this
  -- The lifts on the two sides of a curve fit together up to `k` turns, which we remove on one side.
  have (x : E) : ∃ k : ℤ, opp x ≠ x → Φ (A.door x) = c x * A'.side (η x) ^ k * A'.door (η x) * (c (opp x))⁻¹ := by
    by_cases ne : opp x = x
    · exact ⟨0, fun h => absurd ne h⟩
    have conj := congrArg Φ (A.door_conj ne)
    simp only [map_mul, map_inv, (h _).map_side (hu _)] at conj
    obtain ⟨-, k, hk⟩ := A'.eq_zpow_mul_door (x := η x) (e := (c x)⁻¹ * Φ (A.door x) * c (opp x)) <| calc
      _ = (c x)⁻¹ * (Φ (A.door x) * (c (opp x) * A'.side (η (opp x)) * (c (opp x))⁻¹) * (Φ (A.door x))⁻¹) * c x := by
        rw [map_opp]; group
      _ = _ := by rw [conj]; group
    exact ⟨k, fun _ => by rw [mul_assoc (c x), ← hk]; group⟩
  choose k hk using this
  obtain ⟨S, hS⟩ := A.exists_orientation
  let n (x : E) : ℤ := if S x then -k x else 0
  refine ⟨fun x => A'.loop (η x) ^ n x * u x, map_opp, fun x => ?_, _, fun x => (h x).loop_mul (n x), fun x ne => ?_⟩
  · rw [Perm.mul_apply, hu, Triangulation.zpow_loop_apply_self]
  refine ⟨map_opp x ▸ inj.ne ne, ?_⟩
  by_cases s : S x <;> simp only [n, hS x ne, s, ite_true, ite_false, not_true, not_false_iff, neg_neg]
  · rw [hk x ne]
    simp
  · have back := hk (opp x) (by rwa [A.opp_opp, ne_comm])
    rw [A.opp_opp, A.door_opp, map_inv, inv_eq_iff_eq_inv] at back
    rw [back, map_opp, A'.door_opp]
    simp [mul_assoc]

namespace HasSeams

theorem isLift {Φ : π → π'} (h : A.HasSeams A' Φ η G) (x : E) :
    IsLift (piece (pieceOf x)) (piece' (pieceOf' (η x))) (G x) :=
  let ⟨_, r, _⟩ := h.restricts
  (r x).isLift

theorem mem {Φ : π → π'} {x : E} {j : I'} {u : Perm Cusp} {c : π'} (h : A.HasSeams A' Φ η G)
    (hu : A.Restricts A' Φ (pieceOf x) j u c) : G x * u⁻¹ ∈ (piece' j).deck :=
  let ⟨_, r, _⟩ := h.restricts
  (hu.unique (r x)).2.1

theorem mul_loop_zpow {Φ : π → π'} (h : A.HasSeams A' Φ η G) (x : E) (k : ℤ) :
    G x * A.loop x ^ k = A'.loop (η x) ^ k * G x := by
  rw [loop, loop, ← h.map_cusp, (h.isLift x).loop_apply, conj_zpow, inv_mul_cancel_right]

theorem congr {Φ : π → π'} {ζ : E → E'} (h : A.HasSeams A' Φ η G) (ends : ∀ x, η x = ζ x) (lifts : ∀ x, G x = H x) :
    A.HasSeams A' Φ ζ H := funext ends ▸ funext lifts ▸ h

theorem id (A : Atlas piece pieceOf cusp opp π) : A.HasSeams A id id fun _ => 1 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => 1, fun _ => .id A _, fun _ ne => ⟨ne, by simp⟩⟩

/-- The seams of a product are the products of the seams. -/
theorem comp {Φ : π → π'} {Ψ : π' →* π''} (h' : A'.HasSeams A'' Ψ η' G') (h : A.HasSeams A' Φ η G) :
    A.HasSeams A'' (Ψ ∘ Φ) (η' ∘ η) fun x => G' (η x) * G x := by
  obtain ⟨c, r, door⟩ := h.restricts
  obtain ⟨c', r', door'⟩ := h'.restricts
  refine ⟨fun x => by simp [h.map_opp, h'.map_opp], fun x => by simp [h.map_cusp, h'.map_cusp], _,
    fun x => (r' (η x)).comp (r x), fun x ne => ?_⟩
  obtain ⟨ne', eq⟩ := door x ne
  obtain ⟨ne'', eq'⟩ := door' _ ne'
  refine ⟨ne'', ?_⟩
  simp only [Function.comp_apply]
  rw [← mul_assoc, ← map_mul, eq, map_mul, mul_assoc, h.map_opp, eq', mul_assoc]

theorem inner {Φ Φ' : π → π'} {z : π'} (h : A.HasSeams A' Φ η G) (eq : ∀ a, Φ' a = z * Φ a * z⁻¹) :
    A.HasSeams A' Φ' η G :=
  let ⟨_, r, door⟩ := h.restricts
  ⟨h.map_opp, h.map_cusp, _, fun x => (r x).inner eq, fun x ne =>
    ⟨(door x ne).1, by simp [eq, mul_assoc, (door x ne).2]⟩⟩

/-- The seams of a map are unique, up to moving turns from one side of a curve to the other. -/
theorem exists_turns {Φ : π → π'} (h : A.HasSeams A' Φ η G) (h' : A.HasSeams A' Φ η H) :
    ∃ n : E → ℤ, (∀ x, H x = A'.loop (η x) ^ n x * G x) ∧ ∀ x, opp x ≠ x → n x + n (opp x) = 0 := by
  obtain ⟨c, r, door⟩ := h.restricts
  obtain ⟨c', r', door'⟩ := h'.restricts
  choose n hG hc using fun x => (r x).exists_turns (h.map_cusp x) (r' x) (h'.map_cusp x)
  refine ⟨n, hG, fun x ne => ?_⟩
  obtain ⟨ne', eq⟩ := door' x ne
  rw [hc, hc, ← mul_assoc, (door x ne).2, mul_assoc, mul_assoc, h.map_opp, A'.door_mul_zpow ne'] at eq
  have := A'.side_zpow_injective _ (mul_right_cancel (mul_left_cancel eq))
  omega

/-- Turns can be moved from one side of a curve to the other. -/
theorem move_turns {Φ : π → π'} (h : A.HasSeams A' Φ η G) {n : E → ℤ}
    (balanced : ∀ x, opp x ≠ x → n x + n (opp x) = 0) : A.HasSeams A' Φ η fun x => A'.loop (η x) ^ n x * G x := by
  obtain ⟨c, r, door⟩ := h.restricts
  refine ⟨h.map_opp, fun x => ?_, _, fun x => (r x).loop_mul (n x), fun x ne => ⟨(door x ne).1, ?_⟩⟩
  · rw [Perm.mul_apply, h.map_cusp, Triangulation.zpow_loop_apply_self]
  · rw [← mul_assoc, (door x ne).2, mul_assoc, mul_assoc, h.map_opp, A'.door_mul_zpow (door x ne).1,
      show - -n (opp x) = -n x by have := balanced x ne; omega]

/-- **The seams determine a map,** up to an inner automorphism. This takes the place of Fact 7.6. -/
theorem exists_inner [Nonempty I] {Φ Φ' : π →* π'} (h : A.HasSeams A' Φ η G) (h' : A.HasSeams A' Φ' η G) :
    ∃ z, ∀ a, Φ' a = z * Φ a * z⁻¹ := by
  obtain ⟨c, r, door⟩ := h.restricts
  obtain ⟨c', r', door'⟩ := h'.restricts
  obtain ⟨x₀, -⟩ := A.exists_end (Classical.choice ‹_›) ⊤
  -- `Agree i t` says that on the chart `i` the two maps differ by conjugation with `t`. This determines `t`.
  let Agree (i : I) (t : π') : Prop := ∀ g ∈ (piece i).deck, Φ' (A.chart i g) = t * Φ (A.chart i g) * t⁻¹
  have agree_iff (x : E) (t : π') : Agree (pieceOf x) t ↔ t * c x = c' x := by
    refine ⟨fun agree => (r' x).translate_eq ⟨(r x).isLift, fun g hg => ?_⟩, fun eq g hg => ?_⟩
    · rw [agree g hg, (r x).eq g hg]
      simp only [mul_assoc, mul_inv_rev]
    · rw [(r x).eq g hg, (r' x).eq g hg, ← eq]
      simp only [mul_assoc, mul_inv_rev]
  -- The conjugating element is the same on neighbouring regions, and hence on all.
  refine ⟨c' x₀ * (c x₀)⁻¹, fun a => ?_⟩
  generalize hz : c' x₀ * (c x₀)⁻¹ = z
  have all := A.connected (fun i a => Agree i ((Φ' a)⁻¹ * z * Φ a)) (fun i a g hg agree => ?_)
    (fun x a e he agree => ?_) (pieceOf x₀) 1 (pieceOf x₀) a ((agree_iff ..).2 (by simp [← hz]))
  · have eq : (Φ' a)⁻¹ * z * Φ a = z := (eq_mul_inv_of_mul_eq ((agree_iff ..).1 all)).trans hz
    calc Φ' a = z * Φ a * ((Φ' a)⁻¹ * z * Φ a)⁻¹ := by group
      _ = _ := by rw [eq]
  · rwa [show (Φ' (a * A.chart i g))⁻¹ * z * Φ (a * A.chart i g) = (Φ' a)⁻¹ * z * Φ a by
      rw [map_mul, map_mul, agree g hg]; group]
  · obtain ⟨ne, k, rfl⟩ := A.eq_zpow_mul_door he
    rw [agree_iff, ← A.chart_loop_zpow]
    simp only [map_mul]
    rw [agree _ (zpow_mem (Triangulation.loop_mem ..) k), eq_mul_inv_of_mul_eq (door x ne).2,
      eq_mul_inv_of_mul_eq (door' x ne).2, ← (agree_iff ..).1 agree]
    simp [mul_assoc]

end HasSeams

/-! ## Instructions for gluing -/

/-- The classes `ψ i` from the pieces `i` to the pieces `σ i` fit together. They induce the map `η` on the ends, and
`G x` is a lift at the end `x`. -/
structure IsGluing (A : Atlas piece pieceOf cusp opp π) (A' : Atlas piece' pieceOf' cusp' opp' π') (σ : I → I')
    (ψ : I → Perm Cusp) (η : E → E') (G : E → Perm Cusp) : Prop where
  isLift : ∀ i, IsLift (piece i) (piece' (σ i)) (ψ i)
  map_opp : ∀ x, η (opp x) = opp' (η x)
  map_piece : ∀ x, pieceOf' (η x) = σ (pieceOf x)
  map_cusp : ∀ x, G x (cusp x) = cusp' (η x)
  mem : ∀ x, G x * (ψ (pieceOf x))⁻¹ ∈ (piece' (σ (pieceOf x))).deck

variable {σ : I → I'} {ψ : I → Perm Cusp}

variable (A A') in
/-- Classes of the pieces fit together if they take the two sides of each curve to the two sides of a curve. -/
theorem exists_isGluing (isLift : ∀ i, IsLift (piece i) (piece' (σ i)) (ψ i)) (map_opp : ∀ x, η (opp x) = opp' (η x))
    (map_piece : ∀ x, pieceOf' (η x) = σ (pieceOf x))
    (ends : ∀ x, (piece' (σ (pieceOf x))).puncture (ψ (pieceOf x) (cusp x)) =
      (piece' (σ (pieceOf x))).puncture (cusp' (η x))) : ∃ G, A.IsGluing A' σ ψ η G := by
  choose δ mem near using fun x => Triangulation.puncture_eq_iff.1 (ends x)
  exact ⟨fun x => δ x * ψ (pieceOf x), isLift, map_opp, map_piece, near, by simpa using mem⟩

theorem IsGluing.isLift_end (h : A.IsGluing A' σ ψ η G) (x : E) :
    IsLift (piece (pieceOf x)) (piece' (pieceOf' (η x))) (G x) := by
  simpa [h.map_piece] using (h.isLift (pieceOf x)).deck_mul (h.mem x)

/-- They can be glued with any amount of twisting. -/
theorem IsGluing.loop_mul (h : A.IsGluing A' σ ψ η G) (n : E → ℤ) :
    A.IsGluing A' σ ψ η fun x => A'.loop (η x) ^ n x * G x := by
  refine ⟨h.isLift, h.map_opp, h.map_piece, fun x => ?_, fun x => ?_⟩
  · rw [Perm.mul_apply, h.map_cusp, Triangulation.zpow_loop_apply_self]
  · rw [mul_assoc, loop, h.map_piece]
    exact mul_mem (zpow_mem (Triangulation.loop_mem ..) _) (h.mem x)

end Atlas

end MappingClasses
