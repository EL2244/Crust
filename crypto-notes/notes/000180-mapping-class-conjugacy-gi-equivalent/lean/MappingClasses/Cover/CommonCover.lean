import MappingClasses.Cover.Recognition

/-!
# Common covers

Any two surfaces have a common cover, and a class lifts to every cover of its source. So the product of any two lifts is
again a lift, of a class between larger surfaces. The paper has no need of this. It lets our algorithms multiply any two
members of `Lift`, without keeping track of their surfaces.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {γ : Perm Cusp}

open Triangulation

/-- A member of the modular group is a lift of a renumbering of the edges, on any surface. -/
theorem modular.exists_isLift (h : γ ∈ modular) (T : Triangulation) : ∃ T', T'.size = T.size ∧ IsLift T T' γ := by
  have h' := inv_mem h
  have rev {x y z : Cusp} (t : FareyTriangle x y z) := T.under_rev (t.1.map h')
  have next {x y z : Cusp} (t : FareyTriangle x y z) := T.under_next (t.map h')
  obtain ⟨T', size, under⟩ := exists_under_eq_iff (fun x y => T.under (γ⁻¹ x) (γ⁻¹ y)) (Set.toFinite _)
    (fun t t' eq => by rw [rev t, rev t', next t, next t', eq]; exact ⟨rfl, rfl⟩)
    fun t => by rw [rev t, next t]; exact ⟨T.rev_ne _, T.next_ne _⟩
  refine ⟨T', ?_, (modular.preservesOrder h ·), fun δ => ?_⟩
  · rw [size, Set.eq_univ_of_forall (s := {l | ∃ x y, Farey x y ∧ T.under (γ⁻¹ x) (γ⁻¹ y) = l}) fun e =>
      let ⟨x, y, k⟩ := T.exists_over e; ⟨γ x, γ y, k.farey.map h, by simpa using k.under_eq⟩]
    simp
  · rw [mem_deck_iff (farey_base.map h), mem_deck_iff farey_base, Subgroup.mul_mem_cancel_right _ h',
      Subgroup.mul_mem_cancel_left _ h]
    exact and_congr_right fun hδ => by simpa using under ((farey_base.map hδ).map h) (farey_base.map h)

/-- There is a surface, such as the punctured torus. -/
private theorem nonempty_triangulation : Nonempty Triangulation := .intro
  { size := 6
    rev := Equiv.addRight 3
    next := Equiv.addRight 4
    size_pos := by decide
    rev_rev := by decide
    rev_ne := by decide
    next_next_next := by decide
    next_ne := by decide
    connected := fun e e' => by
      obtain ⟨n, -, rfl⟩ : ∃ n < 6, (· + 3 + 4)^[n] e = e' := by revert e e'; decide
      induction n with
      | zero => exact .refl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (ih.tail (.inl rfl)).tail (.inr rfl) }

theorem modular_le_lifts : modular ≤ lifts := fun _ h =>
  let ⟨_, _, k⟩ := modular.exists_isLift h nonempty_triangulation.some
  k.mem_lifts

/-- Any two surfaces have a common cover. -/
theorem Triangulation.exists_deck_eq_inf (T T' : Triangulation) : ∃ U : Triangulation, U.deck = T.deck ⊓ T'.deck := by
  obtain ⟨U, -, under⟩ := exists_under_eq_iff (fun x y => (T.under x y, T'.under x y)) (Set.toFinite _)
    (fun t t' eq => by simpa [under_rev t.1, under_rev t'.1, under_next t, under_next t'] using eq)
    fun t => by simp [under_rev t.1, under_next t, rev_ne, next_ne]
  refine ⟨U, Subgroup.ext fun γ => ?_⟩
  simp only [Subgroup.mem_inf, mem_deck_iff farey_base, ← and_and_left]
  exact and_congr_right fun h => (under (farey_base.map h) farey_base).trans Prod.ext_iff

/-- A class lifts to every cover of its source. -/
theorem IsLift.exists_of_deck_le {T T' U : Triangulation} {φ : Perm Cusp} (h : IsLift T T' φ) (le : U.deck ≤ T.deck) :
    ∃ U', IsLift U U' φ := by
  let G := U.deck.comap (MulAut.conj φ).symm.toMonoidHom
  have mem {γ : Perm Cusp} : γ ∈ G ↔ φ⁻¹ * γ * φ ∈ U.deck := .rfl
  have sub : G ≤ T'.deck := fun γ k => by simpa [mul_assoc] using h.conj_mem (le (mem.1 k))
  -- The cosets of `U.deck` in the modular group are represented by the edges of `U`.
  let coset (d : Fin U.size) := φ * ofEdge (U.liftEdge d).1 (U.liftEdge d).2 * φ⁻¹
  obtain ⟨U', deck⟩ := exists_deck_eq (sub.trans deck_le_modular) (fun _ k => eq_one_of_pow_eq_one (sub k) (by decide))
    ⟨_, Set.finite_range fun i : Fin U.size × Fin T'.size => (T'.liftEdge i.2).map (coset i.1) (coset i.1),
        fun x y e => by
      obtain ⟨δ, hδ, hx, hy⟩ := (T'.over_under e).exists_deck (T'.over_liftEdge _)
      obtain ⟨β, hβ, eq⟩ : ∃ β ∈ modular, β = φ⁻¹ * δ⁻¹ * φ := ⟨_, deck_le_modular (h.inv_conj_mem (inv_mem hδ)), rfl⟩
      obtain ⟨u, hu, h₁, h₂⟩ := (U.over_under (farey_base.map hβ)).exists_deck (U.over_liftEdge _)
      have rep : coset (U.under (β ⊤) (β 0)) = φ * (u * β) * φ⁻¹ := by
        rw [← modular.ofEdge_eq (mul_mem (deck_le_modular hu) hβ), Perm.mul_apply, Perm.mul_apply, h₁, h₂]
      refine ⟨φ * u * φ⁻¹, mem.2 (by simpa [mul_assoc] using hu), (U.under (β ⊤) (β 0), T'.under x y), ?_⟩
      simp only [Prod.map, rep, ← hx, ← hy]
      simp [eq]⟩
  exact ⟨U', h.ccw, fun γ => by simp [deck, mem, mul_assoc]⟩

/-- The lifts of all classes between all punctured surfaces form a group. -/
theorem mem_lifts_iff {φ : Perm Cusp} : φ ∈ lifts ↔ ∃ T T', IsLift T T' φ := by
  refine ⟨fun h => ?_, fun ⟨_, _, h⟩ => h.mem_lifts⟩
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨_, _, .one nonempty_triangulation.some⟩
  | inv _ _ ih => exact let ⟨_, _, h⟩ := ih; ⟨_, _, h.inv⟩
  | mul φ ψ _ _ hφ hψ =>
    obtain ⟨T, _, hφ⟩ := hφ
    obtain ⟨_, T', hψ⟩ := hψ
    obtain ⟨U, eq⟩ := T.exists_deck_eq_inf T'
    obtain ⟨W, hφ⟩ := hφ.exists_of_deck_le (eq.trans_le inf_le_left)
    obtain ⟨V, hψ⟩ := hψ.inv.exists_of_deck_le (eq.trans_le inf_le_right)
    exact ⟨V, W, hφ.mul (by simpa using hψ.inv)⟩

end MappingClasses
