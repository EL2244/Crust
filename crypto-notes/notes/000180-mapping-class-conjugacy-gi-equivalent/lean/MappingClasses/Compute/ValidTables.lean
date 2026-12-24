import MappingClasses.Compute.LiftCode

/-!
# Recognizing the code of a lift

An algorithm that is stopped by its clock (`CanFind.of_ptime`) may print nonsense, so we must be able to tell the code
of a lift from other strings. A table whose triples are positively oriented and fit together describes a map that
preserves the cyclic order. If two such maps are inverse to each other, then they are lifts of maps between two finite
covers of any surface that we choose.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Compressed

namespace Table

variable {M : Table} {f : Cusp → Cusp}

/-- The triples are positively oriented, the automaton respects the relations `S² = N³ = 1`, and neighbouring triples
fit together. -/
def Valid (M : Table) : Prop := ∀ i, Ccw (M.image i).1 (M.image i).2.1 (M.image i).2.2 ∧
  M.step (M.step i true) true = i ∧ M.step (M.step (M.step i false) false) false = i ∧
  M.transition i false (M.image (M.step i false)).2.2 = (M.image i).1 ∧
  ∀ g, M.transition i g (M.image (M.step i g)).1 = (M.image i).2.1 ∧
    M.transition i g (M.image (M.step i g)).2.1 = if g then (M.image i).1 else (M.image i).2.2

/-- The table of a map that preserves the cyclic order is valid, if all its states are reached. -/
theorem Describes.valid {state : Perm Cusp → Fin M.size} (h : M.Describes f state) (order : PreservesOrder f)
    (reached : ∀ i, ∃ γ ∈ modular, state γ = i) : M.Valid := by
  intro i
  obtain ⟨γ, hγ, rfl⟩ := reached i
  obtain ⟨μ, lays : M.Lays f μ _ _⟩ := h.congruent γ hγ
  have next g := (h.lays_step hγ lays g).2
  simp only [h.mul γ hγ, Perm.mul_apply] at next
  refine ⟨?_, ?_, ?_, μ.injective ?_, fun g => ⟨μ.injective ?_, μ.injective ?_⟩⟩
  · rw [← (modular.preservesOrder lays.1).ccw_iff]
    simpa only [lays.2] using order (fareyTriangle_base.map hγ).ccw
  · simpa [generator, S_mul_S] using (foldl_spell h.mul hγ [true, true]).symm
  · simpa [generator, ← mul_assoc N, N_mul_N_mul_N] using (foldl_spell h.mul hγ [false, false, false]).symm
  · simp [next, lays.2, generator]
  all_goals cases g <;> simp [next, lays.2, generator]

/-- The triples of a valid table can be laid out over the whole tessellation. -/
theorem Valid.describes (valid : M.Valid) :
    PreservesOrder M.eval ∧ ∃ state, M.Describes M.eval state ∧ M.image M.start = shape M.eval 1 := by
  -- A tile is a state together with a position of its triple. It is determined by its state and its first side.
  let Tile := {s : Fin M.size × Cusp × Cusp × Cusp // Congruent (M.image s.1) s.2}
  have ext : ∀ s t : Tile, s.1.1 = t.1.1 → s.1.2.1 = t.1.2.1 → s.1.2.2.1 = t.1.2.2.1 → s = t := by
    rintro ⟨⟨i, x, y, z⟩, μ, hμ, h₁, h₂, h₃⟩ ⟨⟨_, _, _, z'⟩, ν, hν, k₁, k₂, k₃⟩ ⟨⟩ ⟨⟩ ⟨⟩
    obtain rfl := modular.ext hμ hν (valid i).1.ne₁₂ (h₁.trans k₁.symm) (h₂.trans k₂.symm)
    obtain rfl : z = z' := h₃.symm.trans k₃
    rfl
  have beside : ∀ (s : Tile) (g : Bool), ∃ t : Tile, t.1.1 = M.step s.1.1 g ∧ t.1.2.1 = s.1.2.2.1 ∧
      t.1.2.2.1 = (if g then s.1.2.1 else s.1.2.2.2) ∧ (g = false → t.1.2.2.2 = s.1.2.1) := by
    rintro ⟨⟨i, t⟩, μ, hμ, h₁, h₂, h₃⟩ g
    let ν := μ * M.transition i g
    refine ⟨⟨(M.step i g, (M.image (M.step i g)).map ν (.map ν ν)), ν, mul_mem hμ (carry_mem _ _), rfl, rfl, rfl⟩, ?_⟩
    obtain ⟨-, -, -, third, sides⟩ := valid i
    cases g <;> simp [ν, sides, third, h₁, h₂, h₃]
  choose beside state first second third using beside
  -- The two moves of a tile satisfy the relations of the modular group, so every oriented edge gets a tile.
  obtain ⟨F, base, rev, next⟩ := farey_base.exists_rec (X := Tile) ⟨(M.start, M.image M.start), .refl _⟩
    (fun _ _ s => beside s true) (fun _ _ s => beside s false)
    (fun _ _ s _ => by apply ext <;> simp [state, first, second, (valid s.1.1).2.1])
    (fun _ _ _ s _ => by apply ext <;> simp [state, first, second, third, (valid s.1.1).2.2.1])
  -- The tiles of the edges that begin at a cusp `x` all have the same first corner, which we call `f x`.
  choose other edge using exists_farey
  obtain ⟨f, corner⟩ : ∃ f : Cusp → Cusp, ∀ x y, Farey x y → (F x y).1.2.1 = f x :=
    ⟨fun x => (F x (other x)).1.2.1, fun x y => (edge x).induction_around (P := fun y => (F x y).1.2.1 = _) rfl
      fun y z t => by simp [rev z x t.rotate.rotate.farey, next y z x t.rotate, next x y z t, first, second, third]⟩
  have tile {x y z : Cusp} (t : FareyTriangle x y z) : (F x y).1.2 = (f x, f y, f z) := by
    simp [← corner x y t.farey, ← corner y z t.rotate.farey, ← corner z x t.rotate.rotate.farey, next y z x t.rotate,
      next x y z t, first, second]
  have order : PreservesOrder f := preservesOrder_of_triangles fun x y z t => by
    obtain ⟨μ, hμ, moves⟩ := (F x y).2
    simpa only [moves, tile t] using modular.preservesOrder hμ (valid (F x y).1.1).1
  have describes : M.Describes f fun γ => (F (γ ⊤) (γ 0)).1.1 := by
    refine ⟨order.injective, by simp [base], fun γ hγ g => ?_,
      fun γ hγ => (tile (fareyTriangle_base.map hγ)).subst (motive := Congruent _) (F _ _).2⟩
    cases g <;> simp [generator, rev _ _ (farey_base.map hγ), next _ _ _ (fareyTriangle_base.map hγ), state]
  have start : M.image M.start = shape f 1 := by simpa [base, shape] using tile fareyTriangle_base
  rw [describes.eval_eq start]
  exact ⟨order, _, describes, start⟩

end Table

/-- A permutation that preserves the cyclic order is a lift if both it and its inverse keep a subgroup of finite
index. -/
theorem mem_lifts_of_colors {φ : Perm Cusp} {n m : ℕ} {c d : Chord → ℕ} (order : PreservesOrder φ)
    (forward : Colors (keeps φ) n c) (backward : Colors (keeps ⇑φ⁻¹) m d) : φ ∈ lifts := by
  obtain ⟨U⟩ : Nonempty Triangulation := inferInstance
  have cover {φ : Perm Cusp} {n c} (h : Colors (keeps φ) n c) :
      ∃ T : Triangulation, ∀ γ, γ ∈ T.deck ↔ γ ∈ U.deck ∧ φ * γ * φ⁻¹ ∈ U.deck := by
    obtain ⟨n, c, colors⟩ : ∃ n c, Colors (U.deck ⊓ pullback φ U.deck) n c :=
      ⟨_, _, U.colors.inf (h.pullback φ.injective U.colors)⟩
    have done := fresh_transversal (c := fun u => c (edgeOf (spell u))) (fun _ => colors.lt _) fun _ _ => id
    generalize transversal _ _ = W at done
    obtain ⟨T, eq⟩ := exists_deck_eq (G := U.deck ⊓ pullback φ U.deck) (fun _ h => h.2.1)
      (fun γ h => U.eq_one_of_pow_eq_one h.1 (by decide))
      ⟨_, (([] :: W).map fun u => edgeOf (spell u)).finite_toSet, fun x y edge => by
        obtain ⟨u, hu, mem⟩ := exists_representative done (fun u v => colors.mem _ (spell_mem u) _ (spell_mem v))
          (ofEdge_mem x y)
        refine ⟨_, inv_mem mem, List.mem_map.2 ⟨u, hu, ?_⟩⟩
        simp [edgeOf, Equiv.eq_symm_apply, edge.ofEdge_top, edge.ofEdge_zero]⟩
    refine ⟨T, fun γ => eq ▸ and_congr_right fun hγ =>
      ⟨fun ⟨_, μ, hμ, moves⟩ => ?_, fun h => ⟨U.deck_le_modular hγ, _, h, by simp⟩⟩⟩
    rwa [show φ * γ = μ * φ from Equiv.ext moves, mul_inv_cancel_right]
  obtain ⟨T, hT⟩ := cover forward
  obtain ⟨T', hT'⟩ := cover backward
  exact IsLift.mem_lifts (T := T) (T' := T') ⟨(order ·), fun γ => by simp [hT, hT', mul_assoc, and_comm]⟩

end Compressed

open Compressed

variable {A : Type} {e : A → Tree}

/-- The two tables describe mutually inverse maps, and are the smallest that do. -/
private def IsCode (p : Table × Table) : Prop := ∃ _ : p.1.Valid ∧ p.2.Valid,
  p.1.eval ∘ p.2.eval = (1 : Perm Cusp) ∧ p.2.eval ∘ p.1.eval = (1 : Perm Cusp) ∧ (table p.1.eval, table p.2.eval) = p

/-- The codes of lifts can be told from other strings. -/
@[polytime] theorem recognized_lift : Recognized e fun _ => Lift := by
  have valid (f : Lift) : (table f.1).Valid :=
    let ⟨_, h, _, reached⟩ := describes_lift f
    let ⟨_, _, lift⟩ := mem_lifts_iff.1 f.2
    h.valid lift.preservesOrder reached
  refine .of_codes (β := fun _ => {p // IsCode p}) (.subtype ?_ ?_)
    (fun _ f => ⟨(table f.1, table f⁻¹.1), ⟨valid f, valid f⁻¹⟩, by simp only [eval_table]; simp [funext_iff]⟩)
    (fun _ _ => rfl) ?_
  · have tables : Recognized e fun _ => Table :=
      .of_codes (β := fun _ => Σ n, Fin n × (Fin n → Bool → Fin n) × (Fin n → Cusp × Cusp × Cusp)) (by polytime)
        (fun _ M => ⟨M.size, M.start, M.step, M.image⟩) (fun _ _ => rfl) fun _ ⟨n, s, t, i⟩ => ⟨⟨n, s, t, i⟩, rfl⟩
    exact tables.prod tables
  · refine .dand (by polytime) ?_
    let e' := sub (ext e fun _ => Table × Table) fun p => p.2.1.Valid ∧ p.2.2.Valid
    have both : PTime e' fun p => p.1.2 := PTime.var.restrict
    have first := Table.presented both.fst fun p => p.2.1.describes.2
    have second := Table.presented both.snd fun p => p.2.2.describes.2
    exact ((first.comp second).pdec_eq Spelled.one.presented).and
      (((second.comp first).pdec_eq Spelled.one.presented).and
      (.eq (first.ptime_table.pair second.ptime_table) both))
  · rintro _ ⟨p, ⟨valid, valid'⟩, right, left, smallest⟩
    obtain ⟨order, _, h, -⟩ := valid.describes
    obtain ⟨-, _, h', -⟩ := valid'.describes
    exact ⟨⟨⟨p.1.eval, p.2.eval, congrFun left, congrFun right⟩, mem_lifts_of_colors order h.colors h'.colors⟩,
      Subtype.ext smallest⟩

end MappingClasses
