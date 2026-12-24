import Lueck.Betti.Pants
import Lueck.Betti.Systems

/-!
# The complex of a system of short equations

Each name has a hollow tetrahedron. Each equation has a pair of pants, whose three cuffs are sewn to the names in it. An
edge from a leg to its cuff is labelled by the letter of that term, so that in a cover the cuff lies on the right sheet.

It remains to make the fundamental group free on the letters. We add a few vertices, so that every letter
occurs, join any two vertices of different heights, and fill in every triangle around which the labels cancel. This adds
no solid tetrahedra, and so no 3-cycles.
-/

noncomputable section

namespace Lueck.System

variable {S : Type} (A : System S)

/-- The `inner` vertices belong to the pants and the `outer` ones to the names. The loop of the letter `s` goes from
`origin` to `start s`, on to `finish`, and back. -/
inductive Vertex
  | origin
  | start (s : S)
  | inner (ρ : A.Equation) (x : Pants.Inner)
  | finish
  | outer (v : A.Name) (j : Fin 4)

instance [Finite S] : Finite A.Vertex := .of_equiv _ (proxy_equiv% A.Vertex)

namespace Vertex

variable {A} {u v w : A.Vertex}

/-- The height orders the vertices of every face. -/
def height : A.Vertex → ℕ
  | origin => 0
  | start _ => 1
  | inner _ x => Pants.height (.inl x)
  | finish => 11
  | outer _ j => j + 12

/-- The far vertices are `finish` and the `outer` ones. -/
abbrev IsFar (v : A.Vertex) : Prop := 11 ≤ v.height

/-- The letter on the edges from a vertex to the far ones. -/
def letter : A.Vertex → Option S
  | start s => some s
  | inner ρ (.leg i _) => A.letter ρ i
  | _ => none

/-- The letter on an edge, read upwards. -/
def step (u v : A.Vertex) : Option S := if v.IsFar then u.letter else none

theorem not_isFar_inner (ρ : A.Equation) (x : Pants.Inner) : ¬(inner ρ x).IsFar := by
  cases x <;> grind [height, Pants.height]

theorem letter_eq_none (h : v.IsFar) : v.letter = none := by
  obtain _ | _ | ⟨_, _ | _⟩ | _ | _ := v <;> grind [letter, height, Pants.height]

theorem step_eq_none (h : u.height ≤ v.height) : step v u = none :=
  ite_eq_right_iff.2 fun far => letter_eq_none (far.trans h)

end Vertex

open Vertex

/-- Where the pants of an equation lie in the complex. -/
@[simp] def place (ρ : A.Equation) : Pants.Point → A.Vertex
  | .inl x => .inner ρ x
  | .inr (i, j) => .outer (A.name ρ i) j

/-- The vertices of a face have distinct heights. If one of them is far, all those that are not far have the same
letter. Every such triangle is a face, but the only tetrahedra are those of the pants. -/
structure IsFace (t : Set A.Vertex) : Prop where
  distinct : t.InjOn height
  letter_eq : ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t, ¬u.IsFar → ¬v.IsFar → w.IsFar → u.letter = v.letter
  small : t.encard ≤ 3 ∨ ∃ ρ σ, t ⊆ Set.range (A.place ρ ∘ Pants.vertices σ)

variable {A}

theorem IsFace.mono {t t' : Set A.Vertex} (h : A.IsFace t) (le : t' ⊆ t) : A.IsFace t' where
  distinct := h.distinct.mono le
  letter_eq u hu v hv w hw := h.letter_eq u (le hu) v (le hv) w (le hw)
  small := h.small.imp (Set.encard_mono le).trans fun ⟨ρ, σ, h⟩ => ⟨ρ, σ, le.trans h⟩

theorem isFace_singleton (v : A.Vertex) : A.IsFace {v} := ⟨by simp, by simp, by simp⟩

theorem isFace_pair {u v : A.Vertex} (h : u.height < v.height) : A.IsFace {u, v} :=
  ⟨by grind [Set.InjOn], by grind, .inl <| by grw [Set.encard_insert_le]; norm_num⟩

theorem isFace_triple {u v w : A.Vertex} (h : u.height < v.height) (h' : v.height < w.height)
    (same : ¬v.IsFar → w.IsFar → u.letter = v.letter) : A.IsFace {u, v, w} :=
  ⟨by grind [Set.InjOn], by rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) <;> grind,
    .inl <| by grw [Set.encard_insert_le, Set.encard_insert_le]; norm_num⟩

variable (A)

/-- The complex of the system. -/
def complex : AbstractSimplicialComplex A.Vertex where
  faces := {s | s.Nonempty ∧ A.IsFace s}
  isRelLowerSet_faces _ h := ⟨h.1, fun _ le nonempty => ⟨nonempty, h.2.mono le⟩⟩
  singleton_mem v := by simpa using isFace_singleton v

variable [Finite S]

variable {A} in
theorem spans_iff {t : Set A.Vertex} : Spans A.complex t ↔ A.IsFace t := by
  refine ⟨fun ⟨_, hs, le⟩ => hs.2.mono le, fun h => ?_⟩
  obtain rfl | nonempty := t.eq_empty_or_nonempty
  · exact ⟨_, A.complex.singleton_mem origin, Set.empty_subset _⟩
  · exact ⟨t.toFinite.toFinset, ⟨by simpa, by simpa⟩, by simp⟩

/-! ## The tetrahedra -/

/-- A tetrahedron of the pants of an equation, as a simplex of the complex. -/
def tetrahedron (x : A.Equation × Pants.Cell) : (ordered A.complex height).Simplex 3 :=
  have heights : height ∘ A.place x.1 = Pants.height := funext fun | .inl _ | .inr _ => rfl
  have rising : StrictMono ((height ∘ A.place x.1) ∘ Pants.vertices x.2) := heights ▸ Pants.strictMono_height x.2
  ⟨A.place x.1 ∘ Pants.vertices x.2, rising, spans_iff.2
    { distinct := Function.Injective.injOn_range rising.injective
      letter_eq := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨l, rfl⟩
        have touches := Pants.eq_of_touches_cuff x.2 l
        rcases h : Pants.vertices x.2 l with _ | ⟨i, j⟩
        · simp [h, not_isFar_inner]
        · obtain ⟨_, ha | ha⟩ := touches i j h a <;> obtain ⟨_, hb | hb⟩ := touches i j h b <;>
            simp [ha, hb, IsFar, height, Vertex.letter]
      small := .inr ⟨_, _, le_rfl⟩ }⟩

theorem exists_tetrahedron {n : ℕ} (τ : (ordered A.complex height).Simplex (n + 3)) :
    ∃ x π, StrictMono π ∧ (A.tetrahedron x).1 ∘ π = τ.1 := by
  obtain small | ⟨ρ, σ, le⟩ := (spans_iff.1 τ.2.2).small
  · have := τ.2.1.injective.of_comp.encard_range.ge.trans small
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
    exact absurd (mod_cast this : n + 3 + 1 ≤ 3) (by omega)
  obtain ⟨π, e⟩ := Set.range_subset_range_iff_exists_comp.1 le
  have rising := τ.2.1
  rw [e] at rising
  exact ⟨(ρ, σ), π, fun _ _ lt => (A.tetrahedron (ρ, σ)).2.1.lt_iff_lt.1 (rising lt), e.symm⟩

theorem bijective_tetrahedron : A.tetrahedron.Bijective := by
  refine ⟨fun (ρ, σ) (ρ', σ') e => ?_, fun τ => ?_⟩
  · have same (l) : A.place ρ (Pants.vertices σ l) = A.place ρ' (Pants.vertices σ' l) :=
      congrFun (congrArg Subtype.val e) l
    have of_place {x y} : A.place ρ x = A.place ρ' y → Pants.shadow x = Pants.shadow y ∧ (x.isLeft → ρ = ρ') := by
      cases x <;> cases y <;> simp +contextual [Pants.shadow]
    exact Prod.ext ((of_place (same 0)).2 (Pants.isLeft_vertices σ))
      (Pants.eq_of_shadow_eq _ _ fun l => (of_place (same l)).1)
  · obtain ⟨x, π, rising, e⟩ := A.exists_tetrahedron (n := 0) τ
    exact ⟨x, Subtype.ext (by rw [← e, rising.eq_id]; rfl)⟩

instance : IsEmpty ((ordered A.complex height).Simplex 4) := ⟨fun τ => by
  obtain ⟨-, π, rising, -⟩ := A.exists_tetrahedron (n := 1) τ
  simpa using Fintype.card_le_of_injective π rising.injective⟩

/-- The complex has dimension 3. -/
theorem isGreatest_card (ρ : A.Equation) : IsGreatest (Finset.card '' A.complex.faces) 4 := by
  have four (x) : (Set.range (A.tetrahedron x).1).ncard = 4 := by
    rw [Set.ncard_range_of_injective (A.tetrahedron x).2.1.injective.of_comp, Nat.card_fin]
  have bound (s) (hs : s ∈ A.complex) : s.card ≤ 4 := by
    obtain small | ⟨ρ, σ, le⟩ := hs.2.small
    · exact le_trans (by simpa using small) (Nat.le_succ 3)
    · simpa using (Set.ncard_le_ncard le).trans (four (ρ, σ)).le
  obtain ⟨s, hs, le⟩ := (A.tetrahedron (ρ, .inl 0)).2.2
  exact ⟨⟨s, hs, (bound s hs).antisymm (by simpa [four] using Set.ncard_le_ncard le)⟩, Set.forall_mem_image.2 bound⟩

/-! ## The fundamental group -/

/-- An edge is labelled by its letter when read upwards, and by the inverse when read downwards. -/
def labels : Cocycle A.complex (FreeGroup S) where
  label u v := word (step u v) * (word (step v u))⁻¹
  mul_label {u v w} h := by
    have same := (spans_iff.1 h).letter_eq
    have uv := same u (by simp) v (by simp) w (by simp)
    have uw := same u (by simp) w (by simp) v (by simp)
    have vw := same v (by simp) w (by simp) u (by simp)
    by_cases hu : u.IsFar <;> by_cases hv : v.IsFar <;> by_cases hw : w.IsFar <;>
      simp [step, hu, hv, hw, letter_eq_none, uv, uw, vw, -word, word.eq_1]

variable {A}

theorem label_eq {u v : A.Vertex} (h : u.height ≤ v.height) : A.labels.label u v = word (step u v) := by
  simp [labels, step_eq_none h, -word, word.eq_1]

theorem label_start (s : S) : A.labels.label (start s) finish = .of s := label_eq (by simp [height])

omit [Finite S] in
theorem height_pos {v : A.Vertex} (h : v ≠ origin) : 0 < v.height := by
  obtain _ | _ | ⟨_, _ | _⟩ | _ | _ := v <;> simp_all [height]

omit [Finite S] in
/-- Every edge can be reached across triangles from the edges at the origin and one edge for each letter. -/
theorem edge_induction {P : ∀ u v : A.Vertex, u.height < v.height → Prop} (tree : ∀ v h, P origin v h)
    (generator : ∀ s h, P (start s) finish h)
    (triangle : ∀ {u v w} h h', A.IsFace {u, v, w} → P u v h → (P v w h' ↔ P u w (h.trans h'))) :
    ∀ u v h, P u v h := by
  have unlabelled (u v h) (blank : step u v = none) : P u v h := by
    obtain rfl | ne := eq_or_ne u origin
    · exact tree v h
    have face := isFace_triple (u := origin) (height_pos ne) h fun _ far => blank.symm.trans (ite_eq_left far)
    exact (triangle (u := origin) (height_pos ne) h face (tree _ _)).2 (tree _ _)
  intro u v h
  obtain blank | ⟨s, labelled⟩ := (step u v).eq_none_or_eq_some
  · exact unlabelled u v h blank
  obtain ⟨far, hs⟩ : v.IsFar ∧ u.letter = s := by simpa [step] using labelled
  have near : u.height < (finish : A.Vertex).height := not_le.1 fun far => by simp [letter_eq_none far] at hs
  -- Slide the upper end of the edge to `finish`, and then the lower end to `start s`.
  suffices P u finish near by
    obtain rfl | lt : v = finish ∨ 11 < v.height := by
      obtain _ | _ | ⟨_, _ | _⟩ | _ | _ := v <;> grind [height, Pants.height]
    exacts [this, (triangle near lt (isFace_triple near lt (absurd le_rfl)) this).1 (unlabelled _ _ _ (ite_eq_left far))]
  obtain rfl | lt : u = start s ∨ 1 < u.height := by
    obtain _ | _ | ⟨_, _ | _⟩ | _ | _ := u <;> grind [height, Pants.height, Vertex.letter]
  · exact generator s _
  · exact (triangle (u := start s) lt near (isFace_triple lt near fun _ _ => hs.symm)
      (unlabelled _ _ _ (ite_eq_right near.not_ge))).2 (generator s _)

variable (A) in
/-- **The edge-path group is free on the letters.** -/
theorem presents : A.labels.Presents origin := by
  have tree (v) : A.labels.label origin v = 1 := (label_eq (Nat.zero_le _)).trans (by simp [step, Vertex.letter])
  refine ⟨fun v => spans_iff.2 ?_, tree, top_unique ?_, fun G _ c hc => ?_⟩
  · obtain rfl | ne := eq_or_ne v origin
    exacts [by simpa using isFace_singleton origin, isFace_pair (height_pos ne)]
  · exact (FreeGroup.closure_range_of S).ge.trans <| Subgroup.closure_mono <| Set.range_subset_iff.2 fun s =>
      ⟨start s, finish, spans_iff.2 (isFace_pair (by simp [height])), label_start s⟩
  let φ := FreeGroup.lift fun s => c.label (start s) finish
  have upwards : ∀ u v : A.Vertex, u.height < v.height → φ (A.labels.label u v) = c.label u v :=
    edge_induction (by simp [tree, hc]) (by simp [label_start, φ]) fun _ _ face e => by
      rw [← A.labels.mul_label (spans_iff.2 face), ← c.mul_label (spans_iff.2 face), map_mul, e, mul_right_inj]
  refine ⟨φ, fun u v edge => ?_⟩
  obtain lt | eq | lt := lt_trichotomy u.height v.height
  · exact upwards u v lt
  · obtain rfl := (spans_iff.1 edge).distinct (by simp) (by simp) eq
    simp
  · rw [← inv_inj, ← map_inv, A.labels.inv_label edge, c.inv_label edge, upwards v u lt]

end Lueck.System
