import MappingClasses.Graphs.Leaves

/-!
# From relational structures to graphs

Isomorphism of relational structures reduces to graph isomorphism, as Miller showed. A structure on the set `V` has a
relation `R k` for each `k : K`, and the places of each relation are indexed by `I`. Its graph has a copy of each
element for each place, and a copy of each tuple for each relation. Colours say whether the relation holds.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

section
variable {I K V : Type}

/-- The copies of an element are joined to each other. A tuple is joined to its entries, each in its own place. -/
def tupleGraph (I K V : Type) : SimpleGraph (I × V ⊕ K × (I → V)) where
  Adj
    | .inl v, .inl w => v.1 ≠ w.1 ∧ v.2 = w.2
    | .inl v, .inr t => t.2 v.1 = v.2
    | .inr t, .inl v => t.2 v.1 = v.2
    | .inr _, .inr _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h; exacts [⟨h.1.symm, h.2.symm⟩, h, h, h]⟩
  loopless := ⟨by rintro (_ | _) h; exacts [h.1 rfl, h]⟩

open Classical in
/-- An element is coloured by its place, and a tuple by its relation and by whether that holds. -/
def tupleColour (R : K → (I → V) → Prop) : I × V ⊕ K × (I → V) → I ⊕ K × Bool
  | .inl v => .inl v.1
  | .inr t => .inr (t.1, decide (R t.1 t.2))

/-- The coloured graphs of two structures are isomorphic if and only if the structures are. -/
theorem exists_iso_tupleGraph_iff [Nonempty I] [Finite V] (R R' : K → (I → V) → Prop) :
    (∃ φ : tupleGraph I K V ≃g tupleGraph I K V, ∀ u, tupleColour R' (φ u) = tupleColour R u) ↔
      ∃ ψ : Perm V, ∀ k t, R' k (ψ ∘ t) ↔ R k t := by
  refine ⟨fun ⟨φ, colour⟩ => ?_, fun ⟨ψ, keeps⟩ => ?_⟩
  · have copy (i : I) (v : V) : ∃ w, φ (.inl (i, v)) = .inl (i, w) := by
      have := colour (.inl (i, v))
      generalize φ (.inl (i, v)) = u at this
      obtain ⟨j, w⟩ | _ := u <;> simp_all [tupleColour]
    obtain ⟨i₀⟩ := ‹Nonempty I›
    obtain ⟨ψ, first⟩ :=
      exists_perm_of_forall_exists (i := fun v => Sum.inl (i₀, v)) (fun _ _ => by simp) φ.injective (copy i₀)
    -- All copies of an element move together, and take the tuples with them.
    have element (i : I) (v : V) : φ (.inl (i, v)) = .inl (i, ψ v) := by
      obtain rfl | ne := eq_or_ne i i₀
      · exact first v
      obtain ⟨w, eq⟩ := copy i v
      have adj := (φ.map_rel_iff (a := .inl (i, v)) (b := .inl (i₀, v))).2 ⟨ne, rfl⟩
      rw [eq, first] at adj
      rw [eq, show w = ψ v from adj.2]
    refine ⟨ψ, fun k t => ?_⟩
    have same := colour (.inr (k, t))
    have adj (i : I) := (φ.map_rel_iff (a := .inl (i, t i)) (b := .inr (k, t))).2 rfl
    simp only [element] at adj
    generalize φ (.inr (k, t)) = u at same adj
    obtain _ | ⟨k', t'⟩ := u
    · cases same
    obtain rfl : t' = ψ ∘ t := funext adj
    simp only [tupleColour, Sum.inr.injEq, Prod.mk.injEq, decide_eq_decide] at same
    exact same.1 ▸ same.2
  · refine ⟨⟨.sumCongr (.prodCongr (.refl I) ψ) (.prodCongr (.refl K) (.piCongrRight fun _ => ψ)), ?_⟩, ?_⟩
    · rintro (_ | _) (_ | _)
      exacts [and_congr_right' ψ.apply_eq_iff_eq, ψ.apply_eq_iff_eq, ψ.apply_eq_iff_eq, .rfl]
    · rintro (_ | ⟨k, t⟩)
      · rfl
      · change tupleColour R' (.inr (k, ψ ∘ t)) = _
        simp [tupleColour, keeps]

end

/-- **Miller's reduction.** Two structures on one set can be turned, in polynomial time, into two graphs that are
isomorphic if and only if the structures are. Everything depends on an input `a`. The hypotheses say that the relations
and the elements can be listed, and the relations tested, in polynomial time. -/
theorem exists_graphs_of_relations {A I : Type} {e : A → Tree} {K V : A → Type} [Coded I] [Finite I] [Nonempty I]
    [∀ a, Coded (K a)] [∀ a, Finite (K a)] [∀ a, Coded (V a)] [∀ a, Finite (V a)] {R R' : ∀ a, K a → (I → V a) → Prop}
    (hK : Listed e K) (hV : Listed e V) (hR : PDec (ext e fun a => K a × (I → V a)) fun p => R p.1 p.2.1 p.2.2)
    (hR' : PDec (ext e fun a => K a × (I → V a)) fun p => R' p.1 p.2.1 p.2.2) :
    ∃ X : A → GraphCode × GraphCode, PTime e X ∧
      ∀ a, Isomorphic (X a).1 (X a).2 ↔ ∃ ψ : Perm (V a), ∀ k t, R' a k (ψ ∘ t) ↔ R a k t := by
  have tuples := hV.piConst I
  simp only [← exists_iso_tupleGraph_iff]
  exact exists_graphs_of_colours (G := fun a => tupleGraph I (K a) (V a)) (c := fun a => tupleColour (R a))
    (d := fun a => tupleColour (R' a)) (by polytime) (by polytime) (by dsimp only [tupleGraph]; polytime) (by polytime)
    (by polytime)

end MappingClasses
