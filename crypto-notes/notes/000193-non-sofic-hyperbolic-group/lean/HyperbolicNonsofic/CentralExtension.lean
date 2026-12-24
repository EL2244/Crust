import HyperbolicNonsofic.CentralExtension.FundamentalGroup
import HyperbolicNonsofic.CentralExtension.Relations
import HyperbolicNonsofic.Curvature

/-!
# Section 4: the central extension

The presentation shows that `ζ` is central, that `ζ² = 1`, and that `E / ⟨ζ⟩ = Λ`. Negative curvature gives the rest of
Proposition 4.2: that `ζ ≠ 1`, and that `E` is hyperbolic.
-/

noncomputable section

namespace HyperbolicNonsofic.E

variable {I : Finset K} {T : SimpleGraph Vertex}

/-! ## The presentation -/

/-- The generator of an edge. -/
def γ (I : Finset K) (T : SimpleGraph Vertex) (e : Edge) : E I T := .of (.γ e)

theorem relator_eq_one {r : FreeGroup Generator} (h : Relator I T r) : (PresentedGroup.mk _ r : E I T) = 1 :=
  PresentedGroup.one_of_mem h

theorem tree {g : G} {i : Fin 3} (adj : T.Adj (vertex g (i - 1)) (vertex g i)) : γ I T (edge g i) = 1 :=
  relator_eq_one (.tree g i adj)

theorem relations : Relations I (γ I T) (ζ I T) where
  involution := by simpa [ζ, PresentedGroup.of] using relator_eq_one (I := I) (T := T) .involution
  central e := by simpa [γ, ζ, PresentedGroup.of, div_eq_one] using relator_eq_one (I := I) (T := T) (.central e)
  triangle g := by simpa [γ, ζ, PresentedGroup.of, div_eq_one] using relator_eq_one (I := I) (T := T) (.triangle g)

/-- Elements of any group that satisfy the relations define a homomorphism from `E`. -/
theorem exists_hom {Γ : Type} [Group Γ] {c : Edge → Γ} {z : Γ} (h : Relations I c z)
    (tree : ∀ g i, T.Adj (vertex g (i - 1)) (vertex g i) → c (edge g i) = 1) :
    ∃ f : E I T →* Γ, f (ζ I T) = z ∧ ∀ e, f (γ I T e) = c e := by
  refine ⟨PresentedGroup.toGroup (f := fun | .γ e => c e | .ζ => z) ?_, PresentedGroup.toGroup.of _,
    fun _ => PresentedGroup.toGroup.of _⟩
  rintro _ (⟨g, i, adj⟩ | _ | e | g)
  · simpa using tree g i adj
  · simpa using h.involution
  · simpa [div_eq_one] using h.central e
  · simpa [div_eq_one] using h.triangle g

theorem isFinitelyPresented : Group.IsFinitelyPresented (E I T) := by
  have : Finite Edge := .of_surjective _ edge_surjective
  have : Finite Generator := .of_surjective (Option.elim · .ζ .γ) fun | .γ e => ⟨some e, rfl⟩ | .ζ => ⟨none, rfl⟩
  let word (e : Edge) := FreeGroup.of (Generator.γ e)
  let z := FreeGroup.of Generator.ζ
  let relator : G × Fin 3 ⊕ Unit ⊕ Edge ⊕ G → FreeGroup Generator
    | .inl (g, i) => word (edge g i)
    | .inr (.inl ()) => z ^ 2
    | .inr (.inr (.inl e)) => z * word e / (word e * z)
    | .inr (.inr (.inr g)) => word (edge g 0) * word (edge g 1) * word (edge g 2) / z ^ (φ I g).val
  suffices Finite {r | Relator I T r} from inferInstance
  refine Set.Finite.to_subtype ((Set.finite_range relator).subset ?_)
  rintro _ (⟨g, i, -⟩ | _ | e | g)
  exacts [⟨.inl (g, i), rfl⟩, ⟨.inr (.inl ()), rfl⟩, ⟨.inr (.inr (.inl e)), rfl⟩, ⟨.inr (.inr (.inr g)), rfl⟩]

theorem ζ_mem_center : ζ I T ∈ Subgroup.center (E I T) := by
  have := PresentedGroup.generated_by _ (Subgroup.centralizer {ζ I T}) <| by
    rintro (e | _) _ rfl
    exacts [relations.central e, rfl]
  exact Subgroup.mem_center_iff.2 fun g => (this g _ rfl).symm

/-! ## The quotient by `ζ` -/

theorem eq_of_mem_zpowers_ζ {g : E I T} : g ∈ Subgroup.zpowers (ζ I T) → g = 1 ∨ g = ζ I T := by
  rintro ⟨k, rfl⟩
  obtain h | h := Int.emod_two_eq k <;> simp [zpow_eq_zpow_emod' k relations.involution, h]

instance : (Subgroup.zpowers (ζ I T)).Normal where
  conj_mem z hz g := by rwa [Subgroup.mem_center_iff.1 (Subgroup.zpowers_le.2 ζ_mem_center hz) g, mul_inv_cancel_right]

/-- Setting `ζ = 1` in the presentation of `E` gives the presentation of `Λ`. -/
theorem _root_.HyperbolicNonsofic.extension : Extension := by
  intro I T
  obtain ⟨f, fζ, fγ⟩ := exists_hom (I := I) (c := (.of · : Edge → Λ T)) (z := 1)
    ⟨one_pow 2, by simp, by simp [Λ.triangle]⟩ fun _ _ => Λ.tree
  let reduce := QuotientGroup.mk' (Subgroup.zpowers (ζ I T))
  have reduceζ : reduce (ζ I T) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
  let back : Λ T →* E I T ⧸ Subgroup.zpowers (ζ I T) := PresentedGroup.toGroup (f := fun e => reduce (γ I T e)) <| by
    rintro _ (⟨g, i, adj⟩ | g)
    · simp [tree adj]
    · simpa [reduceζ] using congrArg reduce (relations.triangle g)
  have factors : back.comp f = reduce := PresentedGroup.ext fun
    | .γ e => (congrArg back (fγ e)).trans (PresentedGroup.toGroup.of _)
    | .ζ => (congrArg back fζ).trans (back.map_one.trans reduceζ.symm)
  refine ⟨f, fγ, PresentedGroup.generated_by _ f.range fun e => ⟨_, fγ e⟩, fun g => ⟨fun h => ?_, ?_⟩⟩
  · exact eq_of_mem_zpowers_ζ ((QuotientGroup.eq_one_iff g).1 (show reduce g = 1 by simp [← factors, h]))
  · rintro (rfl | rfl)
    exacts [f.map_one, fζ]

/-! ## Proposition 4.2 -/

/-- The lamps can be put out on the universal cover. This solves the relations in a group where `ζ` is not `1`. -/
theorem ζ_ne_one (hT : IsSpanningTree T) : ζ I T ≠ 1 := by
  obtain ⟨Γ, _, ι, c, injective, central, trivial, around⟩ :=
    hT.presentation.exists_central_extension cosetComplex_negativelyCurved
      (fun u v w => Multiplicative.ofAdd (cochain I {v, w, u})) fun u v w => by congr 2; grind
  have solution : Relations I (onCosets c) (ι (.ofAdd 1)) :=
    { involution := by rw [← map_pow, ← ι.map_one]; rfl
      central := fun _ => central _ _
      triangle := fun g => by
        have power : ∀ a : ZMod 2, Multiplicative.ofAdd (1 : ZMod 2) ^ a.val = .ofAdd a := by decide
        rw [onCosets_around, ← map_pow, power, ← cochain_triangle]
        exact around (tri_boundary g 0) }
  obtain ⟨f, fζ, -⟩ := exists_hom (T := T) solution fun _ _ => onCosets_tree trivial
  intro h
  rw [h, map_one, ← ι.map_one] at fζ
  exact absurd (injective fζ) (by decide)

theorem orderOf_ζ (hT : IsSpanningTree T) : orderOf (ζ I T) = 2 := orderOf_eq_prime relations.involution (ζ_ne_one hT)

/-- `E` maps onto the hyperbolic group `Λ` with finite kernel. -/
theorem wordHyperbolic (hT : IsSpanningTree T) : WordHyperbolic (E I T) := by
  obtain ⟨f, -, surjective, kernel⟩ := extension I T
  exact (hT.presentation.wordHyperbolic cosetComplex_negativelyCurved).of_finite_kernel f surjective <|
    (Set.toFinite {1, ζ I T}).subset fun g => (kernel g).1

end HyperbolicNonsofic.E
