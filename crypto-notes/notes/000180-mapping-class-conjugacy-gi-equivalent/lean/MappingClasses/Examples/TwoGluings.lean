import MappingClasses.Closed.Pushing.Bridge
import MappingClasses.Examples.FourTubes
import MappingClasses.Examples.RigidPieces
import MappingClasses.Examples.Stretch

/-!
# A piece is more than a vertex (Example 3.1)

We join two copies of the sphere with four ends by four tubes, either straight or with the middle two crossed. On both
surfaces the two copies of the pseudo-Anosov class `h` extend to a class whose screw numbers are zero. The two classes
have the same labelled graph. They are not conjugate, because even permutations on the two sides cannot undo a single
crossing.
-/

noncomputable section

namespace MappingClasses.Examples

open Equiv Triangulation

/-- The eight ends, by their piece and their number on it. The end `4 i + k` has the label `(i, k)`. -/
def label : Fin 8 ≃ Fin 2 × Fin 4 := (finProdFinEquiv (m := 2) (n := 4)).symm

/-- Two copies of `h`, where the end `k` of the first is joined to the end `τ k` of the second with screw number `0`. -/
abbrev gluing (τ : Perm (Fin 4)) : Dissection where
  count := 2
  ends := 8
  piece _ := sphere
  next := 1
  map _ := ⟨stretch, isLift_stretch.mem_lifts⟩
  pieceOf x := (label x).1
  cusp x := corner (label x).2
  act := swap 0 3 * swap 1 2 * swap 4 7 * swap 5 6
  opp x := label.symm (if (label x).1 = 0 then (1, τ (label x).2) else (0, τ⁻¹ (label x).2))
  screw _ := ⟨0⟩

/-- The gluing on the left of Figure 2. -/
abbrev straight : Dissection := gluing 1

/-- The gluing on the right. -/
abbrev crossed : Dissection := gluing (swap 1 2)

variable {τ : Perm (Fin 4)}

private theorem label_act : ∀ x, label ((gluing τ).act x) = ((label x).1, (label x).2.rev) :=
  (by decide : ∀ x : Fin 8, label (straight.act x) = ((label x).1, (label x).2.rev))

private theorem pieceOf_act (x : Fin 8) : (gluing τ).pieceOf ((gluing τ).act x) = (gluing τ).pieceOf x :=
  (Prod.ext_iff.1 (label_act x)).1

/-! ## The gluings do not match -/

/-- The two labelled graphs are isomorphic, actions included. The statement need not mention the labels, because
`gluing` puts `h` on every piece and the screw number `0` on every tube. -/
theorem same_labelled_graph : ∃ η : Perm (Fin 8), ∀ x, crossed.pieceOf (η x) = straight.pieceOf x ∧
    η (straight.opp x) = crossed.opp (η x) ∧ η (straight.act x) = crossed.act (η x) :=
  ⟨swap 5 6, by decide⟩

theorem firstReturn_gluing (i : Fin 2) : ((gluing τ).firstReturn i).1 = stretch := by
  rw [Dissection.firstReturn, ((gluing τ).isLeast_period i).unique ⟨⟨Nat.one_pos, rfl⟩, fun _ h => h.1⟩,
    Dissection.iterate_one]

/-- No isomorphism of the graphs is induced by symmetries of the pieces. -/
theorem not_matches : ¬ straight.Matches crossed := by
  rintro ⟨η, h⟩
  have even (i : Fin 2) : ∃ (j : Fin 2) (σ : Perm (Fin 4)),
      σ.sign = 1 ∧ ∀ k, η (label.symm (i, k)) = label.symm (j, σ k) := by
    obtain ⟨j, ψ, symmetry, ends⟩ := h.iso i
    rw [firstReturn_gluing, firstReturn_gluing] at symmetry
    obtain ⟨σ, even, moves⟩ := symmetry_is_even symmetry
    refine ⟨j, σ, even, fun k => label.eq_symm_apply.2 ?_⟩
    simpa [Dissection.puncture, puncture_eq_iff_endOf, moves, Prod.ext_iff] using ends (label.symm (i, k)) (by simp)
  obtain ⟨j, σ, left, eq⟩ := even 0
  obtain ⟨j', σ', right, eq'⟩ := even 1
  have : σ' = swap 1 2 * σ := Equiv.ext fun k => by
    simpa [eq, eq', apply_ite Prod.snd] using congrArg (fun x => (label x).2) (h.opp (label.symm (0, k)))
  simp +decide [this, left] at right

/-! ## Both gluings occur -/

/-- At each end, `h` has a lift such that the end returns without turning. -/
private theorem exists_seams : ∃ G : Fin 4 → Perm Cusp,
    ∀ k, G k (corner k) = corner k.rev ∧ G k * stretch⁻¹ ∈ sphere.deck ∧ sphere.Turns (G k.rev * G k) (corner k) 0 := by
  have pair (k : Fin 4) : ∃ u v : Perm Cusp,
      (u (corner k) = corner k.rev ∧ u * stretch⁻¹ ∈ sphere.deck ∧ sphere.Turns (v * u) (corner k) 0) ∧
        v (corner k.rev) = corner k ∧ v * stretch⁻¹ ∈ sphere.deck ∧ sphere.Turns (u * v) (corner k.rev) 0 := by
    obtain ⟨g, mem, turns⟩ := exists_turns_zero k
    obtain ⟨δ, hδ, eq : (δ * stretch) _ = _⟩ :=
      puncture_eq_iff.1 ((puncture_eq_iff_endOf (p := stretch (corner k)) (q := corner k.rev)).2
        (by simp [endOf_stretch]))
    refine ⟨δ * stretch, g * (δ * stretch)⁻¹, ⟨eq, by simpa, by rwa [inv_mul_cancel_right]⟩,
      by simpa [← eq] using turns.apply_eq, ?_, eq ▸ turns.conj (isLift_stretch.deck_mul hδ)⟩
    simpa [mul_assoc] using mul_mem mem (isLift_stretch.conj_mem (inv_mem hδ))
  obtain ⟨u₀, u₃, h₀, h₃⟩ := pair 0
  obtain ⟨u₁, u₂, h₁, h₂⟩ := pair 1
  exact ⟨![u₀, u₁, u₂, u₃], fun | 0 => h₀ | 1 => h₁ | 2 => h₂ | 3 => h₃⟩

/-- However the ends are joined, the result is the closed surface of genus `3`. -/
private theorem exists_closedCut (τ : Perm (Fin 4)) :
    ∃ W, Nonempty (ClosedCut genusThree W (gluing τ).piece (gluing τ).pieceOf (gluing τ).cusp (gluing τ).opp) := by
  obtain ⟨w, h⟩ := exists_areFourTubes
  obtain ⟨_, _, _, _, _, _, C, -⟩ := h.system.exists_closedCut ⟨0, Circle.self_mem_walls _⟩
  obtain ⟨σ, e, injective, sizes, ends⟩ := h.exists_pieces rfl C
  let tubes : Perm (Fin 2 × Fin 4) := prodCongrRight fun i => if i = 0 then 1 else τ⁻¹
  let onPiece (i : Fin 2) : {x // (label x).1 = i} ≃ Fin 4 :=
    ⟨fun x => (label x.1).2, fun k => ⟨label.symm (i, k), by simp⟩, fun ⟨x, eq⟩ => by simp [← eq], fun k => by simp⟩
  refine ⟨_, C.nonempty_of_size_eq injective (label.trans (tubes.trans e)) (fun x => (ends _).1) (fun x => ?_) sizes
    fun i => hasEnds_corner.comp (onPiece i)⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := label.symm.surjective x
  revert i
  simp [Fin.forall_fin_two, ends, tubes]

/-- If the gluing respects `(1 4)(2 3)`, it is the dissection of a class along its canonical reduction system. -/
theorem exists_closedDissects (respects : ∀ x, (gluing τ).act ((gluing τ).opp x) = (gluing τ).opp ((gluing τ).act x)) :
    ∃ f, (gluing τ).ClosedDissects genusThree (genusThree.closedCrs f) f := by
  obtain ⟨W, ⟨C⟩⟩ := exists_closedCut τ
  obtain ⟨G, hG⟩ := exists_seams
  obtain ⟨f, hf, seams⟩ := C.exists_isLift_hasSeams C (σ := id) (η := (gluing τ).act) (G := fun x => G (label x).2)
    ⟨fun _ => isLift_stretch, respects, pieceOf_act,
      fun x => (hG _).1.trans (congrArg (corner ·.2) (label_act x)).symm, fun x => (hG _).2.1⟩
  have period : ∀ x, (gluing τ).act ((gluing τ).act x) = x ∧ (gluing τ).act x ≠ x :=
    (by decide : ∀ x : Fin 8, straight.act (straight.act x) = x ∧ straight.act x ≠ x)
  suffices h : (gluing τ).ClosedDissects genusThree W f from
    ⟨f, h.closedCrs_eq (fun i => firstReturn_gluing i ▸ isPseudoAnosov_stretch) ▸ h⟩
  refine ⟨inferInstance, hf, C, Nat.two_pos, fun i => ?_, pieceOf_act, fun x => ?_,
    fun _ _ => rfl, fun x _ => ⟨2, ⟨⟨Nat.two_pos, by rw [pow_two, Perm.mul_apply, (period x).1]⟩, ?_⟩, ?_⟩⟩
  · obtain ⟨x, rfl, -⟩ := C.exists_end i ⊤
    have restricts := (seams.restricts.choose_spec.1 x).deck_mul (inv_mem (hG (label x).2).2.1)
    rw [pieceOf_act, mul_inv_rev, inv_mul_cancel_right] at restricts
    exact ⟨_, restricts⟩
  · exact puncture_eq_iff_endOf.2 (by rw [endOf_stretch, endOf_corner, endOf_corner, label_act])
  · exact fun | 1, h => ((period x).2 (pow_one (gluing τ).act ▸ h.2)).elim | _ + 2, _ => Nat.le_add_left ..
  · obtain ⟨c, restricts, doors⟩ := ((seams.comp (Ψ := hf.onPi.toMonoidHom) seams).congr (ζ := id)
      (H := fun x => G (label x).2.rev * G (label x).2) (fun x => (period x).1) fun x => by rw [label_act]).restricts
    exact ⟨_, _, _, _, _, 0, 0, C.atlas.door_conj (C.opp_ne x), (doors x (C.opp_ne x)).2, restricts x, restricts _,
      (hG _).2.2, (hG _).2.2, by simp⟩

/-- **Example 3.1.** The closed surface of genus `3` has two classes that are not conjugate, and that give the straight
and the crossed gluing when they are cut along their canonical reduction systems. -/
theorem two_gluings : ∃ f f' : MappingClass, f.S = f'.S ∧ f.S.closed ∧ f.S.T.genus = 3 ∧
    straight.ClosedDissects f.S.T (f.S.T.closedCrs f.lift) f.lift ∧
    crossed.ClosedDissects f'.S.T (f'.S.T.closedCrs f'.lift) f'.lift ∧ ¬ Conjugate f f' := by
  obtain ⟨f, h⟩ := exists_closedDissects (τ := 1) (by decide)
  obtain ⟨f', h'⟩ := exists_closedDissects (τ := swap 1 2) (by decide)
  obtain ⟨one, three⟩ := genusThree_type
  generalize genusThree = T at h h' one three
  let S : Surface := ⟨T, true, fun _ => ⟨one, by omega⟩⟩
  refine ⟨⟨S, f, h.2.1⟩, ⟨S, f', h'.2.1⟩, rfl, rfl, three, h, h', fun ⟨_, ψ, conjugator⟩ => ?_⟩
  rw [MappingClass.isConjugator_iff_closed rfl] at conjugator
  exact not_matches ((exists_closedConjugates_iff_matches h h').1 ⟨ψ, conjugator⟩)

end MappingClasses.Examples
