import MappingClasses.Compute.Sequences
import MappingClasses.Pieces.Tight

/-!
# The gaps between the strands of a curve system

A curve system cuts each triangle into a *central region*, which meets all three sides, and strips that cut off a corner
(Figure 5 of note 000179 on braids). A region of the universal cover meets an edge in at most one of the gaps between the
strands. The position of that gap is the *depth* of the edge's first cusp: the number of axes between the cusp and the
region. Comparing it with the number of strands in the corner tells us how the region continues in the next triangle
(`depth_cases`). This is how the normal coordinates of the system determine the collapse maps of its pieces.
-/

noncomputable section

namespace MappingClasses.Cutting

open Complexity Equiv Triangulation

/-- The number of strands that cut off the corner on the left of the beginning of `e`. -/
def cornerWeight (T : Triangulation) (code : SystemCode) (e : Fin T.size) : ℕ :=
  ((code.getD e ⟨0⟩).val + (code.getD (T.next (T.next e)) ⟨0⟩).val - (code.getD (T.next e) ⟨0⟩).val) / 2

/-- The number of axes between the cusp `x` and the region of `c`. -/
def depth (R : Set (Perm Cusp)) (c : Cusp → Cusp) (x : Cusp) : ℕ := {γ ∈ regionOf R c | x ∈ leftOf γ}.ncard

/-- The edge `E` is *central*: the region of `c` contains the centre of the triangle on its left. -/
structure Central (c : Cusp → Cusp) (E : Chord) : Prop where
  farey : Farey E.1 E.2
  ccw : Ccw (c E.1) (c E.2) (c (apex E.1 E.2))

/-- The next side of the triangle on the left. -/
def nextEdge (E : Chord) : Chord := (E.2, apex E.1 E.2)

variable {T Y : Triangulation} {R : Set (Perm Cusp)} {c : Cusp → Cusp} {b x y z : Cusp} {e : Fin T.size} {E F : Chord}

@[ptime] theorem btime_cornerWeight {A : Type} {e : A → Tree} {T : A → Triangulation} {code : A → SystemCode}
    {i : ∀ a, Fin (T a).size} (hT : PTime e T) (hcode : PTime e code) (hi : PTime e i) :
    BTime e fun a => cornerWeight (T a) (code a) (i a) := by
  polytime

theorem Central.next (hE : Central c E) : Central c (nextEdge E) :=
  have t := hE.farey.triangle.rotate
  ⟨t.farey, by simpa only [nextEdge, t.apex_eq] using hE.ccw.rotate⟩

theorem Central.triangle (hE : Central c E) (tight : IsTight c) : FareyTriangle (c E.1) (c E.2) (c (apex E.1 E.2)) :=
  tight.fareyTriangle hE.farey.triangle hE.ccw

/-- A normal coordinate can be read off any lift of its edge. -/
theorem getD_systemCode (hR : T.IsCurveSystem R) (lies : T.Over x y e) :
    ((T.systemCode R).getD e ⟨0⟩).val = {γ ∈ R | x ∈ leftOf γ ∧ y ∉ leftOf γ}.ncard := by
  obtain ⟨δ, hδ, rfl, rfl⟩ := (T.over_liftEdge e).exists_deck lies
  simp only [systemCode, List.getD_eq_getElem?_getD, List.getElem?_ofFn, e.2, dite_eq_left, Option.getD_some]
  rw [← Set.ncard_image_of_injective _ (f := fun γ => δ * γ * δ⁻¹) fun _ _ => by simp]
  congr 1
  ext γ
  obtain ⟨γ, rfl⟩ := (MulAut.conj δ).surjective γ
  simp [hR.preserves hδ γ, apply_mem_leftOf_conj (preservesOrder_of_mem hδ)]

variable (h : T.IsPiece R Y c)
include h

/-- The strands on an edge separate one of its ends from the region. Some axis separates both ends from it exactly if
the edge is collapsed. -/
theorem depth_add_depth (lies : T.Over x y e) : ∃ both : ℕ,
    (depth R c x + depth R c y = ((T.systemCode R).getD e ⟨0⟩).val + 2 * both ∧
      both ≤ min (depth R c x) (depth R c y)) ∧
      (c x = c y ↔ 0 < both) := by
  have V := h.isRegion
  let only (x y : Cusp) := {γ ∈ regionOf R c | x ∈ leftOf γ ∧ y ∉ leftOf γ}
  let both (x y : Cusp) := {γ ∈ regionOf R c | x ∈ leftOf γ ∧ y ∈ leftOf γ}
  have finite (x : Cusp) (P : Perm Cusp → Prop) : {γ ∈ regionOf R c | x ∈ leftOf γ ∧ P γ}.Finite :=
    (V.finite x).subset fun _ m => ⟨m.1, m.2.1⟩
  have split (x y : Cusp) : depth R c x = (only x y).ncard + (both x y).ncard := by
    rw [depth, ← Set.ncard_inter_add_ncard_sdiff_eq_ncard _ {γ | y ∈ leftOf γ} (V.finite x), add_comm]
    congr 2 <;> exact Set.ext fun _ => and_assoc
  have strands : {γ ∈ R | x ∈ leftOf γ ∧ y ∉ leftOf γ} = only x y ∪ (·⁻¹) '' only y x := by
    ext γ
    simp only [Set.mem_union, Set.mem_image, inv_eq_iff_eq_inv, exists_eq_right, only, Set.mem_ofPred_eq]
    by_cases hγ : γ ∈ R
    · simp only [V.inv_mem_iff γ hγ, (h.system.isHyperbolic hγ).mem_leftOf_inv]
      grind
    · simp [hγ, mt (@V.subset γ) hγ, mt (@V.subset γ⁻¹) (mt h.system.inv_mem_iff.1 hγ)]
  refine ⟨(both x y).ncard, ?_, ?_⟩
  · rw [getD_systemCode h.system lies, strands,
      Set.ncard_union_eq (Set.disjoint_left.2 ?_) (finite ..) ((finite ..).image _),
      Set.ncard_image_of_injective _ inv_injective, split x y, split y x,
      show both y x = both x y from Set.ext fun _ => and_congr_right' and_comm]
    · simp only [only]
      omega
    · rintro _ m ⟨γ, m', rfl⟩
      exact (V.inv_mem_iff γ m'.1.1).1 m.1 m'.1
  · rw [Set.ncard_pos (finite ..), h.eq_iff_sameEnd]
    exact or_iff_right lies.farey.ne

/-- Where a region that crosses an edge goes in the triangle on its left. It turns right if its position exceeds the
corner weight, and left if its position is less. Otherwise it contains the centre. -/
theorem depth_cases (lies : T.Over x y e) (ne : c x ≠ c y) :
    let k := cornerWeight T (T.systemCode R)
    depth R c x + depth R c y = k e + k (T.next e) ∧
      (c (apex x y) = c x ↔ k e < depth R c x) ∧ (c (apex x y) = c y ↔ depth R c x < k e) ∧
      (k e ≤ depth R c x → depth R c (apex x y) + k e = depth R c x + k (T.next (T.next e))) := by
  have t := lies.farey.triangle
  obtain ⟨a, ha, a_pos⟩ := depth_add_depth h lies
  obtain ⟨b, hb, b_pos⟩ := depth_add_depth h (lies.next t)
  obtain ⟨d, hd, d_pos⟩ := depth_add_depth h ((lies.next t).next t.rotate)
  have : ¬ (0 < b ∧ 0 < d) := fun pos => ne ((b_pos.2 pos.1).trans (d_pos.2 pos.2)).symm
  have := mt a_pos.2 ne
  simp only [cornerWeight, T.next_next_next, d_pos, eq_comm.trans b_pos]
  omega

/-- What lies between two cusps of one end belongs to that end. -/
theorem collapse_eq_of_linked (linked : Linked x z b y) (eq : c z = c x) (ne : c x ≠ c y) : c b = c x := by
  obtain ⟨p, fibre⟩ | ⟨γ, hγ, fibre⟩ := h.fibre (c x) <;>
    simp only [Set.ext_iff, Set.mem_preimage, Set.mem_singleton_iff] at fibre
  · exact absurd (((fibre x).1 rfl).trans ((fibre z).1 eq).symm) linked.ne_left
  · by_contra out
    exact (h.system.isHyperbolic hγ).not_linked ((fibre x).1 rfl) ((fibre z).1 eq) (mt (fibre b).2 out)
      (mt (fibre y).2 ne.symm) linked

/-- Each edge of the piece comes from only one central edge. -/
theorem Central.unique (tight : IsTight c) (hE : Central c E) (hF : Central c F) (eq : E.map c c = F.map c c) :
    E = F := by
  obtain ⟨first, second⟩ : c E.1 = c F.1 ∧ c E.2 = c F.2 := Prod.ext_iff.1 eq
  have := (h.existsUnique_fareyTriangle tight (hF.triangle tight)).unique (y₁ := (E.1, E.2, _)) (y₂ := (F.1, F.2, _))
    ⟨hE.farey.triangle, first, second, (first ▸ second ▸ hE.triangle tight).unique (hF.triangle tight)⟩
    ⟨hF.farey.triangle, rfl, rfl, rfl⟩
  exact congrArg (fun p : Cusp × Cusp × Cusp => (p.1, p.2.1)) this

end MappingClasses.Cutting
