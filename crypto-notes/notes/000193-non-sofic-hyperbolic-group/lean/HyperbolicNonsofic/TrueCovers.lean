import HyperbolicNonsofic.Complex
import HyperbolicNonsofic.CoverCount
import HyperbolicNonsofic.TrueCovers.Sheets

/-!
# From Theorem 6.1 to Theorem 1.2

A finite cover of `X` is an approximate cover in which every lift closes up, and its triangles are the lifts. So all the
errors that Theorem 6.1 promises are lamps that stay on.
-/

noncomputable section

open Equiv Finset AbstractSimplicialComplex

namespace AbstractSimplicialComplex.Sheets

open HyperbolicNonsofic

variable {W J : Type} [DecidableEq W] {Y : AbstractSimplicialComplex W} {π : W → Vertex} (S : Y.Sheets π J)

/-- The permutations `p_e` that describe the cover. -/
def edgePerm (e : Edge) : Perm J := S.perm e.start e.stop

/-- The edge `(e, j)` of the cover. -/
def liftEdge (e : Edge) (j : J) : Finset W := {S.point (e.start, j), S.point (e.stop, S.edgePerm e j)}

/-- The three vertices that a lift visits. -/
def liftTriangle : G × J → Finset W
  | (g, j) => {S.point (vertex g 2, j), S.point (vertex g 0, S.edgePerm (edge g 0) j),
      S.point (vertex g 1, S.edgePerm (edge g 1) (S.edgePerm (edge g 0) j))}

theorem image_liftTriangle (ω : G × J) : (S.liftTriangle ω).image π = triangle ω.1 := by
  ext v
  simp only [liftTriangle, image_insert, image_singleton, S.proj_point, triangle, mem_insert, mem_singleton]
  tauto

omit [DecidableEq W] in
private theorem point_ne {g : G} {i k : Fin 3} {j l : J} (h : i ≠ k) :
    S.point (vertex g i, j) ≠ S.point (vertex g k, l) := fun e => h (congrArg (·.1.type) (S.point.injective e))

theorem liftTriangle_injective : S.liftTriangle.Injective := by
  rintro ⟨g, j⟩ ⟨g', j'⟩ e
  obtain rfl : g = g' := triangle_injective (by rw [← S.image_liftTriangle (g, j), e, image_liftTriangle])
  have : S.point (vertex g 2, j) ∈ S.liftTriangle (g, j') := e ▸ mem_insert_self ..
  simpa [liftTriangle, vertex] using this

/-- A face over the triangle `g` is the lift that starts in it, and that lift is closed. -/
theorem eq_liftTriangle (h : Y.IsCover X π) {t : Finset W} {g : G} {j : J} (face : t ∈ Y.faces)
    (above : t.image π = triangle g) (start : S.point (vertex g 2, j) ∈ t) :
    S.liftTriangle (g, j) = t ∧ S.edgePerm (edge g 2) (S.edgePerm (edge g 1) (S.edgePerm (edge g 0) j)) = j := by
  have step (i) {j} (hj : S.point (vertex g (i - 1), j) ∈ t) : S.point (vertex g i, S.edgePerm (edge g i) j) ∈ t := by
    simp only [edgePerm, start_stop]
    exact S.follow face hj (by rw [above]; fin_cases i <;> simp [triangle])
  have first := step 0 start
  have second := step 1 first
  refine ⟨eq_of_subset_of_card_le (insert_subset start (insert_subset first (singleton_subset_iff.2 second))) ?_, ?_⟩
  · rw [← card_image_of_injOn (h.injOn t face), above, ← S.image_liftTriangle (g, j)]
    exact card_image_le
  · simpa using h.injOn t face (step 2 second) start (by simp only [S.proj_point])

/-- Every lift is a face of the cover, and is closed. -/
theorem liftTriangle_closed (h : Y.IsCover X π) (g : G) (j : J) : S.liftTriangle (g, j) ∈ Y.faces ∧
    S.edgePerm (edge g 2) (S.edgePerm (edge g 1) (S.edgePerm (edge g 0) j)) = j := by
  obtain ⟨t, ⟨face, start⟩, above⟩ := (h.bijOn (S.point (vertex g 2, j))).surjOn (a := triangle g)
    ⟨⟨insert_nonempty .., g, subset_rfl⟩, by simp [S.proj_point, triangle]⟩
  obtain ⟨rfl, closed⟩ := S.eq_liftTriangle h face above start
  exact ⟨face, closed⟩

/-- The triangles of the cover are the lifts. -/
theorem triangles_eq (h : Y.IsCover X π) : Y.triangles = Set.range S.liftTriangle := by
  ext t
  constructor
  · intro ht
    obtain ⟨g, above⟩ := triangles_X ▸ h.image_mem_triangles ht
    obtain ⟨w, hw, e⟩ := mem_image.1 (show vertex g 2 ∈ t.image π by simp [← above, triangle])
    obtain ⟨⟨v, j⟩, rfl⟩ := S.point.surjective w
    obtain rfl : v = vertex g 2 := (S.proj_point _).symm.trans e
    exact ⟨_, (S.eq_liftTriangle h ht.1 above.symm hw).1⟩
  · rintro ⟨⟨g, j⟩, rfl⟩
    exact ⟨(S.liftTriangle_closed h g j).1,
      card_eq_three.2 ⟨_, _, _, S.point_ne (by decide), S.point_ne (by decide), S.point_ne (by decide), rfl⟩⟩

/-- The simplicial coboundary is the `δβ` of Section 4.1. -/
theorem coboundary_liftTriangle (h : Y.IsCover X π) (β : Finset W → ZMod 2) (ω : G × J) :
    coboundary β (S.liftTriangle ω) = toggles S.edgePerm (fun e j => β (S.liftEdge e j)) ω := by
  rw [liftTriangle, coboundary_three (S.point_ne (by decide)) (S.point_ne (by decide)) (S.point_ne (by decide))]
  simp [toggles, Fin.sum_univ_three, entry, liftEdge, start_stop, (S.liftTriangle_closed h _ _).2]
  rfl

end AbstractSimplicialComplex.Sheets

namespace HyperbolicNonsofic

variable {I : Finset K}

/-- On every finite cover, more than a ninth of the lamps stay on. -/
theorem farFromCoboundaries (hI : IsHalf I) : X.FarFromCoboundariesOnCovers (cochain I) (1 / 9) := by
  intro W _ _ ⟨w⟩ Y π cover β
  obtain ⟨S⟩ := cover.nonempty_sheets connected_X (π w)
  have : Nonempty {w' // π w' = π w} := ⟨⟨w, rfl⟩⟩
  let switches (e j) := β (S.liftEdge e j)
  have closed : openLifts S.edgePerm = ∅ :=
    eq_empty_of_forall_notMem fun ⟨g, j⟩ h => mem_openLifts.1 h (S.liftTriangle_closed cover g j).2
  have lamps : Y.mismatches π (cochain I) β = S.liftTriangle '' lampsOn I S.edgePerm switches := by
    rw [mismatches, S.triangles_eq cover]
    refine Set.image_preimage_eq_range_inter.symm.trans (congrArg _ (Set.ext fun ω => ?_))
    show coboundary β _ ≠ cochain I _ ↔ _
    simp [lampsOn, switches, S.coboundary_liftTriangle cover, S.image_liftTriangle, cochain_triangle]
  have count := (Nat.cast_le (α := ℝ)).2 (many_errors hI S.edgePerm switches)
  have pos := (Nat.cast_pos (α := ℝ)).2 (Fintype.card_pos (α := G × {w' // π w' = π w}))
  rw [lamps, S.triangles_eq cover, ← Set.image_univ, Set.ncard_image_of_injective _ S.liftTriangle_injective,
    Set.ncard_image_of_injective _ S.liftTriangle_injective, Set.ncard_univ, Nat.card_eq_fintype_card,
    Set.ncard_coe_finset]
  push_cast [closed, card_empty] at count
  linarith

/-- On `X` itself, with no switch pressed, exactly an eighth of the lamps are on. -/
theorem nearly_sharp : NearlySharp := fun I hI far => by
  have : Nonempty Vertex := ⟨vertex 1 0⟩
  have lamps : X.mismatches id (cochain I) 0 = triangle '' litTriangles I := by
    rw [mismatches, triangles_X]
    refine Set.image_preimage_eq_range_inter.symm.trans (congrArg _ (Set.ext fun g => ?_))
    show coboundary 0 _ ≠ cochain I _ ↔ _
    simp [coboundary, cochain_triangle, φ, litTriangles]
  have := far Vertex X id isCover_id 0
  rw [lamps, card_triangles_X, ← card_G, ← card_litTriangles hI, Set.ncard_image_of_injective _ triangle_injective,
    Set.ncard_coe_finset] at this
  push_cast at this
  linarith

end HyperbolicNonsofic
