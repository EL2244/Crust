import MappingClasses.Gluing.Atlas
import MappingClasses.Pieces.Basic

/-!
# The atlas of a punctured surface

The pieces of a curve system give an atlas of the deck group (`CutsInto.atlas`). The main point is that every region of
the universal cover is a translate of the region of one of the charts, as we see by walking through the tree of regions.
A restriction in the sense of the atlas is then the same as a restriction to a region (`restricts_iff`).
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- The action of a lift on fundamental groups. -/
def IsLift.deckEquiv {T T' : Triangulation} {φ : Perm Cusp} (h : IsLift T T' φ) : T.deck ≃* T'.deck where
  toFun γ := ⟨φ * γ.1 * φ⁻¹, h.conj_mem γ.2⟩
  invFun γ := ⟨φ⁻¹ * γ.1 * φ⁻¹⁻¹, h.inv.conj_mem γ.2⟩
  left_inv γ := Subtype.ext (by simp [mul_assoc])
  right_inv γ := Subtype.ext (by simp [mul_assoc])
  map_mul' γ δ := Subtype.ext (by simp [mul_assoc])

@[simp] theorem IsLift.deckEquiv_apply {T T' : Triangulation} {φ : Perm Cusp} (h : IsLift T T' φ) (γ : T.deck) :
    (h.deckEquiv γ).1 = φ * γ.1 * φ⁻¹ := rfl

namespace Triangulation

/-- The cusps that are collapsed to an end are those that the closed path around it does not move counterclockwise. -/
theorem IsPiece.eq_iff_not_ccw {T Y : Triangulation} {R : Set (Perm Cusp)} {c : Cusp → Cusp} (h : T.IsPiece R Y c)
    (p y : Cusp) : c p = y ↔ p ∉ leftOf (T.embed c (Y.loop y))⁻¹ := by
  obtain ⟨q, fibre⟩ | ⟨γ, hγ, fibre⟩ := h.fibre y
  · rw [h.embed_eq (T.loop_mem q) (h.induces_loop_of_cusp fibre), show c p = y ↔ p = q from Set.ext_iff.1 fibre p]
    refine ⟨fun eq => by simp [eq, leftOf, loop_apply_self], fun out => by_contra fun ne => out ?_⟩
    have before := (T.ccw_zpow_loop_iff (i := -1) (j := 0) ne).2 (by omega)
    have after := T.ccw_loop ne
    simp only [zpow_neg, zpow_one, zpow_zero, Perm.one_apply] at before
    simp only [leftOf, Set.mem_ofPred_eq, inv_inv]
    by_picture [before, after]
  · rw [h.embed_eq (h.system.isCurve γ hγ).mem (h.induces_loop_of_side hγ fibre),
      (h.system.isHyperbolic hγ).mem_leftOf_inv, not_not]
    exact Set.ext_iff.1 fibre p

/-- The curve system `R` cuts `T` into the given pieces, whose ends are listed by `E` and joined by `opp`. The map `c i`
collapses the universal cover onto a region over the piece `i`. -/
structure CutsInto (T : Triangulation) (R : Set (Perm Cusp)) {I E : Type} (piece : I → Triangulation)
    (pieceOf : E → I) (cusp : E → Cusp) (opp : E → E) (c : I → Cusp → Cusp) : Prop where
  nonempty : Nonempty I
  isPiece : ∀ i, T.IsPiece R (piece i) (c i)
  /-- Every puncture of every piece is listed. -/
  exists_end : ∀ i p, ∃ x, pieceOf x = i ∧ ∃ δ ∈ (piece i).deck, δ p = cusp x
  /-- None is listed twice. -/
  eq_of_fibre : ∀ x y, ∀ δ ∈ T.deck, (∀ p, c (pieceOf y) (δ p) = cusp y ↔ c (pieceOf x) p = cusp x) → x = y
  /-- A puncture of the surface is its own opposite. -/
  of_cusp : ∀ x p, c (pieceOf x) ⁻¹' {cusp x} = {p} → opp x = x
  /-- The opposite of a side of a curve is its other side. -/
  of_side : ∀ x, ∀ γ ∈ R, c (pieceOf x) ⁻¹' {cusp x} = leftOf γ →
    ∃ γ', T.SameCurve γ⁻¹ γ' ∧ c (pieceOf (opp x)) ⁻¹' {cusp (opp x)} = leftOf γ'

namespace CutsInto

variable {T T' : Triangulation} {R R' : Set (Perm Cusp)} {I I' E E' : Type}
  {piece : I → Triangulation} {pieceOf : E → I} {cusp : E → Cusp} {opp : E → E} {c : I → Cusp → Cusp}
  {piece' : I' → Triangulation} {pieceOf' : E' → I'} {cusp' : E' → Cusp} {opp' : E' → E'} {c' : I' → Cusp → Cusp}
  (h : T.CutsInto R piece pieceOf cusp opp c) {i j : I} {x y : E} {a b : T.deck} {g γ : Perm Cusp} {p : Cusp}

include h in
theorem system : T.IsCurveSystem R := h.nonempty.elim fun i => (h.isPiece i).system

open Classical in
/-- A closed path of a piece, as a member of the deck group. -/
def chart (i : I) (g : Perm Cusp) : T.deck :=
  if hg : g ∈ (piece i).deck then ⟨T.embed (c i) g, (h.isPiece i).embed_mem hg⟩ else 1

/-- The closed path around an end. -/
def side (x : E) : T.deck := h.chart (pieceOf x) ((piece (pieceOf x)).loop (cusp x))

theorem chart_val (hg : g ∈ (piece i).deck) : (h.chart i g).1 = T.embed (c i) g := by rw [chart, dite_eq_left hg]

theorem induces_chart (hg : g ∈ (piece i).deck) : Induces (c i) (c i) (h.chart i g).1 g :=
  h.chart_val hg ▸ (h.isPiece i).induces_embed hg

theorem chart_eq (induces : Induces (c i) (c i) a.1 g) : h.chart i g = a :=
  Subtype.ext ((h.chart_val ((h.isPiece i).mem_deck_of_induces a.2 induces)).trans ((h.isPiece i).embed_eq a.2 induces))

/-! ## The ends -/

theorem side_of_cusp (fibre : c (pieceOf x) ⁻¹' {cusp x} = {p}) : (h.side x).1 = T.loop p :=
  congrArg Subtype.val (h.chart_eq (a := ⟨_, T.loop_mem p⟩) ((h.isPiece _).induces_loop_of_cusp fibre))

theorem side_of_curve (hγ : γ ∈ R) (fibre : c (pieceOf x) ⁻¹' {cusp x} = leftOf γ) : (h.side x).1 = γ :=
  congrArg Subtype.val
    (h.chart_eq (a := ⟨γ, (h.system.isCurve γ hγ).mem⟩) ((h.isPiece _).induces_loop_of_side hγ fibre))

/-- An end is a puncture of the surface, or one of the two sides of a curve. -/
theorem side_cases (x : E) : (opp x = x ∧ ∃ p, (h.side x).1 = T.loop p) ∨ opp x ≠ x ∧ (h.side x).1 ∈ R ∧
    c (pieceOf x) ⁻¹' {cusp x} = leftOf (h.side x).1 ∧ IsConj (h.side (opp x)) (h.side x)⁻¹ := by
  obtain ⟨p, fibre⟩ | ⟨γ, hγ, fibre⟩ := (h.isPiece (pieceOf x)).fibre (cusp x)
  · exact .inl ⟨h.of_cusp x p fibre, p, h.side_of_cusp fibre⟩
  obtain ⟨γ', same, fibre'⟩ := h.of_side x γ hγ fibre
  obtain rfl := h.side_of_curve (h.system.mem_of_sameCurve (h.system.inv_mem γ hγ) same) fibre'
  obtain rfl := h.side_of_curve hγ fibre
  refine .inr ⟨fun eq => (h.system.isCurve _ hγ).not_sameCurve_inv (by simpa only [eq] using same.symm), hγ, fibre, ?_⟩
  obtain ⟨δ, hδ, eq⟩ := same
  exact (isConj_iff.2 ⟨⟨δ, hδ⟩, Subtype.ext eq⟩).symm

theorem collapse_eq_iff (x : E) (p : Cusp) : c (pieceOf x) p = cusp x ↔ p ∉ leftOf (h.side x).1⁻¹ := by
  rw [(h.isPiece _).eq_iff_not_ccw, side, h.chart_val (loop_mem ..)]

theorem eq_of_isConj (conj : IsConj (h.side x) (h.side y)) : x = y := by
  obtain ⟨δ, eq⟩ := isConj_iff.1 conj
  refine h.eq_of_fibre x y δ δ.2 fun p => ?_
  rw [h.collapse_eq_iff, h.collapse_eq_iff, ← eq, ← apply_mem_leftOf_conj (preservesOrder_of_mem δ.2) (x := p)]
  simp [mul_assoc]

theorem isConj_inv_iff : IsConj (h.side y) (h.side x)⁻¹ ↔ y = opp x ∧ y ≠ x := by
  obtain ⟨fixed, p, loop⟩ | ⟨ne, -, -, conj⟩ := h.side_cases x
  · refine iff_of_false (fun conj => ?_) (by simp [fixed])
    obtain ⟨δ, eq⟩ := isConj_iff.1 conj
    replace eq : δ.1 * (h.side y).1 * δ.1⁻¹ = (T.loop p)⁻¹ := loop ▸ congrArg Subtype.val eq
    have still : (δ.1 * (h.side y).1 * δ.1⁻¹) p = p := by simpa [eq] using T.zpow_loop_apply_self p (-1)
    obtain ⟨-, q, loop'⟩ | ⟨-, mem, -⟩ := h.side_cases y
    · rw [loop', ← loop_deck_apply δ.2] at eq still
      obtain rfl : p = δ.1 q := by simpa using (zpow_loop_apply_eq_iff (i := 1)).1 (by simpa using still)
      exact absurd ((zpow_loop_inj (i := 1) (j := -1)).1 (by simpa using eq)) (by omega)
    · exact (h.system.isCurve _ (h.system.conj_mem _ mem δ δ.2)).apply_ne p still
  · exact ⟨fun conj' => h.eq_of_isConj (conj.trans conj'.symm) ▸ ⟨rfl, ne⟩, fun ⟨eq, _⟩ => eq ▸ conj⟩

include h in
theorem opp_opp (x : E) : opp (opp x) = x := by
  by_cases ne : opp x = x
  · rw [ne, ne]
  obtain ⟨e, eq⟩ := isConj_iff.1 (h.isConj_inv_iff.2 ⟨rfl, ne⟩).symm
  exact (h.isConj_inv_iff.1 (isConj_iff.2 ⟨e, by rw [← eq]; group⟩)).1.symm

theorem eq_zpow (comm : Commute a (h.side x)) : ∃ k : ℤ, a = h.side x ^ k := by
  have eq : a.1 * (h.side x).1 * a.1⁻¹ = (h.side x).1 := congrArg Subtype.val (mul_inv_eq_of_eq_mul comm.eq)
  suffices ∃ k : ℤ, a.1 = (h.side x).1 ^ k from this.imp fun k eq => Subtype.ext eq
  obtain ⟨-, p, loop⟩ | ⟨-, mem, -⟩ := h.side_cases x
  · rw [loop] at eq ⊢
    exact exists_eq_zpow_loop a.2 (T.loop_injective ((loop_deck_apply a.2 p).trans eq))
  · exact (h.system.isCurve _ mem).exists_zpow_of_conj_eq a.2 eq

/-! ## The regions -/

/-- The translate by `a` of the region of the piece `i`. -/
def region (_ : T.CutsInto R piece pieceOf cusp opp c) (i : I) (a : T.deck) : Set (Perm Cusp) :=
  conjSet a.1 (regionOf R (c i))

include h in
theorem conjSet_eq (a : T.deck) : conjSet a.1 R = R := preserves_iff.1 (h.system.preserves a.2)

theorem isRegion (i : I) (a : T.deck) : IsRegion R (h.region i a) := by
  simpa only [region, h.conjSet_eq] using (h.isPiece i).isRegion.conj (preservesOrder_of_mem a.2)

theorem region_eq_iff {V : Set (Perm Cusp)} : h.region i a = V ↔ regionOf R (c i) = conjSet (a⁻¹).1 V := by
  constructor <;> intro eq
  · simp [← eq, region, ← conjSet_mul, conjSet_one]
  · simp [eq, region, ← conjSet_mul, conjSet_one]

/-- Different charts have inequivalent regions, and the stabilizer of each is the image of its chart. -/
theorem region_eq_region_iff : h.region i a = h.region j b ↔ i = j ∧ ∃ g ∈ (piece i).deck, b = a * h.chart i g := by
  have order := preservesOrder_of_mem (a⁻¹ * b).2
  rw [h.region_eq_iff, region, ← conjSet_mul, eq_comm, ← Subgroup.coe_mul,
    ← (h.isPiece j).exists_induces_iff (h.isPiece i) order (h.system.preserves (a⁻¹ * b).2)]
  constructor
  · rintro ⟨g, induces⟩
    obtain ⟨x, rfl, -⟩ := h.exists_end j ⊤
    obtain ⟨y, rfl, δ, hδ, near⟩ := h.exists_end i (g (cusp x))
    obtain rfl := h.eq_of_fibre x y _ (h.chart _ δ * (a⁻¹ * b)).2 fun p =>
      near ▸ ((h.induces_chart hδ).mul induces).eq_iff
    exact ⟨rfl, g, (h.isPiece _).mem_deck_of_induces (a⁻¹ * b).2 induces, by simp [h.chart_eq induces]⟩
  · rintro ⟨rfl, g, hg, rfl⟩
    exact ⟨g, by simpa using h.induces_chart hg⟩

theorem region_eq_regionRight (ne : opp x ≠ x) (a : T.deck) :
    (a * h.side x * a⁻¹).1 ∈ R ∧ h.region (pieceOf x) a = regionRight R (a * h.side x * a⁻¹).1 := by
  obtain ⟨-, mem, fibre, -⟩ := (h.side_cases x).resolve_left fun h => ne h.1
  rw [region, ((h.isPiece _).regionOf_eq_regionRight_iff mem).2 ⟨_, fibre⟩,
    conjSet_regionRight (preservesOrder_of_mem a.2), h.conjSet_eq]
  exact ⟨h.system.conj_mem _ mem a a.2, rfl⟩

/-- Each loop of a piece around a puncture is conjugate to the closed path around one of the listed ends. -/
theorem exists_side_of_induces (hγ : γ ∈ T.deck) (induces : Induces (c i) (c i) γ ((piece i).loop p)) :
    ∃ x, pieceOf x = i ∧ ∃ g ∈ (piece i).deck, (h.chart i g * h.side x * (h.chart i g)⁻¹).1 = γ := by
  obtain ⟨x, rfl, δ, hδ, near⟩ := h.exists_end i p
  refine ⟨x, rfl, δ⁻¹, inv_mem hδ,
    congrArg Subtype.val ((h.chart_eq ?_).symm.trans (h.chart_eq (a := ⟨γ, hγ⟩) induces))⟩
  rw [show p = δ⁻¹ (cusp x) by simp [← near], loop_deck_apply (inv_mem hδ)]
  exact (h.induces_chart (inv_mem hδ)).conj (h.induces_chart (loop_mem ..))

/-- Each boundary line of a region is a translate of a listed end. -/
theorem exists_side_of_region (hγ : γ ∈ R) (eq : h.region i a = regionRight R γ) :
    ∃ x b, opp x ≠ x ∧ (b * h.side x * b⁻¹).1 = γ := by
  have mem := h.system.conj_mem γ hγ _ (a⁻¹).2
  rw [h.region_eq_iff, conjSet_regionRight (preservesOrder_of_mem (a⁻¹).2), h.conjSet_eq] at eq
  obtain ⟨p, fibre⟩ := ((h.isPiece i).regionOf_eq_regionRight_iff mem).1 eq
  obtain ⟨x, -, g, -, conj⟩ :=
    h.exists_side_of_induces (h.system.isCurve _ mem).mem ((h.isPiece i).induces_loop_of_side mem fibre)
  refine ⟨x, a * h.chart i g, ((h.side_cases x).resolve_left fun ⟨_, q, loop⟩ => ?_).1, ?_⟩
  · exact (h.system.isCurve _ mem).apply_ne ((h.chart i g).1 q) (by rw [← conj]; simp [loop, loop_apply_self])
  · simpa [mul_assoc] using congrArg (a.1 * · * a.1⁻¹) conj

theorem region_across {e : T.deck} (he : e * h.side (opp x) * e⁻¹ = (h.side x)⁻¹) (a : T.deck) :
    h.region (pieceOf (opp x)) (a * e) = regionRight R (a * h.side x * a⁻¹).1⁻¹ := by
  have ne := (h.isConj_inv_iff.1 (isConj_iff.2 ⟨e, he⟩)).2
  rw [(h.region_eq_regionRight (by rwa [h.opp_opp, ne_comm]) _).2, ← Subgroup.coe_inv, ← inv_inv (h.side x), ← he]
  congr 2

/-- By crossing curves one can reach every region. -/
theorem exists_region {P : I → T.deck → Prop} (inside : ∀ i a, ∀ g ∈ (piece i).deck, P i a → P i (a * h.chart i g))
    (across : ∀ x a e, e * h.side (opp x) * e⁻¹ = (h.side x)⁻¹ → P (pieceOf x) a → P (pieceOf (opp x)) (a * e))
    (start : P i a) {V : Set (Perm Cusp)} (hV : IsRegion R V) : ∃ j b, h.region j b = V ∧ P j b := by
  refine h.system.region_induction (P := fun V => ∃ j b, h.region j b = V ∧ P j b) (h.isRegion i a) ⟨i, a, rfl, start⟩
    (fun γ hγ ⟨j, b, eq, holds⟩ => ?_) hV
  obtain ⟨x, b', ne, rfl⟩ := h.exists_side_of_region ((h.isRegion i a).subset hγ) eq
  obtain ⟨rfl, g, hg, rfl⟩ := h.region_eq_region_iff.1 (eq.trans (h.region_eq_regionRight ne b').2.symm)
  obtain ⟨e, he⟩ := isConj_iff.1 (h.isConj_inv_iff.2 ⟨rfl, ne⟩)
  exact ⟨_, _, h.region_across he _, across x _ e he (inside _ b g hg holds)⟩

/-- The atlas of the deck group that the pieces give. -/
def atlas : Atlas piece pieceOf cusp opp T.deck where
  chart := h.chart
  side := h.side
  opp_opp := h.opp_opp
  exists_end := h.exists_end
  chart_mul hg hg' := h.chart_eq ((h.induces_chart hg).mul (h.induces_chart hg'))
  chart_inj hg hg' eq := Induces.unique (h.isPiece _).surjective (h.induces_chart hg) (eq ▸ h.induces_chart hg')
  chart_loop _ := rfl
  eq_zpow := h.eq_zpow
  eq_of_isConj := h.eq_of_isConj
  isConj_inv_iff := h.isConj_inv_iff
  connected P inside across i a j b start := by
    obtain ⟨j', b', eq, holds⟩ := h.exists_region inside across start (h.isRegion j b)
    obtain ⟨rfl, g, hg, rfl⟩ := h.region_eq_region_iff.1 eq
    exact inside _ _ g hg holds

theorem region_surjective {V : Set (Perm Cusp)} (hV : IsRegion R V) : ∃ i a, h.region i a = V := by
  simpa using h.exists_region (P := fun _ _ => True) (i := h.nonempty.some) (a := 1) (by simp) (by simp) trivial hV

/-- Every side of a curve is listed. -/
theorem exists_side (hγ : γ ∈ R) : ∃ x a, opp x ≠ x ∧ (a * h.side x * a⁻¹).1 = γ :=
  let ⟨_, _, eq⟩ := h.region_surjective (h.system.isRegion_regionRight hγ)
  h.exists_side_of_region hγ eq

/-- Every puncture of the surface is listed. -/
theorem exists_side_eq_loop (p : Cusp) : ∃ x a, opp x = x ∧ (a * h.side x * a⁻¹).1 = T.loop p := by
  obtain ⟨i, a, eq⟩ := h.region_surjective (h.system.isRegion_regionAt p)
  rw [h.region_eq_iff, conjSet_regionAt (preservesOrder_of_mem (a⁻¹).2), h.conjSet_eq,
    (h.isPiece i).regionOf_eq_regionAt_iff] at eq
  obtain ⟨x, -, g, -, conj⟩ := h.exists_side_of_induces (loop_mem ..) ((h.isPiece i).induces_loop_of_cusp eq)
  rw [loop_deck_apply (a⁻¹).2] at conj
  have loop : (a * h.chart i g * h.side x * (a * h.chart i g)⁻¹).1 = T.loop p := by
    simpa [mul_assoc] using congrArg (a.1 * · * a.1⁻¹) conj
  exact ⟨x, _, by_contra fun ne =>
    (h.system.isCurve _ (loop ▸ (h.region_eq_regionRight ne _).1)).apply_ne p (T.loop_apply_self p), loop⟩

/-! ## Restrictions -/

/-- The restrictions of a lift are determined by its action on the fundamental group. -/
theorem restricts_iff (h' : T'.CutsInto R' piece' pieceOf' cusp' opp' c') {φ u : Perm Cusp} (hφ : IsLift T T' φ)
    {j : I'} {a : T'.deck} :
    h.atlas.Restricts h'.atlas hφ.deckEquiv i j u a ↔ Induces (c i) (c' j) (a.1⁻¹ * φ) u := by
  have lift := hφ.deck_mul (inv_mem a.2)
  have key (hu : IsLift (piece i) (piece' j) u) {g} (hg : g ∈ (piece i).deck) :
      hφ.deckEquiv (h.chart i g) = a * h'.chart j (u * g * u⁻¹) * a⁻¹ ↔
        T'.embed (c' j) (u * g * u⁻¹) = a.1⁻¹ * φ * T.embed (c i) g * (a.1⁻¹ * φ)⁻¹ := by
    rw [← h.chart_val hg, ← h'.chart_val (hu.conj_mem hg), eq_comm, mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq,
      Subtype.ext_iff]
    simp [mul_assoc]
  refine ⟨fun r p => ?_, fun induces => ?_⟩
  · rw [(h'.isPiece j).eq_iff_not_ccw, r.isLift.loop_apply, (key r.isLift (loop_mem ..)).1 (r.eq _ (loop_mem ..)),
      conj_inv, apply_mem_leftOf_conj lift.preservesOrder, ← (h.isPiece i).eq_iff_not_ccw]
  · have hu := (h.isPiece i).isLift (h'.isPiece j) lift induces
    exact ⟨hu, fun g hg => (key hu hg).2 ((h.isPiece i).embed_conj (h'.isPiece j) lift induces hg)⟩

end CutsInto

end Triangulation

end MappingClasses
