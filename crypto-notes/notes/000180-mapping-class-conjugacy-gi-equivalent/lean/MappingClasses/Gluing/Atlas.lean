import MappingClasses.Cover.Lifts

/-!
# Pieces inside a fundamental group

The criterion for conjugacy is the same for punctured and for closed surfaces. To prove it once, we describe a surface
that is cut into pieces only by its fundamental group `π` and the way in which the groups of the pieces lie in it. This
is a graph of groups. We call it an *atlas*, and call the inclusion of the group of a piece a *chart*.

The pieces are indexed by `I` and their ends by `E`. The end `x` is the puncture of the piece `pieceOf x` under
`cusp x`. It is joined to the end `opp x`, or is a puncture of the surface if `opp x = x`. In the comments we picture
the universal cover, cut into regions by the lifts of the curves. The *region of a chart* is the one that its image
stabilizes.

We then say what it means for a map of fundamental groups to restrict to a class between two pieces, and show that this
class is unique.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- What we need to know about the fundamental group `π` of a surface that is glued from the given pieces. -/
structure Atlas {I E : Type} (piece : I → Triangulation) (pieceOf : E → I) (cusp : E → Cusp) (opp : E → E)
    (π : Type) [Group π] where
  /-- A closed path of a piece, as a closed path of the surface. -/
  chart : I → Perm Cusp → π
  /-- The closed path around an end. It is a peripheral loop, or runs along one side of a curve. -/
  side : E → π
  opp_opp : ∀ x, opp (opp x) = x
  /-- Every puncture of every piece is listed. -/
  exists_end : ∀ i p, ∃ x, pieceOf x = i ∧ ∃ δ ∈ (piece i).deck, δ p = cusp x
  chart_mul : ∀ {i g h}, g ∈ (piece i).deck → h ∈ (piece i).deck → chart i (g * h) = chart i g * chart i h
  chart_inj : ∀ {i g h}, g ∈ (piece i).deck → h ∈ (piece i).deck → chart i g = chart i h → g = h
  chart_loop : ∀ x, chart (pieceOf x) ((piece (pieceOf x)).loop (cusp x)) = side x
  /-- The path around an end commutes only with its own powers. -/
  eq_zpow : ∀ {x a}, Commute a (side x) → ∃ k : ℤ, a = side x ^ k
  /-- The paths around different ends are not freely homotopic. -/
  eq_of_isConj : ∀ {x y}, IsConj (side x) (side y) → x = y
  /-- One of them is homotopic to the reverse of another exactly at the two sides of a curve. -/
  isConj_inv_iff : ∀ {x y}, IsConj (side y) (side x)⁻¹ ↔ y = opp x ∧ y ≠ x
  /-- The regions of the universal cover hang together. The pair `(i, a)` stands for the translate by `a` of the region
  of the chart `i`. -/
  connected : ∀ P : I → π → Prop, (∀ i a, ∀ h ∈ (piece i).deck, P i a → P i (a * chart i h)) →
    (∀ x a e, e * side (opp x) * e⁻¹ = (side x)⁻¹ → P (pieceOf x) a → P (pieceOf (opp x)) (a * e)) →
    ∀ i a j b, P i a → P j b

namespace Atlas

variable {I I' I'' E E' E'' π π' π'' : Type} [Group π] [Group π'] [Group π'']
  {piece : I → Triangulation} {pieceOf : E → I} {cusp : E → Cusp} {opp : E → E}
  {piece' : I' → Triangulation} {pieceOf' : E' → I'} {cusp' : E' → Cusp} {opp' : E' → E'}
  {piece'' : I'' → Triangulation} {pieceOf'' : E'' → I''} {cusp'' : E'' → Cusp} {opp'' : E'' → E''}

section
variable (A : Atlas piece pieceOf cusp opp π) {i : I} {h : Perm Cusp} {x : E}

/-- A chart, as a homomorphism on the group of its piece. -/
def chartHom (i : I) : (piece i).deck →* π := .mk' (fun g => A.chart i g) fun g g' => A.chart_mul g.2 g'.2

theorem chartHom_injective (i : I) : Function.Injective (A.chartHom i) := fun g g' eq =>
  Subtype.ext (A.chart_inj g.2 g'.2 eq)

theorem chart_one (i : I) : A.chart i 1 = 1 := map_one (A.chartHom i)

theorem chart_zpow (hh : h ∈ (piece i).deck) (k : ℤ) : A.chart i (h ^ k) = A.chart i h ^ k :=
  map_zpow (A.chartHom i) ⟨h, hh⟩ k

theorem chart_inv (hh : h ∈ (piece i).deck) : A.chart i h⁻¹ = (A.chart i h)⁻¹ := map_inv (A.chartHom i) ⟨h, hh⟩

theorem chart_conj {g : Perm Cusp} (hg : g ∈ (piece i).deck) (hh : h ∈ (piece i).deck) :
    A.chart i (g * h * g⁻¹) = A.chart i g * A.chart i h * (A.chart i g)⁻¹ := by
  rw [A.chart_mul (mul_mem hg hh) (inv_mem hg), A.chart_mul hg hh, A.chart_inv hg]

theorem chart_loop_zpow (x : E) (k : ℤ) :
    A.chart (pieceOf x) ((piece (pieceOf x)).loop (cusp x) ^ k) = A.side x ^ k := by
  rw [A.chart_zpow (Triangulation.loop_mem ..), A.chart_loop]

theorem side_zpow_injective (x : E) : Function.Injective fun k : ℤ => A.side x ^ k := fun m n eq =>
  Triangulation.zpow_loop_inj.1 <| A.chart_inj (zpow_mem (Triangulation.loop_mem ..) m)
    (zpow_mem (Triangulation.loop_mem ..) n) ((A.chart_loop_zpow x m).trans (eq.trans (A.chart_loop_zpow x n).symm))

/-! ## Crossing a curve -/

include A in
/-- One side of each curve can be singled out. -/
theorem exists_orientation : ∃ S : E → Prop, ∀ x, opp x ≠ x → (S (opp x) ↔ ¬ S x) := by
  obtain ⟨_, -⟩ := exists_wellFoundedLT E
  exact ⟨fun x => x < opp x, fun x ne => by simp only [A.opp_opp, not_lt, ne.le_iff_lt]⟩

theorem exists_doors : ∃ e : E → π, ∀ x, e (opp x) = (e x)⁻¹ ∧
    (opp x ≠ x → e x * A.side (opp x) * (e x)⁻¹ = (A.side x)⁻¹) := by
  classical
  obtain ⟨S, hS⟩ := A.exists_orientation
  have (x : E) : ∃ e, opp x ≠ x → e * A.side (opp x) * e⁻¹ = (A.side x)⁻¹ := by
    by_cases ne : opp x = x
    · exact ⟨1, fun h => absurd ne h⟩
    · exact (isConj_iff.1 (A.isConj_inv_iff.2 ⟨rfl, ne⟩)).imp fun _ h _ => h
  choose e he using this
  refine ⟨fun x => if opp x = x then 1 else if S x then e x else (e (opp x))⁻¹, fun x => ?_⟩
  by_cases ne : opp x = x
  · simp [ne]
  have back := he (opp x) (by rwa [A.opp_opp, ne_comm])
  rw [A.opp_opp, eq_comm, inv_eq_iff_eq_inv] at back
  by_cases s : S x <;> simp only [A.opp_opp, ne, Ne.symm ne, hS x ne, s, ite_true, ite_false, not_true, not_false_iff]
  · exact ⟨trivial, he x⟩
  · exact ⟨by group, fun _ => by rw [back]; group⟩

/-- A chosen way to cross the curve at the end `x`. The region on the other side is the translate by `door x` of the
region of a chart. In a graph of groups this is the stable letter of the edge. -/
def door (x : E) : π := A.exists_doors.choose x

theorem door_opp (x : E) : A.door (opp x) = (A.door x)⁻¹ := (A.exists_doors.choose_spec x).1

theorem door_conj (ne : opp x ≠ x) : A.door x * A.side (opp x) * (A.door x)⁻¹ = (A.side x)⁻¹ :=
  (A.exists_doors.choose_spec x).2 ne

theorem door_mul_zpow (ne : opp x ≠ x) (k : ℤ) : A.door x * A.side (opp x) ^ k = A.side x ^ (-k) * A.door x := by
  rw [zpow_neg, ← inv_zpow, ← A.door_conj ne, conj_zpow]
  group

/-- Any other way to cross a curve winds around it first. -/
theorem eq_zpow_mul_door {e : π} (he : e * A.side (opp x) * e⁻¹ = (A.side x)⁻¹) :
    opp x ≠ x ∧ ∃ k : ℤ, e = A.side x ^ k * A.door x := by
  have ne := (A.isConj_inv_iff.1 (isConj_iff.2 ⟨e, he⟩)).2
  have comm : Commute (e * (A.door x)⁻¹) (A.side x)⁻¹ := by
    show _ * _ = _ * _
    conv_lhs => rw [← A.door_conj ne]
    rw [← he]
    group
  obtain ⟨k, hk⟩ := A.eq_zpow (by simpa using comm.inv_right)
  exact ⟨ne, k, by rw [← hk]; group⟩

end

/-! ## Restrictions -/

/-- The map `Φ` takes the region of the chart `i` to the translate by `c` of the region of the chart `j`, and acts on it
as `u`. -/
structure Restricts (A : Atlas piece pieceOf cusp opp π) (A' : Atlas piece' pieceOf' cusp' opp' π') (Φ : π → π')
    (i : I) (j : I') (u : Perm Cusp) (c : π') : Prop where
  isLift : IsLift (piece i) (piece' j) u
  eq : ∀ h ∈ (piece i).deck, Φ (A.chart i h) = c * A'.chart j (u * h * u⁻¹) * c⁻¹

namespace Restricts

variable {A : Atlas piece pieceOf cusp opp π} {A' : Atlas piece' pieceOf' cusp' opp' π'}
  {A'' : Atlas piece'' pieceOf'' cusp'' opp'' π''} {Φ Φ' : π → π'} {i : I} {j j' : I'} {l : I''} {x : E} {x' : E'}
  {k u u' : Perm Cusp} {c c' z : π'}

theorem id (A : Atlas piece pieceOf cusp opp π) (i : I) : A.Restricts A id i i 1 1 := ⟨.one _, by simp⟩

theorem comp {Ψ : π' →* π''} {d : π''} (h' : A'.Restricts A'' Ψ j l u' d) (h : A.Restricts A' Φ i j u c) :
    A.Restricts A'' (Ψ ∘ Φ) i l (u' * u) (Ψ c * d) := by
  refine ⟨h'.isLift.mul h.isLift, fun g hg => ?_⟩
  rw [Function.comp_apply, h.eq g hg, map_mul, map_mul, map_inv, h'.eq _ (h.isLift.conj_mem hg)]
  simp only [mul_assoc, mul_inv_rev]

/-- An inner automorphism does not change the restrictions. -/
theorem inner (h : A.Restricts A' Φ i j u c) (eq : ∀ a, Φ' a = z * Φ a * z⁻¹) : A.Restricts A' Φ' i j u (z * c) :=
  ⟨h.isLift, fun g hg => by rw [eq, h.eq g hg]; simp only [mul_assoc, mul_inv_rev]⟩

/-- Any other lift of the restriction will do. -/
theorem deck_mul (h : A.Restricts A' Φ i j u c) (hk : k ∈ (piece' j).deck) :
    A.Restricts A' Φ i j (k * u) (c * (A'.chart j k)⁻¹) := by
  refine ⟨h.isLift.deck_mul hk, fun g hg => ?_⟩
  rw [show k * u * g * (k * u)⁻¹ = k * (u * g * u⁻¹) * k⁻¹ by group, A'.chart_conj hk (h.isLift.conj_mem hg), h.eq g hg]
  simp [mul_assoc]

theorem loop_mul (h : A.Restricts A' Φ i (pieceOf' x') u c) (n : ℤ) :
    A.Restricts A' Φ i (pieceOf' x') ((piece' (pieceOf' x')).loop (cusp' x') ^ n * u) (c * A'.side x' ^ (-n)) := by
  rw [zpow_neg, ← A'.chart_loop_zpow]
  exact h.deck_mul (zpow_mem (Triangulation.loop_mem ..) n)

theorem map_side (h : A.Restricts A' Φ (pieceOf x) (pieceOf' x') u c) (hu : u (cusp x) = cusp' x') :
    Φ (A.side x) = c * A'.side x' * c⁻¹ := by
  rw [← A.chart_loop, h.eq _ (Triangulation.loop_mem ..), ← h.isLift.loop_apply, hu, A'.chart_loop]

theorem isConj_side (h : A.Restricts A' Φ (pieceOf x) j u c) (hj : pieceOf' x' = j)
    (hu : (piece' j).puncture (u (cusp x)) = (piece' j).puncture (cusp' x')) : IsConj (A'.side x') (Φ (A.side x)) := by
  subst hj
  obtain ⟨δ, hδ, hu⟩ := Triangulation.puncture_eq_iff.1 hu
  exact isConj_iff.2 ⟨_, ((h.deck_mul hδ).map_side hu).symm⟩

/-- The restriction takes each end to the end that the closed path around it indicates. -/
theorem map_end (h : A.Restricts A' Φ (pieceOf x) j u c) (conj : IsConj (A'.side x') (Φ (A.side x))) :
    pieceOf' x' = j ∧ ∃ δ ∈ (piece' j).deck, δ (u (cusp x)) = cusp' x' := by
  obtain ⟨y, hy, near⟩ := A'.exists_end j (u (cusp x))
  obtain rfl := A'.eq_of_isConj (conj.trans (h.isConj_side hy (Triangulation.puncture_eq_iff.2 near)).symm)
  exact ⟨hy, near⟩

theorem exists_end (h : A.Restricts A' Φ (pieceOf x) j u c) : ∃ x', IsConj (A'.side x') (Φ (A.side x)) :=
  let ⟨y, hy, near⟩ := A'.exists_end j (u (cusp x))
  ⟨y, h.isConj_side hy (Triangulation.puncture_eq_iff.2 near)⟩

/-- Two lifts of a restriction that agree at an end differ by turns about it. -/
theorem exists_turns (h : A.Restricts A' Φ (pieceOf x) (pieceOf' x') u c) (hu : u (cusp x) = cusp' x')
    (h' : A.Restricts A' Φ (pieceOf x) (pieceOf' x') u' c') (hu' : u' (cusp x) = cusp' x') :
    ∃ n : ℤ, u' = (piece' (pieceOf' x')).loop (cusp' x') ^ n * u ∧ c' = c * A'.side x' ^ (-n) := by
  have same := (h.map_side hu).symm.trans (h'.map_side hu')
  obtain ⟨n, hn⟩ := A'.eq_zpow (x := x') (a := c'⁻¹ * c) <| calc
    _ = c'⁻¹ * (c * A'.side x' * c⁻¹) * c := by group
    _ = _ := by rw [same]; group
  obtain rfl : c' = c * A'.side x' ^ (-n) := by rw [zpow_neg, ← hn]; group
  have turned := h.loop_mul n
  refine ⟨n, (piece (pieceOf x)).eq_of_conj_eq fun g hg => ?_, rfl⟩
  exact A'.chart_inj (h'.isLift.conj_mem hg) (turned.isLift.conj_mem hg)
    (mul_left_cancel (mul_right_cancel ((h'.eq g hg).symm.trans (turned.eq g hg))))

/-- A restriction is unique up to a deck transformation. -/
theorem unique (h : A.Restricts A' Φ i j u c) (h' : A.Restricts A' Φ i j' u' c') :
    j' = j ∧ u' * u⁻¹ ∈ (piece' j).deck ∧ c' = c * (A'.chart j (u' * u⁻¹))⁻¹ := by
  obtain ⟨x, rfl, -⟩ := A.exists_end i ⊤
  obtain ⟨x', conj⟩ := h.exists_end
  obtain ⟨rfl, δ, hδ, hu⟩ := h.map_end conj
  obtain ⟨rfl, δ', hδ', hu'⟩ := h'.map_end conj
  obtain ⟨n, eu, ec⟩ := (h.deck_mul hδ).exists_turns hu (h'.deck_mul hδ') hu'
  have turns := zpow_mem ((piece' (pieceOf' x')).loop_mem (cusp' x')) n
  have eq : u' * u⁻¹ = δ'⁻¹ * ((piece' (pieceOf' x')).loop (cusp' x') ^ n * δ) := by
    rw [eq_inv_mul_of_mul_eq eu]
    simp [mul_assoc]
  refine ⟨rfl, eq ▸ mul_mem (inv_mem hδ') (mul_mem turns hδ), ?_⟩
  rw [eq, A'.chart_mul (inv_mem hδ') (mul_mem turns hδ), A'.chart_mul turns hδ, A'.chart_inv hδ', A'.chart_loop_zpow,
    eq_mul_of_mul_inv_eq ec]
  simp [mul_assoc]

theorem translate_eq (h : A.Restricts A' Φ i j u c) (h' : A.Restricts A' Φ i j u c') : c' = c := by
  simpa [A'.chart_one] using (h.unique h').2.2

end Restricts

/-! ## Isomorphisms that take pieces to pieces -/

variable {A : Atlas piece pieceOf cusp opp π} {A' : Atlas piece' pieceOf' cusp' opp' π'}

/-- An isomorphism that takes pieces to pieces, and whose inverse does too, induces a bijection between the ends. -/
theorem exists_equiv_ends {Ψ : π ≃* π'} (forth : ∀ i, ∃ j u c, A.Restricts A' Ψ i j u c)
    (back : ∀ j, ∃ i u c, A'.Restricts A Ψ.symm j i u c) :
    ∃ η : E ≃ E', ∀ x, IsConj (A'.side (η x)) (Ψ (A.side x)) := by
  choose _ _ _ forth using forth
  choose _ _ _ back using back
  choose η side using fun x => (forth (pieceOf x)).exists_end
  choose η' side' using fun x => (back (pieceOf' x)).exists_end
  exact ⟨⟨η, η', fun x => A.eq_of_isConj ((side' _).trans (by simpa using Ψ.symm.toMonoidHom.map_isConj (side x))),
    fun x => A'.eq_of_isConj ((side _).trans (by simpa using Ψ.toMonoidHom.map_isConj (side' x)))⟩, side⟩

end Atlas

end MappingClasses
