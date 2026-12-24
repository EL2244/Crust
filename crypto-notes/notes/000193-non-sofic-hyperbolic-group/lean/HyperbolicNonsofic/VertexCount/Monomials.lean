import HyperbolicNonsofic.Complex.Subgroups
import HyperbolicNonsofic.VertexCount.Exponents
import HyperbolicNonsofic.VertexCount.LocalCode

/-!
# The monomials at a vertex

At a vertex of type `i`, call the edges of type `i` rows and those of type `i + 1` columns. The functions `x i` and `w`
have small degree along rows and are constant along columns. The functions `x (i + 1)` and `bar z` do the opposite. A
monomial is a product of both kinds.

The paper treats the corner with two extra coordinates separately. Here `Extra i` is the set of extra coordinates at the
corner `i`, and one argument serves all three.
-/

noncomputable section

namespace HyperbolicNonsofic

/-- The extra coordinates at the corner `i`. -/
abbrev Extra (i : Fin 3) := {l : Fin 4 // corner l = i}

namespace Extra

variable {i : Fin 3} (g : G) (t : K) (l : Extra i)

/-- The paper's `w`. -/
def w : K := g.z l + bar (g.x (i + 1)) * g.x i ^ power l

/-- The paper's `z̄`. -/
def zBar : K := bar (g.z l)

/-! The paper's table of degrees. -/

theorem z_row : (page g i t).z l = g.z l := by
  simp [page, μ_apply, l.2, Pi.single_eq_of_ne (by omega : i + 1 ≠ i)]

theorem w_row : w (page g i t) l = g.z l + bar (g.x (i + 1)) * t ^ power l := by
  simp [w, z_row, Function.update_of_ne (by omega : i + 1 ≠ i)]

theorem zBar_row : zBar (page g i t) l = zBar g l := congrArg bar (z_row g t l)

theorem z_column : (page g (i + 1) t).z l = w g l + g.x i ^ power l * bar t := by
  simp [page, μ_apply, l.2, w, CharTwo.sub_eq_add, bar_add]
  ring

theorem w_column : w (page g (i + 1) t) l = w g l := by
  rw [w, z_column]
  simp [Function.update_of_ne (by omega : i ≠ i + 1), mul_comm, add_assoc, CharTwo.add_self_eq_zero]

theorem zBar_column : zBar (page g (i + 1) t) l = bar (w g l) + bar (g.x i ^ power l) * t := by
  rw [zBar, z_column, bar_add, bar_mul, bar_bar]

end Extra

open Extra

/-- The exponents of `x i` and the `w`, and those of `x (i + 1)` and the `z̄`. -/
abbrev ExponentsAt (i : Fin 3) := Exponents (2 ^ 16) (2 ^ 8) (Extra i) × Exponents (2 ^ 16) (2 ^ 8) (Extra i)

/-- The monomial with these exponents, as a function on the triangles at `v`. -/
def Vertex.monomial (v : Vertex) (e : ExponentsAt v.type) (g : G) : K :=
  if vertex g v.type = v then e.1.eval (g.x v.type) (w g) * e.2.eval (g.x (v.type + 1)) (zBar g) else 0

/-- The exponents for which the degrees along rows and along columns are both less than `q / 2`. -/
def lowExponents (i : Fin 3) : Finset (ExponentsAt i) :=
  Exponents.below _ _ (fun l : Extra i => power l) (2 ^ 15) ×ˢ Exponents.below _ _ (fun _ => 1) (2 ^ 15)

theorem Vertex.monomial_mem_localCode (v : Vertex) {e : ExponentsAt v.type} (he : e ∈ lowExponents v.type) :
    v.monomial e ∈ localCode v := by
  simp only [lowExponents, Exponents.below, Finset.mem_product, Finset.mem_filter] at he
  refine ⟨fun g hg => ite_eq_right hg, fun g j hj => ?_⟩
  simp only [Function.comp_def, monomial, vertex_page hj]
  split_ifs
  swap
  · exact RS.zero_mem
  obtain rfl | rfl := hj
  · obtain ⟨p, degree, hp⟩ := e.1.exists_polynomial (power ·) (g.z ·) fun _ => bar (g.x (v.type + 1))
    refine mem_RS (e.2.eval (g.x (v.type + 1)) (zBar g)) (degree.trans_lt he.1.2) fun t => ?_
    simp [hp, funext (w_row g t), funext (zBar_row g t), Function.update_of_ne (by omega : v.type + 1 ≠ v.type),
      mul_comm]
  · obtain ⟨p, degree, hp⟩ := e.2.exists_polynomial (fun _ => 1) (bar <| w g ·) (bar <| g.x v.type ^ power ·)
    refine mem_RS (e.1.eval (g.x v.type) (w g)) (degree.trans_lt he.2.2) fun t => ?_
    simp [hp, funext (w_column g t), funext (zBar_column g t), Function.update_of_ne (by omega : v.type ≠ v.type + 1)]

/-- The coordinates of a triangle that belong to the corner `i`. -/
def G.coordinatesAt (g : G) (i : Fin 3) : (K × K) × (Extra i → K) := ((g.x i, g.x (i + 1)), fun l => g.z l)

/-- By Lemma 3.1, these coordinates identify the triangles at a vertex with `K³` or `K⁴`. -/
theorem Vertex.bijective_coordinates (v : Vertex) :
    Function.Bijective fun g : v.triangles => g.1.coordinatesAt v.type := by
  obtain ⟨g₀, i, rfl⟩ : ∃ g i, vertex g i = v := Prod.exists.1 (vertex_surjective v)
  have mem {g} : g ∈ (vertex g₀ i).triangles ↔ ∃ h : G, h.SupportedAt i ∧ g = g₀ * h := by
    simp [eq_comm (b := vertex g₀ i), vertex_eq_vertex_iff, mem_vertexGroup, ← inv_mul_eq_iff_eq_mul]
  constructor
  · rintro ⟨g, hg⟩ ⟨g', hg'⟩ e
    obtain ⟨⟨h, hh, rfl⟩, h', hh', rfl⟩ := And.intro (mem.1 hg) (mem.1 hg')
    simp only [G.coordinatesAt, type_vertex, Prod.mk.injEq, G.x_mul, Pi.add_apply, add_right_inj] at e
    have hx : h.x = h'.x := funext fun j => by
      obtain rfl | rfl | rfl : j = i ∨ j = i + 1 ∨ j = i - 1 := by omega
      exacts [e.1.1, e.1.2, hh.1.trans hh'.1.symm]
    have hz : h.z = h'.z := funext fun l => by
      by_cases hl : corner l = i
      · simpa [hx] using congrFun e.2 ⟨l, hl⟩
      · rw [hh.2 l hl, hh'.2 l hl]
    exact Subtype.ext (congrArg (g₀ * ·) (G.ext hx hz))
  · rintro ⟨⟨a, b⟩, z⟩
    let x : Fin 3 → K := fun j => if j = i then a - g₀.x j else if j = i + 1 then b - g₀.x j else 0
    let h : G := ⟨x, fun l => if hl : corner l = i then z ⟨l, hl⟩ - μ g₀.x x l - g₀.z l else 0⟩
    have hh : h.SupportedAt i := ⟨(ite_eq_right (by omega)).trans (ite_eq_right (by omega)), fun l hl => dite_eq_right hl⟩
    refine ⟨⟨g₀ * h, mem.2 ⟨h, hh, rfl⟩⟩, Prod.ext ?_ (funext fun ⟨l, (hl : corner l = i)⟩ => ?_)⟩
    · simp [G.coordinatesAt, h, x, show i + 1 ≠ i by omega]
    · simp [G.coordinatesAt, h, hl]

theorem Vertex.card_triangles (v : Vertex) : v.triangles.card = (2 ^ 16) ^ (2 + Fintype.card (Extra v.type)) := by
  rw [← Fintype.card_coe, Fintype.card_of_bijective v.bijective_coordinates, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, card_K, pow_add _ 2, pow_two]

theorem Vertex.linearIndependent_monomial (v : Vertex) : LinearIndependent K v.monomial := by
  choose g hg using v.bijective_coordinates.2
  refine .of_comp (LinearMap.funLeft K K fun p => (g p).1) ?_
  have independent :=
    linearIndependent_monomials (Q := 2 ^ 8) card_K (by norm_num) fun x y (l : Extra v.type) => bar y * x ^ power l
  refine (congrArg (LinearIndependent K ·) (funext₂ fun e p => ?_)).mpr independent
  conv_rhs => rw [← hg p]
  exact ite_eq_left (mem_triangles.1 (g p).2)

end HyperbolicNonsofic
