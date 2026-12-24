import EKEX.Geometry.Isometries

/-! # Witt's theorem

Two vectors that have the same norm, and the same dot products with a subspace that contains neither, are exchanged by an
isometry that fixes the subspace. One or two reflections, or one shear, will do. Codes are then moved one vector at a time. -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode
variable {p : ℕ} [Modulus p] {I : Type} [Fintype I] {h : ℕ} {W X X' : Code p I} {x y w : I → ZMod p}

theorem exists_shear {d : I → ZMod p} (ww : w ⬝ᵥ w = 0) (dd : d ⬝ᵥ d = 0) (wd : w ⬝ᵥ d = 0) (c : ZMod p) :
    ∃ g : Isom p I, ∀ v : I → ZMod p, g • v = v - c • ((v ⬝ᵥ w) • d - (v ⬝ᵥ d) • w) := by
  refine ⟨.of ⟨⟨fun v => v - c • ((v ⬝ᵥ w) • d - (v ⬝ᵥ d) • w), fun u v => ?_⟩, fun t v => ?_⟩ fun u v => ?_, fun _ => rfl⟩
  · simp only [add_dotProduct]; module
  · simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply]; module
  · show (u - c • ((u ⬝ᵥ w) • d - (u ⬝ᵥ d) • w)) ⬝ᵥ (v - c • ((v ⬝ᵥ w) • d - (v ⬝ᵥ d) • w)) = _
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm w v,
      dotProduct_comm d v, ww, dd, wd, dot_flip wd]
    ring

theorem reflection_sub_smul (e : x ⬝ᵥ x = y ⬝ᵥ y) (ne : x ⬝ᵥ x ≠ x ⬝ᵥ y) : Isom.reflection (x - y) • x = y := by
  have n : (x - y) ⬝ᵥ (x - y) = 2 * (x ⬝ᵥ x - x ⬝ᵥ y) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm y x, ← e]; ring
  rw [Isom.reflection_smul, n, dotProduct_sub, div_mul_eq_mul_div, div_self (mul_ne_zero two_ne_zero (sub_ne_zero.2 ne)),
    one_smul, sub_sub_cancel]

theorem two_reflections (d : x - y ∈ W.dual) (e : x ⬝ᵥ x = y ⬝ᵥ y) (xy : x ⬝ᵥ x = x ⬝ᵥ y) (m : w ∈ W.dual)
    (xw : x ⬝ᵥ w ≠ 0) (yw : y ⬝ᵥ w ≠ 0) (ww : w ⬝ᵥ w ≠ 0) : ∃ g, Fixes W g ∧ g • x = y := by
  have a := fixes_reflection m
  refine ⟨.reflection (Isom.reflection w • x - y) * .reflection w, (fixes_reflection ?_).mul a, ?_⟩
  · rw [← sub_add_sub_cancel _ x]; exact add_mem (a.sub_mem x) d
  rw [mul_smul]
  refine reflection_sub_smul (by rw [dot_smul, e]) ?_
  rw [dot_smul, Isom.reflection_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm w y, xy]
  exact fun t => mul_ne_zero (mul_ne_zero (div_ne_zero two_ne_zero ww) xw) yw (by linear_combination t)

/-- **Witt's theorem** for one vector. -/
theorem witt_vector (d : x - y ∈ W.dual) (e : x ⬝ᵥ x = y ⬝ᵥ y) (nx : x ∉ W) (ny : y ∉ W) :
    ∃ g, Fixes W g ∧ g • x = y := by
  by_cases xy : x ⬝ᵥ x = x ⬝ᵥ y
  case neg => exact ⟨_, fixes_reflection d, reflection_sub_smul e xy⟩
  obtain ⟨w, m, xw, yw⟩ : ∃ w ∈ W.dual, x ⬝ᵥ w ≠ 0 ∧ y ⬝ᵥ w ≠ 0 := by
    obtain ⟨u, mu, xu⟩ := exists_dot nx
    obtain ⟨v, mv, yv⟩ := exists_dot ny
    by_cases yu : y ⬝ᵥ u = 0
    case neg => exact ⟨u, mu, xu, yu⟩
    by_cases xv : x ⬝ᵥ v = 0
    case neg => exact ⟨v, mv, xv, yv⟩
    exact ⟨u + v, add_mem mu mv, by rwa [dotProduct_add, xv, add_zero], by rwa [dotProduct_add, yu, zero_add]⟩
  by_cases ww : w ⬝ᵥ w = 0
  case neg => exact two_reflections d e xy m xw yw ww
  have xd : x ⬝ᵥ (x - y) = 0 := by rw [dotProduct_sub, xy, sub_self]
  have yd : y ⬝ᵥ (x - y) = 0 := by rw [dotProduct_sub, dotProduct_comm y x, ← xy, e, sub_self]
  have dd : (x - y) ⬝ᵥ (x - y) = 0 := by rw [sub_dotProduct, xd, yd, sub_self]
  by_cases wd : w ⬝ᵥ (x - y) = 0
  · obtain ⟨g, v⟩ := exists_shear ww dd wd (x ⬝ᵥ w)⁻¹
    exact ⟨g, fun z k => by rw [v, m z k, d z k]; simp, by rw [v, xd, zero_smul, sub_zero, inv_smul_smul₀ xw, sub_sub_cancel]⟩
  refine two_reflections d e xy (add_mem m d) (by rwa [dotProduct_add, xd, add_zero]) (by
    rwa [dotProduct_add, yd, add_zero]) ?_
  simp only [add_dotProduct, dotProduct_add, ww, dd, dotProduct_comm (x - y) w]
  exact fun t => mul_ne_zero two_ne_zero wd (by linear_combination t)

/-- `z` is outside `W`, and has the norm of `x` and its dot products with `W`. -/
def Like (W : Code p I) (x z : I → ZMod p) : Prop := z - x ∈ W.dual ∧ z ⬝ᵥ z = x ⬝ᵥ x ∧ z ∉ W

theorem like_iff (nx : x ∉ W) (z : I → ZMod p) : Like W x z ↔ ∃ g, Fixes W g ∧ g • x = z :=
  ⟨fun l => witt_vector (by simpa using neg_mem l.1) l.2.1.symm nx l.2.2,
    fun ⟨_, a, e⟩ => e ▸ ⟨a.sub_mem x, dot_smul .., mt a.smul_mem_iff.1 nx⟩⟩

theorem fixing_smul_vector (nx : x ∉ W) : ((fixing W).map fun g => g • x) = uniformOn (Like W x) :=
  fixing_orbit (like_iff nx)

theorem exists_pair {Y : Code p I} (d : X.dim = X'.dim) (s : X ⊔ Y = X' ⊔ Y) (lt : dim (X ⊓ X') < X.dim) :
    ∃ x y, x ∈ X ∧ x ∉ X' ∧ y ∈ X' ∧ y ∉ X ∧ x - y ∈ Y := by
  obtain ⟨x, mx, nx⟩ := exists_of_dim_lt lt
  obtain ⟨y, my, ny⟩ := exists_of_dim_lt (lt.trans_eq d)
  obtain ⟨y', my', u, mu, eu⟩ := Submodule.mem_sup.1 (s.le (Submodule.mem_sup_left mx))
  obtain ⟨x', mx', v, mv, ev⟩ := Submodule.mem_sup.1 (s.ge (Submodule.mem_sup_left my))
  have a : x - y' ∈ Y := by rwa [← eu, add_sub_cancel_left]
  have b : x' - y ∈ Y := by rw [← ev]; simpa using mv
  by_cases k : y' ∈ X
  case neg => exact ⟨x, y', mx, fun t => nx ⟨mx, t⟩, my', k, a⟩
  by_cases l : x' ∈ X'
  case neg => exact ⟨x', y, mx', l, my, fun t => ny ⟨t, my⟩, b⟩
  exact ⟨x + x', y' + y, X.add_mem mx mx', fun t => nx ⟨mx, (X'.add_mem_iff_left l).1 t⟩, X'.add_mem my' my,
    fun t => ny ⟨(X.add_mem_iff_right k).1 t, my⟩, by rw [add_sub_add_comm]; exact Y.add_mem a b⟩

/-- **Witt's theorem** for self-orthogonal codes that meet `W` alike. -/
theorem witt_code (s : SelfOrthogonal h X) (s' : SelfOrthogonal h X') (above : X ⊔ W.dual = X' ⊔ W.dual)
    (below : X ⊓ W = X' ⊓ W) : ∃ g, Fixes W g ∧ g • X = X' := by
  have outside {X X' : Code p I} {x} (i : X ⊓ W = X' ⊓ W) (m : x ∈ X) (k : x ∉ X') : x ∉ W ⊔ X ⊓ X' := fun t => by
    obtain ⟨w, mw, v, mv, rfl⟩ := Submodule.mem_sup.1 t
    exact k (X'.add_mem (i.le ⟨(X.add_mem_iff_left mv.1).1 m, mw⟩).1 mv.2)
  induction hk : h - dim (X ⊓ X') using Nat.strong_induction_on generalizing X with | _ k ih
  have d := s.2; have d' := s'.2
  by_cases lt : dim (X ⊓ X') < X.dim
  case neg => exact ⟨1, fixes_one, by
    rw [one_smul]
    exact (eq_of_dim_le (X := X ⊓ X') inf_le_left (by omega)).symm.trans (eq_of_dim_le inf_le_right (by omega))⟩
  obtain ⟨x, y, mx, nx, my, ny, m⟩ := exists_pair (by omega) above lt
  obtain ⟨g, a, e⟩ := witt_vector (W := W ⊔ X ⊓ X') (x := x) (y := y)
    (by rw [dual_sup]; exact ⟨m, sub_mem (dual_le_dual inf_le_left (s.1 mx)) (dual_le_dual inf_le_right (s'.1 my))⟩)
    ((s.1 mx _ mx).trans (s'.1 my _ my).symm) (outside below mx nx) (by rw [inf_comm X]; exact outside below.symm my ny)
  have b : Fixes W g := a.mono le_sup_left
  have up : dim (X ⊓ X') < dim (g • X ⊓ X') := dim_lt (x := y)
    (le_inf ((a.smul_of_le le_sup_right).ge.trans (smul_le_smul_code.2 inf_le_left)) inf_le_right)
    ⟨e ▸ smul_mem_smul.2 mx, my⟩ fun t => ny t.1
  obtain ⟨g', c, e'⟩ := ih _ (by omega) (X := g • X) (selfOrthogonal_smul.2 s)
    (by rw [← above, ← b.smul_of_dual_le (X := X ⊔ W.dual) le_sup_right, smul_sup, b.smul_of_dual_le le_rfl])
    (by rw [← below, ← b.smul_of_le (X := X ⊓ W) inf_le_right, smul_inf, b.smul_of_le le_rfl]) rfl
  exact ⟨g' * g, c.mul b, by rw [mul_smul, e']⟩

theorem _root_.EKEX.SelfOrthogonal.witt (s : SelfOrthogonal h X) (s' : SelfOrthogonal h X') :
    ∃ g : Isom p I, g • X = X' :=
  (witt_code (W := ⊥) s s' (by rw [dual_bot, sup_top_eq, sup_top_eq]) (by rw [inf_bot_eq, inf_bot_eq])).imp fun _ k => k.2

/-- No nonzero vector of `W` is orthogonal to `X`. If `W` is spanned by coordinates, `X` takes all values on them. -/
def Detects (X W : Code p I) : Prop := W ⊓ X.dual = ⊥

theorem detects_iff : Detects X W ↔ ∀ w ∈ W, w ∈ X.dual → w = 0 := disjoint_iff.symm.trans Submodule.disjoint_def

theorem Detects.mono {W' : Code p I} (d : Detects X W) (le : W' ≤ W) : Detects X W' :=
  detects_iff.2 fun w m => detects_iff.1 d w (le m)

theorem Detects.sup_dual (d : Detects X W) : X ⊔ W.dual = ⊤ :=
  dual_injective (by rw [dual_sup, dual_dual, inf_comm, dual_top]; exact d)

theorem Detects.dim_inf (d : Detects X W) : dim (X ⊓ W.dual) + W.dim = X.dim := by
  rw [dim_inf_dual, show W ⊓ X.dual = ⊥ from d, dim_bot, zero_add]

theorem Detects.smul {g : Isom p I} (d : Detects X W) (a : Fixes W g) : Detects (g • X) W :=
  detects_iff.2 fun w m k => detects_iff.1 d w m (by rwa [← smul_dual, mem_smul, a.inv w m] at k)

/-- The codes that detect `W` form one orbit of the isometries that fix `W`. -/
theorem witt_of_detects (s : SelfOrthogonal h X) (s' : SelfOrthogonal h X') (d : Detects X W) (d' : Detects X' W) :
    ∃ g, Fixes W g ∧ g • X = X' := by
  have bot {X : Code p I} (s : SelfOrthogonal h X) (d : Detects X W) : X ⊓ W = ⊥ :=
    bot_unique fun x m => (Submodule.mem_bot _).2 (detects_iff.1 d x m.2 (s.1 m.1))
  exact witt_code s s' (by rw [d.sup_dual, d'.sup_dual]) (by rw [bot s d, bot s' d'])

end EKEX.Geometry
