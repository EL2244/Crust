import MappingClasses.Groups.Pants

/-!
# The sphere with four punctures

This sphere is the quotient of `ℝ² - ℤ²` by the maps `x ↦ ±x + 2z`. So every cusp has a position in `ℤ²`, and the loop
at a cusp acts on the plane as the half turn about its position. We show that every class acts on positions as an affine
map of determinant `1`.

To keep track of the orientation, we let a half turn also record the area that it sweeps out. The loops at four cusps
can then have a trivial product only if the positions are the corners of a parallelogram of the right signed area.
The cusps `p₁`, `p₂`, `p₄`, `p₃` are in counterclockwise order, so the plane is oriented with its second axis first.
-/

noncomputable section

namespace MappingClasses.Examples

open Equiv Triangulation

/-- A hexagon in which the two sides at every other corner are glued together. -/
def hexagon : Fan := ⟨6, fun i => if i % 2 = 0 then i + 1 else i - 1, by decide, by decide, by decide, by decide⟩

/-- The sphere with four punctures. -/
abbrev sphere : Triangulation := hexagon.T

/-- The cusps `p₁` to `p₄` lie over the four ends. -/
def p₁ : Cusp := Fan.cusp 0
@[inherit_doc p₁] def p₂ : Cusp := Fan.cusp 1
@[inherit_doc p₁] def p₃ : Cusp := Fan.cusp 5
@[inherit_doc p₁] def p₄ : Cusp := Fan.cusp 3

variable {a b c d : Cusp} {δ φ ψ : Perm Cusp}

/-! ## The fundamental group -/

/-- The product of the loops at the four cusps is trivial. -/
def IsSquare (a b c d : Cusp) : Prop := sphere.loop a * sphere.loop b * sphere.loop c * sphere.loop d = 1

private theorem loop_corner (e : Fin sphere.size) (n : ℕ)
    (first : 0 < n ∧ (sphere.next * sphere.rev) ^ n • e = e ∧
      ∀ k < n, 0 < k → (sphere.next * sphere.rev) ^ k • e ≠ e := by decide) :
    sphere.loop (Fan.cusp (Fan.vertex e)) = (sphere.readAround (hexagon.label hexagon.petal) e n)⁻¹ :=
  have ⟨pos, returns, moved⟩ := first
  hexagon.label_petal ▸ hexagon.domain.loop_corner ((MulAction.period_le_of_fixed pos returns).antisymm
    (MulAction.le_period (sphere.valence_pos e) fun k pos lt => moved k lt pos))

private theorem loops_eq :
    sphere.loop p₂ = hexagon.petal 0 ∧ sphere.loop p₄ = hexagon.petal 2 ∧ sphere.loop p₃ = hexagon.petal 4 :=
  ⟨(loop_corner (hexagon.sideEdge 1) 1).trans (hexagon.petal_opp (i := 1) (by decide)).symm,
    (loop_corner (hexagon.sideEdge 3) 2).trans (hexagon.petal_opp (i := 3) (by decide)).symm,
    (loop_corner (hexagon.sideEdge 5) 1).trans (hexagon.petal_opp (i := 5) (by decide)).symm⟩

theorem isSquare_base : IsSquare p₂ p₄ p₃ p₁ := by
  have loop : sphere.loop p₁ = _ := hexagon.loop_top
  rw [Function.minimalPeriod_eq_prime (p := 3) (by decide) (by decide)] at loop
  rw [IsSquare, loops_eq.1, loops_eq.2.1, loops_eq.2.2, loop, mul_inv_eq_one]
  rfl

theorem IsSquare.rotate (h : IsSquare a b c d) : IsSquare b c d a := by
  simp only [IsSquare, eq_inv_of_mul_eq_one_right h]
  group

/-- The square after a half twist about its first side. -/
theorem IsSquare.halfTwist (h : IsSquare a b c d) : IsSquare (sphere.loop a b) a c d := by
  rwa [IsSquare, loop_deck_apply (sphere.loop_mem a), inv_mul_cancel_right]

private theorem exists_deck_corner (x : Cusp) : ∃ γ ∈ sphere.deck, γ x = p₁ ∨ γ x = p₂ ∨ γ x = p₃ ∨ γ x = p₄ := by
  have step (i : ℕ) (hi : i < hexagon.n) : (∃ γ ∈ sphere.deck, γ x = Fan.cusp (hexagon.glued i)) →
      ∃ γ ∈ sphere.deck, γ x = Fan.cusp i := fun ⟨γ, hγ, eq⟩ =>
    ⟨_, mul_mem (hexagon.petal_mem i) hγ, (congrArg (hexagon.petal i) eq).trans (hexagon.petal_cusp_glued hi)⟩
  match hexagon.exists_deck_cusp x with
  | ⟨0, _, h⟩ => exact h.imp fun _ => .imp_right .inl
  | ⟨2, _, h⟩ => exact (step 0 (by decide) h).imp fun _ => .imp_right .inl
  | ⟨4, _, h⟩ => exact (step 0 (by decide) (step 2 (by decide) h)).imp fun _ => .imp_right .inl
  | ⟨1, _, γ, hγ, eq⟩ => exact ⟨γ, hγ, .inr (.inl eq)⟩
  | ⟨5, _, γ, hγ, eq⟩ => exact ⟨γ, hγ, .inr (.inr (.inl eq))⟩
  | ⟨3, _, γ, hγ, eq⟩ => exact ⟨γ, hγ, .inr (.inr (.inr eq))⟩

/-- Three of the loops generate the fundamental group. -/
private theorem deck_le_closure : sphere.deck ≤ .closure {sphere.loop p₂, sphere.loop p₄, sphere.loop p₃} := by
  rw [← hexagon.domain.closure_pairing, ← hexagon.label_petal, Subgroup.closure_le, loops_eq.1, loops_eq.2.1,
    loops_eq.2.2]
  rintro _ ⟨e, rfl⟩
  have lt := hexagon.vertex_lt e.2
  unfold Fan.label
  split
  · obtain even | odd := (by decide : ∀ i < hexagon.n, i ∈ [0, 2, 4] ∨ hexagon.opp i ∈ [0, 2, 4]) _ lt
    · exact Subgroup.subset_closure (by simpa using List.mem_map_of_mem (f := hexagon.petal) even)
    · rw [SetLike.mem_coe, ← inv_mem_iff, ← hexagon.petal_opp lt]
      exact Subgroup.subset_closure (by simpa using List.mem_map_of_mem (f := hexagon.petal) odd)
  · exact one_mem _

private theorem apply_iff_of_loops {P : Cusp → Cusp → Prop} (hδ : δ ∈ sphere.deck)
    (loops : ∀ p ∈ [p₂, p₄, p₃], ∀ x y, P (sphere.loop p x) (sphere.loop p y) ↔ P x y) :
    ∀ x y, P (δ x) (δ y) ↔ P x y := by
  replace hδ := deck_le_closure hδ
  induction hδ using Subgroup.closure_induction with
  | mem _ h => obtain rfl | rfl | rfl := h <;> exact loops _ (by simp)
  | one => exact fun _ _ => .rfl
  | mul _ _ _ _ h h' => exact fun x y => (h _ _).trans (h' x y)
  | inv γ _ h => exact fun x y => by simpa using (h (γ⁻¹ x) (γ⁻¹ y)).symm

/-- Every cusp is reached from the four corners by going around loops. -/
theorem cusp_induction {P : Cusp → Prop} (corners : P p₁ ∧ P p₂ ∧ P p₃ ∧ P p₄)
    (loop : ∀ p, P p → ∀ q, P (sphere.loop p q) ↔ P q) (x : Cusp) : P x := by
  obtain ⟨γ, hγ, eq⟩ := exists_deck_corner x
  refine (apply_iff_of_loops (P := fun x _ => P x) hγ (fun p mem q _ => loop p ?_ q) x x).1 ?_
  · revert p
    simp [corners]
  · obtain eq | eq | eq | eq := eq <;> simp only [eq, corners]

/-- The three loops generate the group freely. -/
private theorem exists_hom {G : Type} [Group G] (u v w : G) : ∃ f : Perm Cusp → G,
    (∀ γ ∈ sphere.deck, ∀ δ ∈ sphere.deck, f (γ * δ) = f γ * f δ) ∧
      f (sphere.loop p₂) = u ∧ f (sphere.loop p₄) = v ∧ f (sphere.loop p₃) = w ∧
      ∀ {a b c d}, IsSquare a b c d →
        f (sphere.loop a) * f (sphere.loop b) * f (sphere.loop c) * f (sphere.loop d) = 1 := by
  let g (i : ℕ) := [u, u⁻¹, v, v⁻¹, w].getD i w⁻¹
  have inv : ∀ i < hexagon.n, g (hexagon.opp i) = (g i)⁻¹
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => by simp [g, hexagon]
  have hc := hexagon.isCocycle_label inv
  rw [loops_eq.1, loops_eq.2.1, loops_eq.2.2]
  refine ⟨_, fun _ hγ _ => hc.holonomy_mul hγ, hexagon.holonomy_petal inv (by decide),
    hexagon.holonomy_petal inv (by decide), hexagon.holonomy_petal inv (by decide), fun h => ?_⟩
  rw [← hc.holonomy_one, ← h]
  simp only [hc.holonomy_mul, mul_mem_cancel_right, loop_mem]

/-- Any square is the image of the first under a class. -/
theorem IsSquare.exists_isLift (h : IsSquare a b c d) :
    ∃ φ, IsLift sphere sphere φ ∧ φ p₂ = a ∧ φ p₄ = b ∧ φ p₃ = c ∧ φ p₁ = d := by
  obtain ⟨f, mul, ha, hb, hc, square⟩ :=
    exists_hom (G := sphere.deck) ⟨_, sphere.loop_mem a⟩ ⟨_, sphere.loop_mem b⟩ ⟨_, sphere.loop_mem c⟩
  have hd : f (sphere.loop p₁) = ⟨_, sphere.loop_mem d⟩ := by
    rw [eq_inv_of_mul_eq_one_right (square isSquare_base), ha, hb, hc]
    exact Subtype.ext (inv_eq_of_mul_eq_one_right h)
  have peripheral : IsPeripheralHom sphere sphere fun γ => (f γ).1 :=
    .of_orbits (fun γ _ => (f γ).2) (fun γ hγ δ hδ => congrArg Subtype.val (mul γ hγ δ hδ)) fun p => by
      obtain ⟨γ, hγ, eq | eq | eq | eq⟩ := exists_deck_corner p <;>
        exact ⟨γ, hγ, by simp only [eq, ha, hb, hc, hd]; exact ⟨_, rfl⟩⟩
  obtain ⟨φ, lift, conj⟩ := peripheral.exists_isLift le_rfl
  have image {p q : Cusp} (eq : f (sphere.loop p) = ⟨_, sphere.loop_mem q⟩) : φ p = q :=
    sphere.loop_injective (by rw [lift.loop_apply, conj _ (sphere.loop_mem p), eq])
  exact ⟨φ, lift, image ha, image hb, image hc, image hd⟩

/-- A lift is determined by the images of the corners. -/
theorem lift_ext (hφ : IsLift sphere sphere φ) (hψ : IsLift sphere sphere ψ)
    (corners : φ p₁ = ψ p₁ ∧ φ p₂ = ψ p₂ ∧ φ p₃ = ψ p₃ ∧ φ p₄ = ψ p₄) : φ = ψ :=
  Equiv.ext <| cusp_induction corners fun p eq q => by
    rw [← (sphere.loop (φ p)).injective.eq_iff (a := φ q)]
    conv_rhs => rhs; rw [eq]
    simp [hφ.loop_apply, hψ.loop_apply]

/-- The corners of a square lie in counterclockwise order. -/
theorem IsSquare.ccw (h : IsSquare a b c d) : Ccw d a b := by
  obtain ⟨φ, lift, rfl, rfl, -, rfl⟩ := h.exists_isLift
  exact lift.ccw ((Fan.triangle 0).ccw.trans (Fan.triangle 1).ccw)

/-! ## Positions in the plane -/

/-- The half turn about `p`. The third coordinate adds up areas. -/
private def halfTurn (p : ℤ × ℤ) : Perm (ℤ × ℤ × ℤ) where
  toFun q := (2 * p.1 - q.1, 2 * p.2 - q.2.1, q.2.2 + 2 * (p.1 * q.2.1 - p.2 * q.1) + 1)
  invFun q := (2 * p.1 - q.1, 2 * p.2 - q.2.1, q.2.2 + 2 * (p.1 * q.2.1 - p.2 * q.1) - 1)
  left_inv q := by ext <;> dsimp only <;> ring
  right_inv q := by ext <;> dsimp only <;> ring

private theorem halfTurn_apply (p : ℤ × ℤ) (x y t : ℤ) :
    halfTurn p (x, y, t) = (2 * p.1 - x, 2 * p.2 - y, t + 2 * (p.1 * y - p.2 * x) + 1) := rfl

private theorem halfTurn_conj (p q : ℤ × ℤ) :
    halfTurn p * halfTurn q * (halfTurn p)⁻¹ = halfTurn (2 * p.1 - q.1, 2 * p.2 - q.2) :=
  mul_inv_eq_of_eq_mul <| Equiv.ext fun (x, y, t) => by ext <;> simp only [Perm.mul_apply, halfTurn_apply] <;> ring

private theorem halfTurn_injective : Function.Injective halfTurn := fun p q eq => by
  have := congrArg (· (0, 0, 0)) eq
  simp only [halfTurn_apply, Prod.ext_iff] at this ⊢
  omega

/-- The function `v` gives each cusp its position in the plane. The corners go to those of the unit square, and loops
act as half turns. These two rules determine `v`. Moreover, every square goes to a parallelogram of signed area `1`. -/
structure IsPosition (v : Cusp → ℤ × ℤ) : Prop where
  corners : v p₁ = (0, 0) ∧ v p₂ = (0, 1) ∧ v p₃ = (1, 0) ∧ v p₄ = (1, 1)
  loop : ∀ p q, v (sphere.loop p q) = (2 * (v p).1 - (v q).1, 2 * (v p).2 - (v q).2)
  square : ∀ {a b c d}, IsSquare a b c d → v b = ((v a).1 + (v c).1 - (v d).1, (v a).2 + (v c).2 - (v d).2) ∧
    ((v c).1 - (v d).1) * ((v a).2 - (v d).2) - ((v a).1 - (v d).1) * ((v c).2 - (v d).2) = 1

theorem exists_isPosition : ∃ v, IsPosition v := by
  obtain ⟨f, mul, h₂, h₄, h₃, square⟩ := exists_hom (halfTurn (0, 1)) (halfTurn (1, 1)) (halfTurn (1, 0))
  have h₁ : f (sphere.loop p₁) = halfTurn (0, 0) := by
    rw [eq_inv_of_mul_eq_one_right (square isSquare_base), h₂, h₃, h₄]
    exact inv_eq_of_mul_eq_one_right <| Equiv.ext fun (x, y, t) => by
      ext <;> simp only [Perm.mul_apply, halfTurn_apply, Perm.one_apply] <;> ring
  have conj (p q : Cusp) :
      f (sphere.loop (sphere.loop p q)) = f (sphere.loop p) * f (sphere.loop q) * (f (sphere.loop p))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← mul _ (loop_mem ..) _ (loop_mem ..), ← mul _ (loop_mem ..) _ (loop_mem ..),
      loop_deck_apply (sphere.loop_mem p), inv_mul_cancel_right]
  choose v hv using cusp_induction (P := fun p => ∃ v, f (sphere.loop p) = halfTurn v)
    ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, _, h₄⟩ fun p ⟨v, hv⟩ q => by
      rw [conj, hv]
      refine ⟨fun ⟨w, hw⟩ => ⟨(2 * v.1 - w.1, 2 * v.2 - w.2), ?_⟩, fun ⟨w, hw⟩ => ⟨_, hw ▸ halfTurn_conj v w⟩⟩
      exact mul_left_cancel (mul_right_cancel (hw.trans (by simp [halfTurn_conj])))
  simp only [hv, halfTurn_conj, halfTurn_injective.eq_iff] at h₁ h₂ h₃ h₄ conj square
  refine ⟨v, ⟨h₁, h₂, h₃, h₄⟩, conj, fun {a b c d} h => ?_⟩
  have closes := congrArg (· (0, 0, 0)) (square h)
  simp only [Perm.mul_apply, halfTurn_apply, Perm.one_apply, Prod.mk.injEq] at closes
  obtain ⟨first, second, area⟩ := closes
  have fourth : v b = ((v a).1 + (v c).1 - (v d).1, (v a).2 + (v c).2 - (v d).2) := by ext <;> dsimp only <;> omega
  simp only [fourth] at area
  exact ⟨fourth, by linarith⟩

/-- The point of `ℤ²` that lies under a cusp. -/
def position : Cusp → ℤ × ℤ := exists_isPosition.choose

theorem isPosition : IsPosition position := exists_isPosition.choose_spec

/-- The lift `φ` moves the positions of the cusps by the map `A`. -/
def Covers (φ : Perm Cusp) (A : ℤ × ℤ → ℤ × ℤ) : Prop := ∀ p, position (φ p) = A (position p)

/-- Every lift of a class acts on positions as an affine map, with linear part in `SL₂(ℤ)`. -/
theorem exists_affine (hφ : IsLift sphere sphere φ) :
    ∃ a b c d s t : ℤ, a * d - b * c = 1 ∧ Covers φ fun (x, y) => (a * x + b * y + s, c * x + d * y + t) := by
  obtain ⟨fourth, area⟩ := isPosition.square (a := φ p₂) (b := φ p₄) (c := φ p₃) (d := φ p₁) <| by
    simpa only [IsSquare, hφ.loop_apply, conj_mul, mul_inv_eq_one, mul_eq_left] using isSquare_base
  refine ⟨_, _, _, _, (position (φ p₁)).1, (position (φ p₁)).2, area, cusp_induction ?_ fun p eq q => ?_⟩
  · simp only [isPosition.corners, fourth, Prod.ext_iff]
    omega
  · rw [show φ (sphere.loop p q) = sphere.loop (φ p) (φ q) by simp [hφ.loop_apply]]
    simp only [isPosition.loop, eq, Prod.ext_iff]
    exact and_congr ⟨fun _ => by linarith, fun _ => by linarith⟩ ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- A deck transformation changes the vector between two cusps at most by its sign. -/
theorem position_sub_of_mem (hδ : δ ∈ sphere.deck) (p q : Cusp) :
    position (δ p) - position (δ q) = position p - position q ∨
      position (δ p) - position (δ q) = position q - position p := by
  refine (apply_iff_of_loops (P := fun x y => position x - position y = position p - position q ∨
    position x - position y = position q - position p) hδ (fun _ _ x y => ?_) p q).2 (.inl rfl)
  simp only [isPosition.loop, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  omega

/-! ## The ends -/

/-- The ends are the integer points modulo `2`. They are numbered from `0` to `3`, where the paper has `1` to `4`. -/
def endOf (p : Cusp) : Fin 4 := ⟨(2 * ((position p).1 % 2) + (position p).2 % 2).toNat, by omega⟩

/-- A cusp over each end. -/
def corner : Fin 4 → Cusp := ![p₁, p₂, p₃, p₄]

@[simp] theorem endOf_corner : ∀ k, endOf (corner k) = k
  | 0 | 1 | 2 | 3 => by simp [endOf, corner, isPosition.corners]

theorem puncture_eq_iff_endOf {p q : Cusp} : sphere.puncture p = sphere.puncture q ↔ endOf p = endOf q := by
  have same {δ} (hδ : δ ∈ sphere.deck) (p : Cusp) : endOf (δ p) = endOf p :=
    (apply_iff_of_loops (P := fun x _ => endOf x = endOf p) hδ
      (fun _ _ x _ => by simp only [endOf, isPosition.loop, Fin.mk.injEq]; omega) p p).2 rfl
  have lies (p : Cusp) : sphere.puncture p = sphere.puncture (corner (endOf p)) := by
    obtain ⟨γ, hγ, eq⟩ := exists_deck_corner p
    obtain ⟨k, eq⟩ : ∃ k, γ p = corner k := by
      obtain eq | eq | eq | eq := eq
      exacts [⟨0, eq⟩, ⟨1, eq⟩, ⟨2, eq⟩, ⟨3, eq⟩]
    rw [← same hγ p, ← puncture_deck_apply hγ p, eq, endOf_corner]
  refine ⟨fun eq => ?_, fun eq => by rw [lies p, lies q, eq]⟩
  obtain ⟨δ, hδ, rfl⟩ := puncture_eq_iff.1 eq
  exact (same hδ p).symm

end MappingClasses.Examples
