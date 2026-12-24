import MappingClasses.Closed.Pushing.Triangles

/-!
# Pushing the puncture (Fact 8.1(a))

The paper cites this fact, and here we prove it. The pushes along paths of edges give a homomorphism from the
fundamental group of the closed surface to the classes of the punctured one. So the push along a simple arc depends only
on the homotopy class of the arc on the closed surface, and we can recover the arc from it as its attracting fixed
point. This proves Baer's theorem that homotopic simple arcs are isotopic. It follows that a class which acts on the
fundamental group as conjugation by `γ` is the push along `γ`. That the homomorphism is injective is left to `Tree`.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

open Pushing

variable {T T' : Triangulation} [T.IsClosed] {γ δ φ ψ : Perm Cusp} {a b : Chord} {p q : Cusp} {g h : Perm T.Circle}
  {x y : T.Circle}

/-! ## The two sides of a wall -/

theorem Circle.mem_side_rev : y ∈ x.rev.side ↔ Ccw x x.rev y := by
  simp only [side, rev_rev, Set.mem_ofPred_eq, ccw_rotate (x := x)]

theorem Circle.mem_side_or (ne : y ≠ x) (ne' : y ≠ x.rev) : y ∈ x.side ∨ y ∈ x.rev.side := by
  rw [mem_side_rev]
  show Ccw _ _ _ ∨ _
  by_picture [x.rev_ne, ne, ne']

theorem Circle.apply_mem_side (hg : g ∈ T.mod) : g y ∈ (g x).side ↔ y ∈ x.side := by
  simp only [side, Set.mem_ofPred_eq, rev_apply hg, (preservesOrder_of_mem_mod hg).ccw_iff]

/-- In a triangulation that contains the arc, the next edge lies on its left. -/
theorem Circle.side_nonempty (x : T.Circle) : x.side.Nonempty := by
  obtain ⟨T', φ, hφ, edge⟩ := x.isArc.exists_frame
  obtain ⟨r, t⟩ : ∃ r, IsTriangle T (frameEdges φ) x.chord.1 x.chord.2 r :=
    ⟨_, by simpa using (Farey.triangle edge).isTriangle hφ⟩
  have same := x.isArc.sameArc_previous
  have ne : r ≠ T.previous x.chord := fun eq => t.notMem_arcs' (eq ▸ same.mem_arcs (self_mem_arcs _))
  have sector : T.InSector x.chord r := by
    by_picture [t.ccw, x.isArc.ccw_previous, ne, t.lifted.not_linked t.mem₂ (t.lifted.mem_of_sameArc same edge)]
  have side := sector.mem_side x.isArc t.rotate.rotate.isArc.swap
  exact ⟨_, by rwa [point_chord] at side⟩

private theorem slide_point (ha : T.IsArc a) : T.slide a (T.point a) = T.point a := by
  rw [← ha.act_slideOn (self_mem_arcs a), act_point (ha.isLift_slideOn (self_mem_arcs a)) ha,
    ha.slideOn_smul_self (.refl a), ha.sameArc_previous.point_eq]

/-- An arc is the attracting fixed point of its push. -/
private theorem point_eq_of_slide_eq (ha : T.IsArc a) (hb : T.IsArc b) (eq : T.slide a = T.slide b) :
    T.point b = T.point a := by
  have fixed : T.slide a (T.point b) = T.point b := eq ▸ slide_point hb
  by_contra ne
  refine (Circle.mem_side_or ne fun opposite => ?_).elim (fun side => (ha.ccw_slide side).ne₂₃ fixed) fun side =>
    (ha.swap.ccw_slide (ha.point_swap ▸ side)).ne₂₃ (ha.slide_swap ▸ Perm.inv_eq_iff_eq.2 fixed.symm)
  rw [ha.swap.slide_congr ((point_eq_point_iff ha.swap hb).1 (ha.point_swap.trans opposite.symm)), ha.slide_swap] at eq
  obtain ⟨y, side⟩ := (T.point a).side_nonempty
  have once := ha.ccw_slide side
  have twice := ha.ccw_slide (once.trans side)
  rw [← Perm.mul_apply, mul_eq_one_iff_eq_inv.2 eq] at twice
  exact once.asymm twice

/-! ## The homomorphism -/

private theorem travel_deck (hγ : γ ∈ T.deck) (p : Cusp) : travel T ⊤ (γ p) = travel T ⊤ (γ ⊤) * travel T ⊤ p := by
  rw [← travel_mul ⊤ (γ ⊤), travel_apply (.of_mem hγ), act_of_mem hγ, one_mul, inv_one, mul_one]

private theorem travel_contractible (hγ : γ ∈ T.contractible) (p : Cusp) : travel T ⊤ (γ p) = travel T ⊤ p := by
  induction hγ using Subgroup.closure_induction generalizing p with
  | mem γ hγ =>
    obtain ⟨hγ, q, fixed⟩ := hγ
    have : travel T ⊤ (γ ⊤) = 1 := right_eq_mul.1 (fixed ▸ travel_deck hγ q)
    rw [travel_deck hγ, this, one_mul]
  | one => rfl
  | mul γ δ _ _ hγ hδ => exact (hγ _).trans (hδ p)
  | inv γ _ hγ => simpa using (hγ (γ⁻¹ p)).symm

private theorem exists_isPush (hγ : γ ∈ T.deck) : ∃ φ, T.IsPush γ φ ∧ T.act φ = travel T ⊤ (γ ⊤) := by
  obtain ⟨φ, hφ, top, eq, trivial⟩ := exists_lift_travel (T := T) ⊤ (γ ⊤)
  exact ⟨φ * γ,
    ⟨hφ.mul_deck hγ, top, fun δ hδ => by simpa [mul_assoc] using trivial _ ((IsLift.of_mem hγ).conj_mem hδ)⟩,
    by rw [act_mul hφ (.of_mem hγ), act_of_mem hγ, mul_one, eq]⟩

/-- Every inner automorphism of the fundamental group of the closed surface comes from a class. -/
theorem isPush_pushLift (hγ : γ ∈ T.deck) : T.IsPush γ (T.pushLift γ) :=
  Classical.epsilon_spec ((exists_isPush hγ).imp fun _ => And.left)

/-- **Fact 8.1(a).** Only one class acts on the fundamental group of the closed surface as conjugation by `γ`. -/
theorem IsPush.act_eq (h : T.IsPush γ φ) (hγ : γ ∈ T.deck) : T.act φ = T.push γ := Equiv.ext fun x => by
  have h' := isPush_pushLift hγ
  have image {φ} (h : T.IsPush γ φ) : T.slide (φ • x.chord) = travel T ⊤ ((γ * T.position x.chord.2 * γ⁻¹) ⊤) := by
    rw [← travel_contractible (h.conj _ (T.position_mem x.chord.2)), ← Perm.mul_apply, inv_mul_cancel_right,
      ← travel_eq_slide (x.isArc.map h.isLift), Perm.mul_apply, Perm.inv_eq_iff_eq.2 h.apply_top.symm]
    simp [h.apply_top]
  rw [push, act_apply h.isLift, act_apply h'.isLift]
  exact point_eq_of_slide_eq (x.isArc.map h'.isLift) (x.isArc.map h.isLift) ((image h').trans (image h).symm)

private theorem push_eq_travel (hγ : γ ∈ T.deck) : T.push γ = travel T ⊤ (γ ⊤) :=
  let ⟨_, h, eq⟩ := exists_isPush hγ
  (h.act_eq hγ).symm.trans eq

private theorem push_position (p : Cusp) : T.push (T.position p) = travel T ⊤ p := by
  rw [push_eq_travel (T.position_mem p), position_apply_top]

theorem push_mul (hγ : γ ∈ T.deck) (hδ : δ ∈ T.deck) : T.push (γ * δ) = T.push γ * T.push δ := by
  rw [push_eq_travel (mul_mem hγ hδ), push_eq_travel hγ, push_eq_travel hδ, Perm.mul_apply, travel_deck hγ]

theorem push_of_mem_contractible (hγ : γ ∈ T.contractible) : T.push γ = 1 := by
  rw [push_eq_travel (contractible_le_deck hγ), travel_contractible hγ, travel_self]

@[simp] theorem push_one : T.push 1 = 1 := push_of_mem_contractible (one_mem _)

@[simp] theorem push_loop (p : Cusp) : T.push (T.loop p) = 1 := push_of_mem_contractible (T.loop_mem_contractible p)

variable (T) in
/-- A loop, as a member of the fundamental group of the closed surface. -/
def closeUp : T.deck →* Perm T.Circle := .mk' (T.push ·.1) fun γ δ => push_mul γ.2 δ.2

theorem push_inv (hγ : γ ∈ T.deck) : T.push γ⁻¹ = (T.push γ)⁻¹ := T.closeUp.map_inv ⟨γ, hγ⟩

theorem push_pow (hγ : γ ∈ T.deck) (k : ℕ) : T.push (γ ^ k) = T.push γ ^ k := T.closeUp.map_pow ⟨γ, hγ⟩ k

theorem push_zpow (hγ : γ ∈ T.deck) (k : ℤ) : T.push (γ ^ k) = T.push γ ^ k := T.closeUp.map_zpow ⟨γ, hγ⟩ k

theorem push_deck_conj (hδ : δ ∈ T.deck) (hγ : γ ∈ T.deck) :
    T.push (δ * γ * δ⁻¹) = T.push δ * T.push γ * (T.push δ)⁻¹ := by
  rw [push_mul (mul_mem hδ hγ) (inv_mem hδ), push_mul hδ hγ, push_inv hδ]

theorem push_eq_of_apply_eq (hγ : γ ∈ T.deck) (hδ : δ ∈ T.deck) (eq : γ p = δ p) : T.push γ = T.push δ :=
  mul_right_cancel (b := travel T ⊤ p)
    (by rw [push_eq_travel hγ, push_eq_travel hδ, ← travel_deck hγ, ← travel_deck hδ, eq])

/-! ## Naturality -/

/-- How a lift to the cover of the punctured surface acts once the punctures are filled in. It is `act φ` if `φ` fixes
`∞`, and `push φ` if `φ` is a deck transformation. -/
def filled (T : Triangulation) (φ : Perm Cusp) : Perm T.Circle := T.push (T.position (φ ⊤)) * T.act φ

theorem filled_of_apply_top (top : φ ⊤ = ⊤) : T.filled φ = T.act φ := by
  rw [filled, top, push_position, travel_self, one_mul]

theorem filled_of_mem (hγ : γ ∈ T.deck) : T.filled γ = T.push γ := by
  rw [filled, act_of_mem hγ, mul_one, push_position, push_eq_travel hγ]

/-- Any cusp could stand for `∞` in the definition of `filled`. -/
theorem filled_mul_push_position (hφ : IsLift T T φ) (p : Cusp) :
    T.filled φ * T.push (T.position p) = T.push (T.position (φ p)) * T.act φ := by
  simp [filled, push_position, ← travel_mul ⊤ (φ ⊤) (φ p), travel_apply hφ, mul_assoc]

theorem filled_mul (hφ : IsLift T T φ) (hψ : IsLift T T ψ) : T.filled (φ * ψ) = T.filled φ * T.filled ψ := by
  rw [filled.eq_1 T ψ, ← mul_assoc, filled_mul_push_position hφ, mul_assoc, ← act_mul hφ hψ, filled, Perm.mul_apply]

theorem filled_inv (hφ : IsLift T T φ) : T.filled φ⁻¹ = (T.filled φ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← filled_mul hφ.inv hφ, inv_mul_cancel, filled_of_mem (one_mem _), push_one])

theorem push_mem_pi (hγ : γ ∈ T.deck) : T.push γ ∈ T.pi := Subgroup.subset_closure ⟨γ, hγ, rfl⟩

theorem pi_le_mod : T.pi ≤ T.mod :=
  (Subgroup.closure_le _).2 fun _ ⟨_, hγ, eq⟩ => eq ▸ act_mem_mod (isPush_pushLift hγ).isLift

theorem push_mem_mod (hγ : γ ∈ T.deck) : T.push γ ∈ T.mod := pi_le_mod (push_mem_pi hγ)

theorem filled_mem_mod (hφ : IsLift T T φ) : T.filled φ ∈ T.mod :=
  mul_mem (push_mem_mod (T.position_mem _)) (act_mem_mod hφ)

/-- Pushing is natural. -/
theorem push_conj (hφ : IsLift T T φ) (hγ : γ ∈ T.deck) :
    T.push (φ * γ * φ⁻¹) = T.filled φ * T.push γ * (T.filled φ)⁻¹ := by
  rw [← filled_of_mem (hφ.conj_mem hγ), filled_mul (hφ.mul_deck hγ) hφ.inv, filled_mul hφ (.of_mem hγ), filled_inv hφ,
    filled_of_mem hγ]

theorem IsPush.map (h : T.IsPush γ ψ) (hφ : IsLift T T' φ) (top : φ ⊤ = ⊤) : T'.IsPush (φ * γ * φ⁻¹) (φ * ψ * φ⁻¹) :=
  ⟨hφ.conj h.isLift, by rw [Perm.mul_apply, Perm.inv_eq_iff_eq.2 top.symm, Perm.mul_apply, h.apply_top, top],
    fun δ hδ => by simpa [mul_assoc] using hφ.conj_mem_contractible (h.conj _ (hφ.inv_conj_mem hδ))⟩

theorem _root_.MappingClasses.IsLift.circle_push (h : IsLift T T' φ) (top : φ ⊤ = ⊤) (hγ : γ ∈ T.deck) (x : T.Circle) :
    h.circle (T.push γ x) = T'.push (φ * γ * φ⁻¹) (h.circle x) := by
  have := h.isClosed
  rw [← ((isPush_pushLift hγ).map h top).act_eq (h.conj_mem hγ), push, h.circle_act (isPush_pushLift hγ).isLift]

theorem mem_pi_iff : g ∈ T.pi ↔ ∃ γ ∈ T.deck, T.push γ = g :=
  have le : T.pi ≤ T.closeUp.range := (Subgroup.closure_le _).2 fun _ ⟨γ, hγ, eq⟩ => ⟨⟨γ, hγ⟩, eq⟩
  ⟨fun hg => let ⟨γ, eq⟩ := le hg; ⟨γ, γ.2, eq⟩, fun hg => Subgroup.subset_closure hg⟩

/-- The pushes form a normal subgroup. -/
theorem conj_mem_pi (hg : g ∈ T.mod) (hh : h ∈ T.pi) : g * h * g⁻¹ ∈ T.pi := by
  obtain ⟨φ, hφ, top, rfl⟩ := mem_mod_iff.1 hg
  obtain ⟨γ, hγ, rfl⟩ := mem_pi_iff.1 hh
  rw [← filled_of_apply_top top, ← push_conj hφ hγ]
  exact push_mem_pi (hφ.conj_mem hγ)

theorem _root_.MappingClasses.IsLift.act_conj_mem_pi (h : IsLift T T' φ) (hψ : IsLift T T ψ) (mem : T.act ψ ∈ T.pi) :
    T'.act (φ * ψ * φ⁻¹) ∈ T'.pi := by
  have := h.isClosed
  obtain ⟨γ, hγ, eq⟩ := mem_pi_iff.1 mem
  obtain ⟨δ, hδ, top⟩ := T'.exists_deck_apply (φ ⊤) ⊤
  have based := h.deck_mul hδ
  have same : based.circle = h.circle := Equiv.ext fun x => point_deck_smul hδ (φ • x.chord)
  refine mem_pi_iff.2 ⟨_, based.conj_mem hγ, Equiv.ext (h.circle.surjective.forall.2 fun x => ?_)⟩
  rw [← h.circle_act hψ, ← eq, ← same, based.circle_push top hγ]

/-! ## The push along a simple arc -/

/-- The product of opposite twists beside an arc is the push around the loop that the arc closes up to. -/
theorem IsArc.slide_eq_push (ha : T.IsArc a) : T.slide a = (T.point a).push := by
  rw [Circle.push, push_position, ← ha.slide_congr ha.sameArc_point]
  exact (travel_eq_slide (Circle.isArc _)).symm

private theorem Circle.push_eq_slide (x : T.Circle) : x.push = T.slide x.chord := by
  rw [x.isArc.slide_eq_push, point_chord]

theorem Circle.push_mem_pi (x : T.Circle) : x.push ∈ T.pi := Triangulation.push_mem_pi (T.position_mem _)

theorem Circle.push_mem_mod (x : T.Circle) : x.push ∈ T.mod := pi_le_mod x.push_mem_pi

theorem Circle.push_rev (x : T.Circle) : x.rev.push = x.push⁻¹ := by
  rw [rev, ← x.isArc.swap.slide_eq_push, x.isArc.slide_swap, x.push_eq_slide]

theorem Circle.push_apply (hg : g ∈ T.mod) (x : T.Circle) : (g x).push = g * x.push * g⁻¹ := by
  obtain ⟨φ, hφ, -, rfl⟩ := mem_mod_iff.1 hg
  rw [act_apply hφ, ← (x.isArc.map hφ).slide_eq_push, x.isArc.slide_smul hφ, x.push_eq_slide]

@[simp] theorem Circle.push_apply_self (x : T.Circle) : x.push x = x := by
  simpa only [point_chord, ← x.push_eq_slide] using slide_point x.isArc

@[simp] theorem Circle.push_apply_rev (x : T.Circle) : x.push x.rev = x.rev :=
  (Perm.inv_eq_iff_eq.1 (x.push_rev ▸ x.rev.push_apply_self)).symm

/-- A push moves the points on its left clockwise, towards `x`. -/
theorem Circle.ccw_push (h : y ∈ x.side) : Ccw x (x.push y) y := by
  simpa only [point_chord, ← x.push_eq_slide] using x.isArc.ccw_slide (y := y) (by rwa [point_chord])

/-- It moves the points on its right counterclockwise. -/
theorem Circle.ccw_push_right (h : Ccw x x.rev y) : Ccw x y (x.push y) := by
  have stays : Ccw x x.rev (x.push y) := by simpa using preservesOrder_of_mem_mod x.push_mem_mod h
  have back : Ccw x.rev y (x.push y) := by simpa [push_rev] using ccw_push (mem_side_rev.2 stays)
  by_picture [stays, back]

/-- Its powers bring a point as near to `x` as we please. -/
theorem Circle.ccw_pow_push {z : T.Circle} (hy : y ∈ x.side) (hz : z ∈ x.side) {n : ℕ}
    (large : T.arcInter z.chord y.chord + 3 ≤ n) : Ccw x ((x.push ^ n) y) z := by
  simpa only [point_chord, ← x.push_eq_slide] using x.isArc.ccw_pow_slide (by rwa [point_chord])
    (by rwa [point_chord]) large

theorem Circle.exists_ccw_pow_push {z : T.Circle} (hy : y ∈ x.side) (hz : z ∈ x.side) :
    ∃ n : ℕ, Ccw x ((x.push ^ n) y) z :=
  ⟨_, ccw_pow_push hy hz le_rfl⟩

/-- **Baer's theorem.** Simple arcs that are homotopic on the closed surface, with their ends fixed, are equal. -/
theorem Circle.push_injective : Function.Injective (Circle.push : T.Circle → _) := fun x y eq => by
  rw [x.push_eq_slide, y.push_eq_slide] at eq
  simpa using point_eq_of_slide_eq y.isArc x.isArc eq.symm

/-! ## The wall of a chord -/

theorem wall_top (q : Cusp) : T.wall (⊤, q) = T.point (⊤, q) := by simp [wall, push_position]

@[simp] theorem wall_chord (x : T.Circle) : T.wall x.chord = x := (wall_top _).trans (point_chord x)

theorem wall_deck_smul (hγ : γ ∈ T.deck) (a : Chord) : T.wall (γ • a) = T.push γ (T.wall a) := by
  rw [wall, wall, point_deck_smul hγ, push_position, push_position, push_eq_travel hγ, ← Perm.mul_apply,
    ← travel_deck hγ]
  rfl

theorem IsArc.wall_smul (ha : T.IsArc a) (hφ : IsLift T T φ) : T.wall (φ • a) = T.filled φ (T.wall a) := by
  rw [wall, wall, ← Perm.mul_apply (T.filled φ), filled_mul_push_position hφ, ← act_point hφ ha]
  rfl

theorem IsArc.push_position_snd (ha : T.IsArc a) :
    T.push (T.position a.2) = T.push (T.position a.1) * (T.point a).push := by
  rw [push_position, push_position, ← ha.slide_eq_push, ← travel_eq_slide ha, travel_mul]

/-- A deck transformation that takes one end of a simple chord to the other translates along its wall. -/
theorem IsArc.push_wall (ha : T.IsArc a) (hγ : γ ∈ T.deck) (eq : γ a.1 = a.2) : (T.wall a).push = T.push γ := by
  rw [wall, Circle.push_apply (push_mem_mod (T.position_mem _)), ← ha.push_position_snd, ← eq, push_position,
    push_position, travel_deck hγ, mul_inv_cancel_right, push_eq_travel hγ]

theorem IsArc.wall_swap (ha : T.IsArc a) : T.wall a.swap = (T.wall a).rev := by
  rw [wall, wall, Circle.rev_apply (push_mem_mod (T.position_mem _)), Prod.fst_swap, ha.push_position_snd,
    ha.point_swap, Perm.mul_apply, Circle.push_apply_rev]

theorem ccw_wall {r s : Cusp} (hq : T.IsArc (p, q)) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) (h₁ : Ccw p q r)
    (h₂ : Ccw p r s) (h₃ : Ccw p s (T.loop p q)) : Ccw (T.wall (p, q)) (T.wall (p, r)) (T.wall (p, s)) :=
  preservesOrder_of_mem_mod (push_mem_mod (T.position_mem p)) (ccw_point hq hr hs h₁ h₂ h₃)

theorem IsArc.filled_slideOn (ha : T.IsArc a) : T.filled (T.slideOn a a) = 1 := by
  have := filled_mul_push_position (ha.isLift_slideOn (self_mem_arcs a)) a.2
  rw [show T.slideOn a a a.2 = a.1 from congrArg Prod.snd (ha.slideOn_smul_self (.refl a)),
    ha.act_slideOn (self_mem_arcs a), ha.slide_eq_push, ← ha.push_position_snd] at this
  exact mul_eq_right.1 this

/-- Sliding the ends of a chord does not change its wall. -/
theorem IsArc.wall_slideOn_smul (ha : T.IsArc a) (hb : T.IsArc b) : T.wall (T.slideOn a a • b) = T.wall b := by
  rw [hb.wall_smul (ha.isLift_slideOn (self_mem_arcs a)), ha.filled_slideOn, Perm.one_apply]

end Triangulation

end MappingClasses
