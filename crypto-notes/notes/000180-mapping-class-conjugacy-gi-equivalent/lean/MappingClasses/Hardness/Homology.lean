import MappingClasses.Hardness.Tubes

/-!
# A multitwist seen in homology

The paper tells multitwists apart by their canonical reduction systems. We use a cheaper invariant, which does not
notice whether the puncture has been filled in. For cohomology classes `a` and `b`, the cup product of `a` with
`b - b ∘ f` is

  `∑ (number of twists about c) · a(c) · b(c)`,

summed over the curves `c` of the multitwist `f`. We call this bilinear form the *form* of `f`. It depends only on the
values of `a` and `b` around the tubes, and conjugate multitwists have equivalent forms. To compute a cup product,
combine the two classes into a map to the Heisenberg group, and evaluate it on the loop around the puncture.
-/

noncomputable section

namespace MappingClasses.Hardness

open Finset Sum
open FreeGroup (of)

/-- The Heisenberg group. -/
@[ext] structure Heisenberg where
  x : ℤ
  y : ℤ
  area : ℤ

namespace Heisenberg

instance : Mul Heisenberg := ⟨fun g h => ⟨g.x + h.x, g.y + h.y, g.area + h.area + g.x * h.y⟩⟩
instance : One Heisenberg := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heisenberg := ⟨fun g => ⟨-g.x, -g.y, g.x * g.y - g.area⟩⟩

theorem mul_def (g h : Heisenberg) : g * h = ⟨g.x + h.x, g.y + h.y, g.area + h.area + g.x * h.y⟩ := rfl
theorem one_def : (1 : Heisenberg) = ⟨0, 0, 0⟩ := rfl
theorem inv_def (g : Heisenberg) : g⁻¹ = ⟨-g.x, -g.y, g.x * g.y - g.area⟩ := rfl

instance : Group Heisenberg :=
  .ofLeftAxioms (fun _ _ _ => by ext <;> simp only [mul_def] <;> ring) (fun _ => by simp [mul_def, one_def])
    fun _ => by simp [mul_def, inv_def, one_def]

theorem prod_map {κ : Type} [Fintype κ] {l : List κ} (nodup : l.Nodup) (all : ∀ k, k ∈ l) {g : κ → Heisenberg}
    (flat : ∀ k, (g k).y = 0) : (l.map g).prod = ⟨∑ k, (g k).x, 0, ∑ k, (g k).area⟩ := by
  classical
  rw [← eq_univ_of_forall fun k => List.mem_toFinset.2 (all k), List.sum_toFinset _ nodup, List.sum_toFinset _ nodup]
  clear nodup all
  induction l with
  | nil => rfl
  | cons k l ih => simp [ih, mul_def, flat]

end Heisenberg

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (sphere : E ⊕ E → V) (d : V ⊕ E ⊕ E → ℕ)

/-- A cohomology class with the values `a` on the tubes has this value on the hole `h`. -/
def onHole (a : E → ℤ) (h : E ⊕ E) : ℤ := h.elim a fun e => -a e

/-- It has this value on the neck of the sphere `v`. -/
def onNeck (a : E → ℤ) (v : V) : ℤ := ∑ h, if sphere h = v then onHole a h else 0

/-- The bilinear form of a multitwist. -/
def form (a b : E → ℤ) : ℤ :=
  ∑ v, d (inl v) * (onNeck sphere a v * onNeck sphere b v) + ∑ h, d (inr h) * (onHole a h * onHole b h)

variable {holes : List (E ⊕ E)} {spheres : List V} (nodup : holes.Nodup) (all : ∀ h, h ∈ holes) (nodup' : spheres.Nodup)
  (all' : ∀ v, v ∈ spheres)

omit [Fintype E] in
theorem toAdd_hole (b : Loops E →* Multiplicative ℤ) (h : E ⊕ E) :
    (b (hole h)).toAdd = onHole (fun e => (b (of (inl e))).toAdd) h := by
  cases h <;> simp [hole, onHole]

include nodup all

omit [Fintype V] in
theorem toAdd_neck (b : Loops E →* Multiplicative ℤ) (v : V) :
    (b (neck sphere holes v)).toAdd = onNeck sphere (fun e => (b (of (inl e))).toAdd) v := by
  classical
  rw [neck, map_list_prod, List.map_map, ← List.prod_toFinset _ nodup,
    eq_univ_of_forall fun k => List.mem_toFinset.2 (all k), toAdd_prod]
  exact sum_congr rfl fun h _ => by by_cases mem : sphere h = v <;> simp [holeIn, mem, toAdd_hole]

include nodup' all'

/-- The cup product with a class that vanishes around the tubes. -/
private theorem apply_rim (ρ : Loops E →* Heisenberg) (flat : ∀ e, (ρ (of (inl e))).y = 0) :
    ρ (rim sphere holes spheres) = ⟨0, 0, ∑ e, (ρ (of (inl e))).x * (ρ (of (inr e))).y⟩ := by
  have far (e : E) : ρ (hole (inr e)) =
      ⟨-(ρ (of (inl e))).x, 0, (ρ (of (inl e))).x * (ρ (of (inr e))).y - (ρ (of (inl e))).area⟩ := by
    ext <;> simp only [hole, map_mul, map_inv, Heisenberg.mul_def, Heisenberg.inv_def, flat] <;> ring
  have flat' (h : E ⊕ E) : (ρ (hole h)).y = 0 := h.rec flat fun e => by rw [far]
  have necks (v : V) : ρ (neck sphere holes v) =
      ⟨∑ h, if sphere h = v then (ρ (hole h)).x else 0, 0, ∑ h, if sphere h = v then (ρ (hole h)).area else 0⟩ := by
    rw [neck, map_list_prod, List.map_map, Heisenberg.prod_map nodup all]
    all_goals simp [holeIn, apply_ite ρ, apply_ite Heisenberg.x, apply_ite Heisenberg.y, apply_ite Heisenberg.area,
      Heisenberg.one_def, flat']
  rw [rim, map_list_prod, List.map_map, Function.comp_def, Heisenberg.prod_map nodup' all' fun v => by rw [necks]]
  simp only [necks, sum_comm (s := (univ : Finset V)), sum_ite_eq, mem_univ, ite_true]
  simp only [Fintype.sum_sum_type, far]
  simp [hole]

/-- The cup product of a class with `b - b ∘ f` is given by the form of the multitwist `f`. -/
theorem apply_rim_eq_form (ρ : Loops E →* Heisenberg) (b : Loops E →* Multiplicative ℤ)
    (hy : ∀ g, (ρ g).y = (b g).toAdd - (b (multitwist sphere holes d g)).toAdd) :
    ρ (rim sphere holes spheres) =
      ⟨0, 0, form sphere d (fun e => (ρ (of (inl e))).x) fun e => (b (of (inl e))).toAdd⟩ := by
  rw [apply_rim sphere nodup all nodup' all' ρ fun e => by
    rw [hy, multitwist, slide_of, elim_inl, map_mul b, map_mul b, map_inv b, mul_inv_cancel_comm, sub_self]]
  set α := fun e => (ρ (of (inl e))).x
  set β := fun e => (b (of (inl e))).toAdd
  have byHoles : form sphere d α β =
      ∑ h, onHole α h * (d (inl (sphere h)) * onNeck sphere β (sphere h) + d (inr h) * onHole β h) := by
    simp only [form, onNeck.eq_def sphere α, sum_mul, mul_sum, sum_comm (s := (univ : Finset V)), ite_mul, mul_ite,
      zero_mul, mul_zero, sum_ite_eq, mem_univ, ite_true, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [byHoles, Fintype.sum_sum_type, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun e _ => ?_)
  simp only [hy, multitwist, slide_of, map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_hole,
    toAdd_neck sphere nodup all, nsmul_eq_mul, onHole, elim_inl, elim_inr, α, β]
  ring

/-- If a class conjugates one multitwist to another, at least in homology, then the form of the second embeds in that of
the first. -/
theorem exists_isometry (d' : V ⊕ E ⊕ E → ℕ) (φ : Loops E →* Loops E)
    (hφ : φ (rim sphere holes spheres) = rim sphere holes spheres)
    (conj : ∀ (b : Loops E →* Multiplicative ℤ) g,
      b (φ (multitwist sphere holes d g)) = b (multitwist sphere holes d' (φ g))) :
    ∃ p : (E → ℤ) → E → ℤ, ∀ a b, form sphere d (p a) (p b) = form sphere d' a b := by
  let extend (a : E → ℤ) : Loops E →* Multiplicative ℤ := FreeGroup.lift fun h => .ofAdd (h.elim a 0)
  refine ⟨fun a e => (extend a (φ (of (inl e)))).toAdd, fun a b => ?_⟩
  let ρ : Loops E →* Heisenberg := FreeGroup.lift fun h =>
    ⟨(extend a (of h)).toAdd, (extend b (of h)).toAdd - (extend b (multitwist sphere holes d' (of h))).toAdd, 0⟩
  have hρ (g : Loops E) : (ρ g).x = (extend a g).toAdd ∧
      (ρ g).y = (extend b g).toAdd - (extend b (multitwist sphere holes d' g)).toAdd := by
    induction g using FreeGroup.induction_on with
    | one => simp [Heisenberg.one_def]
    | of h => simp only [ρ, FreeGroup.lift_apply_of, and_self]
    | inv_of h ih => simp only [map_inv, Heisenberg.inv_def, toAdd_inv]; omega
    | mul g h ih ih' => simp only [map_mul, Heisenberg.mul_def, toAdd_mul]; omega
  have first := apply_rim_eq_form sphere d nodup all nodup' all' (ρ.comp φ) ((extend b).comp φ) fun g => by
    simp only [MonoidHom.comp_apply, conj, hρ]
  rw [MonoidHom.comp_apply, hφ,
    apply_rim_eq_form sphere d' nodup all nodup' all' ρ (extend b) fun g => (hρ g).2] at first
  have values (a : E → ℤ) (e : E) : (extend a (of (inl e))).toAdd = a e := by simp [extend]
  simpa only [MonoidHom.comp_apply, hρ, values] using congrArg Heisenberg.area first.symm

end MappingClasses.Hardness
