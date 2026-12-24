import SubgroupMembership.Background.Problems

/-!
# Drawings (Section 2.1)

A drawing is a set of arrows between points, labelled by elements of a group. Its closed paths at a point form a subgroup.
To show that there is no path with a given label, one exhibits an action that contains the drawing.

As in the paper, groups act on the right.
-/

namespace SubgroupMembership

open MulOpposite (op unop)

variable {G G' P Ω : Type} [Group G] [Group G']

/-! ## Right actions -/

variable (G Ω) in
/-- An action of `G` on `Ω` from the right: a homomorphism to the permutations of `Ω`, composed from left to right.
It is given in this form, and not as an instance, because the proofs build their actions from presentations. -/
abbrev RightAction : Type := G →* (Equiv.Perm Ω)ᵐᵒᵖ

/-- The point to which `g` takes `x`. -/
def act (ρ : RightAction G Ω) (x : Ω) (g : G) : Ω := (ρ g).unop x

section
variable {ρ : RightAction G Ω} {x y : Ω} {g h : G}

@[simp] theorem act_one : act ρ x 1 = x := by simp [act]

theorem act_mul : act ρ x (g * h) = act ρ (act ρ x g) h := by simp [act]

@[simp] theorem act_inv_act : act ρ (act ρ x g) g⁻¹ = x := by simp [← act_mul]

@[simp] theorem act_act_inv : act ρ (act ρ x g⁻¹) g = x := by simp [← act_mul]

theorem act_inv_eq_iff : act ρ x g⁻¹ = y ↔ x = act ρ y g := by constructor <;> rintro rfl <;> simp

@[simp] theorem act_comp (f : G' →* G) (g : G') : act (ρ.comp f) x g = act ρ x (f g) := rfl

/-- An element that adds `d` on a numbered line has powers that add the multiples of `d`. -/
theorem act_zpow {line : ℤ → Ω} {d : ℤ} (adds : ∀ N, act ρ (line N) g = line (N + d)) (N k : ℤ) :
    act ρ (line N) (g ^ k) = line (N + d * k) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, act_mul, ih, adds, mul_add, mul_one, add_assoc]
  | pred k ih => rw [zpow_sub_one, act_mul, ih, act_inv_eq_iff, adds]; congr 1; ring

/-- The elements that fix the point `x`. -/
def stabilizer (ρ : RightAction G Ω) (x : Ω) : Subgroup G := (MulAction.stabilizer (Equiv.Perm Ω) x).op.comap ρ

@[simp] theorem mem_stabilizer : g ∈ stabilizer ρ x ↔ act ρ x g = x := .rfl

/-- Every subgroup is the stabilizer of a point, namely of the base point among its cosets. -/
theorem exists_stabilizer_eq (H : Subgroup G) : ∃ (Ω : Type) (ρ : RightAction G Ω) (ω : Ω), stabilizer ρ ω = H := by
  refine ⟨G ⧸ H, .mk' (fun g => op (MulAction.toPermHom G (G ⧸ H) g⁻¹)) fun g h => by
    rw [mul_inv_rev, map_mul, MulOpposite.op_mul], (1 : G), Subgroup.ext fun g => ?_⟩
  show ((g⁻¹ * 1 : G) : G ⧸ H) = (1 : G) ↔ _
  simp [QuotientGroup.eq]

/-- **Relations repeat arrows** (2.1). If `g z = z h`, then a `z`-arrow repeats for ever, with its tail moved by `g` and
its head by `h`. -/
theorem act_repeat {z : G} (relation : g * z = z * h) (arrow : act ρ x z = y) (k : ℤ) :
    act ρ (act ρ x (g ^ k)) z = act ρ y (h ^ k) := by
  rw [← act_mul, ← (SemiconjBy.zpow_right relation.symm k).eq, act_mul, arrow]

end

/-! ## Paths in a drawing -/

variable (G P) in
/-- A drawing on the points `P`: the triple `(p, g, q)` is an arrow from `p` to `q` with the label `g`. -/
abbrev Drawing : Type := Set (P × G × P)

/-- `Path D p g q`: some path from `p` to `q` spells `g`. An arrow that is followed backwards spells the inverse of its
label. -/
inductive Path (D : Drawing G P) : P → G → P → Prop
  | arrow {p g q} : (p, g, q) ∈ D → Path D p g q
  | refl (p) : Path D p 1 p
  | symm {p g q} : Path D p g q → Path D q g⁻¹ p
  | trans {p g q h r} : Path D p g q → Path D q h r → Path D p (g * h) r

variable {D : Drawing G P} {p q : P} {g : G}

/-- The subgroup of a drawing: what the closed paths at the point `p` spell. -/
def loops (D : Drawing G P) (p : P) : Subgroup G where
  carrier := {g | Path D p g p}
  one_mem' := .refl p
  mul_mem' := .trans
  inv_mem' := .symm

@[simp] theorem mem_loops : g ∈ loops D p ↔ Path D p g p := .rfl

/-- An action that contains the arrows of a drawing contains its paths. -/
theorem Path.act_eq (path : Path D p g q) {ρ : RightAction G Ω} (place : P → Ω)
    (contains : ∀ p g q, (p, g, q) ∈ D → act ρ (place p) g = place q) : act ρ (place p) g = place q := by
  induction path with
  | arrow h => exact contains _ _ _ h
  | refl => exact act_one
  | symm _ ih => exact act_inv_eq_iff.2 ih.symm
  | trans _ _ ih ih' => rw [act_mul, ih, ih']

/-- The subgroup of a finite drawing is finitely generated, with one generator for each arrow. -/
theorem loops_fg (finite : D.Finite) (base : P) : (loops D base).FG := by
  -- choose a way to each point that can be reached
  have (p : P) : ∃ u, ∀ g, Path D base g p → Path D base u p :=
    (em (∃ g, Path D base g p)).elim (fun ⟨u, h⟩ => ⟨u, fun _ _ => h⟩) fun no => ⟨1, fun g h => (no ⟨g, h⟩).elim⟩
  choose way hway using this
  let T : Set G := insert (way base) ((fun e : P × G × P => way e.1 * e.2.1 * (way e.2.2)⁻¹) '' D) ∩ loops D base
  have closed {p g q} (path : Path D p g q) (hp : Path D base (way p) p) : way p * g * (way q)⁻¹ ∈ Subgroup.closure T := by
    induction path with
    | arrow h =>
      have out := hp.trans (.arrow h)
      exact Subgroup.subset_closure ⟨.inr ⟨_, h, rfl⟩, out.trans (hway _ _ out).symm⟩
    | refl => simp
    | symm path ih => simpa [mul_assoc] using inv_mem (ih (hway _ _ (hp.trans path.symm)))
    | trans path _ ih ih' => simpa [mul_assoc] using mul_mem (ih hp) (ih' (hway _ _ (hp.trans path)))
  have eq : Subgroup.closure T = loops D base := by
    refine le_antisymm ((Subgroup.closure_le _).2 Set.inter_subset_right) fun g path => ?_
    have home := hway _ _ (.refl base)
    have mem : way base ∈ Subgroup.closure T := Subgroup.subset_closure ⟨.inl rfl, home⟩
    simpa [mul_assoc] using mul_mem (mul_mem (inv_mem mem) (closed path home)) mem
  exact eq ▸ fg_closure (((finite.image _).insert _).subset Set.inter_subset_left)

end SubgroupMembership
