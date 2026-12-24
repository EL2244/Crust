import AnyHardCode.Advice.Descent.Setting
import AnyHardCode.Advice.Monomial.Programs

/-! # Any action that is given by circuits

A group `G` of permutations acts on bit strings, and circuits for the action and for a transporter are written down. From these
data we make a `Setting`. All permutations have to act on its objects, so we pass to the induced action: an object is a coset
of `G` together with a string. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Cryptography Equiv PermGroups
open scoped Pointwise

/-- A group of permutations of `ν` points, with programs that act on strings of `w` bits and transport them. -/
structure StringAction where
  (ν w : ℕ)
  scale : Scale (Fin ν)
  G : Subgroup (Perm (Fin ν))
  act : Program (Perm (Fin ν) × Str w) (Str w)
  transport : Program (Subgroup (Perm (Fin ν)) × Str w × Str w) (Perm (Fin ν))

namespace StringAction

instance : Coded StringAction :=
  .comap (fun A : StringAction => Sigma.mk (β := fun ν => Σ w, Scale (Fin ν) × Subgroup (Perm (Fin ν)) ×
      Program (Perm (Fin ν) × Str w) (Str w) × Program (Subgroup (Perm (Fin ν)) × Str w × Str w) (Perm (Fin ν)))
    A.ν ⟨A.w, A.scale, A.G, A.act, A.transport⟩) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)

theorem ptime_mk {α : Type} {e : α → Tree} {ν w : α → ℕ} {scale : ∀ a, Scale (Fin (ν a))} {G : ∀ a, Subgroup (Perm (Fin (ν a)))}
    {act : ∀ a, Program (Perm (Fin (ν a)) × Str (w a)) (Str (w a))}
    {transport : ∀ a, Program (Subgroup (Perm (Fin (ν a))) × Str (w a) × Str (w a)) (Perm (Fin (ν a)))} (hν : PTime e ν)
    (hw : PTime e w) (hscale : PTime e scale) (hG : PTime e G) (hact : PTime e act) (htransport : PTime e transport) :
    PTime e fun a => mk (ν a) (w a) (scale a) (G a) (act a) (transport a) :=
  hν.node (hw.node (hscale.node (hG.node (hact.node htransport))))

variable (A : StringAction) {x : Str A.w} {g h : Perm (Fin A.ν)}

/-- The programs are correct on the orbit of `x`. -/
structure IsObject (x : Str A.w) : Prop where
  one : A.act.run (1, x) = x
  mul : ∀ g ∈ A.G, ∀ h ∈ A.G, A.act.run (g, A.act.run (h, x)) = A.act.run (g * h, x)
  transports : ∀ R ≤ A.G, Group.IsSolvable R → ∀ g ∈ A.G, ∀ r ∈ R,
    let t := A.transport.run (R, A.act.run (g, x), A.act.run (r * g, x))
    t ∈ R ∧ A.act.run (t * g, x) = A.act.run (r * g, x)

/-! ## The induced action -/

/-- The representative of the coset `g G`. That of `G` itself is 1. -/
def representative (g : Perm (Fin A.ν)) : Perm (Fin A.ν) := pick (g • (A.G : Set (Perm (Fin A.ν)))) * (pick A.G)⁻¹

/-- The permutation `g` moves the coset. What is left of it lies in `G`, and acts on the string. -/
def move (g : Perm (Fin A.ν)) (y : Perm (Fin A.ν) × Str A.w) : Perm (Fin A.ν) × Str A.w :=
  (A.representative (g * y.1), A.act.run ((A.representative (g * y.1))⁻¹ * (g * y.1), y.2))

variable {A}

theorem representative_inv_mul_mem (g : Perm (Fin A.ν)) : (A.representative g)⁻¹ * g ∈ A.G := by
  have nonempty : (A.G : Set (Perm (Fin A.ν))).Nonempty := ⟨1, A.G.one_mem⟩
  simpa [representative, mul_assoc] using
    A.G.mul_mem (pick_mem nonempty) (A.G.inv_mem (mem_smul_iff.1 (pick_mem (nonempty.smul_set (a := g)))))

theorem representative_congr (same : g⁻¹ * h ∈ A.G) : A.representative g = A.representative h := by
  rw [representative, (leftCoset_eq_iff A.G).2 same, representative]

theorem move_of_mem (mem : g ∈ A.G) : A.move g (1, x) = (1, A.act.run (g, x)) := by
  simp [move, representative, leftCoset_mem_leftCoset A.G mem]

theorem IsObject.move_move (object : A.IsObject x) : A.move g (A.move h (1, x)) = A.move (g * h) (1, x) := by
  have same : A.representative (g * A.representative h) = A.representative (g * h) :=
    representative_congr (by simpa [mul_assoc] using representative_inv_mul_mem h)
  simp only [move, mul_one]
  rw [object.mul _ (representative_inv_mul_mem _) _ (representative_inv_mul_mem _), same]
  simp [mul_assoc]

end StringAction

/-- An action on strings, and one of its objects. -/
abbrev Instance : Type := Σ A : StringAction, {x // A.IsObject x}

namespace Instance
variable (i : Instance)

/-- The orbit of that object in the induced action. -/
abbrev Orbit : Type := {y // ∃ g, i.1.move g (1, i.2.1) = y}

instance : MulAction (Perm (Fin i.1.ν)) i.Orbit where
  smul g y := ⟨i.1.move g y.1, by obtain ⟨_, h, rfl⟩ := y; exact ⟨_, i.2.2.move_move.symm⟩⟩
  one_smul := by
    rintro ⟨_, g, rfl⟩
    exact Subtype.ext (i.2.2.move_move.trans (by rw [one_mul]))
  mul_smul g h := by
    rintro ⟨_, k, rfl⟩
    exact Subtype.ext (show i.1.move _ _ = i.1.move g (i.1.move h _) by simp only [i.2.2.move_move, mul_assoc])

/-- The object itself. -/
def origin : i.Orbit := ⟨(1, i.2.1), 1, by rw [StringAction.move_of_mem (one_mem _), i.2.2.one]⟩

variable {i} {g h : Perm (Fin i.1.ν)}

theorem smul_origin (mem : g ∈ i.1.G) : (g • i.origin).1 = (1, i.1.act.run (g, i.2.1)) := StringAction.move_of_mem mem

theorem smul_origin_eq_iff (hg : g ∈ i.1.G) (hh : h ∈ i.1.G) :
    g • i.origin = h • i.origin ↔ i.1.act.run (g, i.2.1) = i.1.act.run (h, i.2.1) := by
  rw [Subtype.ext_iff, smul_origin hg, smul_origin hh, Prod.mk_right_inj]

/-- The setting in which the descent runs. -/
def setting (i : Instance) : Setting where
  V := Fin i.1.ν
  X := i.Orbit
  scale := i.1.scale
  G := i.1.G
  x := i.origin
  transport R y z := i.1.transport.run (R, y.1.2, z.1.2)
  transports R le solvable g hg r hr := by
    obtain ⟨mem, same⟩ := i.2.2.transports R le solvable g hg r hr
    simp only [smul_smul, smul_origin hg, smul_origin (mul_mem (le hr) hg)]
    exact ⟨mem, (smul_origin_eq_iff (mul_mem (le mem) hg) (mul_mem (le hr) hg)).2 same⟩

theorem efficient_setting : Setting.Efficient enc setting := by
  have action : PTime (ext enc fun i : Instance => Perm (Fin i.1.ν) × i.Orbit) fun p => p.1.1.move p.2.1 p.2.2.1 := by polytime
  have transport : PTime (ext enc fun i : Instance => Subgroup (Perm (Fin i.1.ν)) × i.Orbit × i.Orbit)
      fun p => p.1.1.transport.run (p.2.1, p.2.2.1.1.2, p.2.2.2.1.2) := by polytime
  refine ⟨?_, ?_, ⟨action⟩, ?_, ?_, ?_, transport⟩ <;> dsimp only [setting] <;> polytime

end Instance

end AnyHardCode.Advice
