import PlantedClique.Gaussians.Polar
import PlantedClique.Gaussians.Spheres
import PlantedClique.Turns

/-!
# An inner product in public (Section 3.2, and step 3 of Construction 14.5)

Each party has a vector. The speaker announces a random subspace that contains the speaker's vector and has `1 / n` of
the dimension, and both parties project onto it. This keeps their inner product. They take turns until only a line is
left, and then the inner product is the product of their two numbers.

We count the turns down, so that a vector with `t` turns to go has the dimension `n ^ t`. The last section is no part of
the protocol. It has the terms in which Lemma 14.8 is stated.
-/

noncomputable section

namespace PlantedClique.Pca

open Matrix

/-! ## One turn -/

section

variable {Ω I J : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The projection onto the hyperplane orthogonal to the unit vector `v`. -/
def across (v : I → ℝ) : Matrix I I ℝ := 1 - vecMulVec v v

/-- The matrix Z of Section 14.9. It maps `o` to a multiple of `v`, and is the noise `G` in the other directions. -/
def spanning (v : I → ℝ) (o : J → ℝ) (G : Matrix I J ℝ) : Matrix I J ℝ :=
  √(Fintype.card I) • vecMulVec v o + across v * G * across o

variable (J) in
/-- A uniform orthonormal basis of a uniform subspace that contains the nonzero vector `x`, drawn as in Section 14.9. In
this basis `x` has the direction `o`. -/
def announce (x : I → ℝ) : Random (Matrix I J ℝ) :=
  (sphere J).bind fun o => (gaussianMatrix I J).map fun G => polar (spanning (unit x) o G)

@[fun_prop] theorem measurable_spanning {v : Ω → I → ℝ} {o : Ω → J → ℝ} {G : Ω → Matrix I J ℝ} (hv : Measurable v)
    (ho : Measurable o) (hG : Measurable G) : Measurable fun ω => spanning (v ω) (o ω) (G ω) := by
  unfold spanning across; fun_prop

@[fun_prop] theorem measurable_announce {x : Ω → I → ℝ} (hx : Measurable x) :
    Measurable fun ω => announce J (x ω) := by
  unfold announce; fun_prop

end

/-! ## The messages of all turns -/

/-- A vector with `t` turns to go. -/
abbrev Vec (n t : ℕ) : Type := Fin (n ^ t) → ℝ

/-- The message that leaves `t` turns to go. -/
abbrev Basis (n t : ℕ) : Type := Matrix (Fin (n ^ (t + 1))) (Fin (n ^ t)) ℝ

/-- The messages of the last `t` turns. -/
def Bases (n t : ℕ) : Type := Turns (Basis n) t

variable {Ω : Type} [MeasurableSpace Ω] {n t : ℕ}

namespace Bases

instance measurableSpace : ∀ t, MeasurableSpace (Bases n t)
  | 0 => (inferInstance : MeasurableSpace Unit)
  | t + 1 => letI := measurableSpace t; (inferInstance : MeasurableSpace (Basis n t × Bases n t))

/-- No messages. -/
def nil : Bases n 0 := ()

/-- One message, followed by the others. -/
def cons (U : Basis n t) (later : Bases n t) : Bases n (t + 1) := (U, later)

/-- The first message. -/
def head (Us : Bases n (t + 1)) : Basis n t := Us.1

/-- The messages after the first. -/
def tail (Us : Bases n (t + 1)) : Bases n t := Us.2

@[simp] theorem head_cons (U : Basis n t) (later : Bases n t) : (cons U later).head = U := rfl

@[simp] theorem tail_cons (U : Basis n t) (later : Bases n t) : (cons U later).tail = later := rfl

@[fun_prop] theorem measurable_cons {U : Ω → Basis n t} {later : Ω → Bases n t} (hU : Measurable U)
    (h : Measurable later) : Measurable fun ω => cons (U ω) (later ω) := hU.prodMk h

@[fun_prop] theorem measurable_head : Measurable (head : Bases n (t + 1) → _) := measurable_fst

@[fun_prop] theorem measurable_tail : Measurable (tail : Bases n (t + 1) → _) := measurable_snd

/-- Every message has orthonormal columns. -/
protected def Orthonormal : ∀ {t}, Bases n t → Prop
  | 0, _ => True
  | _ + 1, Us => Us.headᵀ * Us.head = 1 ∧ Us.tail.Orthonormal

@[fun_prop] theorem measurable_orthonormal : Measurable (Bases.Orthonormal : Bases n t → _) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact .and (by fun_prop) (ih.fun_comp measurable_tail)

/-- The paper's `e`: the single vector of the last basis, written in the coordinates that were in use before the first
turn. It spans the *last line*. A party that starts with `x` ends with the *last number* `x ⬝ᵥ Us.line`. -/
def line : ∀ {t}, Bases n t → Vec n t
  | 0, _ => fun _ => 1
  | _ + 1, Us => Us.head *ᵥ Us.tail.line

@[simp] theorem line_cons (U : Basis n t) (later : Bases n t) : (cons U later).line = U *ᵥ later.line := rfl

/-- In one dimension, the inner product is the product of the two numbers. -/
theorem dotProduct_line_zero (Us : Bases n 0) (x y : Vec n 0) : (x ⬝ᵥ Us.line) * (y ⬝ᵥ Us.line) = x ⬝ᵥ y := by
  have : Unique (Fin (n ^ 0)) := inferInstanceAs (Unique (Fin 1))
  simp only [line, dotProduct, Fintype.sum_unique, mul_one]

@[fun_prop] theorem measurable_line : Measurable (line : Bases n t → _) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact measurable_head.mulVec (ih.fun_comp measurable_tail)

end Bases

/-- The last `t` turns between a speaker who holds `x` and a listener who holds `y`. After each message both take their
coordinates in the new basis, and they change roles. -/
def turns : ∀ {t}, Vec n t → Vec n t → Random (Bases n t)
  | 0, _, _ => .pure .nil
  | t + 1, x, y => (announce (Fin (n ^ t)) x).bind fun U => (turns (Uᵀ *ᵥ y) (Uᵀ *ᵥ x)).map (.cons U)

@[fun_prop] theorem measurable_turns {x y : Ω → Vec n t} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun ω => turns (x ω) (y ω) := by
  induction t generalizing Ω with
  | zero => exact measurable_const
  | succ t ih =>
    exact Random.measurable_bind (by fun_prop) (Random.measurable_map (ih (by fun_prop) (by fun_prop)) (by fun_prop))

/-! ## The blocks

A *block* is the subspace that one turn discards, and the *block norms* of a vector are the lengths of its parts in the
blocks (Figure 2). Unlike the paper, we do not count the last line as a block. -/

section

variable {I J : Type} [Fintype I] [Fintype J] {U : Ω → Matrix I J ℝ} {x : Ω → I → ℝ} {x' : Ω → J → ℝ}

/-- The part of `x` that is orthogonal to the orthonormal columns of `U`. -/
def outside (U : Matrix I J ℝ) (x : I → ℝ) : I → ℝ := x - U *ᵥ Uᵀ *ᵥ x

/-- A vector with the coordinates `x'` in the basis `U`. Its part outside the subspace is as long as that of `x`, and
has a uniform direction. -/
def lift (U : Matrix I J ℝ) (x : I → ℝ) (x' : J → ℝ) : Random (I → ℝ) :=
  (gaussian I).map fun g => U *ᵥ x' + l2Norm (outside U x) • unit (outside U g)

@[fun_prop] theorem measurable_outside (hU : Measurable U) (hx : Measurable x) :
    Measurable fun ω => outside (U ω) (x ω) := by
  unfold outside; fun_prop

@[fun_prop] theorem measurable_lift (hU : Measurable U) (hx : Measurable x) (hx' : Measurable x') :
    Measurable fun ω => lift (U ω) (x ω) (x' ω) := by
  unfold lift; fun_prop

end

/-- A vector with the same last number and the same block norms as `x`, whose parts in the blocks have fresh,
independent and uniform directions. -/
def redraw : ∀ {t}, Bases n t → Vec n t → Random (Vec n t)
  | 0, _, x => .pure x
  | _ + 1, Us, x => (redraw Us.tail (Us.headᵀ *ᵥ x)).bind fun x' => lift Us.head x x'

@[fun_prop] theorem measurable_redraw {Us : Ω → Bases n t} {x : Ω → Vec n t} (hU : Measurable Us) (hx : Measurable x) :
    Measurable fun ω => redraw (Us ω) (x ω) := by
  induction t generalizing Ω with
  | zero => exact Random.measurable_pure hx
  | succ t ih => exact Random.measurable_bind (ih (by fun_prop) (by fun_prop)) (by fun_prop)

/-- For every `i`, the projection of `x` after `i` turns has length at most `a / n ^ (i / 4)`. For `a = 1` this bound is
the dashed line of Figure 3. -/
def StaysBelow : ∀ {t}, ℝ → Bases n t → Vec n t → Prop
  | 0, a, _, x => l2Norm x ≤ a
  | _ + 1, a, Us, x => l2Norm x ≤ a ∧ StaysBelow (a / √(√n)) Us.tail (Us.headᵀ *ᵥ x)

@[fun_prop] theorem measurable_staysBelow (a : ℝ) {Us : Ω → Bases n t} {x : Ω → Vec n t} (hU : Measurable Us)
    (hx : Measurable x) : Measurable fun ω => StaysBelow a (Us ω) (x ω) := by
  induction t generalizing a with
  | zero => unfold StaysBelow; fun_prop
  | succ t ih => exact .and (by fun_prop) (ih _ (by fun_prop) (by fun_prop))

/-- The messages `Us` leave `x` hidden: they are orthonormal, and the projections of `x` rise at most a factor
`√n / (t + 1)` above the dashed line. The divisor pays for adding up the `t` blocks and the last line. -/
def Hides (Us : Bases n t) (x : Vec n t) : Prop := Us.Orthonormal ∧ StaysBelow (√n / (t + 1)) Us x

@[fun_prop] theorem measurable_hides {Us : Ω → Bases n t} {x : Ω → Vec n t} (hU : Measurable Us) (hx : Measurable x) :
    Measurable fun ω => Hides (Us ω) (x ω) := by
  unfold Hides; fun_prop

end PlantedClique.Pca
