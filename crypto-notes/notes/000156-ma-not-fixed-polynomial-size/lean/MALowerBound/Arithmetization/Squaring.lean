import MALowerBound.Family

/-!
# Repeated squaring of a transition matrix

A polynomial `E ξ ξ'` in two blocks of `l` variables is read as a matrix whose rows and columns are the Boolean points.
Squaring the matrix doubles the number of steps that it describes, and does not raise its degree in either block. One
squaring takes `l + 1` steps of a family: the first forms the product `E ξ ζ * E ζ ξ'`, and each of the others sums over
one variable of `ζ`. This is the second half of the proof of Lemma 9.2.
-/

noncomputable section

namespace MALowerBound.Squaring

variable {F : Type} [Field F] {l D : ℕ} {E : (Fin l → F) → (Fin l → F) → F}

/-! ## Squaring -/

/-- The square of the matrix `E`. -/
def square (E : (Fin l → F) → (Fin l → F) → F) (ξ ξ' : Fin l → F) : F :=
  ∑ ζ : Fin l → Bool, E ξ (cubePoint ζ) * E (cubePoint ζ) ξ'

/-- On Boolean points, `E` is the transition matrix of the map `next`. -/
def IsMatrixOf (E : (Fin l → F) → (Fin l → F) → F) (next : (Fin l → Bool) → Fin l → Bool) : Prop :=
  ∀ ξ ξ', E (cubePoint ξ) (cubePoint ξ') = if next ξ = ξ' then 1 else 0

/-- After `j` squarings the matrix describes `2 ^ j` steps. -/
theorem IsMatrixOf.iterate_square {next : (Fin l → Bool) → Fin l → Bool} (h : IsMatrixOf E next) :
    ∀ j, IsMatrixOf (square^[j] E) next^[2 ^ j]
  | 0 => h
  | j + 1 => fun ξ ξ' => by
    rw [Function.iterate_succ_apply', pow_succ, mul_two, Function.iterate_add_apply]
    simp only [square, h.iterate_square j _ _, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `E` has degree at most `D` in each of its two blocks: when polynomials of degrees `a` and `b` are substituted for
the blocks, the result has degree at most `D a + D b`. -/
def HasBlockDegree (E : (Fin l → F) → (Fin l → F) → F) (D : ℕ) : Prop :=
  ∀ ⦃σ : Type⦄ ⦃u v : (σ → F) → Fin l → F⦄ (a b : ℕ), (∀ i, HasDegreeLE (u · i) a) → (∀ i, HasDegreeLE (v · i) b) →
    HasDegreeLE (fun p => E (u p) (v p)) (D * a + D * b)

/-- Squaring does not raise the degree, since each factor of a term sees only one of the blocks. -/
theorem HasBlockDegree.iterate_square (h : HasBlockDegree E D) (j : ℕ) : HasBlockDegree (square^[j] E) D := by
  induction j generalizing E with
  | zero => exact h
  | succ j ih =>
    exact ih fun _ _ _ a b hu hv => .sum fun ζ _ =>
      ((h a 0 hu fun i => .const (cubePoint ζ i)).mul (h 0 b (fun i => .const (cubePoint ζ i)) hv)).mono (by simp)

/-! ## One variable at a time -/

section Blocks

variable {X : Type}

/-- The block `ξ` of the point `(ξ, ξ', ζ)`. -/
def source (p : Fin (l + l + l) → X) : Fin l → X := fun i => p ((i.castAdd l).castAdd l)

/-- The block `ξ'`. -/
def target (p : Fin (l + l + l) → X) : Fin l → X := fun i => p ((i.natAdd l).castAdd l)

/-- The block `ζ`. -/
def middle (p : Fin (l + l + l) → X) : Fin l → X := fun i => p (i.natAdd (l + l))

/-- The point `(ξ, ξ', ζ)`. -/
def join (ξ ξ' ζ : Fin l → X) : Fin (l + l + l) → X := Fin.append (Fin.append ξ ξ') ζ

variable {m : ℕ} (ξ ξ' ζ : Projection l m) (p : Fin m → F)

theorem source_join : source (Projection.apply (join ξ ξ' ζ) p) = ξ.apply p := by
  funext i; simp only [source, join, Projection.apply, Fin.append_left]

theorem target_join : target (Projection.apply (join ξ ξ' ζ) p) = ξ'.apply p := by
  funext i; simp only [target, join, Projection.apply, Fin.append_left, Fin.append_right]

theorem middle_join : middle (Projection.apply (join ξ ξ' ζ) p) = ζ.apply p := by
  funext i; simp only [middle, join, Projection.apply, Fin.append_right]

end Blocks

/-- The polynomials on the way from `E` to its square: first `E`, and then the product `E ξ ζ * E ζ ξ'`, summed over the
first `k` variables of `ζ`. -/
def stage (E : (Fin l → F) → (Fin l → F) → F) : ℕ → (Fin (l + l + l) → F) → F
  | 0, p => E (source p) (target p)
  | k + 1, p => ∑ z : Fin k → Bool,
    let ζ (i : Fin l) := if h : i < k then cubePoint z ⟨i, h⟩ else middle p i
    E (source p) ζ * E ζ (target p)

/-- The step from stage `k` to the next. -/
def step (l k : ℕ) : Step (l + l + l) :=
  let zero : Projection l (l + l + l) := fun _ => .inr false
  let fix (b : Bool) := join (source .inl) (target .inl) fun i => if i.val + 1 = k then .inr b else middle .inl i
  if k = 0 then ⟨join (source .inl) (middle .inl) zero, join (middle .inl) (target .inl) zero, true⟩
  else ⟨fix true, fix false, false⟩

theorem stage_succ (k : ℕ) : stage E (k + 1) = (step l k).apply (stage E k) := by
  funext p
  obtain _ | k := k
  · simp [stage, step, Step.apply, Step.combine, source_join, target_join]
    rfl
  have split (b : Bool) (z : Fin k → Bool) (i : Fin l) :
      (if h : i < k + 1 then cubePoint (Fin.snocEquiv (fun _ => Bool) (b, z)) ⟨i, h⟩ else middle p i) =
        if h : i < k then cubePoint z ⟨i, h⟩
        else Projection.apply (fun i => if i.val + 1 = k + 1 then .inr b else middle .inl i) p i := by
    rcases lt_trichotomy i.val k with h | h | h
    · simp [cubePoint, Fin.snocEquiv_apply, Fin.snoc, h, Nat.lt_succ_of_lt h]
    · simp [cubePoint, Fin.snocEquiv_apply, Fin.snoc, Projection.apply, h]
    · simp [Projection.apply, middle, h.ne', show ¬i < k by omega, show ¬i < k + 1 by omega]
  rw [stage, ← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [split, step, Nat.succ_ne_zero, ite_false, Step.apply, Step.combine, Bool.false_eq_true, stage, source_join,
    target_join, middle_join]
  rfl

theorem stage_last : stage E (l + 1) = stage (square E) 0 := by
  funext p; simp [stage, square]

theorem HasBlockDegree.degree_stage (h : HasBlockDegree E D) : ∀ k, HasDegreeLE (stage E k) (4 * D)
  | 0 => (h 1 1 (fun _ => hasDegreeLE_apply _) fun _ => hasDegreeLE_apply _).mono (by omega)
  | k + 1 => .sum fun z _ => by
    have ζ (i : Fin l) : HasDegreeLE (fun p => if h : i < k then (cubePoint z ⟨i, h⟩ : F) else middle p i) 1 := by
      by_cases h : i < k <;> simp only [h, dite_true, dite_false]
      exacts [.const _, hasDegreeLE_apply _]
    exact ((h 1 1 (fun _ => hasDegreeLE_apply _) ζ).mul (h 1 1 ζ fun _ => hasDegreeLE_apply _)).mono (by omega)

/-! ## One squaring after another -/

/-- The polynomial `f_i` of Lemma 9.2. -/
def sequence (E : (Fin l → F) → (Fin l → F) → F) (i : ℕ) : (Fin (l + l + l) → F) → F :=
  stage (square^[i / (l + 1)] E) (i % (l + 1))

theorem sequence_eq (j : ℕ) {k : ℕ} (h : k ≤ l + 1) : sequence E ((l + 1) * j + k) = stage (square^[j] E) k := by
  obtain h | rfl := h.lt_or_eq
  · rw [sequence, Nat.mul_add_div l.succ_pos, Nat.mul_add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, add_zero]
  · rw [sequence, ← Nat.mul_succ, Nat.mul_mod_right, Nat.mul_div_cancel_left _ l.succ_pos, stage_last,
      Function.iterate_succ_apply']

theorem sequence_succ (i : ℕ) : sequence E (i + 1) = (step l (i % (l + 1))).apply (sequence E i) := by
  have := sequence_eq (E := E) (i / (l + 1)) (k := i % (l + 1) + 1) (Nat.mod_lt i l.succ_pos)
  rwa [← add_assoc, Nat.div_add_mod, stage_succ] at this

end MALowerBound.Squaring
