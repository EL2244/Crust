import ShiftConjugacy.Obstruction.RowSpans
/-!
# Shift equivalences over ℤ are products of steps

Over ℤ every shift equivalence is a product of steps RS → SR (`signedSteps`). Wagoner showed that any two such products
differ by triangles. We prove the consequence that is needed: if a function of steps satisfies the triangle identity,
then its sum over the steps depends only on their product (`Cocycle.value`, `value_step` and `value_mul`).

Given a shift equivalence with lag l = j + i, the rows of (A^j, R; S, B^i) span a lattice F(j, i), on which A ⊕ B acts.
There are canonical steps

    A → F(0, l) → F(1, l - 1) → ⋯ → F(l, 0) → B,

and we define the value by summing over these. When one more step is put in front, a ladder of triangles joins the new
lattices to the old, and shows that the sum grows by the value of that step.
-/
namespace ShiftConjugacy.Wagoner
open Matrix

/-- A function of steps that satisfies the triangle identity. -/
structure Cocycle (Γ : Type) [AddCommGroup Γ] where
  step : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix ι κ ℤ → Matrix κ ι ℤ → Γ
  triangle : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (R : Matrix ι κ ℤ) (R' : Matrix κ μ ℤ)
    (S : Matrix μ ι ℤ), step (R * R') S = step R (R' * S) + step R' (S * R)

variable {Γ : Type} [AddCommGroup Γ] (c : Cocycle Γ)

section
variable {ι κ ι' κ' ι'' κ'' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype ι''] [Fintype κ'']
  {M : Matrix ι κ ℤ} {M' : Matrix ι' κ' ℤ} {M'' : Matrix ι'' κ'' ℤ}

/-- The value on a step between two lattices. -/
noncomputable def Cocycle.between (L : RowBasis M) (L' : RowBasis M') (D : Matrix κ κ' ℤ) (D' : Matrix κ' κ ℤ) : Γ :=
  c.step (restrict L L' D) (restrict L' L D')

/-- The triangle identity for three lattices, with maps x, y and z going round them. -/
theorem Cocycle.between_triangle (L : RowBasis M) (L' : RowBasis M') (L'' : RowBasis M'') {x y z} (hx : Maps M x M')
    (hy : Maps M' y M'') (hz : Maps M'' z M) (xy yz zx)
    (e : M * (x * y) = M * (xy : Matrix κ κ'' ℤ) ∧ M' * (y * z) = M' * (yz : Matrix κ' κ ℤ) ∧
      M'' * (z * x) = M'' * (zx : Matrix κ'' κ' ℤ)) :
    c.between L L'' xy z = c.between L L' x yz + c.between L' L'' y zx := by
  rw [between, ← restrict_comp L L' L'' hx hy e.1, c.triangle, restrict_comp L' L'' L hy hz e.2.1,
    restrict_comp L'' L L' hz hx e.2.2]
  rfl

end

/-! ## The canonical steps -/

variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

attribute [local simp] fromBlocks_multiply fromRows_mul_fromCols fromCols_mul_fromRows fromCols_mul_fromBlocks
  fromBlocks_mul_fromRows Matrix.mul_assoc

/-- The rows that span F(j, i). -/
@[simp] def bridge (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) (j i : ℕ) :=
  fromBlocks (A ^ j) R S (B ^ i)

/-- X ⊕ Y. -/
@[simp] def diag (X : Matrix ι μ ℤ) (Y : Matrix κ κ ℤ) := fromBlocks X 0 0 Y

section
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ} {l : ℕ}

theorem maps_first (A : Matrix ι ι ℤ) (B R) (S : Matrix κ ι ℤ) (l : ℕ) :
    Maps (1 : Matrix ι ι ℤ) (fromCols 1 R) (bridge A B R S 0 l) :=
  ⟨fromCols 1 0, by simp⟩

/-- The step from F(j, i + 1) to F(j + 1, i) factors A ⊕ B as (A ⊕ I)(I ⊕ B). -/
theorem maps_forward (h : IsShiftEquivalence A B R S l) (j i : ℕ) :
    Maps (bridge A B R S j (i + 1)) (diag A 1) (bridge A B R S (j + 1) i) :=
  ⟨diag 1 B, by simp [h.BS, pow_succ A, pow_succ' B]⟩

theorem maps_back (h : IsShiftEquivalence A B R S l) (j i : ℕ) :
    Maps (bridge A B R S (j + 1) i) (diag 1 B) (bridge A B R S j (i + 1)) :=
  ⟨diag A 1, by simp [h.AR, pow_succ' A, pow_succ B]⟩

theorem signedStep (RS : R * S = A) (SR : S * R = B) : SignedSteps A B R :=
  .step S (fun _ _ => trivial) (fun _ _ => trivial) RS SR

/-- The canonical steps lead from F(j, i) to B, and their product is the projection on the second block. -/
theorem signedSteps_tail (h : IsShiftEquivalence A B R S l) (F : ∀ j i, RowBasis (bridge A B R S j i)) (i j : ℕ)
    (lag : j + i = l) :
    SignedSteps (restrict (F j i) (F j i) (diag A B)) B (restrict (F j i) (standard κ) (fromRows 0 1)) := by
  induction i generalizing j with
  | zero =>
    obtain rfl : j = l := lag
    have back : Maps (1 : Matrix κ κ ℤ) (fromCols (B * S) B) (bridge A B R S j 0) := ⟨fromCols 0 B, by simp⟩
    exact signedStep (restrict_comp _ (standard κ) _ (maps_one _ _) back (by simp [← h.RS, h.BS]))
      ((restrict_comp (standard κ) _ (standard κ) back (maps_one _ _) (by simp)).trans (restrict_standard B))
  | succ i ih =>
    have forward := maps_forward h j i
    have back := maps_back h j i
    rw [← restrict_comp _ (F (j + 1) i) _ forward (maps_one _ (fromRows 0 1)) (by simp) (DD := fromRows 0 1)]
    exact .trans (signedStep (restrict_comp _ _ _ forward back (by simp)) (restrict_comp _ _ _ back forward (by simp)))
      (ih (j + 1) (by omega))

/-- **Over ℤ, every shift equivalence is a product of steps.** -/
theorem signedSteps (h : IsShiftEquivalence A B R S l) : SignedSteps A B R := by
  let F j i := rowBasis (bridge A B R S j i)
  have into := maps_first A B R S l
  have back := maps_one (bridge A B R S 0 l) (fromRows A 0)
  have first := signedStep
    ((restrict_comp (standard ι) (F 0 l) (standard ι) into back (by simp)).trans (restrict_standard A))
    (restrict_comp _ (standard ι) _ back into (DD := diag A B) (by simp [← h.SR, h.AR]))
  have all := Steps.trans first (signedSteps_tail h F l 0 (zero_add l))
  rwa [restrict_comp (standard ι) _ (standard κ) into (maps_one _ _) (DD := R) (by simp), restrict_standard] at all

end

/-! ## The sum over the canonical steps -/

namespace Cocycle

/-- The sum over the canonical steps from F(j, i) to B. -/
noncomputable def tail (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) : ℕ → ℕ → Γ
  | j, 0 => c.between (rowBasis (bridge A B R S j 0)) (standard κ) (fromRows 0 1) (fromCols (B * S) B)
  | j, i + 1 =>
    c.between (rowBasis (bridge A B R S j (i + 1))) (rowBasis (bridge A B R S (j + 1) i)) (diag A 1) (diag 1 B) +
      tail A B R S (j + 1) i

/-- The sum over all the canonical steps. -/
noncomputable def canonical (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) (l : ℕ) : Γ :=
  c.between (standard ι) (rowBasis (bridge A B R S 0 l)) (fromCols 1 R) (fromRows A 0) + c.tail A B R S 0 l

theorem between_standard (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) :
    c.between (standard ι) (standard κ) R S = c.step R S := by
  rw [between, restrict_standard, restrict_standard]

theorem step_one (A : Matrix ι ι ℤ) : c.step (1 : Matrix ι ι ℤ) A = 0 := by
  simpa using c.triangle (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ) A

theorem canonical_one (A : Matrix ι ι ℤ) : c.canonical A A 1 1 0 = 0 := by
  rw [← c.step_one A, ← between_standard]
  exact (c.between_triangle _ _ _ (maps_first A A 1 1 0) (maps_one _ _) (maps_one _ A) _ _ _
    (by simp [mul_fromCols])).symm

variable {P : Matrix ι μ ℤ} {Q : Matrix μ ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix μ κ ℤ} {S : Matrix κ μ ℤ} {l : ℕ}

/-- The ladder. Putting the step PQ → QP in front gives new lattices F', and P ⊕ I is a rung from each of them to an old
one. Each square has a lattice G in its middle, which cuts it into four triangles.

    F'(j, i + 2)  →  F'(j + 1, i + 1)
         ↓        G        ↓
    F(j, i + 1)   →  F(j + 1, i)
-/
theorem tail_step (h : IsShiftEquivalence (Q * P) B R S l) (i j : ℕ) (hj : j + i = l) :
    c.tail (P * Q) B (P * R) (S * Q) j (i + 1) =
      c.between (rowBasis (bridge (P * Q) B (P * R) (S * Q) j (i + 1))) (rowBasis (bridge (Q * P) B R S j i))
        (diag P 1) (diag Q B) + c.tail (Q * P) B R S j i := by
  have h' := (IsShiftEquivalence.step P Q).trans h
  have hP := pow_intertwine (Matrix.mul_assoc P Q P)
  have hQ := pow_intertwine (Matrix.mul_assoc Q P Q)
  have rung j i : Maps (bridge (P * Q) B (P * R) (S * Q) j (i + 1)) (diag P 1) (bridge (Q * P) B R S j i) :=
    ⟨diag P B, by simp [hP, h.BS, pow_succ' B]⟩
  induction i generalizing j with
  | zero =>
    obtain rfl : j = l := hj
    have back : Maps (1 : Matrix κ κ ℤ) (fromCols (S * Q) B) (bridge (P * Q) B (P * R) (S * Q) j (0 + 1)) :=
      ⟨fromCols 0 1, by simp⟩
    refine (c.between_triangle _ _ _ (maps_forward h' j 0) (maps_one _ _) back (fromRows 0 1) _ _ ?_).symm.trans
      (c.between_triangle _ _ _ (rung j 0) (maps_one _ _) back _ _ _ ?_)
    · rw [add_comm] at h'; simp [← h'.RS, h'.BS]
    · simp [← h.RS, h.BS]
  | succ i ih =>
    let G := fromBlocks ((Q * P) ^ j * Q) R (S * Q) (B ^ (i + 1))
    have oldG : Maps (bridge (Q * P) B R S j (i + 1)) (diag Q 1) G := ⟨1, by simp [G]⟩
    have newG : Maps (bridge (P * Q) B (P * R) (S * Q) (j + 1) (i + 1)) 1 G :=
      ⟨diag P 1, by simp [G, hQ, pow_succ' (P * Q)]⟩
    have Gnew : Maps G (diag 1 B) (bridge (P * Q) B (P * R) (S * Q) j (i + 1 + 1)) :=
      ⟨diag Q 1, by simp [G, hQ, ← h.AR, pow_succ B]⟩
    have Gold : Maps G (diag P 1) (bridge (Q * P) B R S (j + 1) i) :=
      ⟨diag 1 B, by simp [G, h.BS, pow_succ (Q * P), pow_succ' B]⟩
    have back : Maps (bridge (Q * P) B R S (j + 1) i) (diag Q B) (bridge (P * Q) B (P * R) (S * Q) (j + 1) (i + 1)) :=
      ⟨diag Q 1, by simp [hQ, ← h.AR, pow_succ B]⟩
    have left := c.between_triangle (rowBasis _) (rowBasis _) (rowBasis G) (rung j (i + 1)) oldG Gnew
      (diag (P * Q) 1) (diag Q B) (diag P B) (by simp)
    have top := c.between_triangle (rowBasis _) (rowBasis _) (rowBasis G) (maps_forward h' j (i + 1)) newG Gnew
      (diag (P * Q) 1) (diag 1 B) (diag (P * Q) B) (by simp)
    have bottom := c.between_triangle (rowBasis _) (rowBasis G) (rowBasis _) oldG Gold (maps_back h j i)
      (diag (Q * P) 1) (diag P B) (diag Q B) (by simp)
    have right := c.between_triangle (rowBasis _) (rowBasis G) (rowBasis _) newG Gold back
      (diag P 1) (diag (P * Q) B) (diag Q B) (by simp)
    rw [tail, ih (j + 1) (by omega), tail, bottom, right]
    simp only [← add_assoc, ← left, ← top]

/-- Putting a step in front adds its value. -/
theorem canonical_step (h : IsShiftEquivalence (Q * P) B R S l) :
    c.canonical (P * Q) B (P * R) (S * Q) (l + 1) = c.step P Q + c.canonical (Q * P) B R S l := by
  have rung : Maps (bridge (P * Q) B (P * R) (S * Q) 0 (l + 1)) (diag P 1) (bridge (Q * P) B R S 0 l) :=
    ⟨diag P B, by simp [h.BS, pow_succ' B]⟩
  rw [canonical, canonical, c.tail_step h l 0 (zero_add l), ← add_assoc, ← add_assoc, ← between_standard,
    ← c.between_triangle _ _ _ (maps_first ..) rung (maps_one _ (fromRows Q 0)) (fromCols P (P * R)),
    ← c.between_triangle _ _ _ (maps_one _ P) (maps_first ..) (maps_one _ (fromRows Q 0)) (fromCols P (P * R))]
  · simp [mul_fromCols, fromRows_mul]
  · simp [← h.SR, ← h.AR]

variable {A : Matrix ι ι ℤ} {C : Matrix μ μ ℤ} {R : Matrix ι κ ℤ} {S S' : Matrix κ ι ℤ} {R' : Matrix κ μ ℤ} {l' : ℕ}

/-- Lengthening the lag puts steps (I, A) in front, and they have value 0. -/
theorem canonical_delay (h : IsShiftEquivalence A B R S l) (n : ℕ) :
    c.canonical A B R (S * A ^ n) (l + n) = c.canonical A B R S l := by
  induction n with
  | zero => rw [pow_zero, Matrix.mul_one, add_zero]
  | succ n ih =>
    have : IsShiftEquivalence (A * 1) B R (S * A ^ n) (l + n) := by
      simpa [add_comm] using (IsShiftEquivalence.pow A 0 n).trans h
    simpa [step_one, ih, pow_succ, add_assoc] using c.canonical_step this

/-! ## The value on an equivalence -/

open Classical in
/-- The value of the cocycle on an equivalence: the sum over its canonical steps. -/
noncomputable def value (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (R : Matrix ι κ ℤ) : Γ :=
  if h : IsEquivalence A B R then c.canonical A B R h.choose h.choose_spec.choose else 0

/-- The choice of S and of the lag does not matter, since any two choices agree once the lag is lengthened. -/
theorem value_eq (h : IsShiftEquivalence A B R S l) : c.value A B R = c.canonical A B R S l := by
  have any {S' l'} (h' : IsShiftEquivalence A B R S' l') : c.canonical A B R S' l' = c.canonical A B R S l := by
    rw [← c.canonical_delay h' l, ← c.canonical_delay h l', add_comm, ← h.RS, ← Matrix.mul_assoc, h'.SR,
      pow_intertwine h.BS]
  have e : IsEquivalence A B R := ⟨S, l, h⟩
  rw [value, dite_eq_left e, any e.choose_spec.choose_spec]

theorem value_one (A : Matrix ι ι ℤ) : c.value A A 1 = 0 :=
  (c.value_eq (by simpa using IsShiftEquivalence.pow A 0 0)).trans (c.canonical_one A)

theorem value_step_mul (h : IsEquivalence (S * R) C R') :
    c.value (R * S) C (R * R') = c.step R S + c.value (S * R) C R' := by
  obtain ⟨S', l, h⟩ := h
  rw [c.value_eq h, c.value_eq ((IsShiftEquivalence.step R S).trans h), add_comm 1, c.canonical_step h]

/-- **On a single step, the value is that of the cocycle.** -/
theorem value_step (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) : c.value (R * S) (S * R) R = c.step R S := by
  simpa [value_one] using c.value_step_mul (IsEquivalence.pow (S * R) 0)

/-- **The values add under composition.** So the value is the sum over any steps with product R. -/
theorem value_mul (h : SignedSteps A B R) (h' : IsEquivalence B C R') :
    c.value A C (R * R') = c.value A B R + c.value B C R' := by
  induction h generalizing μ with
  | step S _ _ hA hB => subst hA hB; rw [c.value_step_mul h', value_step]
  | trans _ s ih ih' => rw [Matrix.mul_assoc, ih (s.isEquivalence.trans h'), ih' h', ih s.isEquivalence, add_assoc]

end Cocycle
end ShiftConjugacy.Wagoner
