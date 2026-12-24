import ShiftConjugacy.Algorithm.Semidecidable
import ShiftConjugacy.Williams.NumberedSteps
import ShiftConjugacy.Obstruction.Computation
/-!
# Lists of steps

A sequence of steps RS → SR as data that a program can search for, check, and read the residues from. A list of
non-negative steps shows that two shifts are conjugate, and a list of signed steps gives the residues of an isomorphism.
-/
namespace ShiftConjugacy.Algorithm
open Complexity

/-- The two sizes of a step, and the tables of its matrices R and S. -/
abbrev StepData := ℕ × ℕ × List (List ℤ) × List (List ℤ)

/-- A matrix that has been reached, and the product of the steps that led to it. -/
abbrev Position (n : ℕ) := Σ m, IntMat m m × IntMat n m

open Classical in
/-- Takes one step, if it applies. Negative entries are allowed when `signed` is set. -/
noncomputable def advance (signed : Bool) {n : ℕ} (x : StepData) (s : Position n) : Option (Position n) :=
  let R := tableMatrix s.1 x.2.1 x.2.2.1
  let S := tableMatrix x.2.1 s.1 x.2.2.2
  if x.1 = s.1 ∧ R * S = s.2.1 ∧ (∀ i j, signed ∨ 0 ≤ R i j) ∧ ∀ i j, signed ∨ 0 ≤ S i j then
    some ⟨x.2.1, S * R, s.2.2 * R⟩
  else none

/-- Takes the steps of a list, starting from its end. -/
noncomputable def follow (signed : Bool) {n : ℕ} (A : IntMat n n) (steps : List StepData) : Option (Position n) :=
  steps.foldr (fun x s => s.bind fun s => advance signed x s) (some ⟨n, A, 1⟩)

/-- The sum of the residues of the steps modulo `k`. -/
noncomputable def totalResidue (steps : List StepData) (k : ℕ) : ℕ :=
  (steps.map fun x => stepResidue k x.1 x.2.1 x.2.2.1 x.2.2.2).sum

theorem tableMatrix_ofFn {n m : ℕ} (R : IntMat n m) : tableMatrix n m (List.ofFn fun i => List.ofFn (R i)) = R := by
  ext i j; simp [tableMatrix]

theorem exists_table {n m : ℕ} (R : IntMat n m) : ∃ T, tableMatrix n m T = R := ⟨_, tableMatrix_ofFn R⟩

section
variable {signed : Bool} {n m : ℕ} {A : IntMat n n} {B : IntMat m m} {R : IntMat n m} {steps : List StepData}

/-- Every sequence of steps can be written as a list. -/
theorem exists_list (h : Steps (fun x => signed ∨ 0 ≤ x) A B R) : ∃ steps, follow signed A steps = some ⟨m, B, R⟩ := by
  refine Matrix.one_mul R ▸ h.numbered_induction (motive := fun m l B C R => ∀ P : IntMat n m,
    (∃ steps, follow signed A steps = some ⟨m, B, P⟩) → ∃ steps, follow signed A steps = some ⟨l, C, P * R⟩)
    ?_ ?_ 1 ⟨[], rfl⟩
  · rintro m l R S hR hS P ⟨steps, h⟩
    obtain ⟨R, rfl⟩ := exists_table R
    obtain ⟨S, rfl⟩ := exists_table S
    exact ⟨(m, l, R, S) :: steps, (congrArg (Option.bind · _) h).trans (ite_eq_left ⟨rfl, rfl, hR, hS⟩)⟩
  · intro _ _ _ _ _ _ _ _ ih ih' P h
    rw [← Matrix.mul_assoc]
    exact ih' _ (ih P h)

theorem follow_induction {motive : List StepData → ∀ m, IntMat m m → IntMat n m → Prop}
    (h : follow signed A steps = some ⟨m, B, R⟩) (nil : motive [] n A 1)
    (cons : ∀ steps m l R S P,
      (∀ i j, signed ∨ 0 ≤ tableMatrix m l R i j) → (∀ i j, signed ∨ 0 ≤ tableMatrix l m S i j) →
      motive steps m (tableMatrix m l R * tableMatrix l m S) P →
      motive ((m, l, R, S) :: steps) l (tableMatrix l m S * tableMatrix m l R) (P * tableMatrix m l R)) :
    motive steps m B R := by
  induction steps generalizing m with
  | nil => cases h; exact nil
  | cons x steps ih =>
    obtain ⟨m', l, R', S'⟩ := x
    obtain ⟨⟨m, B, P⟩, before, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨size, RS, hR, hS⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    obtain rfl : m' = m := size
    replace RS : tableMatrix m' l R' * tableMatrix l m' S' = B := RS
    exact cons steps m' l R' S' P hR hS (RS ▸ ih before)

/-- **A strong shift equivalence is a list of non-negative steps.** -/
theorem positiveSteps_iff_list (hA : Nonneg A) :
    PositiveSteps A B R ↔ ∃ steps, follow false A steps = some ⟨m, B, R⟩ :=
  ⟨fun h => exists_list (by simpa using h), fun ⟨_, h⟩ =>
    follow_induction (motive := fun _ _ B R => PositiveSteps A B R) h (pow_zero A ▸ .pow hA 0)
      fun _ _ _ _ _ _ hR hS ih => Steps.trans ih (.step _ (by simpa using hR) (by simpa using hS) rfl rfl)⟩

/-- **Every isomorphism is given by a list of signed steps.** -/
theorem exists_signed_list (h : IsEquivalence A B R) : ∃ steps, follow true A steps = some ⟨m, B, R⟩ :=
  exists_list (by simpa using h.signedSteps)

/-- **Its residues are the sums of those of the steps.** -/
theorem residue_of_list (h : follow true A steps = some ⟨m, B, R⟩) :
    IsEquivalence A B R ∧ residue A B R = fun k => (totalResidue steps k : ZMod k) := by
  refine follow_induction
    (motive := fun steps _ B R => IsEquivalence A B R ∧ residue A B R = fun k => (totalResidue steps k : ZMod k)) h
    ⟨pow_zero A ▸ .pow A 0, (residue_one A).trans (funext fun _ => Nat.cast_zero.symm)⟩
    fun steps m l R S P _ _ ⟨e, ih⟩ => ?_
  have step : IsEquivalence _ _ _ := ⟨_, _, .step (tableMatrix m l R) (tableMatrix l m S)⟩
  refine ⟨e.trans step, funext fun k => ?_⟩
  rw [residue_mul e step, ih, Pi.add_apply, residue_eq_stepResidue, ← Nat.cast_add, add_comm]; rfl

end

/-! ## Rules for the tactic `computable` -/

variable {α : Type} {e : α → Tree} {n m k : α → ℕ} {A : ∀ a, IntMat (n a) (n a)} {B : ∀ a, IntMat (m a) (m a)}
  {R : ∀ a, IntMat (n a) (m a)} {S : ∀ a, IntMat (m a) (n a)} {steps : α → List StepData}

@[computable] theorem computable_toInt {M : ∀ a, Mat (n a)} (hn : CTime e n) (hM : CTime e M) :
    CTime e fun a => toInt (M a) :=
  CTime.congr (f := fun a => Matrix.of fun i j => (M a i j : ℤ)) (by computable) fun _ => rfl

@[computable] theorem computable_neg (hn : CTime e n) (hm : CTime e m) (hR : CTime e R) : CTime e fun a => -R a :=
  CTime.congr (f := fun a => 0 - R a) (by computable) fun _ => (zero_sub _).symm

@[computable] theorem computable_pow_apply {i j : ∀ a, Fin (n a)} (hn : CTime e n) (hA : CTime e A) (hk : CTime e k)
    (hi : CTime e i) (hj : CTime e j) : CTime e fun a => (A a ^ k a) (i a) (j a) :=
  have entry (P : ∀ a, IntMat (n a) (n a)) (hP : CTime e P) : CTime e fun a => P a (i a) (j a) := by computable
  entry (fun a => A a ^ k a) (by computable)

@[computable] theorem computable_submatrix {n' m' : α → ℕ} {f : ∀ a, Fin (n' a) → Fin (n a)}
    {g : ∀ a, Fin (m' a) → Fin (m a)} (hn : CTime e n') (hm : CTime e m') (hR : CTime e R) (hf : CTime e f)
    (hg : CTime e g) : CTime e fun a => (R a).submatrix (f a) (g a) := by
  unfold Matrix.submatrix; computable

@[computable] theorem decidable_nonneg (hn : CTime e n) (hm : CTime e m) (hR : CTime e R) :
    CDec e fun a => Nonneg (R a) := by
  unfold Nonneg; computable

@[computable] theorem decidable_isShiftEquivalence (hn : CTime e n) (hm : CTime e m) (hA : CTime e A) (hB : CTime e B)
    (hR : CTime e R) (hS : CTime e S) (hk : CTime e k) :
    CDec e fun a => IsShiftEquivalence (A a) (B a) (R a) (S a) (k a) :=
  CDec.congr
    (p := fun a => A a * R a = R a * B a ∧ B a * S a = S a * A a ∧ R a * S a = A a ^ k a ∧ S a * R a = B a ^ k a)
    (by computable) fun _ => ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

@[computable] theorem computable_tableMatrix {T : α → List (List ℤ)} (hn : CTime e n) (hm : CTime e m)
    (hT : CTime e T) : CTime e fun a => tableMatrix (n a) (m a) (T a) := by
  unfold tableMatrix; computable

@[computable] theorem computable_follow {signed : Bool} (hn : CTime e n) (hA : CTime e A) (hs : CTime e steps) :
    CTime e fun a => follow signed (A a) (steps a) := by
  unfold follow advance; computable

@[computable] theorem computable_totalResidue (hs : CTime e steps) (hk : CTime e k) :
    CTime e fun a => totalResidue (steps a) (k a) := by
  unfold totalResidue; computable [computable_stepResidue]

end ShiftConjugacy.Algorithm
