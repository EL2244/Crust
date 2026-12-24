import ShannonKEM.Quantum.Solver.Affine
import ShannonKEM.Quantum.Solver.Moves
import ShannonKEM.Quantum.Solver.Trial
/-!
# From one syndrome to many

A test reads a matrix and many vectors. In the hybrid `T` the vectors in `T` are syndromes and the
others are uniform. There are two ways to put the solver's one vector `s` into a hybrid.

In a *key step*, `s` is the next vector. In a *slot step* the instance has one more error, and one more
column `X i` for each of many vectors `i`, which is set to `s + X i`. If the further error is the column
`X j`, then vector `j` is a syndrome and the others are uniform. So one run tests many guesses.

The solver can also spend some of its spare rows on eliminating a set `P` of columns, with any error
among them. One vector of a slot step is `s` itself, and tests all these guesses at once. This helps in the
last steps, when few vectors are left.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Finset Sum Function
set_option linter.unusedSectionVars false
variable {α β ι Λ P : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι] [DecidableEq ι]
  [Fintype P] [DecidableEq P]

variable (P) in
/-- **The bound for one step.** Feed the test in any affine way with a matrix of at most `columns`
columns and one vector. If the vector becomes the syndrome of a member of a family `Φ`, of at most
`most` vectors of weight `t`, the test moves by a step whose size depends only on `|Φ|`. Errors in `P` count
in the weight, but not in the syndrome. -/
def StepBound (test : (Λ → Bits (α ⊕ β)) → ℝ) (t columns least most : ℕ) (ϑ e : ℕ → ℝ) : Prop :=
  ∀ (J Φ : Type) [Fintype J] [Fintype Φ] [Nonempty Φ] (f : Φ → Sparse ((α ⊕ P) ⊕ J) t)
    (V : (Option J → Bits (α ⊕ β)) → Λ → Bits (α ⊕ β)),
    Fintype.card J ≤ columns → least ≤ Fintype.card Φ ∧ Fintype.card Φ ≤ most → Injective f →
    (∀ l, Affine (V · l)) →
    Moves (ϑ (Fintype.card Φ)) (e (Fintype.card Φ)) ((unif _).ex fun M => test (V M)) (unif Φ)
      fun φ => syndromeRate (fun M => test (V M)) ((f φ).1 ∘ inl ∘ inl ⧺ (f φ).1 ∘ inr)

variable (test : (α ⊕ ι → Bits (α ⊕ β)) → ℝ)

/-- The hybrid `T`, for the secret vectors `e` and the other vectors `w`. -/
def hybridAt (T : Finset ι) (e : ι → Bits (α ⊕ α)) (w : ι → Bits (α ⊕ β)) : ℝ :=
  (unif (α → Bits (α ⊕ β))).ex fun C => test (C ⧺ fun i => if i ∈ T then syn C (e i) else w i)

def hybrid (T : Finset ι) (e : ι → Bits (α ⊕ α)) : ℝ := (unif (ι → Bits (α ⊕ β))).ex (hybridAt test T e)

theorem hybrid_update {T : Finset ι} {j : ι} (hj : j ∉ T) (e : ι → Bits (α ⊕ α)) (f : Bits (α ⊕ α)) :
    hybrid test T (update e j f) = hybrid test T e := by
  refine Law.ex_congr _ fun w => Law.ex_congr _ fun C => congrArg (fun v => test (C ⧺ v)) ?_
  funext i
  by_cases h : i = j <;> simp [h, hj]

variable {test} (mem : ∀ M, 0 ≤ test M ∧ test M ≤ 1) {t columns least most : ℕ} {ϑ b : ℕ → ℝ}

include mem in
theorem hybrid_mem (T : Finset ι) (e : ι → Bits (α ⊕ α)) : 0 ≤ hybrid test T e ∧ hybrid test T e ≤ 1 :=
  ex_mem _ fun _ => ex_mem _ fun _ => mem _

variable [Nonempty (Sparse (α ⊕ α) t)]

include mem in
theorem key_step {n : ℕ} (hn : Fintype.card (Sparse (α ⊕ α) t) = n)
    (bound : StepBound P test t (Fintype.card α) n n ϑ b)
    {T : Finset ι} {j : ι} (hj : j ∉ T) (e : ι → Bits (α ⊕ α)) :
    Moves (ϑ n) (b n) (hybrid test T e) (unif (Sparse (α ⊕ α) t))
      fun f => hybrid test (insert j T) (update e j f.1) := by
  unfold hybrid
  rw [← ex_update j (hybridAt test T e)]
  refine Moves.ex _ (fun _ => (ex_mem _ fun _ => ex_mem _ fun _ => mem _).1) fun w => ?_
  let V (M : Option α → Bits (α ⊕ β)) : α ⊕ ι → Bits (α ⊕ β) := (fun a => M (some a)) ⧺ fun i =>
    if i ∈ T then syn (fun a => M (some a)) (e i) else if i = j then M none else w i
  have null : (unif _).ex (fun M => test (V M)) =
      (unif (Bits (α ⊕ β))).ex fun s => hybridAt test T e (update w j s) := by
    rw [ex_option, Law.ex_comm]
    simp only [hybridAt, update_apply]
    rfl
  have real (f : Bits (α ⊕ α)) :
      syndromeRate (fun M => test (V M)) f = hybridAt test (insert j T) (update e j f) w := by
    refine Law.ex_congr _ fun C => congrArg test ?_
    funext l
    rcases l with a | i
    · rfl
    · by_cases h : i = j <;> simp [V, h, hj]
  let errors (f : Bits (α ⊕ α)) : Bits ((α ⊕ P) ⊕ α) := (f ∘ inl ⧺ 0) ⧺ f ∘ inr
  have back (f) : errors f ∘ inl ∘ inl ⧺ errors f ∘ inr = f := funext fun i => by cases i <;> rfl
  have weight (f : Sparse (α ⊕ α) t) : (ones (errors f.1)).card = t := by
    refine Eq.trans ?_ f.2
    simp only [card_filter, Fintype.sum_sum_type]
    rw [Finset.sum_eq_zero (s := (univ : Finset P)) fun _ _ => ite_eq_right (by simp [errors]), add_zero]
    rfl
  simpa only [null, back, real, hn] using bound α _ (fun f => ⟨_, weight f⟩) V le_rfl ⟨hn.ge, hn.le⟩
    (fun f g h => Subtype.ext (by rw [← back f.1, ← back g.1, Subtype.mk.inj h])) fun
    | inl a => .column (some a)
    | inr i => .ite (i ∈ T) (.syn some (e i)) (.ite (i = j) (.column none) (.const (w i)))

/-! ## Slot steps -/

private theorem twice {ρ : Type} (a b : Bits ρ) : a + (a + b) = b := by
  rw [← add_assoc, ZModModule.add_self, zero_add]

/-- If only the differences of some uniform vectors matter, one of them may as well be zero. -/
theorem ex_update_zero {ρ : Type} [Finite ρ] (j : ι) (g : (ι → Bits ρ) → ℝ)
    (differences : ∀ X c, g (fun i => c + X i) = g X) :
    (unif (ι → Bits ρ)).ex (fun X => g (update X j 0)) = (unif (ι → Bits ρ)).ex g := by
  let shift (X : ι → Bits ρ) (i : ι) := if i = j then X j else X j + X i
  have back X : shift (shift X) = X := funext fun i => by by_cases h : i = j <;> simp [shift, h, twice]
  refine (ex_of_inverse shift shift back back _).trans (Law.ex_congr _ fun X => ?_)
  refine (congrArg g (funext fun i => ?_)).trans (differences X (X j))
  by_cases h : i = j <;> simp [shift, h, ZModModule.add_self]

variable {O : Finset ι} (bare : O)

variable (P) in
/-- Where the further error may be: in the column of one of the vectors `O`, or in `P`. The vector `bare`
has no column. -/
abbrev Guess : Type := {j : O // j ≠ bare} ⊕ P

/-- The vector that is a syndrome if the guess is right. -/
def Guess.vector {bare : O} : Guess P bare → O := Subtype.val ⧺ fun _ => bare

theorem card_guess : Fintype.card (Guess P bare) = O.card - 1 + Fintype.card P := by
  rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_subtype_eq]

/-- The errors of the instance, for a guess and a secret vector. -/
def Guess.errors {bare : O} (g : Guess P bare) (f : Bits (α ⊕ α)) : Bits ((α ⊕ P) ⊕ α ⊕ O) :=
  (f ∘ inl ⧺ g.elim (fun _ => 0) (Pi.single · 1)) ⧺ f ∘ inr ⧺ g.elim (Pi.single ·.1 1) fun _ => 0

theorem Guess.weight {bare : O} (g : Guess P bare) (f : Sparse (α ⊕ α) t) :
    (ones (g.errors f.1)).card = t + 1 := by
  have one {ρ : Type} [Fintype ρ] [DecidableEq ρ] (j : ρ) : (ones (Pi.single j 1)).card = 1 :=
    card_eq_one.2 ⟨j, by ext i; by_cases h : i = j <;> simp [h]⟩
  have zero {ρ : Type} [Fintype ρ] : (ones (0 : Bits ρ)).card = 0 := by simp [ones]
  have both {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (x : Bits ρ) (y : Bits ρ') :
      (ones (x ⧺ y)).card = (ones x).card + (ones y).card := by
    simp only [card_filter, Fintype.sum_sum_type]
    rfl
  have halves := (both (f.1 ∘ inl) (f.1 ∘ inr)).symm
  rw [elim_comp_inl_inr, f.2] at halves
  cases g <;> simp only [errors, both, elim_inl, elim_inr, one, zero] <;> omega

theorem Guess.errors_injective :
    Injective fun p : Guess P bare × Bits (α ⊕ α) => p.1.errors p.2 := by
  rintro ⟨g, f⟩ ⟨g', f'⟩ h
  replace h : ∀ x, g.errors f x = g'.errors f' x := congrFun h
  refine Prod.ext ?_ (funext fun | inl a => h (inl (inl a)) | inr a => h (inr (inl a)))
  rcases g with j | j
  · have := h (inr (inr j.1))
    rcases g' with j' | j'
    · exact congrArg inl (Subtype.ext (by_contra fun ne => by simp [errors, ne] at this))
    · simp [errors] at this
  · have := h (inl (inr j))
    rcases g' with j' | j'
    · simp [errors] at this
    · exact congrArg inr (by_contra fun ne => by simp [errors, ne] at this)

include mem in
theorem slot_step [Nonempty P] (bound : StepBound P test (t + 1) columns least most ϑ b) {T : Finset ι}
    (apart : ∀ j ∈ O, j ∉ T) (narrow : Fintype.card α + O.card ≤ columns) {n : ℕ}
    (hn : Fintype.card (Guess P bare × Sparse (α ⊕ α) t) = n) (few : least ≤ n ∧ n ≤ most)
    (e : ι → Bits (α ⊕ α)) :
    Moves (ϑ n) (b n) (hybrid test T e) (unif (Guess P bare × Sparse (α ⊕ α) t))
      fun p => hybrid test (insert p.1.vector.1 T) (update e p.1.vector.1 p.2.1) := by
  subst hn
  unfold hybrid
  simp only [← ex_overwrite O (hybridAt test _ _)]
  refine Moves.ex _ (fun _ => (ex_mem _ fun _ => ex_mem _ fun _ => mem _).1) fun w => ?_
  -- The test's input, for the matrix `C`, the solver's vector `s` and the columns `X`.
  let input (C : α → Bits (α ⊕ β)) (s) (X : O → Bits (α ⊕ β)) : α ⊕ ι → Bits (α ⊕ β) :=
    C ⧺ fun i => if i ∈ T then syn C (e i) else if h : i ∈ O then s + X ⟨i, h⟩ else w i
  let V (M : Option (α ⊕ O) → Bits (α ⊕ β)) :=
    input (fun a => M (some (inl a))) (M none) (update (fun i => M (some (inr i))) bare 0)
  have move (C s c X) : input C s (fun i => c + X i) = input C (c + s) X := by
    simp only [input, add_left_comm s, add_assoc]
  have null : (unif _).ex (fun M => test (V M)) = (unif (O → Bits (α ⊕ β))).ex fun X =>
      hybridAt test T e fun i => if h : i ∈ O then X ⟨i, h⟩ else w i := by
    unfold hybridAt
    rw [ex_option, ex_append, Law.ex_comm (unif (O → Bits (α ⊕ β)))]
    refine Law.ex_congr _ fun C => ?_
    refine (ex_update_zero bare (fun X => (unif _).ex fun s => test (input C s X)) fun X c => ?_).trans ?_
    · simp only [move]
      exact (ex_of_inverse (c + ·) (c + ·) (twice c) (twice c) fun s => test (input C s X)).symm
    rw [Law.ex_comm]
    refine (Law.ex_congr _ fun s => ?_).trans (Law.ex_const _ _)
    exact (ex_of_inverse (fun (X : O → Bits (α ⊕ β)) i => s + X i) (fun X i => s + X i)
      (by simp [twice]) (by simp [twice]) fun X =>
        test (C ⧺ fun i => if i ∈ T then syn C (e i) else if h : i ∈ O then X ⟨i, h⟩ else w i)).symm
  have real (g : Guess P bare) (f : Bits (α ⊕ α)) :
      syndromeRate (fun M => test (V M)) (g.errors f ∘ inl ∘ inl ⧺ g.errors f ∘ inr) =
      (unif (O → Bits (α ⊕ β))).ex fun X => hybridAt test (insert g.vector.1 T) (update e g.vector.1 f)
        fun i => if h : i ∈ O then X ⟨i, h⟩ else w i := by
    unfold hybridAt
    rw [syndromeRate, ex_append, Law.ex_comm (unif (O → Bits (α ⊕ β)))]
    refine Law.ex_congr _ fun C => ?_
    have total (X : O → Bits (α ⊕ β)) : syn (C ⧺ X) (g.errors f ∘ inl ∘ inl ⧺ g.errors f ∘ inr) =
        syn C f + update X bare 0 g.vector := by
      rw [syn, combine_sum, ← add_assoc]
      refine congrArg (syn C f + ·) ?_
      rcases g with j | j
      · exact (combine_single j.1 X).trans (update_of_ne j.2 _ X).symm
      · exact (combine_zero X).trans (update_self bare _ X).symm
    simp only [total]
    generalize g.vector = j
    refine (ex_update_zero bare (fun X => test (input C (syn C f + X j) X)) fun X c => ?_).trans ?_
    · rw [move, add_left_comm (syn C f), twice]
    -- Each other vector still has a uniform column of its own.
    let shift (X : O → Bits (α ⊕ β)) (i : O) := if i = j then X j else syn C f + X j + X i
    have back X : shift (shift X) = X := funext fun i => by by_cases h : i = j <;> simp [shift, h, twice]
    refine Eq.trans ?_ (ex_of_inverse shift shift back back _).symm
    refine Law.ex_congr _ fun X => congrArg (fun v => test (C ⧺ v)) (funext fun i => ?_)
    by_cases h : i = j.1
    · simp [h, apart j j.2, add_assoc, ZModModule.add_self]
    · have other (hi : i ∈ O) : (⟨i, hi⟩ : O) ≠ j := fun eq => h (congrArg Subtype.val eq)
      simp only [shift, mem_insert, h, false_or, update_of_ne h, other, ite_false]
  have affine : ∀ l, Affine (V · l)
    | inl a => .column (some (inl a))
    | inr i => .ite (i ∈ T) (.syn (fun a => some (inl a)) (e i)) (by
      simp only [update_apply]
      split_ifs
      exacts [(Affine.column _).add (.const _), (Affine.column _).add (.column _), .const _])
  simpa only [null, real] using
    bound (α ⊕ O) (Guess P bare × Sparse (α ⊕ α) t) (fun p => ⟨_, p.1.weight p.2⟩) V
      (by rwa [Fintype.card_sum, Fintype.card_coe]) few
      (fun p q h => (injective_id.prodMap Subtype.val_injective)
        (Guess.errors_injective bare (Subtype.mk.inj h))) affine

end ShannonKEM.KEM.Solver
