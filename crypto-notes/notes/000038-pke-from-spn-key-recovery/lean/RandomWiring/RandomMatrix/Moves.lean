import RandomWiring.RandomMatrix.Cipher

/-!
# The moves for two guesses reach every array

An *array* has a word for each row and each string `z` of `μ` bits. A move for the guess `ζ` changes the words so that,
if the key word were `ζ`, the outputs of the S-box would change by an affine function of `z` in each row. The moves for
two different guesses do not commute. As in Barrington's theorem, their commutators change one word alone, and so a
short path of moves leads from a constant array to a random one. Any quantity that rises along this path, and that the
moves for the right guess preserve, tells which guess is right. This is Step 2 of Lemma 17.3, and the start of Step 3.
Our moves may change several rows at once, and the paper's change one.
-/

noncomputable section
namespace RandomWiring.RandomMatrix
open Complexity Cryptography

variable {F : Type} [Words F] (S : Equiv.Perm F)

/-! ## Moves on one word -/

@[simp] theorem box_move (ζ e x : F) : S (move S ζ e x + ζ) = S (x + ζ) + e := by
  simp [move, LinearBits.add_add_cancel_right]

@[simp] theorem move_zero (ζ x : F) : move S ζ 0 x = x := by simp [move, LinearBits.add_add_cancel_right]

theorem move_move (ζ e e' x : F) : move S ζ e (move S ζ e' x) = move S ζ (e' + e) x := by
  rw [move, box_move, add_assoc, move]

theorem move_involutive (ζ e : F) : Function.Involutive (move S ζ e) := fun x => by
  rw [move_move, LinearBits.add_self, move_zero]

/-- A map that commutes with all moves for one guess is one of them. -/
theorem eq_move_of_commute {φ : F → F} {ζ : F} (commutes : ∀ e, Function.Commute φ (move S ζ e)) :
    ∃ e, φ = move S ζ e := by
  have transitive (x : F) : ∃ e, move S ζ e 0 = x :=
    ⟨S ζ + S (x + ζ), by simp [move, LinearBits.add_add_cancel_left, LinearBits.add_add_cancel_right]⟩
  obtain ⟨e, image⟩ := transitive (φ 0)
  refine ⟨e, funext fun x => ?_⟩
  obtain ⟨e', rfl⟩ := transitive x
  rw [commutes, ← image, move_move, move_move, add_comm]

variable {S}

/-- Two different guesses have only the trivial move in common. -/
theorem eq_zero_of_move_eq (differ : MovesDiffer S) {ζ ζ' e e' : F} (ne : ζ ≠ ζ') (same : move S ζ e = move S ζ' e') :
    e = 0 := by
  have conjugate (ζ ζ' e x : F) : move S ζ' e x = move S ζ e (x + (ζ + ζ')) + (ζ + ζ') := by
    simp only [move, add_assoc, LinearBits.add_add_cancel_left, add_comm ζ' ζ]
  have swapped : move S ζ' e = move S ζ e' := funext fun x => by
    rw [conjugate ζ ζ', same, add_comm ζ, ← conjugate]
  have sum : move S ζ (e + e') = move S ζ' (e + e') := funext fun x => by
    rw [← move_move, same, ← swapped, move_move, add_comm]
  obtain rfl : e = e' := LinearBits.add_eq_zero.1 (by_contra fun nonzero => differ _ _ _ ne nonzero sum)
  exact by_contra fun nonzero => differ _ _ _ ne nonzero same

/-- So only the identity commutes with the moves for both. -/
theorem exists_not_commute (differ : MovesDiffer S) {guess : F2 → F} (ne : guess 0 ≠ guess 1) {φ : Equiv.Perm F}
    (nontrivial : φ ≠ 1) : ∃ side e x, φ (move S (guess side) e x) ≠ move S (guess side) e (φ x) := by
  by_contra! commutes
  obtain ⟨e, first⟩ := eq_move_of_commute S (commutes 0)
  obtain ⟨e', second⟩ := eq_move_of_commute S (commutes 1)
  obtain rfl := eq_zero_of_move_eq differ ne (first.symm.trans second)
  exact nontrivial (Equiv.ext fun x => by simp [first])

/-! ## Moves on arrays -/

variable {R : Type} {μ J J' : ℕ}

/-- The coefficients of one affine function of `μ` bits for each row. The index `none` is that of the constant term. -/
abbrev Coefficient (R : Type) (μ : ℕ) : Type := R × Option (Fin μ)

/-- The value at `z` of the affine function of row `l`. -/
def affine {M : Type} [AddCommGroup M] [Module F2 M] (c : Coefficient R μ → M) (z : Str μ) (l : R) : M :=
  ∑ i : Option (Fin μ), i.elim 1 z • c (l, i)

abbrev WordArray (F R : Type) (μ : ℕ) : Type := Str μ → R → F

variable (S) (guess : F2 → F)

/-- The move for the guess `ζ` by the affine functions `B`. -/
def moveAll (ζ : F) (B : Coefficient R μ → F) (x : WordArray F R μ) : WordArray F R μ :=
  fun z l => move S ζ (affine B z l) (x z l)

theorem moveAll_moveAll (ζ : F) (B B' : Coefficient R μ → F) (x : WordArray F R μ) :
    moveAll S ζ B (moveAll S ζ B' x) = moveAll S ζ (B' + B) x := by
  funext z l
  simp only [moveAll, move_move, affine, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- At most `J` moves for the two guesses lead from one array to another. -/
inductive Reach : ℕ → WordArray F R μ → WordArray F R μ → Prop
  | stay {J x} : Reach J x x
  | step {J x y} (side : F2) (B : Coefficient R μ → F) : Reach J (moveAll S (guess side) B x) y → Reach (J + 1) x y

/-- At most `J` moves apply the permutation `g z l` to each word of any array. -/
def Performs (J : ℕ) (g : Str μ → R → Equiv.Perm F) : Prop := ∀ x, Reach S guess J x fun z l => g z l (x z l)

variable {S guess} {x y w : WordArray F R μ} {g g' : Str μ → R → Equiv.Perm F}

theorem Reach.mono (path : Reach S guess J x y) (le : J ≤ J') : Reach S guess J' x y := by
  induction path generalizing J' with
  | stay => exact .stay
  | step side B _ rest =>
    obtain ⟨J', rfl⟩ : ∃ K, J' = K + 1 := ⟨J' - 1, by omega⟩
    exact .step side B (rest (by omega))

theorem Reach.trans (path : Reach S guess J x y) (more : Reach S guess J' y w) : Reach S guess (J' + J) x w := by
  induction path with
  | stay => exact more.mono (by omega)
  | step side B _ rest => exact .step side B (rest more)

theorem Reach.symm (path : Reach S guess J x y) : Reach S guess J y x := by
  induction path with
  | stay => exact .stay
  | @step J x y side B _ rest =>
    have back : moveAll S (guess side) B (moveAll S (guess side) B x) = x :=
      funext fun z => funext fun l => move_involutive S _ _ _
    exact (rest.trans (.step (J := 0) side B (by rw [back]; exact .stay))).mono (by omega)

theorem Performs.mul (second : Performs S guess J g) (first : Performs S guess J' g') :
    Performs S guess (J + J') fun z l => g z l * g' z l := fun x => (first x).trans (second _)

theorem Performs.inv (performs : Performs S guess J g) : Performs S guess J fun z l => (g z l)⁻¹ := fun x => by
  simpa using (performs fun z l => (g z l)⁻¹ (x z l)).symm

theorem Performs.mono (performs : Performs S guess J g) (le : J ≤ J') (same : ∀ z l, g' z l = g z l) :
    Performs S guess J' g' := fun x => by simpa only [same] using (performs x).mono le

variable [DecidableEq R]

/-- One move acts on the words of one row at which an affine condition holds. -/
theorem performs_move (side : F2) (e : F) (l₀ : R) (c : Option (Fin μ) → F2) :
    Performs S guess 1 fun z l => if l = l₀ ∧ ∑ i : Option (Fin μ), i.elim 1 z * c i = 1
      then (move_involutive S (guess side) e).toPerm else 1 := fun x => by
  refine .step side (fun t => if t.1 = l₀ then c t.2 • e else 0) ?_
  convert Reach.stay using 1
  funext z l
  by_cases row : l = l₀
  · simp only [moveAll, affine, row, ite_true, true_and, smul_smul, ← Finset.sum_smul]
    rcases F2.eq_zero_or_one (∑ i : Option (Fin μ), i.elim 1 z * c i) with value | value <;> rw [value] <;> simp
  · simp [moveAll, affine, row]

/-- **Barrington's commutators.** For any set of bits, some nontrivial permutation can be applied to exactly the words
of one row at which these bits have given values. -/
theorem exists_performs (differ : MovesDiffer S) (ne : guess 0 ≠ guess 1) (fixed : Finset (Fin μ)) :
    ∃ φ : Equiv.Perm F, φ ≠ 1 ∧ ∀ (z₀ : Str μ) (l₀ : R),
      Performs S guess (4 ^ fixed.card) fun z l => if l = l₀ ∧ ∀ i ∈ fixed, z i = z₀ i then φ else 1 := by
  induction fixed using Finset.induction_on with
  | empty =>
    refine ⟨(move_involutive S (guess 0) 1).toPerm, fun trivial => ?_, fun z₀ l₀ =>
      (performs_move 0 1 l₀ (Pi.single none 1)).mono le_rfl fun z l => by simp⟩
    have fixes : move S (guess 0) 1 0 = 0 := congrArg (· 0) trivial
    simpa [fixes] using box_move S (guess 0) 1 0
  | insert i fixed new ih =>
    obtain ⟨φ, nontrivial, performs⟩ := ih
    obtain ⟨side, e, ω, differs⟩ := exists_not_commute differ ne nontrivial
    let t := (move_involutive S (guess side) e).toPerm
    refine ⟨(t * φ)⁻¹ * (φ * t), fun trivial => differs (congrArg (· ω) (inv_mul_eq_one.1 trivial)).symm,
      fun z₀ l₀ => ?_⟩
    have onBit : Performs S guess 1 fun z l => if l = l₀ ∧ z i = z₀ i then t else 1 := by
      refine (performs_move side e l₀ fun o => o.elim (z₀ i + 1) fun j => if j = i then 1 else 0).mono le_rfl
        fun z l => ?_
      have literal : ∀ b c : F2, c + 1 + b = 1 ↔ b = c := by decide
      simp [Fintype.sum_option, literal, t]
    refine ((onBit.mul (performs z₀ l₀)).inv.mul ((performs z₀ l₀).mul onBit)).mono ?_ fun z l => ?_
    · have := Nat.pow_pos (n := fixed.card) (show 0 < 4 by omega)
      rw [Finset.card_insert_of_notMem new]
      omega
    · simp only [Finset.forall_mem_insert]
      split_ifs <;> first | tauto | simp

/-- For two suitable words, every array of these words is reached from a constant one. -/
theorem exists_reach [Fintype R] (differ : MovesDiffer S) (ne : guess 0 ≠ guess 1) :
    ∃ word : F2 → F, word 0 ≠ word 1 ∧ ∀ β : Str μ → R → F2,
      Reach S guess (Fintype.card (Str μ × R) * 4 ^ μ) (fun _ _ => word 0) fun z l => word (β z l) := by
  obtain ⟨φ, nontrivial, performs⟩ := exists_performs (R := R) differ ne (Finset.univ : Finset (Fin μ))
  obtain ⟨ω, moved⟩ : ∃ ω, φ ω ≠ ω := not_forall.1 fun fixes => nontrivial (Equiv.ext fixes)
  have cells (U : Finset (Str μ × R)) :
      Reach S guess (U.card * 4 ^ μ) (fun _ _ => ω) fun z l => if (z, l) ∈ U then φ ω else ω := by
    induction U using Finset.induction_on with
    | empty => simpa using Reach.stay
    | insert cell U new ih =>
      have one : Performs S guess (4 ^ μ) fun z l => if (z, l) = cell then φ else 1 :=
        (performs cell.1 cell.2).mono (by simp) fun z l => by simp [Prod.ext_iff, funext_iff, and_comm]
      convert ih.trans (one _) using 1
      · rw [Finset.card_insert_of_notMem new]
        ring
      · funext z l
        by_cases here : (z, l) = cell <;> simp [here, new]
  refine ⟨fun b => if b = 1 then φ ω else ω, by simpa using moved.symm, fun β => ?_⟩
  simpa using (cells (Finset.univ.filter fun cell => β cell.1 cell.2 = 1)).mono
    (Nat.mul_le_mul_right (4 ^ μ) (Finset.card_le_univ _))

/-! ## Telling the guesses apart -/

/-- A *probe* is an array and a bit. We run a test on the array, and add the bit to its answer. If the test accepts each
array `x` with probability `q x`, then this is the probability that the result is `side`. -/
def score {A : Type} (q : A → ℝ) (side : F2) (probe : A × F2) : ℝ := if probe.2 = side then 1 - q probe.1 else q probe.1

/-- Probe before and after each move of a path. If the moves for one guess preserve `q`, then the whole rise of `q`
along the path counts in favour of that guess. -/
theorem Reach.exists_probes (path : Reach S guess J x y) :
    ∃ probe : Fin J → F2 → WordArray F R μ × F2, ∀ q side, (∀ B w, q (moveAll S (guess side) B w) = q w) →
      ∑ i, (score q side (probe i 0) + score q side (probe i 1)) = J + (q y - q x) := by
  induction path with
  | @stay J x =>
    refine ⟨fun _ b => (x, b), fun q side _ => ?_⟩
    rcases F2.eq_zero_or_one side with rfl | rfl <;> simp [score]
  | @step J x y mover B _ rest =>
    obtain ⟨probe, total⟩ := rest
    refine ⟨Fin.cons (fun b => if b = 0 then (x, mover + 1) else (moveAll S (guess mover) B x, mover)) probe,
      fun q side preserved => ?_⟩
    simp only [Fin.sum_univ_succ (n := J), Fin.cons_zero, Fin.cons_succ, total q side preserved]
    by_cases right : mover = side
    · simp [score, right, preserved]
      ring
    · simp [score, right, F2.add_one_eq_of_ne (Ne.symm right)]
      ring

/-- A random probe favours the right guess, for every test that rejects a constant array and often accepts a random
one. -/
theorem exists_probe [Fintype R] (differ : MovesDiffer S) (ne : guess 0 ≠ guess 1) (pos : 0 < J)
    (long : Fintype.card (Str μ × R) * 4 ^ μ ≤ J) :
    ∃ (word : F2 → F) (probe : Law (WordArray F R μ × F2)), word 0 ≠ word 1 ∧ ∀ q side,
      (∀ B w, q (moveAll S (guess side) B w) = q w) → (q fun _ _ => word 0) = 0 →
      (1 / 4 ≤ (unif (Str μ → R → F2)).ex fun β => q fun z l => word (β z l)) →
      1 / 2 + 1 / (8 * J : ℝ) ≤ probe.ex (score q side) := by
  obtain ⟨word, distinct, reach⟩ := exists_reach (R := R) (μ := μ) differ ne
  choose probe total using fun β => ((reach β).mono long).exists_probes
  have : Nonempty (Fin J) := ⟨⟨0, pos⟩⟩
  refine ⟨word, (unif _).bind fun β => (unif _).bind fun i => law (probe β i), distinct,
    fun q side preserved constant random => ?_⟩
  simp only [Law.ex_bind, ex_law, ex_unif_F2, Law.ex_div_const]
  simp only [ex_unif (Fin J), total _ q side preserved, constant, sub_zero, Law.ex_div_const, Fintype.card_fin]
  rw [Law.ex_add, Law.ex_const]
  calc 1 / 2 + 1 / (8 * J : ℝ) = (J + 1 / 4) / J / 2 := by field_simp; ring
    _ ≤ _ := by gcongr

end RandomWiring.RandomMatrix
