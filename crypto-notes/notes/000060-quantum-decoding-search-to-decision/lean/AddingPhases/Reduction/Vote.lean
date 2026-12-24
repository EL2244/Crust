import AddingPhases.Circuits.Hadamard
import AddingPhases.Circuits.Trees
import AddingPhases.Reduction.Decoders

/-!
# The circuit `U`

It guesses a parity, mixes the equations, runs the distinguisher and takes a vote, all in superposition. The mean of the vote is
the gap.
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography Matrix Function

variable {N : Type} {kind : N → OracleKind} {n r c s d h : ℕ} [NeZero c]

/-- The vote, as a bit whose sign is +1 if the distinguisher accepts the guess 0 or rejects the guess 1. -/
def vote (D : Test n r) (I : Instance n (r + c)) (x : Str n) : Law F2 :=
  (unif (F2 × Matrix (Fin r) (Fin c) F2)).bind fun (b, M) => (D (mix I x b M)).map fun answer => b + answer + 1

/-- The mean of the vote is the gap. -/
theorem mean_vote (D : Test n r) (I : Instance n (r + c)) (x : Str n) : (vote D I x).ex bitSign = gap D I x := by
  have guess (J : Instance n r) (b : F2) : ((D J).ex fun a => bitSign (b + a + 1)) = bitSign b * (2 * accepts D J - 1) := by
    simp only [bitSign_add, Law.ex_mul_const, Law.ex_const_mul]
    rw [Law.ex_bitSign (D J) fun a => a]
    simp [accepts, Law.mass]; ring
  simp only [vote, Law.ex_bind, Law.ex_map, guess, ex_unif_pair, ex_unif_F2, Law.ex_const_mul, Law.ex_sub, gap]
  simp; ring

/-! ## Mixing the equations, one column at a time -/

/-- One column of the guess, added to one column of the spare checks. -/
theorem computes_addGuess : Computes kind (fun p : Str c × F2 => update p.1 0 (p.1 0 + p.2)) 2 1 := by
  let parts := Equiv.funSplitAt (0 : Fin c) F2
  have split : Computes kind (fun p : Str c × F2 => ((p.1 0, p.2), fun k : {k : Fin c // k ≠ 0} => p.1 k)) 0 0 :=
    .wire _ (fun q => (parts.symm (q.1.1, q.2), q.1.2)) fun q =>
      congrArg (fun v => ((v.1, q.1.2), v.2)) (parts.apply_symm_apply (q.1.1, q.2))
  have join : Computes kind parts.symm 0 0 :=
    .wire _ parts parts.symm_apply_apply (.pi fun k => by simp only [parts, Equiv.funSplitAt_symm_apply]; split_ifs <;> selects)
  refine ((split.andThen ((Computes.gate fun p : F2 × F2 => p.1 + p.2).prod .id)).andThen join).congr fun p => funext fun k => ?_
  by_cases h : k = 0 <;> simp [h, parts]

/-- One entry of the distinguisher's input is a bit of the instance plus `c` products. -/
theorem computes_entry : Computes kind (fun p : Str c × F2 × Str c => p.2.1 + p.2.2 ⬝ᵥ p.1) (4 * c + 2) (c + 2) := by
  have zip : Computes kind (fun p : Str c × F2 × Str c => (p.2.1, fun k => (p.2.2 k, p.1 k))) 0 0 :=
    .wire _ fun q => (fun k => (q.2 k).2, q.1, fun k => (q.2 k).1)
  have products := ((Computes.gate (kind := kind) fun p : F2 × F2 => p.1 * p.2).pi (Fin c)).andThen
    (.sum (k := c) (by simpa using c.lt_two_pow_self.le))
  exact ((zip.andThen (Computes.id.prod products)).andThen (.gate fun p : F2 × F2 => p.1 + p.2)).mono
    (by rw [Fintype.card_fin]; omega) (by omega)

/-- One column of the distinguisher's input, from `M` and that column of the checks, of the spare checks and of the guess. -/
theorem computes_column [NeZero r] (height : r ≤ 2 ^ h) :
    Computes kind (fun p : Matrix (Fin r) (Fin c) F2 × Str r × Str c × F2 =>
      p.2.1 + p.1 *ᵥ update p.2.2.1 0 (p.2.2.1 0 + p.2.2.2)) (r * (6 * c + 2) + 2) (h + c + 3) := by
  have zip : Computes kind (fun p : Matrix (Fin r) (Fin c) F2 × Str r × Str c × F2 => (p.2.2, fun i => (p.2.1 i, p.1 i))) 0 0 :=
    .wire _ fun q => (of fun i => (q.2 i).2, fun i => (q.2 i).1, q.1)
  have entries := (computes_entry (kind := kind) (c := c)).each (J := Fin r) (k := h) (by simpa using height)
  exact ((zip.andThen (computes_addGuess.prod .id)).andThen entries).mono (le_of_eq (by simp; ring)) (by omega)

/-- The `n + 1` columns of `(A | s)`. -/
def column (I : Instance n r) : Option (Fin n) → Str r
  | some j => fun i => I.1 i j
  | none => fun i => I.2 i

/-- The whole input `I(x, b, M)`: cut the instance and the guess into columns, fan `M` out to them, and join the results. -/
theorem computes_mix [NeZero r] (rows : r ≤ 2 ^ h) (columns : n + 1 ≤ 2 ^ h) :
    Computes kind (fun p : (Instance n (r + c) × Str n) × F2 × Matrix (Fin r) (Fin c) F2 => mix p.1.1 p.1.2 p.2.1 p.2.2)
      ((n + 1) * (8 * r * c + 2 * r + 2)) (2 * h + c + 3) := by
  have split : Computes kind (fun p : (Instance n (r + c) × Str n) × F2 × Matrix (Fin r) (Fin c) F2 =>
      (p.2.2, fun j => (column (firstChecks p.1.1) j, column (spareChecks p.1.1) j, j.elim p.2.1 p.1.2))) 0 0 :=
    .wire _ (fun q => (((of fun i j => Fin.append (q.2 (some j)).1 (q.2 (some j)).2.1 i, Fin.append (q.2 none).1 (q.2 none).2.1),
        fun j => (q.2 (some j)).2.2), (q.2 none).2.2, q.1))
      (fun q => Prod.ext rfl (funext fun j => by cases j <;> simp [column, firstChecks, spareChecks]))
      (.prod (by selects) (.pi fun j => by
        cases j <;> dsimp only [column, firstChecks, spareChecks, Option.elim, submatrix_apply, Function.comp_apply] <;> selects))
  have join : Computes kind (fun v : Option (Fin n) → Str r => ((of fun i j => v (some j) i, v none) : Instance n r)) 0 0 :=
    .wire _ column
  have all := (computes_column (kind := kind) (c := c) rows).each (J := Option (Fin n)) (k := h) (by simpa using columns)
  refine (((split.andThen all).andThen join).congr fun ((I, x), b, M) => ?_).mono (le_of_eq (by simp; ring)) (by omega)
  refine Prod.ext (Matrix.ext fun i j => congrArg (I.1 (.castAdd c i) j + M i ⬝ᵥ ·) (funext fun k => ?_)) rfl
  by_cases h : k = 0 <;> simp [h, addGuess, column]

/-! ## The vote -/

/-- The permutation is only a matter of wiring. -/
theorem Samples.permuted {D : Tables kind → Test n r} (hD : Samples kind D s d) (π : Equiv.Perm (Fin n)) :
    Samples kind (fun o => permuted (D o) π) s d :=
  (hD.comp (.wire (fun I : Instance n r => (of fun i j => I.1 i (π j), I.2)) (fun I => (I.1.submatrix id π.symm, I.2))
    fun I => by ext <;> simp)).mono (by omega) (by omega)

/-- **The vote costs little more than the distinguisher:** about `10 c` for each bit of its input, and two fan-outs in depth. -/
theorem Samples.vote [NeZero r] {D : Tables kind → Test n r} (hD : Samples kind D s d) (rows : r ≤ 2 ^ h)
    (columns : n + 1 ≤ 2 ^ h) :
    Samples kind (fun o (p : Instance n (r + c) × Str n) => vote (D o) p.1 p.2) (s + (10 * c + 10) * (r * (n + 1)))
      (d + 2 * h + c + 7) := by
  have choices := (Samples.uniform (kind := kind) (X := Instance n (r + c) × Str n) (F2 × Matrix (Fin r) (Fin c) F2)).map
    (Computes.id.prod (Computes.duplicate.prod .id))
  have keepGuess : Computes kind
      (fun p : (Instance n (r + c) × Str n) × (F2 × F2) × Matrix (Fin r) (Fin c) F2 => (p.2.1.1, p.1, p.2.1.2, p.2.2)) 0 0 :=
    .wire _ fun q => (q.2.1, (q.1, q.2.2.1), q.2.2.2)
  have answer := Samples.prod (Computes.id (X := F2)) (hD.comp (computes_mix (c := c) rows columns))
  refine (((choices.map keepGuess).bind answer).map (.gate fun p : F2 × F2 => p.1 + p.2 + 1)).mono ?_ (by omega)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne r)
  simp only [len_prod, len_F2, len_matrix, Fintype.card_fin]
  ring_nf; omega

end AddingPhases
