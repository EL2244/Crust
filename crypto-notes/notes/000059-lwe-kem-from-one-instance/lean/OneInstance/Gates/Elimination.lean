import OneInstance.Cost.BlackBox
import OneInstance.Gates.Gauss
import OneInstance.Gates.Matrices
import OneInstance.Solver.Solver
import Shared.Complexity.Circuit.Bool

/-!
# The gates of a Gaussian elimination

Almost all of them go into updating the entries, at one multiplication and one addition for each entry and each column that
is cleared. The paper skips the columns that are finished and has a smaller multiplier. The overhead `G` leaves room to do
without either saving.
-/

noncomputable section
namespace OneInstance
open Complexity Cryptography Cryptography.Noise Matrix Gauss
open Fintype (card)

variable {n l κ : Type} [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l] [Fintype κ]

/-- The gates that clear one column: they choose a pivot among `n` rows, divide once, and update the entries. -/
def clearGates (n rows columns : ℕ) : ℕ := n * (26 + 39 * columns) + 2 ^ 19 + (rows + 2) * columns * 1859

omit [DecidableEq n] [DecidableEq l] in
theorem hasCirc_pivot (j : n) (rest : List n) :
    HasCirc (fun M : Matrix (n ⊕ l) (n ⊕ κ) Zq => M (.inl (pivot M j rest))) (rest.length * (26 + 39 * card (n ⊕ κ))) := by
  have row (i : n) : IsProj fun M : Matrix (n ⊕ l) (n ⊕ κ) Zq => M (.inl i) := .pi (isProj_entry .id _)
  induction rest with
  | nil => exact (row j).hasCirc
  | cons i rest later =>
    have isZero : HasCirc (fun M : Matrix (n ⊕ l) (n ⊕ κ) Zq => decide (M (.inl i) (.inl j) = 0)) (0 + 0 + 2 * len Zq) :=
      .decideEq (isProj_entry .id _ _).hasCirc (IsProj.const 0).hasCirc
    refine ((isZero.ifThenElse later ((row i).hasCirc (s := 0))).congr fun M => ?_).mono (le_of_eq ?_)
    · split <;> simp_all [pivot]
    · rw [len_fun, len_Zq, List.length_cons]; ring

/-- The one division of a step looks up an inverse in a table. -/
theorem hasCirc_one_sub_div : HasCirc (fun p : Zq × Zq => (1 - p.1) / p.2) (2 ^ 19) := by
  have product := hasCirc_add_mul (α := Zq × Zq) (.const 0) IsProj.id.fst IsProj.id.snd
  have above := hasCirc_add_mul (α := Zq × Zq) (.const 1) (.const (-1)) IsProj.id.fst
  have below := (HasCirc.table fun x : Zq => x⁻¹).comp_proj (IsProj.id.snd (β := Zq))
  refine ((product.comp (above.prodMk below)).congr fun p => by dsimp only; ring).mono ?_
  rw [len_Zq, ZMod.card]
  norm_num

omit [DecidableEq n] [DecidableEq l] in
theorem hasCirc_normalRow (j : n) :
    HasCirc (fun p : Matrix (n ⊕ l) (n ⊕ κ) Zq × (n ⊕ κ → Zq) => normalRow p.1 j p.2) (2 ^ 19 + card (n ⊕ κ) * 1859) := by
  have factor := hasCirc_one_sub_div.comp_proj
    (f := fun p : Matrix (n ⊕ l) (n ⊕ κ) Zq × (n ⊕ κ → Zq) => (p.1 (.inl j) (.inl j), p.2 (.inl j)))
    ((isProj_entry IsProj.id.fst _ _).prodMk (by fun_prop))
  have row : HasCirc (fun (p : (Matrix (n ⊕ l) (n ⊕ κ) Zq × (n ⊕ κ → Zq)) × Zq) k => p.1.1 (.inl j) k + p.2 * p.1.2 k)
      (card (n ⊕ κ) * 1859) :=
    .pi_const fun k => hasCirc_add_mul (isProj_entry IsProj.id.fst.fst _ _) IsProj.id.snd (by fun_prop)
  exact (factor.share row).congr fun _ => rfl

theorem hasCirc_clearWith (j : n) : HasCirc (fun p : Matrix (n ⊕ l) (n ⊕ κ) Zq × (n ⊕ κ → Zq) => clearWith p.1 j p.2)
    (card (n ⊕ κ) * 1859 + card (n ⊕ l) * (card (n ⊕ κ) * 1859)) := by
  have negated : HasCirc (fun (p : Matrix (n ⊕ l) (n ⊕ κ) Zq × (n ⊕ κ → Zq)) k => -p.2 k) (card (n ⊕ κ) * 1859) :=
    .pi_const fun k => hasCirc_neg (by fun_prop)
  have updated : HasCirc (fun p : (Matrix (n ⊕ l) (n ⊕ κ) Zq × (n ⊕ κ → Zq)) × (n ⊕ κ → Zq) =>
      of fun r k => if r = Sum.inl j then p.1.2 k else p.1.1 r k + p.1.1 r (.inl j) * p.2 k)
      (card (n ⊕ l) * (card (n ⊕ κ) * 1859)) := hasCirc_matrix fun r k => by
    by_cases row : r = .inl j <;> simp only [of_apply, row, ↓reduceIte]
    · exact IsProj.hasCirc (by fun_prop)
    · exact hasCirc_add_mul (isProj_entry IsProj.id.fst.fst _ _) (isProj_entry IsProj.id.fst.fst _ _) (by fun_prop)
  exact (negated.share updated).congr fun p => by simp only [clearWith, mul_neg, sub_eq_add_neg]

theorem hasCirc_eliminate (todo : List n) (short : todo.length ≤ card n) :
    HasCirc (eliminate todo : Matrix (n ⊕ l) (n ⊕ κ) Zq → _)
      (todo.length * clearGates (card n) (card (n ⊕ l)) (card (n ⊕ κ))) := by
  induction todo with
  | nil => exact IsProj.id.hasCirc
  | cons j rest later =>
    have short : rest.length ≤ card n := Nat.le_of_succ_le short
    have choose := (hasCirc_pivot (l := l) (κ := κ) j rest).mono (Nat.mul_le_mul_right _ short)
    have step := (choose.share (hasCirc_normalRow j)).share (hasCirc_clearWith j)
    exact (((later short).comp step).congr fun M => rfl).mono (le_of_eq (by rw [List.length_cons, clearGates]; ring))

/-- The gates that eliminate in a system with `2n` columns, check that the square was invertible, and reject if not. -/
def eliminationGates (n rows : ℕ) : ℕ := n * clearGates n rows (n + (n + 1)) + 26 * n ^ 2 + 1

theorem blackBox_eliminated :
    BlackBox (eliminated : SystemTest Zq (n ⊕ l) n → _) 1 (eliminationGates (card n) (card (n ⊕ l))) := by
  -- The right-hand side goes through the elimination as one more column.
  let join (x : System Zq (n ⊕ l) (n ⊕ n)) : Matrix (n ⊕ l) (n ⊕ n ⊕ Unit) Zq :=
    fromCols x.1.toCols₁ (fromCols x.1.toCols₂ (replicateCol Unit x.2))
  let split (M : Matrix (n ⊕ l) (n ⊕ n ⊕ Unit) Zq) : System Zq (n ⊕ l) n :=
    (M.submatrix id fun k => .inr (.inl k), fun r => M r (.inr (.inr ())))
  have joined : IsProj join := isProj_matrix <| by
    have input : IsProj fun x : System Zq (n ⊕ l) (n ⊕ n) => x := .id
    rintro r (k | k | _)
    exacts [isProj_entry input.fst r (.inl k), isProj_entry input.fst r (.inr k), (IsProj.apply r).comp input.snd]
  have query : HasCirc split 0 := ((IsProj.id.submatrix _ _).prodMk (.pi fun r => isProj_entry .id r _)).hasCirc
  have check : HasCirc (fun M : Matrix (n ⊕ l) (n ⊕ n ⊕ Unit) Zq => decide (M.toBlocks₁₁ = 1)) _ :=
    ((IsProj.id.submatrix _ _).hasCirc (s := 0)).decideEq ((IsProj.const 1).hasCirc (s := 0))
  have reduce : HasCirc (fun x => reduced (join x)) _ := (hasCirc_eliminate Finset.univ.toList (by simp)).comp_proj joined
  have accept : HasCirc (fun p : Bool × Bool => p.1 && p.2) 1 :=
    .boolOp and (s := 0) (t := 0) IsProj.id.fst.hasCirc IsProj.id.snd.hasCirc
  refine ((BlackBox.run ((query.prodMk check).comp reduce) (.output (r := 0) accept)).congr fun D (M, y) => ?_).mono le_rfl
    (le_of_eq ?_)
  · by_cases unit : IsUnit (join (M, y)).toBlocks₁₁
    · refine (ite_eq_left unit).trans ?_
      simp only [reduced_eq_one_iff.2 unit, decide_true, Bool.and_true]
      rw [Law.bind_pure, reduced_eq unit]
      rfl
    · refine (ite_eq_right unit).trans ?_
      simp only [mt reduced_eq_one_iff.1 unit, decide_false, Bool.and_false, Law.bind_const]
  · simp only [eliminationGates, len_matrix, len_Zq, Finset.length_toList, Finset.card_univ, Fintype.card_sum,
      Fintype.card_unit]
    ring

end OneInstance
