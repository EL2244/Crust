import DecodingToLWE.Preliminaries.Programs.Wire

/-! # Gaussian elimination modulo 2, as a program

The program treats the columns of `A` in turn. Its state is a pivot row for each column that it has treated, and the matrix `V` of
the column operations that it has made. At the end the pivot rows of `A * V` form the identity matrix. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
open Fintype (card)
variable {B : Prims} [Arith B (ZMod 2)] {n : Type} [Fintype n] [DecidableEq n]

/-- Whether a matrix is invertible, and its inverse. -/
def invert (A : Matrix n n (ZMod 2)) : Bool × Matrix n n (ZMod 2) := (decide (IsUnit A.det), A⁻¹)

namespace Elimination
local notation "Square" => Matrix n n (ZMod 2)

/-- A program finds a 1 in a vector. -/
theorem find_pivot [Nonempty n] (S : Finset n) :
    ∃ f : (n → ZMod 2) → n, Fn B f (S.card * 7 + 1) ∧ ∀ w : n → ZMod 2, (∃ i ∈ S, w i = 1) → w (f w) = 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary n, Fn.const.le (by simp), by simp⟩
  | insert a S new ih =>
    obtain ⟨f, program, finds⟩ := ih
    refine ⟨fun w => if w a = 1 then a else f w, ?_, fun w ⟨i, mem, one⟩ => ?_⟩
    · rw [Finset.card_insert_of_notMem new]; wire [program]; cost
    · dsimp only
      split_ifs with h
      exacts [h, finds w ⟨i, (Finset.mem_insert.1 mem).resolve_left fun e => h (e ▸ one), one⟩]

/-- One step finds a pivot in column `j` of `A * V`, and clears the rest of its row. -/
def step (find : (n → ZMod 2) → n) (j : n) (A : Square) (pivot : n → n) (V : Square) : Law ((n → n) × Square) := do
  let i ← pure (find (A *ᵥ fun l => V l j))
  let v ← pure (A i ᵥ* V - (1 : Square) j)
  pure (fun l => if l = j then i else pivot l, of fun a b => V a b - V a j * v b)

theorem step_prog {find : (n → ZMod 2) → n} (program : Fn B find (card n * 7 + 1)) (j : n) :
    Prog B (fun x : Square × (n → n) × Square => step find j x.1 x.2.1 x.2.2) (12 * (card n + 1) ^ 2) := by
  have row : Fn B (fun p : Square × n => p.1 p.2) (card n * card n + 2) :=
    (Fn.lookupWide (Y := n → ZMod 2) (f := fun p : Square × n => p.1) Fn.id.fst Fn.id.snd).le (by cost)
  unfold step
  apply Prog.le
  · exact Prog.bind (Prog.call program (Fn.id.fst.mulVec (Fn.array fun _ => Fn.id.snd.snd.entry))) <|
      Prog.bind ((Fn.vecMul (Prog.call₂ row Fn.id.fst.fst Fn.id.snd) Fn.id.fst.snd.snd).subVec Fn.const) <|
      Fn.pair (Fn.array fun _ => Fn.iteStatic Fn.id.fst.snd Fn.id.fst.fst.snd.fst.get) <|
      Fn.of (Fn.array fun _ => Fn.array fun _ =>
        Fn.id.fst.fst.snd.snd.entry.sub (Fn.id.fst.fst.snd.snd.entry.mul Fn.id.snd.get))
  · simp only [max_self]; cost

/-- After the columns `S` have been treated, their pivot rows in `A * V` are unit vectors, and so are the other rows of `V`. -/
theorem steps [Nonempty n] (S : Finset n) :
    ∃ g : Square → (n → n) × Square, Fn B g (S.card * (12 * (card n + 1) ^ 2) + (card n + card n ^ 2)) ∧
      ∀ A, IsUnit A.det → ∀ j l, (if j ∈ S then (A * (g A).2) ((g A).1 j) l else (g A).2 j l) = (1 : Square) j l := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => (fun _ => Classical.arbitrary n, 1), Fn.const.le (by simp [sq]), by simp⟩
  | insert j S new ih =>
    obtain ⟨g, earlier, invariant⟩ := ih
    obtain ⟨find, program, finds⟩ := find_pivot (B := B) (n := n) Finset.univ
    have whole := Prog.call (step_prog program j) (Fn.id.pair earlier)
    simp only [step, pure_bind] at whole
    refine ⟨_, whole.le (by rw [Finset.card_insert_of_notMem new]; cost), fun A unit a b => ?_⟩
    replace invariant := invariant A unit
    dsimp only
    generalize (g A).1 = pivot, (g A).2 = V at invariant ⊢
    -- Column `j` of `V` is not zero, so neither is column `j` of `A * V`.
    have found : (A * V) (find (A *ᵥ fun l => V l j)) j = 1 := by
      have diagonal : (A⁻¹ * (A * V) : Square) j j = 1 := by
        rw [nonsing_inv_mul_cancel_left _ _ unit]; simpa [new] using invariant j j
      rw [Matrix.mul_apply] at diagonal
      obtain ⟨i, mem, nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero (diagonal.trans_ne (by decide))
      exact finds (A *ᵥ fun l => V l j) ⟨i, mem, (by decide : ∀ x y : ZMod 2, x * y ≠ 0 → y = 1) _ _ nonzero⟩
    generalize find (A *ᵥ fun l => V l j) = i at found ⊢
    have product (v : n → ZMod 2) (x) : (A * of fun a b => V a b - V a j * v b) x b = (A * V) x b - (A * V) x j * v b := by
      simp only [Matrix.mul_apply, of_apply, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
    rw [product, show A i ᵥ* V = (A * V) i from rfl]
    by_cases e : a = j
    · subst e
      rw [ite_eq_left (Finset.mem_insert_self _ _), ite_eq_left rfl, found, one_mul, Pi.sub_apply, sub_sub_cancel]
    · have entry := invariant a b
      have cleared := (invariant a j).trans (one_apply_ne e)
      by_cases s : a ∈ S <;> simp only [s, ite_true, ite_false] at entry cleared <;> simp [e, s, entry, cleared]

end Elimination

/-- **A matrix is inverted at cubic cost.** The program checks its result, and so learns whether there is an inverse. -/
theorem invert_prog : Fn B (invert (n := n)) (68 * (card n + 1) ^ 3) := by
  rcases isEmpty_or_nonempty n with empty | _
  · exact Fn.congr ((Fn.const (y := invert (n := n) 0)).le (by cost)) fun A => congrArg invert (Matrix.ext empty.elim)
  obtain ⟨g, program, invariant⟩ := Elimination.steps (B := B) (n := n) Finset.univ
  have rows : Fn B (fun p : n → n => (1 : Matrix n n (ZMod 2)).submatrix p id) _ :=
    Fn.gather (f := fun _ => (1 : Matrix n n (ZMod 2))) (g := fun p : n → n => p) Fn.const Fn.id
  have finish : Fn B (fun s : (n → n) × Matrix n n (ZMod 2) => s.2 * (1 : Matrix n n (ZMod 2)).submatrix s.1 id) _ :=
    Fn.id.snd.mulMat (Prog.call rows Fn.id.fst)
  have isOne : Fn B (fun P : Matrix n n (ZMod 2) => decide (P = 1)) _ :=
    Fn.congr (Fn.forall_mem (P := fun (P : Matrix n n (ZMod 2)) (i : n × n) => P i.1 i.2 = (1 : Matrix n n (ZMod 2)) i.1 i.2)
      Finset.univ fun _ => @Fn.eq _ _ _ _ _ _ _ _ _ _ _ (fun _ => propDecidable _) Fn.id.entry Fn.const)
      fun P => decide_eq_decide.2 (by simp [← Matrix.ext_iff])
  have check : Fn B (fun p : Matrix n n (ZMod 2) × Matrix n n (ZMod 2) => if p.2 * p.1 = 1 then (true, p.2) else (false, 0)) _ :=
    Fn.iteWide (Prog.call isOne (Fn.id.snd.mulMat Fn.id.fst)) (Fn.const.pair Fn.id.snd) Fn.const
  refine Fn.congr ((Prog.call₂ check Fn.id (Prog.call finish program)).le (by cost)) fun A => ?_
  dsimp only [invert]
  split_ifs with inverse
  · rw [decide_eq_true (isUnit_det_of_left_inverse inverse), inv_eq_left_inv inverse]
  · have singular : ¬ IsUnit A.det := fun unit => inverse <| by
      rw [Matrix.mul_assoc, mul_eq_one_comm, Matrix.mul_assoc]
      ext j l
      rw [← invariant A unit, ite_eq_left (Finset.mem_univ j), Matrix.mul_apply]
      simp [Matrix.one_apply]
    rw [decide_eq_false singular, nonsing_inv_apply_not_isUnit _ singular]

end DecodingToLWE
