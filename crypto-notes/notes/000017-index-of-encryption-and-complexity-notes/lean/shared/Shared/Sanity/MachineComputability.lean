import Shared.Complexity.Computability
import Shared.Complexity.Computability.NovikovBoone
import Shared.Complexity.Computability.PartrecTypes
import Shared.Complexity.PolyTime

/-!
# Computability under a promise, and the word problem

This file tests `ComputablePredOn`, `ComputableFrom`, the numbering of matrices and `wordProblem`. The halting problem is
undecidable, nothing is asked outside a promise, and the word problems of small presentations have their known answers.
-/

noncomputable section

namespace Complexity.Sanity.MachineComputability

/-! ## Computability -/

/-- Some set of numbers is enumerable and not decidable, although numbers are written in unary. -/
theorem halting_unary : ∃ A : Set ℕ, IsEnumerable A ∧ ¬IsDecidable A := by
  let p (n : ℕ) : Prop := (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom
  refine ⟨{n | p n}, rePred_iff_isEnumerable.1 ?_, fun h => ComputablePred.halting_problem 0 ?_⟩
  · exact (Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (.const 0)).dom_re
  · obtain ⟨_, h⟩ := computablePred_iff_isDecidable.2 h
    exact ComputablePred.of_eq ⟨inferInstance, h.comp Computable.encode⟩ fun c => by simp [p]

/-- The halting problem is undecidable when nothing is promised. -/
theorem not_computablePredOn_halting (n : ℕ) :
    ¬ComputablePredOn Set.univ fun c : Nat.Partrec.Code => (c.eval n).Dom :=
  fun h => ComputablePred.halting_problem n (computablePredOn_univ.1 h)

/-- Membership in any set is decidable under the promise that the input is a member. -/
theorem computablePredOn_self {α : Type} [Primcodable α] (S : Set α) : ComputablePredOn S (· ∈ S) :=
  ⟨fun _ => .some true, (Computable.const true).partrec, fun a => by simp [a.2]⟩

/-- If `y` is computable from `x`, then `x` determines `y`. Where it does not, `ComputableFrom` fails for that reason alone. -/
theorem eq_of_computableFrom {ι α β : Type} [Primcodable α] [Primcodable β] {x : ι → α} {y : ι → β}
    (h : ComputableFrom x y) {i j : ι} (e : x i = x j) : y i = y j :=
  let ⟨_, _, h⟩ := h
  Part.mem_unique (h i) (e ▸ h j)

/-- From the number of a square matrix one can compute its size and the list of its rows, and conversely. -/
theorem matrix_numbering :
    (Computable fun A : Σ n, Matrix (Fin n) (Fin n) ℤ => (A.1, List.ofFn fun i => List.ofFn fun j => A.2 i j)) ∧
    ComputableFrom (fun A : Σ n, Matrix (Fin n) (Fin n) ℤ => List.ofFn fun i => List.ofFn fun j => A.2 i j) id := by
  have rows : Computable fun A : Σ n, Matrix (Fin n) (Fin n) ℤ => List.ofFn fun i => List.ofFn fun j => A.2 i j :=
    TuringComputable.computable (by computable)
  refine ⟨((Computable.list_length.comp rows).of_eq (by simp)).pair rows, rows.computableFrom_of_injective ?_ id⟩
  rintro ⟨m, A⟩ ⟨n, B⟩ h
  obtain rfl : m = n := by simpa using congrArg List.length h
  exact congrArg _ (Matrix.ext (by simpa [funext_iff] using h))

/-! ## The word problem -/

/-- Without relators, the trivial words are those that reduce freely to the empty word. -/
theorem mem_wordProblem_nil {α : Type} [DecidableEq α] {w : List (α × Bool)} :
    w ∈ wordProblem [] ↔ FreeGroup.reduce w = [] := by
  rw [mem_wordProblem_iff]
  constructor
  · intro h
    have := h (FreeGroup α) FreeGroup.of (by simp)
    rw [FreeGroup.evalWord_of] at this
    simpa using congrArg FreeGroup.toWord this
  · intro h G _ f _
    rw [← FreeGroup.lift_mk_eq_evalWord, ← FreeGroup.reduce.self, h]
    rfl

/-- In the group with the relator `x²`, the trivial words are those of even length. -/
theorem mem_wordProblem_square {w : List (Unit × Bool)} : w ∈ wordProblem [[((), true), ((), true)]] ↔ Even w.length := by
  have value (G : Type) [Group G] (g : Unit → G) (sq : g () * g () = 1) (w : List (Unit × Bool)) :
      FreeGroup.evalWord g w = g () ^ w.length := by
    induction w with
    | nil => simp [FreeGroup.evalWord]
    | cons l w ih =>
      have inv : (g ())⁻¹ = g () := inv_eq_of_mul_eq_one_right sq
      obtain ⟨⟨⟩, _ | _⟩ := l <;> simp_all [FreeGroup.evalWord, pow_succ']
  rw [mem_wordProblem_iff]
  constructor
  · intro h
    have := h ℤˣ (fun _ => -1) (by simp [FreeGroup.evalWord])
    rwa [value _ _ (by simp), neg_one_pow_eq_one_iff_even (by decide)] at this
  · rintro ⟨k, hk⟩ G _ g hg
    have sq : g () * g () = 1 := by simpa [FreeGroup.evalWord] using hg
    rw [value G g sq, hk, ← two_mul, pow_mul, pow_two, sq, one_pow]

/-- Relators hold up to conjugation, and the sign of a letter matters: in `⟨x, y | x⟩` the word `y x y⁻¹` is trivial,
and `y x y` is not. -/
theorem wordProblem_conjugate :
    [(true, true), (false, true), (true, false)] ∈ wordProblem [[(false, true)]] ∧
      [(true, true), (false, true), (true, true)] ∉ wordProblem [[(false, true)]] := by
  simp only [mem_wordProblem_iff]
  refine ⟨fun G _ f h => ?_, fun h => ?_⟩
  · have : f false = 1 := by simpa using h
    simp [this]
  · exact absurd (h (Multiplicative ℤ) (fun b => .ofAdd (cond b 1 0)) (by simp)) (by decide)

/-- Some finite presentation has an undecidable word problem, in Mathlib's sense (Novikov, Boone). -/
theorem exists_undecidable_wordProblem :
    ∃ (n : ℕ) (R : List (List (Fin n × Bool))), ¬ComputablePred (· ∈ wordProblem R) :=
  let ⟨n, R, h⟩ := novikov_boone
  ⟨n, R, fun h' => h (computablePred_iff_isDecidable.1 h')⟩

end Complexity.Sanity.MachineComputability
