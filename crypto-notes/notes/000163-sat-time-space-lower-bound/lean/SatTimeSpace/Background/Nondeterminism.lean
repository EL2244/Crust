import SatTimeSpace.Background.Nondeterminism.Subroutines
import SatTimeSpace.Background.PolynomialTime.Arrays
/-!
# Building nondeterministic machines

The paper describes a machine in words: guess this, check that, run the subroutine on each of those.
Each such phrase is a lemma here, and a machine is assembled by following the shape of the statement
that it accepts.

| The machine | Lemma |
|-|-|
| makes a test in polynomial time | `NTime.test` |
| checks both statements, or one of its choice | `NTime.and`, `NTime.or` |
| checks a statement, or makes a test, for every index | `NTime.all`, `NTime.test_all` |
| guesses an array, a short datum or an index | `NTime.guess_array`, `.guess`, `.guess_index` |
| verifies a run step by step | `NTime.iterate` |
| guesses and verifies a value, and tests it | `NTime.of_graph` |

`Nondeterminism/Subroutines.lean` has `NTime.comp`, which calls a subroutine, `NTime.mono`, which allows
more time, and `NTime.iff` and `NTime.congr`, which pass to an equivalent statement.
-/
namespace SatTimeSpace.NTime
open scoped BinaryTree

variable {α β σ : Type} [Enc α] [Enc β] [Enc σ] {ok : α → ℕ → Prop} {P Q : α → Prop} {n : α → ℚ}

/-! ## Tests, "and" and "or" -/

theorem test (quick : PolyPred P) : NTime ok P n := by
  obtain ⟨fails, U, hU, computes⟩ := PolyTime.exists_program quick.not (Poly.sz (α := α))
  refine of_program (.comp .stopIfNil fails) 0 (Poly.const (c := 0)) (hU.add (Poly.const (c := 6)))
    fun x N _ _ => ?_
  refine (((Code.accepts_nil _).after (computes x x le_rfl)).mono (by omega)).iff ?_
  by_cases holds : P x <;> simp [holds, enc]

protected theorem and (hP : NTime ok P n) (hQ : NTime ok Q n) : NTime ok (fun x => P x ∧ Q x) n := by
  obtain ⟨e, K, T, hT, left⟩ := hP.exists_program (Poly.sz (α := α))
  obtain ⟨e', K', T', hT', right⟩ := hQ.exists_program (Poly.sz (α := α))
  refine of_program (.cons e e') (K + K') (hT.add hT') (Poly.const (c := 1)) fun x N time correct => ?_
  rw [Nat.mul_add]
  exact (left x x N le_rfl time (split_proviso correct).1).and fun _ =>
    right x x N le_rfl time (split_proviso correct).2

protected theorem or (hP : NTime ok P n) (hQ : NTime ok Q n) : NTime ok (fun x => P x ∨ Q x) n := by
  obtain ⟨e, K, T, hT, left⟩ := hP.exists_program (Poly.sz (α := α))
  obtain ⟨e', K', T', hT', right⟩ := hQ.exists_program (Poly.sz (α := α))
  refine of_program (.either e e') (K + K') (hT.add hT') (Poly.const (c := 8)) fun x N time correct => ?_
  rw [Nat.mul_add]
  exact (left x x N le_rfl time (split_proviso correct).1).or
    (right x x N le_rfl time (split_proviso correct).2)

/-! ## A loop over all indices -/

/-- At most 2^j statements, each accepted in time 2^n, are accepted in time 2^(j + n). -/
theorem all {R : α → ℕ → Prop} {I j : α → ℕ}
    (each : NTime (fun z : α × ℕ => ok z.1) (fun z => R z.1 z.2) fun z => n z.1) (hI : PolyTime I)
    (few : ∀ x, I x ≤ 2 ^ j x) (nonneg : ∀ x, 0 ≤ n x) :
    NTime ok (fun x => ∀ i < I x, R x i) (fun x => (j x : ℚ) + n x) := by
  -- The state of the loop is the number of indices that are left, and the input.
  have states : Poly fun x : α => sz x + 2 * sz (I x) + 1 :=
    (Poly.sz.add (Poly.const.mul hI.poly)).add Poly.const
  obtain ⟨e, K, T, hT, accepts⟩ := each.exists_program states
  obtain ⟨argument, U, hU, passes⟩ :=
    PolyTime.exists_program (f := fun z : ℕ × α => (z.2, z.1 - 1)) (by pt) states
  obtain ⟨next, V, hV, counts⟩ :=
    PolyTime.exists_program (f := fun z : ℕ × α => (z.1 - 1, z.2)) (by pt) states
  obtain ⟨start, X, hX, starts⟩ :=
    PolyTime.exists_program (f := fun x : α => (I x, x)) (by pt) (Poly.sz (α := α))
  refine of_program (.comp (.countdown (.comp e argument) next) start) K
    (hT.add ((hU.add hV).add (Poly.const (c := 5)))) (hX.add (Poly.const (c := 2)))
    fun x N time correct => ?_
  obtain ⟨M, rfl⟩ : ∃ M, N = j x + M :=
    exists_add_of_le (Nat.cast_le.1 (le_of_add_le_of_nonneg_left time (nonneg x)))
  rw [Nat.cast_add, add_le_add_iff_left] at time
  have loop := Code.Accepts.all (state := fun i => enc (i, x)) (R := R x)
    (congrArg encList Nat.zero_bits)
    (fun i => show encList (i + 1).bits ≠ _ by rw [bits_of_ne_zero i.succ_ne_zero]; nofun) (I x)
    fun i hi =>
      have short : sz (i + 1, x) ≤ sz x + 2 * sz (I x) + 1 := by
        have := sz_nat_mono (m := i + 1) hi; rw [sz_pair]; omega
      ⟨(accepts x (x, i) M (by have := sz_nat_mono hi.le; rw [sz_pair]; omega) time
          fun k hk => correct k (hk.trans (Nat.mul_le_mul_left _ (by omega)))).after
        (passes x (i + 1, x) short), counts x (i + 1, x) short⟩
  have round : U x + 2 ^ M * T x + 1 + V x + 4 ≤ 2 ^ M * (T x + (U x + V x + 5)) := by
    have := Nat.le_mul_of_pos_left (U x + V x + 5) (Nat.two_pow_pos M)
    rw [Nat.mul_add (2 ^ M) (T x)]; omega
  have rounds := Nat.mul_le_mul (few x) round
  exact (loop.after (starts x x le_rfl)).mono (by rw [Nat.pow_add, Nat.mul_assoc]; omega)

theorem test_all {R : α → ℕ → Prop} {I j : α → ℕ} (quick : PolyPred fun z : α × ℕ => R z.1 z.2)
    (hI : PolyTime I) (few : ∀ x, I x ≤ 2 ^ j x) (time : (fun x => (j x : ℚ)) ≼ n) :
    NTime ok (fun x => ∀ i < I x, R x i) n :=
  (all (n := fun _ => 0) (test quick) hI few fun _ => le_rfl).mono
    (by simpa only [add_zero] using time)

/-! ## Guessing -/

/-- An array is guessed as a tree, whose shape is then checked. This takes time about its length. -/
theorem guess_array {R : α → BitArray → Prop} {d : α → ℕ}
    (verified : NTime (fun z : α × BitArray => ok z.1) (fun z => R z.1 z.2) fun z => n z.1)
    (hd : Small d) (fits : (fun x => (d x : ℚ)) ≼ n) :
    NTime ok (fun x => ∃ A : BitArray, A.logLength = d x ∧ R x A) n := by
  have shape : NTime (fun z : α × Pointer => ok z.1)
      (fun z => ∀ i < 2 ^ d z.1, z.2.HasPath (d z.1) i) (fun z => n z.1) :=
    test_all (j := fun z => d z.1) (by pt) (by pt) (fun _ => le_rfl)
      (fits.comp (φ := fun z : α × Pointer => z.1) (by pt))
  have sizes : Poly fun x : α => sz x + d x + 2 := (Poly.sz.add hd.poly).add Poly.const
  obtain ⟨check, K, T, hT, checks⟩ := shape.exists_program sizes
  obtain ⟨e, K', T', hT', accepts⟩ := verified.exists_program sizes
  obtain ⟨pack, U, hU, packs⟩ :=
    PolyTime.exists_program (f := fun z : α × Pointer => (z.1, Unary.mk (d z.1), z.2)) (by pt) sizes
  obtain ⟨L, fits⟩ := fits
  refine of_program (.withGuess (.cons check (.comp e pack))) (K + K')
    ((hT.add hT').add ((Poly.const (c := 2)).mul (Poly.two_pow_lg L))) (hU.add (Poly.const (c := 6)))
    fun x N time correct => ?_
  have short (t : Tree) : sz (x, Pointer.mk t) ≤ sz x + d x + 2 := show sz x + 0 + 1 ≤ _ by omega
  have run (A : BitArray) (length : A.logLength = d x) : (Code.comp e pack).Accepts
      (enc x △ full (d x) A.bit) (R x A) (U x + 2 ^ N * T' x + 1) := by
    have code : enc (x, A) = enc (x, Unary.mk (d x), Pointer.mk (full (d x) A.bit)) := by
      rw [← length]; rfl
    refine .after ?_ (packs x (x, ⟨_⟩) (short _))
    exact code ▸ accepts x (x, A) N (show sz x + (A.logLength + 1) + 1 ≤ _ by omega) time
      (split_proviso correct).2
  -- A tree that has passed the check is that of an array, so the subroutine is correct on it.
  let Good (t : Tree) := ∃ A : BitArray, t = full (d x) A.bit ∧ A.logLength = d x ∧ R x A
  have each (t : Tree) : (Code.cons check (.comp e pack)).Accepts (enc x △ t) (Good t)
      (2 ^ N * T x + (U x + 2 ^ N * T' x + 1) + 1) := by
    refine .iff ((checks x (x, ⟨t⟩) N (short t) time (split_proviso correct).1).and fun paths => ?_)
      (and_iff_right_of_imp fun ⟨A, same, _⟩ i _ => same ▸ hasPath_full _ _ i).symm
    obtain ⟨f, beyond, same⟩ := exists_array paths
    refine ⟨fun ⟨A, same, length, holds⟩ => same ▸ (run A length).complete holds, fun y s path => ?_⟩
    exact ⟨⟨d x, f, beyond⟩, same, rfl, (run _ rfl).sound y s (same ▸ path)⟩
  refine ((Code.Accepts.guess each fun _ ⟨A, same, _⟩ => same ▸ (numNodes_full _ _).le).mono ?_).iff
    ⟨fun ⟨A, holds⟩ => ⟨_, A, rfl, holds⟩, fun ⟨_, A, _, holds⟩ => ⟨A, holds⟩⟩
  have depth : (d x : ℚ) ≤ N + L * lg x := by linarith [fits x]
  have length : 2 ^ d x ≤ 2 ^ N * 2 ^ (L * lg x) :=
    Nat.pow_add .. ▸ Nat.pow_le_pow_right (by decide) (by exact_mod_cast depth)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (2 ^ N) 2]
  omega

theorem guess [Data β] {R : α → β → Prop} {S : α → ℕ}
    (verified : NTime (fun z : α × β => ok z.1) (fun z => R z.1 z.2) fun z => n z.1) (hS : Small S) :
    NTime ok (fun x => ∃ y : β, sz y ≤ S x ∧ R x y) n := by
  -- Guess an array with one row. This takes time q^O(1), which is always there.
  have onRow : NTime (fun z : α × BitArray => ok z.1)
      (fun z => sz (z.2.row (S z.1) 0 : β) ≤ S z.1 ∧ R z.1 (z.2.row (S z.1) 0))
      (fun z => max (n z.1) 0) :=
    (test (by pt)).and <|
      (verified.comp (φ := fun z : α × BitArray => (z.1, (z.2.row (S z.1) 0 : β))) (by pt)).round
        fun _ _ => le_of_max_le_left
  have guessed := guess_array (R := fun x A => sz (A.row (S x) 0 : β) ≤ S x ∧ R x (A.row (S x) 0))
    (n := fun x => max (n x) 0) (d := fun x => rowDepth 0 (S x)) onRow (by pt)
    ((LogLe.rowDepth (j := fun _ => 0) hS.poly).trans (.of_le (by simp)))
  refine (guessed.iff fun x => ⟨fun ⟨y, short, holds⟩ => ?_, fun ⟨A, _, holds⟩ => ⟨_, holds⟩⟩).round
    fun x N time => max_le time N.cast_nonneg
  obtain ⟨A, length, rows⟩ := BitArray.exists_rows (fun _ => y) 0 (S x) 1 (by decide) fun _ _ => short
  exact ⟨A, length, by rw [rows 0 (by decide)]; exact ⟨short, holds⟩⟩

theorem guess_index {R : α → ℕ → Prop} {I : α → ℕ}
    (verified : NTime (fun z : α × ℕ => ok z.1) (fun z => R z.1 z.2) fun z => n z.1)
    (hI : PolyTime I) : NTime ok (fun x => ∃ i < I x, R x i) n :=
  (guess (R := fun x i => i < I x ∧ R x i) (S := fun x => 2 * sz (I x))
    ((test (by pt)).and verified) (by pt)).iff fun _ =>
    exists_congr fun _ => (and_iff_right_of_imp fun holds => sz_nat_mono holds.1.le).symm

/-! ## Verifying a value -/

/-- A run in small space is verified in its own time: guess all its configurations. -/
protected theorem iterate [Data σ] {a S : α → ℕ} {start : α → σ} {step : α → σ → σ} (ha : Small a)
    (hS : Small S) (hstart : PolyTime start) (hstep : PolyTime2 step)
    (space : ∀ x j, j ≤ 2 ^ a x → sz ((step x)^[j] (start x)) ≤ S x) :
    NTime (fun z : α × σ => ok z.1) (fun z => (step z.1)^[2 ^ a z.1] (start z.1) = z.2)
      (fun z => (a z.1 : ℚ)) := by
  refine iff ?_ fun z => iterate_iff_rows _ _ z.2 _ _ (space z.1)
  exact guess_array ((test (by pt)).and (test_all (by pt) (by pt) (fun _ => le_rfl) (.refl _)))
    (by pt) (.rowDepth (Small.poly (by pt)))

/-- If the value of a function can be verified, then so can any quick test on it. -/
theorem of_graph [Data σ] {F : α → σ} {S : α → ℕ} {R : α → σ → Prop}
    (verified : NTime (fun z : α × σ => ok z.1) (fun z => F z.1 = z.2) fun z => n z.1) (hS : Small S)
    (short : ∀ x, sz (F x) ≤ S x) (quick : PolyPred fun z : α × σ => R z.1 z.2) :
    NTime ok (fun x => R x (F x)) n :=
  (guess (R := fun x y => F x = y ∧ R x y) (verified.and (test quick)) hS).iff fun x =>
    ⟨fun holds => ⟨F x, short x, rfl, holds⟩, fun ⟨_, _, value, holds⟩ => value ▸ holds⟩

end SatTimeSpace.NTime
