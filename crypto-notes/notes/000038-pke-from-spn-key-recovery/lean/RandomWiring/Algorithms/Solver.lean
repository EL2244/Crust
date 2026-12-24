import RandomWiring.Algorithms.Defs
import RandomWiring.Algorithms.Majority
import RandomWiring.Words
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.Indist

/-!
# A solver finds hidden words

Both attacks produce one hint for each guess at a hidden *word*. The hint for the right guess is a known function of all
hidden words, and the others are uniform. The solver expects hints for *bits*. To convert, draw a table with two strings
for each hidden bit, and publish for each guess the strings that its bits select, encrypted under its hint. Only the
right guess can be decrypted, so the table is an instance of the hint problem. The solver then has a small advantage on
each hidden bit, and a majority over many instances finds them all. This is Lemma 8.9, for instances that have exactly
the right distribution, together with Steps 1 and 2 of Lemma 14.3.
-/

-- The inputs of the circuits are deeply nested tables.
set_option synthInstance.maxSize 2048

noncomputable section
namespace RandomWiring
open Complexity Cryptography

variable {F Q R : Type} [Words F] {l Z : ℕ}

theorem HintSolved.mono {Z' : ℕ} (solved : HintSolved l Z) (pos : 0 < Z) (le : Z ≤ Z') : HintSolved l Z' := by
  intro R I _ _ φ T few small fits q
  obtain ⟨solver, size, advantage⟩ := solved R I φ T few small fits q
  exact ⟨solver, fun A mem => (size A mem).mono le, fun ρ V =>
    (add_le_add le_rfl (one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 le))).trans (advantage ρ V)⟩

theorem isProj_ofBits : IsProj fun x : Str (width F) => (toBits.symm x : F) := fun i =>
  .inl ⟨⟨i, ()⟩, funext fun x => (congrFun (toBits.apply_symm_apply x) i).symm⟩

/-- An experiment whose success a small circuit decides fails about as often on indistinguishable inputs. -/
theorem pr_not_le_of_indist {X : Type} [Bits X] {μ ν : Law X} {ε : ℝ} {Succeeds : X → Prop} {_ : DecidablePred Succeeds}
    (close : μ ≈[Z, ε] ν) (test : HasCirc (fun x => if Succeeds x then (1 : F2) else 0) Z) :
    (μ.pr fun x => ¬Succeeds x) ≤ (ν.pr fun x => ¬Succeeds x) + ε := by
  have close := (abs_le.1 (close.accept test 0)).2
  simp only [ite_eq_right_iff, one_ne_zero, imp_false] at close
  exact sub_le_iff_le_add'.1 close

/-- The hints for the hidden words `V`: a label for the right guess, and noise for each wrong guess. -/
def wordHints {Y : Type} (V : Q → F) (labels : Q → Y) (noise : Q → F → Y) : Q → F → Y :=
  fun q b => if b = V q then labels q else noise q b

/-- A hint for a word. It has `l` bits for each bit of the word, and is used as a one-time pad. -/
abbrev Pad (F : Type) [Words F] (l : ℕ) : Type := Fin (width F) → Str l

/-- Whoever knows the hidden words can pick out the entries for the right guesses. -/
theorem hasCirc_rightEntries [Fintype Q] {Y : Type} [Bits Y] (long : width F ≤ len Y) :
    HasCirc (fun (z : (Q → F → Y) × (Q → F)) q => z.1 q (z.2 q)) (3 * len (Q → F → Y)) := by
  refine (HasCirc.pi_const fun q => HasCirc.lookup (s := 0) (t := 0) (T := fun z : (Q → F → Y) × (Q → F) => z.1 q)
    (a := fun z => z.2 q) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))).mono ?_
  calc _ ≤ Fintype.card Q * (0 + 0 + Fintype.card F * (len Y + 2 * len Y)) := by rw [len_word]; gcongr
    _ = _ := by simp only [len_fun]; ring

namespace Solver

/-- Two strings for each bit of each hidden word. -/
abbrev Table (F Q : Type) [Words F] (l : ℕ) : Type := Q × Fin (width F) → F2 → Str l

/-- The strings of the table that the bits of a guess select. -/
def select (Y : Table F Q l) : Q → F → Pad F l := fun q b i => Y (q, i) (toBits b i)

/-- The active entries of the table, decrypted by someone who knows the hidden bits `z.2`. -/
def decrypt (φ : R × (Q → F) → Q → Pad F l) (z : (R × (Q → F → Pad F l)) × (Q × Fin (width F) → F2))
    (x : Q × Fin (width F)) : Str l :=
  let V (q : Q) : F := toBits.symm fun i => z.2 (q, i)
  z.1.2 x.1 (V x.1) x.2 + φ (z.1.1, V) x.1 x.2

variable [Fintype Q]

theorem size_decrypt [Bits R] {φ : R × (Q → F) → Q → Pad F l} {T : ℕ} (small : HasCirc φ T) (pos : 0 < l) :
    HasCirc (decrypt φ) (T + 4 * len (Q → F → Pad F l)) := by
  have words : IsProj fun (z : (R × (Q → F → Pad F l)) × (Q × Fin (width F) → F2)) q =>
      (toBits.symm fun i => z.2 (q, i) : F) := IsProj.pi fun q => isProj_ofBits.comp (by fun_prop)
  have sealed := (hasCirc_rightEntries (F := F) (Q := Q) (Y := Pad F l)
    (by simpa using Nat.le_mul_of_pos_right (width F) pos)).comp_proj (IsProj.id.fst.snd.prodMk words)
  have flatten : IsProj fun (P : Q → Pad F l) (x : Q × Fin (width F)) => P x.1 x.2 := by fun_prop
  refine (flatten.comp_circ (sealed.add (small.comp_proj (IsProj.id.fst.fst.prodMk words)))).mono ?_
  have : len (Q → Pad F l) ≤ len (Q → F → Pad F l) := by
    rw [len_fun (ι := Q), len_fun (ι := Q), len_fun (ι := F)]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  omega

/-- The encrypted strings say nothing about the inactive entries of the table. So given them, the table is an instance
of the hint problem. -/
theorem law_encrypted (V : Q → F) (labels : Q → Pad F l) :
    (law fun c : Table F Q l × (Q → F → Pad F l) => (select c.1 + wordHints V labels c.2, c.1)) =
      (unif ((Q × Fin (width F) → Str l) × (Q → F → Pad F l))).bind fun c =>
        (hints (fun x => toBits (V x.1) x.2) c.1).map fun Y =>
          (wordHints V (fun q i => c.1 (q, i) + labels q i) c.2, Y) := by
  let hidden (x : Q × Fin (width F)) : F2 := toBits (V x.1) x.2
  let table (active inactive : Q × Fin (width F) → Str l) : Table F Q l :=
    fun x b => if b = hidden x then active x else inactive x
  have split (Y : Table F Q l) : table (fun x => Y x (hidden x)) (fun x => Y x (hidden x + 1)) = Y := by
    funext x b
    by_cases active : b = hidden x
    · simp [table, active]
    · simp [table, active, F2.add_one_eq_of_ne active]
  let coins : ((Q × Fin (width F) → Str l) × (Q → F → Pad F l)) × (Q × Fin (width F) → Str l) ≃
      Table F Q l × (Q → F → Pad F l) :=
    { toFun c := (table c.1.1 c.2, select (table c.1.1 c.2) + c.1.2)
      invFun c := ((fun x => c.1 x (hidden x), select c.1 + c.2), fun x => c.1 x (hidden x + 1))
      left_inv c := by simp [LinearBits.add_add_cancel_left, table]
      right_inv c := by simp only [split, LinearBits.add_add_cancel_left] }
  rw [← law_equiv coins, law_prod]
  refine Law.bind_congr _ fun c => ?_
  rw [hints, law_map]
  refine law_congr fun inactive => Prod.ext (funext₃ fun q b i => ?_) rfl
  by_cases right : b = V q
  · simp [coins, wordHints, select, table, hidden, right]
  · simp [coins, wordHints, right, LinearBits.add_add_cancel_left]

theorem voting_error {bits : ℕ} (few : bits ≤ Z) (pos : 0 < Z) :
    bits * Real.exp (-(2 * Fintype.card (Fin (Z ^ 3)) * (1 / (Z : ℝ)) ^ 2)) ≤ 1 / Z :=
  calc _ = bits * (1 / Real.exp Z ^ 2) := by
        rw [← Real.exp_nat_mul, one_div (Real.exp _), ← Real.exp_neg, Fintype.card_fin]
        congr 2
        push_cast
        field_simp
    _ ≤ Z * (1 / (Z : ℝ) ^ 2) := by
        have : (Z : ℝ) ≤ Real.exp Z := by linarith [Real.add_one_le_exp Z]
        gcongr
    _ = 1 / Z := by field_simp

end Solver

open Solver
variable [Fintype Q] [Bits R] {φ : R × (Q → F) → Q → Pad F l} {T : ℕ}

/-- Given hints for words, a solver guesses any one hidden bit with a small advantage. -/
theorem HintSolved.guess_bit (solved : HintSolved l Z) (small : HasCirc φ T) (few : Fintype.card Q * width F ≤ l)
    (fits : T + len R + 5 * len (Q → F → Pad F l) ≤ l ^ 3) (x : Q × Fin (width F)) :
    ∃ guesser : Law (R × (Q → F → Pad F l) → F2), IsRandomCircuit guesser (Z + l ^ 3) ∧ ∀ ρ V, 1 / 2 + 1 / (Z : ℝ) ≤
      (guesser.prod (unif _)).pr fun c => c.1 (ρ, wordHints V (φ (ρ, V)) c.2) = toBits (V x.1) x.2 := by
  have few' : Fintype.card (Q × Fin (width F)) ≤ l := by simpa using few
  have pos : 0 < l := (Fintype.card_pos_iff.2 ⟨x⟩).trans_le few'
  obtain ⟨solver, size, advantage⟩ := solved _ _ (decrypt φ) _ few' (size_decrypt small pos) (by rw [len_prod]; omega) x
  refine ⟨(unif (Table F Q l)).bind fun Y => solver.map fun A z => A ((z.1, select Y + z.2), Y), ?_, fun ρ V => ?_⟩
  · simp only [IsRandomCircuit, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨Y, -, A, mem, rfl⟩
    have encrypt : HasCirc (fun z : R × (Q → F → Pad F l) => select Y + z.2) _ :=
      HasCirc.add (s := 0) (t := 0) (IsProj.const _).hasCirc IsProj.id.snd.hasCirc
    exact ((size A mem).comp (((IsProj.id.fst.hasCirc (s := 0)).prodMk encrypt).prodMk
      ((IsProj.const Y).hasCirc (s := 0)))).mono (by omega)
  · calc 1 / 2 + 1 / (Z : ℝ)
      _ ≤ (law fun c : Table F Q l × (Q → F → Pad F l) => (select c.1 + wordHints V (φ (ρ, V)) c.2, c.1)).ex fun z =>
          solver.pr fun A => A ((ρ, z.1), z.2) = toBits (V x.1) x.2 := by
        rw [law_encrypted, Law.ex_bind]
        refine Law.const_le_ex _ fun c => ?_
        have opened : decrypt φ ((ρ, wordHints V (fun q i => c.1 (q, i) + φ (ρ, V) q i) c.2),
            fun x => toBits (V x.1) x.2) = c.1 := by
          funext y
          simp [decrypt, wordHints, LinearBits.add_add_cancel_right]
        have := advantage (ρ, wordHints V (fun q i => c.1 (q, i) + φ (ρ, V) q i) c.2) fun x => toBits (V x.1) x.2
        rwa [opened, Law.pr_prod'] at this
      _ = _ := by
        rw [Law.pr_prod', ex_law, ex_unif_pair, Law.ex_comm]
        rfl

/-- **A solver finds all hidden words** from `Z ^ 3` lists of hints with independent noise. -/
theorem HintSolved.find_words (solved : HintSolved l Z) (small : HasCirc φ T) (few : Fintype.card Q * width F ≤ l)
    (fits : T + len R + 5 * len (Q → F → Pad F l) ≤ l ^ 3) (l_le : l ≤ Z) (two_le : 2 ≤ Z) :
    ∃ finder : Law ((Fin (Z ^ 3) → R × (Q → F → Pad F l)) → Q → F), IsRandomCircuit finder (Z ^ 15) ∧
      ∀ (ρ : Fin (Z ^ 3) → R) V, ((finder.prod (unif (Fin (Z ^ 3) → Q → F → Pad F l))).pr fun c =>
        c.1 (fun j => (ρ j, wordHints V (φ (ρ j, V)) (c.2 j))) ≠ V) ≤ 1 / Z := by
  choose guesser size advantage using solved.guess_bit small few fits
  replace few := few.trans l_le
  refine ⟨(Law.pi fun x => (guesser x).iid (Fin (Z ^ 3))).map fun A z q =>
    toBits.symm fun i => majority fun j => A (q, i) j (z j), ?_, fun ρ V => ?_⟩
  · simp only [IsRandomCircuit, Law.mem_support_map, Law.iid, Law.mem_support_pi]
    rintro _ ⟨A, mem, rfl⟩
    refine (HasCirc.pi_const fun q => isProj_ofBits.comp_circ (HasCirc.pi_const fun i =>
      hasCirc_majority_of (fun j => (size (q, i) _ (mem (q, i) j)).comp_proj (IsProj.apply j)) le_rfl)).mono ?_
    simp only [Fintype.card_fin, ← mul_assoc]
    monomial_bound two_le
  have votes := pr_some_majority_ne guesser (unif (Q → F → Pad F l))
    (fun j A noise => A (ρ j, wordHints V (φ (ρ j, V)) noise)) (fun x => toBits (V x.1) x.2) (ε := 1 / Z)
    (by positivity) fun x j => advantage x (ρ j) V
  rw [Law.pr_prod, Law.ex_map, unif_fun]
  refine le_trans (Law.ex_mono _ fun A => Law.pr_mono _ fun noise wrong => ?_)
    (votes.trans (voting_error (by simpa using few) (by omega)))
  by_contra! right
  exact wrong (funext fun q => toBits.symm_apply_eq.2 (funext fun i => right (q, i)))

end RandomWiring
