import UnconditionalEncryption.Attack.RAM.Compile
import Shared.Complexity.WordRAM.Compile

/-!
# Scripts

A script fills some arrays with bits, one formula for each array, and then prints the values of one more formula. In each of these
formulas, every free variable stands for the number of the entry that is being computed.
-/

noncomputable section
namespace UnconditionalEncryption.RAM
open Complexity WordRAM
open Function (update update_apply)
open FinEnum (equiv)

variable {V ι : Type} [DecidableEq V] [FinEnum ι]

/-- An array that holds the first `k` bits of `f`, and then zeros. -/
def firstBits (f : ι → F2) (k j : ℕ) : ℕ := if h : j < FinEnum.card ι ∧ j < k then number (f (equiv.symm ⟨j, h.1⟩)) else 0

theorem firstBits_number (f : ι → F2) (k : ℕ) (i : ι) : firstBits f k (number i) = number (if number i < k then f i else 0) := by
  by_cases lt : number i < k
  · rw [ite_eq_left lt]
    exact (dite_eq_left ⟨(equiv i).2, lt⟩).trans (congrArg (fun i => number (f i)) (equiv.symm_apply_apply i))
  · rw [ite_eq_right lt]
    exact dite_eq_right fun h => lt h.2

theorem allBits_number (f : ι → F2) (i : ι) : firstBits f (FinEnum.card ι) (number i) = number (f i) := by
  rw [firstBits_number, ite_eq_left (show number i < FinEnum.card ι from (equiv i).2)]

theorem words_str {n : ℕ} (f : Str n) : words f = List.ofFn fun i => number (f i) := by
  rw [List.ofFn_eq_map, List.map_eq_flatMap]
  exact List.flatMap_map ..

inductive Script (V : Type) : Type
  | fill (array : ℕ) (n entry : Formula V) (rest : Script V)
  | print (n entry : Formula V)

namespace Script

/-- Evaluate `F` at `0, …, n - 1`. The command `use` finds the argument in the register 2 and the value in the register 3. -/
def forEach (n F : Formula V) (use : Cmd ℕ) : Cmd ℕ :=
  .set 0 (.const 0) ;; n.code (fun _ => 0) 1 ;; .for 2 (.var 1) (F.code (fun _ => 2) 3 ;; use)

def code : Script V → Cmd ℕ
  | fill a n F rest => forEach n F (.put a (.var 2) (.var 3)) ;; rest.code
  | print n F => forEach n F (.print (.var 3))

def degree : Script V → ℕ
  | fill _ n F rest => n.degree + F.degree + 1 + rest.degree
  | print n F => n.degree + F.degree + 1

variable {x y : List ℕ} {n F : Formula V} {B B' T T' : ℕ}

/-- Here `A k` and `out k` are the arrays and the output after `k` rounds. -/
private theorem forEach_ends {use : Cmd ℕ} {r : ℕ → ℕ} {t m : ℕ} {Q : State ℕ → Prop} (A : ℕ → ℕ → ℕ → ℕ) (out : ℕ → List ℕ)
    (two_le : 2 ≤ B) (m_le : m ≤ B) (small : ∀ k, (memory x (A k)).AtMost B) (le : B ^ (n.degree + F.degree + 1) ≤ B')
    (count : ∀ A ρ, n.eval (memory x A) ρ = m) (noSums : n.depth = 0) (cost : ∀ A ρ, F.cost (memory x A) ρ ≤ T)
    (uses : ∀ k < m, ∀ (r : ℕ → ℕ) t, r 2 = k → r 3 = F.eval (memory x (A k)) (fun _ => k) → r 3 ≤ B' →
      use.Ends B' ⟨x, r, A k, [], out k, t⟩ (· = ⟨x, r, A (k + 1), [], out (k + 1), t⟩))
    (next : ∀ r', ∀ t' ≤ t + m * (T + 1), Q ⟨x, r', A m, [], out m, t'⟩) :
    (forEach n F use).Ends B' ⟨x, r, A 0, [], out 0, t⟩ Q := by
  have power {d : ℕ} (h : d ≤ n.degree + F.degree + 1) : B ^ d ≤ B' := (Nat.pow_le_pow_right (by omega) h).trans le
  refine Cmd.ends_seq.2 <| Cmd.ends_set.2 ⟨B'.zero_le, Cmd.ends_seq.2 ?_⟩
  refine Formula.code_ends (r := fun u => if u = 0 then 0 else r u)
    (Formula.fits two_le (small 0) (fun _ => B.zero_le) (power (by omega))) (fun _ => ⟨one_pos, rfl⟩) fun r₁ _ limit => ?_
  rw [Formula.cost_eq_zero noSums]
  refine .for (fun k s => ∃ (r' : ℕ → ℕ) (t' : ℕ), s = ⟨x, r', A k, [], out k, t'⟩ ∧ r' 1 = m ∧ t' ≤ t + k * (T + 1)) m
    (m_le.trans ((pow_one B).ge.trans (power (by omega)))) ⟨_, t, rfl, limit.trans (count ..), by omega⟩
    (by rintro _ _ ⟨_, _, rfl, limit, -⟩; exact limit) ?_ (by rintro _ ⟨_, _, rfl, -, time⟩; exact next _ _ time)
  rintro k lt _ ⟨r₂, t₂, rfl, limit, time⟩ (counter : r₂ 2 = k)
  have fits : F.Fits _ B' fun _ => k := Formula.fits two_le (small k) (fun _ => lt.le.trans m_le) (power (by omega))
  refine Cmd.ends_seq.2 <| Formula.code_ends (r := r₂) (t := t₂ + 1) fits (fun _ => ⟨by omega, counter⟩) fun r₃ kept value => ?_
  have counter' := (kept 2 (by omega)).trans counter
  refine (uses k lt r₃ _ counter' value (value.trans_le fits.le)).mono ?_
  rintro _ rfl
  refine ⟨counter', _, _, rfl, (kept 1 (by omega)).trans limit, ?_⟩
  dsimp only
  linarith only [time, cost (A k) fun _ => k]

/-- With the input `x` and the arrays `A`, the script prints `y` in time `T`. It stores only numbers that are polynomial in `T` and
in those of its memory. -/
def Prints (S : Script V) (x : List ℕ) (A : ℕ → ℕ → ℕ) (y : List ℕ) (T : ℕ) : Prop :=
  ∀ B B' r t, 2 ≤ B → T ≤ B → (memory x A).AtMost B → B ^ S.degree ≤ B' →
    S.code.Ends B' ⟨x, r, A, [], [], t⟩ fun s => s.output = y ∧ s.time ≤ t + T

variable {A : ℕ → ℕ → ℕ}

/-- Filling an array with the bits `f`. The formula for an entry may read the entries before it. -/
theorem Prints.fill {a : ℕ} {rest : Script V} (f : ι → F2) (empty : A a = 0) (count : ∀ A ρ, n.eval (memory x A) ρ = FinEnum.card ι)
    (noSums : n.depth = 0) (entries : ∀ i, F.Is (memory x (update A a (firstBits f (number i)))) (fun _ => number i) (f i))
    (cost : ∀ A ρ, F.cost (memory x A) ρ ≤ T) (later : rest.Prints x (update A a (firstBits f (FinEnum.card ι))) y T') :
    (fill a n F rest).Prints x A y (FinEnum.card ι * (T + 1) + T') := by
  intro B B' r t two_le time small le
  have still (k) : (memory x (update A a (firstBits f k))).AtMost B := by
    refine ⟨small.1, fun b j => ?_⟩
    simp only [memory, update_apply, ite_apply, firstBits]
    split_ifs
    exacts [(ZMod.val_lt (n := 2) _).le.trans two_le, B.zero_le, small.2 b j]
  have start : update A a (firstBits f 0) = A := by
    funext b j
    by_cases same : b = a <;> simp [update_apply, firstBits, same, empty]
  rw [← start]
  refine Cmd.ends_seq.2 <| forEach_ends (fun k => update A a (firstBits f k)) (fun _ => []) two_le
    ((Nat.le_mul_of_pos_right _ T.succ_pos).trans (le_of_add_le_left time)) still
    ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)).trans le) count noSums cost ?store fun r' t' soon =>
      (later B B' r' t' two_le (le_of_add_le_right time) (still _)
        ((Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..)).trans le)).mono fun s h => ⟨h.1, by omega⟩
  intro k lt r t counter value fits
  have correct := (entries (equiv.symm ⟨k, lt⟩)).eq
  rw [show number (equiv.symm ⟨k, lt⟩) = k by simp [number]] at correct
  refine Cmd.ends_put.2 ⟨fits, congrArg (State.mk x r · [] [] t) (funext fun b => funext fun j => ?_)⟩
  change (if b = a ∧ j = r 2 then r 3 else _) = _
  rw [counter, value, correct]
  simp only [update_apply, ite_apply, firstBits]
  clear entries later still cost count correct value
  grind

theorem Prints.print {m : ℕ} (f : Str m) (count : ∀ A ρ, n.eval (memory x A) ρ = m) (noSums : n.depth = 0)
    (entries : ∀ i, F.Is (memory x A) (fun _ => number i) (f i)) (cost : ∀ A ρ, F.cost (memory x A) ρ ≤ T) :
    (print n F).Prints x A (words f) (m * (T + 1)) := by
  intro B B' r t two_le time small le
  rw [words_str]
  refine forEach_ends (fun _ => A) (fun k => (List.ofFn fun i => number (f i)).take k) two_le
    ((Nat.le_mul_of_pos_right _ T.succ_pos).trans time) (fun _ => small) le count noSums cost (fun k lt r t _ value _ => ?_)
    fun _ _ soon => ⟨List.take_of_length_le (by simp), soon⟩
  have correct : r 3 = number (f ⟨k, lt⟩) := value.trans (entries ⟨k, lt⟩).eq
  simp [List.take_add_one, lt, correct]

/-- **A script is a program of the word RAM.** If `B` bounds its time, the length of its input and the numbers there, then the
program takes `O(B)` steps with words of `O(log B)` bits. -/
theorem exists_program (S : Script V) : ∃ (program : Program) (K : ℕ), ∀ {x y : List ℕ} {T B w : ℕ}, S.Prints x 0 y T → 2 ≤ B →
    T ≤ B → x.length ≤ B → (∀ a ∈ x, a ≤ B) → B ^ K ≤ 2 ^ w → program.Outputs w x [] y (K * B) := by
  obtain ⟨program, K, runs⟩ := S.code.exists_program Function.injective_id
  refine ⟨program, (S.degree + 2) * K, fun {x y T B w} prints two_le time length entries wide => ?_⟩
  have grow : B ≤ B ^ (S.degree + 2) := Nat.le_self_pow (by omega) B
  have small : (memory x 0).AtMost B := ⟨fun i => by
    by_cases lt : i < x.length
    · simpa [memory, lt] using entries _ (List.getElem_mem lt)
    · simp [memory, lt], fun _ _ => B.zero_le⟩
  obtain ⟨_, halts, rfl⟩ := runs (r := []) (Q := (· = y)) (two_le.trans grow) ((pow_mul ..).ge.trans wide) (length.trans grow)
    (fun a mem => (entries a mem).trans grow) (prints B _ _ 0 two_le time small (Nat.pow_le_pow_right (by omega) (by omega)))
  refine halts.mono ?_
  rw [mul_comm _ K, mul_assoc, add_mul]
  exact Nat.mul_le_mul_left K (by omega)

end Script
end UnconditionalEncryption.RAM
