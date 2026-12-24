import RigidMatrices.Checking.Constraints
import RigidMatrices.Universal.BitSystem
import RigidMatrices.Universal.Tables

/-!
# The transcript of a verifier

A verifier evaluates the same few constraints at each of many indices. Its transcript has one position for each index,
and one array of numbers for each variable. Two look-up tables hold its input and its guesses.

The input is divided into segments of `2 ^ m` matrices. Segments 0, 1 and 2 hold the operands and the results of the
matrix multiplication gates, and each later segment starts with one of the matrices that the verifier is given.
-/

noncomputable section

namespace RigidMatrices

open Finset Position Words

variable {q μ ν m b a : ℕ}

/-- The entry `(u, v)` of matrix `l` in segment `j` of the input. -/
def cell (m : ℕ) (input : ℕ → ℕ) (j l : ℕ) (u v : Fin (2 ^ ν)) : ℕ :=
  input (j * 2 ^ (m + 2 * ν) + (2 ^ ν * (2 ^ ν * l + u) + v))

/-- The input holds correct products, and the matrices `given`. -/
structure Loaded (q m : ℕ) (given : Fin a → BitMatrix ν) (input : ℕ → ℕ) : Prop where
  products : ∀ l < 2 ^ m, ∀ u v : Fin (2 ^ ν), cell m input 2 l u v % 2 ^ (ν + 1) ≡
    ∑ t, ((cell m input 0 l u t).testBit 0).toNat * ((cell m input 1 l t v).testBit 0).toNat [MOD q]
  given : ∀ (j : Fin a) u v, (cell m input (j + 3) 0 u v).testBit 0 = given j u v

/-- The same for a table, whose segments are read by look-ups. -/
def TableLoaded (q m b : ℕ) (given : Fin a → BitMatrix ν) (index keys values : Words μ ν) : Prop :=
  ∃ segment : ℕ → Words μ ν, (∀ j, Fit b (segment j)) ∧
    (∀ j < a + 3, ∃ start, Fit b start ∧ ∃ address, Fit b address ∧
      start = (fun _ => j * 2 ^ (m + 2 * ν)) ∧ start + index = address ∧ LookUp keys values address (segment j)) ∧
    Stack.Multiplies q (fun x => (segment 0 x).testBit 0) (fun x => (segment 1 x).testBit 0)
      (fun x => segment 2 x % 2 ^ (ν + 1)) ∧
    ∀ j : Fin a, ∀ u v, (segment (j + 3) (0, u, v)).testBit 0 = given j u v

/-- `Z` is the result of an operation on `X` and `Y` at every position. Table 0 is the input, and table 1 the guess. -/
def Executes (index : Words μ ν) (keys values : ℕ → Words μ ν) (Z X Y : Words μ ν) : WordOperation → Prop
  | .zero => Z = fun _ => 0
  | .one => Z = fun _ => 1
  | .logOrder => Z = fun _ => ν
  | .order => Z = fun _ => 2 ^ ν
  | .index => Z = index
  | .add => X + Y = Z
  | .mul => X * Y = Z
  | .input => LookUp (keys 0) (values 0) X Z
  | .guess => LookUp (keys 1) (values 1) X Z

/-- The verifier with the constraints `code` has an accepting transcript, with `b` variables of `b` bits. -/
def HasTranscript (q μ m b : ℕ) (code : WordOperation → ℕ → ℕ → ℕ → Prop) (given : Fin a → BitMatrix ν) : Prop :=
  ∃ index : Words μ ν, Fit b index ∧ ∃ keys : ℕ → Words μ ν, (∀ t, Fit b (keys t)) ∧
    ∃ values : ℕ → Words μ ν, (∀ t, Fit b (values t)) ∧ ∃ y : ℕ → Words μ ν, (∀ i, Fit b (y i)) ∧
      index = (fun x => number x % 2 ^ (m + 2 * ν)) ∧ Increasing (keys 0) ∧ Increasing (keys 1) ∧
      TableLoaded q m b given index (keys 0) (values 0) ∧
      ∀ op, ∀ i < b, ∀ j < b, ∀ k < b, code op i j k → Executes index keys values (y i) (y j) (y k) op

/-- The constraints that a matrix describes. A row names an operation and its result, and a column the operands. -/
def described (M : BitMatrix ν) (op : WordOperation) (i j k : ℕ) : Prop :=
  ∃ u v : Fin (2 ^ ν), u.val = Pairing.pair (Data.key op) i ∧ v.val = Pairing.pair j k ∧ M u v = true

variable {code : List (Constraint ℕ)} {given : Fin a → BitMatrix ν}

/-- The constraints `code` hold at every index, for some guess and some input with correct products and the given
matrices. Only `Allowed` numbers occur. -/
def HasRun (q m : ℕ) (code : List (Constraint ℕ)) (given : Fin a → BitMatrix ν) (Allowed : ℕ → Prop) : Prop :=
  ∃ input guess, Loaded q m given input ∧ (∀ k, Allowed (input k)) ∧ (∀ k, Allowed (guess k)) ∧
    ∀ x < 2 ^ (m + 2 * ν), ∃ y : ℕ → ℕ, (∀ i, Allowed (y i)) ∧ ∀ k ∈ code, k.Holds ⟨ν, input, guess, x⟩ y

/-- If the function `input` answers the look-ups in a loaded table, then it is loaded. -/
theorem TableLoaded.loaded {keys values : Words μ ν} {input : ℕ → ℕ} (le : m ≤ μ)
    (h : TableLoaded q m b given (fun x => number x % 2 ^ (m + 2 * ν)) keys values)
    (isInput : ∀ {questions answers}, LookUp keys values questions answers → ∀ x, answers x = input (questions x)) :
    Loaded q m given input := by
  obtain ⟨segment, -, read, products, matrices⟩ := h
  have cells {j l} (hj : j < a + 3) (hl : l < 2 ^ m) (u v) : segment j (.ofNat μ l, u, v) = cell m input j l u v := by
    obtain ⟨_, -, _, -, rfl, rfl, lookUp⟩ := read j hj
    simp only [isInput lookUp, Pi.add_apply, number_mod, cell, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl,
      Nat.mod_eq_of_lt (hl.trans_le (Nat.pow_le_pow_right Nat.two_pos le))]
  refine ⟨fun l hl u v => ?_, fun j u v => ?_⟩
  · simpa only [cells (show 0 < _ by omega) hl, cells (show 1 < _ by omega) hl, cells (show 2 < _ by omega) hl]
      using products (.ofNat μ l) u v
  · rw [← cells (by omega) (Nat.two_pow_pos m)]
    exact matrices j u v

/-- A transcript contains an accepting run. -/
theorem HasTranscript.hasRun (h : HasTranscript q μ m b (fun op i j k => ⟨op, i, j, k⟩ ∈ code) given) (le : m ≤ μ)
    (few : ∀ k ∈ code, k.result < b ∧ k.first < b ∧ k.second < b) : HasRun q m code given fun _ => True := by
  obtain ⟨_, -, keys, -, values, -, y, -, rfl, increasing, increasing', loaded, steps⟩ := h
  obtain ⟨input, isInput⟩ := increasing.exists_function (values 0)
  obtain ⟨guess, isGuess⟩ := increasing'.exists_function (values 1)
  refine ⟨input, guess, loaded.loaded le isInput, by simp, by simp, fun x lt => ⟨fun i => y i (ofNat x), by simp, ?_⟩⟩
  rintro ⟨op, i, j, k⟩ mem
  have step := steps op i (few _ mem).1 j (few _ mem).2.1 k (few _ mem).2.2 mem
  have index : number (ofNat x : Position μ ν) % 2 ^ (m + 2 * ν) = x := by
    rw [number_ofNat (lt.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))), Nat.mod_eq_of_lt lt]
  cases op with
  | zero | one | logOrder | order => exact congrFun step _
  | index => exact (congrFun step _).trans index
  | add | mul => exact (congrFun step _).symm
  | input => exact isInput step _
  | guess => exact isGuess step _

/-- A table that holds all the segments of a loaded input is loaded. -/
theorem Loaded.tableLoaded {keys : Words μ ν} {input : ℕ → ℕ} (loaded : Loaded q m given input)
    (fits : ∀ k, input k < 2 ^ b) (small : (a + 3) * 2 ^ (m + 2 * ν) ≤ 2 ^ b)
    (lookUp : ∀ questions : Words μ ν, (∀ x, questions x < (a + 3) * 2 ^ (m + 2 * ν)) →
      LookUp keys (input ∘ keys) questions (input ∘ questions)) :
    TableLoaded q m b given (fun x => number x % 2 ^ (m + 2 * ν)) keys (input ∘ keys) := by
  let address (j : ℕ) (x : Position μ ν) := j * 2 ^ (m + 2 * ν) + number x % 2 ^ (m + 2 * ν)
  refine ⟨fun j x => input (address j x), fun _ _ => fits _, fun j hj => ?_, fun l u v => ?_, fun j u v => ?_⟩
  · have inside x : address j x < (a + 3) * 2 ^ (m + 2 * ν) :=
      (Nat.add_lt_add_left (Nat.mod_lt _ (Nat.two_pow_pos _)) _).trans_le (Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ hj)
    have fit : Fit b (address j) := fun x => (inside x).trans_le small
    exact ⟨_, fun x => (Nat.le_add_right ..).trans_lt (fit x), _, fit, rfl, rfl, lookUp _ inside⟩
  · simpa only [address, number_mod, cell] using loaded.products _ (Nat.mod_lt l.toNat (Nat.two_pow_pos m)) u v
  · simpa only [address, number_mod, cell, show (0 : BitVec μ).toNat % 2 ^ m = 0 by simp] using loaded.given j u v

/-- An accepting run on numbers of `b` bits has a transcript, if the tables have room for all its look-ups. -/
theorem HasRun.hasTranscript (h : HasRun q m code given (· < 2 ^ b)) (wide : μ + 2 * ν ≤ b)
    (room : (a + 3 + b) * 2 ^ m ≤ 2 ^ μ) : HasTranscript q μ m b (fun op i j k => ⟨op, i, j, k⟩ ∈ code) given := by
  obtain ⟨input, guess, loaded, inputFits, guessFits, run⟩ := h
  choose y fits holds using fun x : Fin (2 ^ (m + 2 * ν)) => run x x.2
  let index (x : Position μ ν) : Fin (2 ^ (m + 2 * ν)) := ⟨number x % _, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have total : (a + 3) * 2 ^ (m + 2 * ν) + b * 2 ^ (m + 2 * ν) ≤ 2 ^ (μ + 2 * ν) := by
    rw [← Nat.add_mul, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ room
  have positions := Nat.pow_le_pow_right Nat.two_pos wide
  have small : (a + 3) * 2 ^ (m + 2 * ν) ≤ 2 ^ b := by omega
  -- The keys of both tables are the addresses in the segments and the values of the variables.
  let asked := range ((a + 3) * 2 ^ (m + 2 * ν)) ∪ univ.image fun z : Fin b × _ => y z.2 z.1
  obtain ⟨keys, keysFit, increasing, lookUp⟩ := exists_keys (μ := μ) (ν := ν) wide asked
    (fun c h => (mem_union.1 h).elim (fun h => (mem_range.1 h).trans_le small) fun h => by
      obtain ⟨z, -, rfl⟩ := mem_image.1 h
      exact fits ..)
    ((card_union_le ..).trans ((Nat.add_le_add_left card_image_le _).trans (by simpa using total)))
  have valuesFit (t : ℕ) : Fit b ((if t = 0 then input else guess) ∘ keys) := by
    split_ifs
    exacts [fun _ => inputFits _, fun _ => guessFits _]
  refine ⟨fun x => index x, fun x => (Nat.mod_le ..).trans_lt ((number_lt x).trans_le positions), fun _ => keys,
    fun _ => keysFit, _, valuesFit, fun i x => y (index x) i, fun i x => fits .., rfl, increasing, increasing,
    loaded.tableLoaded inputFits small fun _ inside => lookUp input fun x =>
      ⟨mem_union_left _ (mem_range.2 (inside x)), rfl⟩, fun op i _ j hj k _ mem => ?_⟩
  have step x := holds (index x) _ mem
  have isAsked x : y (index x) j ∈ asked := mem_union_right _ (mem_image.2 ⟨(⟨j, hj⟩, index x), mem_univ _, rfl⟩)
  cases op with
  | zero | one | logOrder | order | index => exact funext step
  | add | mul => exact (funext step).symm
  | input => exact lookUp input fun x => ⟨isAsked x, step x⟩
  | guess => exact lookUp guess fun x => ⟨isAsked x, step x⟩

end RigidMatrices
