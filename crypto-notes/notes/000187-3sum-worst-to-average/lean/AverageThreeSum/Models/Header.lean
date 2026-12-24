import AverageThreeSum.Definitions.Algorithms
import Shared.Complexity.WordRAM.Fast.Subroutine
import Shared.LinearAlgebra.GrowthTactic

/-!
# The numbers in front of a program's input

In the statements, a program is told the size of its instance. In the companion note 000076 it is told `N` and the scale, and
this holds even for the solver, whose instances are much smaller than `N`. To pass from one convention to the other, a
program rewrites the header of its input and then runs the given program.
-/

namespace AverageThreeSum
open Complexity.WordRAM Filter

variable {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] {A : ∀ N, X N → Law (Y N)} {old new : ℕ → List ℕ}
  {T T' : ℕ → ℕ}

/-- For all large `N`, one program that is given `header N` before its input carries out `A N` within `T N` steps. -/
def InTimeGiven (header : ℕ → List ℕ) (A : ∀ N, X N → Law (Y N)) (T : ℕ → ℕ) : Prop :=
  ∃ machine : Machine, ∀ᶠ N in atTop, ∀ x, machine.OutputsLaw (header N ++ cells x) ((A N x).map cells) (T N)

theorem InTimeGiven.mono (h : InTimeGiven old A T) (le : ∀ᶠ N in atTop, T N ≤ T' N) : InTimeGiven old A T' :=
  let ⟨machine, runs⟩ := h
  ⟨machine, by filter_upwards [runs, le] with N runs le x using (runs x).mono le⟩

/-- A program can replace `new N` by `old N` at the head of a list in about `T N` steps. -/
def Rewrites (new old : ℕ → List ℕ) (T : ℕ → ℕ) : Prop :=
  ∀ (α : Type) [Stored α] (N : α → ℕ) (rest : α → List ℕ),
    (Fast (fun a => T (N a)) fun a => new (N a) ++ rest a) → Fast (fun a => T (N a)) fun a => old (N a) ++ rest a

/-- An input of one of the lengths in `large`. -/
private structure LargeInput (X : ℕ → Type) (large : Set ℕ) where
  N : ℕ
  isLarge : N ∈ large
  x : X N

/-- Changing the header costs a polylogarithmic factor. The time has to cover rewriting and reading the input, and all
numbers have to be polynomial in `N`. -/
theorem InTimeGiven.rewrite (h : InTimeGiven old A T) (rewrites : Rewrites new old T') (told : ∀ N, N ∈ new N)
    (covers : ∀ᶠ N in atTop, T' N + ((old N).length + (new N).length) + Written.length (X N) ≤ T N)
    (poly : ∃ k, ∀ᶠ N in atTop, ∀ v ∈ T N :: new N, v ≤ N ^ k) :
    ∃ c, InTimeGiven new A fun N => T N * Nat.log 2 N ^ c := by
  obtain ⟨machine, runs⟩ := h
  obtain ⟨k, poly⟩ := poly
  -- Consider only the lengths at which all the hypotheses hold.
  obtain ⟨large, often, holds⟩ := (runs.and (covers.and poly)).exists_mem
  let input (i : LargeInput X large) : List ℕ := new i.N ++ cells i.x
  let _ := Stored.comap input
  have runs (i : LargeInput X large) := (holds _ i.isLarge).1 i.x
  have short (i : LargeInput X large) := List.forall_mem_cons.1 (holds _ i.isLarge).2.2
  have covers (i : LargeInput X large) :
      T' i.N ≤ T i.N ∧ (old i.N ++ cells i.x).length ≤ T i.N ∧ (input i).length ≤ T i.N := by
    have := (holds _ i.isLarge).2.1
    simp only [input, cells, List.length_append, List.length_map, Vector.length_toList]
    omega
  -- The new program rewrites the header and calls the old one as a subroutine.
  have given : Fast (fun i : LargeInput X large => T' i.N) input := Fast.self.same
  have calls := machine.samples ((rewrites _ LargeInput.N (cells ·.x) given).mono fun i => (covers i).1)
    (fun i => (covers i).2.1) runs
  obtain ⟨wrapper, c, wraps⟩ := Samples.exists_machine (input := input) calls (fun i => (covers i).2.2)
    (fun i y possible => by
      obtain ⟨_, rfl⟩ := mem_support_law.1 ((runs i).2 ▸ possible)
      exact machine.program.length_output_le ..)
    ⟨k, fun i => (short i).1.trans
      (Nat.pow_le_pow_left ((le_scale (List.mem_append_left _ (told _))).trans (Nat.le_add_right ..)) k)⟩
  -- The call slows it down by a power of the word length, which is logarithmic.
  have logarithmic : ∀ᶠ N : ℕ in atTop, 2 ≤ Nat.log 2 N ∧ Nat.log 2 (N ^ k + 2) + 1 ≤ Nat.log 2 N ^ 2 := by
    clear * - k
    growth
  refine ⟨2 * c + 1, wrapper, ?_⟩
  filter_upwards [often, logarithmic] with N isLarge ⟨two, logarithmic⟩ x
  let i : LargeInput X large := ⟨N, isLarge, x⟩
  have pos : 0 < T N := (List.length_pos_of_mem (List.mem_append_left _ (told N))).trans_le (covers i).2.2
  have words : scale (input i) ≤ N ^ k := scale_le_iff.2 ⟨(covers i).2.2.trans (short i).1, List.forall_mem_append.2
    ⟨(short i).2, List.forall_mem_map.2 fun b _ => b.toNat_le.trans (le_trans pos (short i).1)⟩⟩
  refine (wraps i _ ?_).1
  calc (T N + 1) * ((scale (input i) + 2).log2 + 1) ^ c ≤ T N * Nat.log 2 N * (Nat.log 2 N ^ 2) ^ c := by
        have := Nat.mul_le_mul_left (T N) two
        have := Nat.log_mono_right (b := 2) (Nat.add_le_add_right words 2)
        exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by rw [Nat.log2_eq_log_two]; omega) c)
    _ = _ := by ring

end AverageThreeSum
