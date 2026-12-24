import PlantedClique.Tradeoff.Roots
import Shared.Complexity.Machines.OnePass
import Shared.Complexity.Timed.Linear
import Shared.Cryptography.Definitions.Algorithms

/-!
# Polynomial time at a root is linear time

A machine first replaces `n` in its input by a root of `n`, in a constant number of passes. A polynomial-time machine
that runs on the result then takes time O(n), if the root is high enough. The calculus of polynomial time does not see
exponents, so here we use the shared library's `InTime x y T`. It says that one machine turns each word `x i` into `y i`
in time O(T i).
-/

namespace PlantedClique

open Complexity Cryptography Filter

/-! ## Codes -/

theorem length_encode_nat (n : ℕ) : (encode n).length = 2 * n + 1 := (codeLength_eq_size n).trans (size_enc_nat n)

/-- The code of a pair is the bit `true`, followed by the codes of the two parts. -/
theorem encode_pair {X Y : Type} [Coded X] [Coded Y] (x : X) (y : Y) : encode (x, y) = true :: (encode x ++ encode y) :=
  rfl

theorem codeLength_pair {X Y : Type} [Coded X] [Coded Y] (x : X) (y : Y) :
    codeLength (x, y) = codeLength x + codeLength y + 1 := by
  simp [codeLength, encode_pair]

/-! ## Further steps that keep the order of the time -/

section

variable {ι : Type} {x y z : ι → List Bool} {T : ι → ℕ}

/-- One pass over a word, with finitely many states and stacks, takes no longer than it took to write the word. -/
private theorem then_onePass {Q K : Type} [Finite Q] [Finite K] (h : InTime x y T) (pass : OnePass Q K) (start : Q)
    (result : ∀ i, pass.output start (fun _ => []) (y i) = z i) : InTime x z T := by
  obtain ⟨M, runs⟩ := pass.exists_machine start none
  have linear : InTime y z fun i => (y i).length := ⟨M, 4, fun i => result i ▸ (runs (y i)).mono (by lia)⟩
  exact (h.comp linear).mono (.add .rfl h.bigO_length)

/-- Drop the first bit. -/
private theorem then_tail {b : Bool} (h : InTime x (fun i => b :: y i) T) : InTime x y T :=
  let skip : OnePass Bool Unit := fun later b _ => (true, fun _ => .keep, cond later (some b) none)
  then_onePass h skip false fun i => OnePass.output_of_copies (T := skip) (q := true) (fun _ _ => rfl) _ (y i)

/-- Replace the number at the front by the pair of a constant `r` and its root, with one pass for each square root. -/
private theorem then_rescale {n : ι → ℕ} (h : InTime x (fun i => encode (n i) ++ y i) T) (r j : ℕ) :
    InTime x (fun i => encode (r, root j (n i)) ++ y i) T := by
  have roots : InTime x (fun i => encode (root j (n i)) ++ y i) T := by
    induction j with
    | zero => exact h
    | succ j ih => exact then_onePass ih .sqrt _ fun i => root_succ j (n i) ▸ OnePass.output_sqrt _ (y i)
  simpa only [encode_pair, List.cons_append, List.append_assoc] using (InTime.const (true :: encode r)).append roots

/-- Run a second machine. Every large factor `c` then bounds the time. -/
private theorem then_run (first : InTime x y T) (second : InTime y z T) :
    ∀ᶠ c in atTop, ∃ M : TuringMachine, ∀ i, M.Outputs (x i) (z i) (c * (T i + 1)) := by
  obtain ⟨M, c₀, outputs⟩ := (first.comp second).mono (.add .rfl .rfl)
  filter_upwards [eventually_ge_atTop c₀] with c large
  exact ⟨M, fun i => (outputs i).mono (by rw [mul_add_one]; gcongr)⟩

end

/-! ## Polynomial-time functions of `r` and a root of `n`

Here `r` is a constant that is built into the machine, and the order of the root is chosen before `r`. The statements
hold for all high roots and all large factors `c`, so that one choice serves for several functions. -/

/-- A polynomial-time function of a constant and a high root of `n` takes time O(n). -/
theorem linearTime_at_root {Y : Type} [Coded Y] {f : ℕ × ℕ → Y} (hf : PolyTime f) : ∀ᶠ j in atTop, ∀ r, ∀ᶠ c in atTop,
    ∃ M : TuringMachine, M.ComputesIn (fun n => f (r, root j n)) fun n => c * (n + 1) := by
  obtain ⟨N, d, computes⟩ := hf
  have polynomial : PBound enc fun p : ℕ × ℕ => (codeLength p + 1) ^ d := by
    simpa only [codeLength_eq_size] using (PBound.size.add (.const 1)).pow d
  have read : InTime (fun n : ℕ => encode n) (fun n => encode n ++ []) fun n => n :=
    (InTime.self.mono ⟨2, by simp [length_encode_nat]⟩).congr (by simp)
  filter_upwards [linear_of_polynomial polynomial] with j time r
  obtain ⟨t, time⟩ := time r
  exact then_run (then_rescale read r j) ⟨N, t, fun n => by simpa using (computes (r, root j n)).mono (time n)⟩

/-- The same holds for a function with a further argument, whose length is at most a polynomial `b`. -/
theorem linearTime_at_root_of_short {X Y : ℕ × ℕ → Type} [∀ p, Coded (X p)] [∀ p, Coded (Y p)] {f : ∀ p, X p → Y p}
    (hf : Efficient f) {b : ℕ × ℕ → ℕ} (hb : PBound enc b) : ∀ᶠ j in atTop, ∀ r, ∀ᶠ c in atTop,
      ∃ M : TuringMachine, ∀ n (x : X (r, root j n)), codeLength x ≤ b (r, root j n) →
        M.Outputs (encode (n, x)) (encode (f _ x)) (c * (n + 1)) := by
  obtain ⟨N, d, computes⟩ := hf
  have polynomial : PBound enc fun p => (codeLength p + b p + 1 + 1) ^ d := by
    simpa only [codeLength_eq_size] using ((PBound.size.add hb).add (.const 2)).pow d
  -- At a high root, both the length of the argument and the time of `N` are O(n).
  filter_upwards [linear_of_polynomial hb, linear_of_polynomial polynomial] with j length time r
  obtain ⟨l, length⟩ := length r
  obtain ⟨t, time⟩ := time r
  let Input := Σ n, {x : X (r, root j n) // codeLength x ≤ b (r, root j n)}
  let given : Input → List Bool := fun ⟨n, x, _⟩ => encode (n, x)
  let rescaled : Input → List Bool := fun ⟨n, x, _⟩ => encode ((r, root j n), x)
  have read : InTime given given Sigma.fst := by
    refine InTime.self.mono ⟨l + 2, fun ⟨n, x, short⟩ => ?_⟩
    simp only [given, encode_pair, List.length_cons, List.length_append, length_encode_nat]
    linarith [show (encode x).length ≤ l * n + l from short.trans (length n)]
  have run : InTime rescaled (fun ⟨_, x, _⟩ => encode (f _ x)) Sigma.fst := by
    refine ⟨N, t, fun ⟨n, x, short⟩ => (computes ⟨_, x⟩).mono ?_⟩
    calc (codeLength ((r, root j n), x) + 1) ^ d
        ≤ (codeLength (r, root j n) + b (r, root j n) + 1 + 1) ^ d := by rw [codeLength_pair]; gcongr
      _ ≤ t * n + t := time n
  filter_upwards [then_run ((then_rescale (then_tail (b := true) read) r j).cons true) run] with c ⟨M, runs⟩
  exact ⟨M, fun n x short => runs ⟨n, x, short⟩⟩

end PlantedClique
