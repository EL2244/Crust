import Mathlib

/-!
# Logarithmic space without machines

A number that is polynomial in the length of the input has logarithmically many digits. So a machine can evaluate, in logarithmic
space, any function that is built from the bits of the input by loops whose values stay polynomially bounded. This file defines
that class of functions. `Calculus` has the rules for working with it, and `Machines` builds the Turing machines.
-/

namespace MonotoneMatching

/-- The input string, and the values of the variables `0, 1, 2, …`. -/
structure Env where
  input : List Bool
  var : ℕ → ℕ

/-- The variables `k` and `k + 1` receive the values `i` and `v`. -/
def Env.bind (e : Env) (k i v : ℕ) : Env := ⟨e.input, fun j => if j = k then i else if j = k + 1 then v else e.var j⟩

/-- The length of the input and the first `k` variables are at most `B`. -/
structure Env.Below (e : Env) (k B : ℕ) : Prop where
  two_le : 2 ≤ B
  input : e.input.length ≤ B
  var : ∀ i < k, e.var i ≤ B

/-- `f` is bounded by a polynomial in the length of the input and the first `k` variables. -/
def Env.PolyBounded (k : ℕ) (f : Env → ℕ) : Prop := ∃ c, ∀ e B, e.Below k B → f e ≤ B ^ c

/-- The value after `n` rounds of a loop. The step sees the number of the round and the present value. -/
def loop (start : ℕ) (step : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => start
  | i + 1 => step i (loop start step i)

/-- `LogFun k f` says that `f` is computed from the input and the first `k` variables by polynomially bounded loops. -/
inductive LogFun : ℕ → (Env → ℕ) → Prop
  | zero {k} : LogFun k fun _ => 0
  | var (k) : LogFun (k + 1) fun e => e.var k
  | length {k} : LogFun k fun e => e.input.length
  | mono {k k' f} : LogFun k f → k ≤ k' → LogFun k' f
  | succ {k f} : LogFun k f → LogFun k fun e => f e + 1
  | bit {k f} : LogFun k f → LogFun k fun e => if e.input[f e]? = some true then 1 else 0
  | bounded_loop {k start step n b} : LogFun k start → LogFun (k + 2) step → LogFun k n → Env.PolyBounded k b →
      (∀ e, ∀ i ≤ n e, loop (start e) (fun i v => step (e.bind k i v)) i ≤ b e) →
      LogFun k fun e => loop (start e) (fun i v => step (e.bind k i v)) (n e)

variable {k : ℕ} {f g : Env → ℕ}

theorem Env.Below.pow_le_pow {e : Env} {B c c' : ℕ} (h : e.Below k B) (le : c ≤ c') : B ^ c ≤ B ^ c' :=
  Nat.pow_le_pow_right (by have := h.two_le; omega) le

theorem Env.PolyBounded.add (hf : Env.PolyBounded k f) (hg : Env.PolyBounded k g) : Env.PolyBounded k fun e => f e + g e := by
  obtain ⟨c, hf⟩ := hf
  obtain ⟨d, hg⟩ := hg
  refine ⟨c + d + 1, fun e B h => ?_⟩
  have := (hf e B h).trans (h.pow_le_pow (Nat.le_add_right c d))
  have := (hg e B h).trans (h.pow_le_pow (Nat.le_add_left d c))
  calc f e + g e ≤ B ^ (c + d) * 2 := by omega
    _ ≤ B ^ (c + d) * B := Nat.mul_le_mul_left _ h.two_le

theorem Env.PolyBounded.mul (hf : Env.PolyBounded k f) (hg : Env.PolyBounded k g) : Env.PolyBounded k fun e => f e * g e :=
  let ⟨c, hf⟩ := hf
  let ⟨d, hg⟩ := hg
  ⟨c + d, fun e B h => Nat.pow_add B c d ▸ Nat.mul_le_mul (hf e B h) (hg e B h)⟩

theorem LogFun.polyBounded (h : LogFun k f) : Env.PolyBounded k f := by
  induction h with
  | zero => exact ⟨0, fun _ _ _ => Nat.zero_le _⟩
  | var k => exact ⟨1, fun e B h => by simpa using h.var k k.lt_succ_self⟩
  | length => exact ⟨1, fun e B h => by simpa using h.input⟩
  | mono _ le ih => exact ih.imp fun c hc e B h => hc e B ⟨h.two_le, h.input, fun i hi => h.var i (hi.trans_le le)⟩
  | succ _ ih => exact ih.add ⟨0, fun _ _ _ => le_rfl⟩
  | bit => exact ⟨0, fun _ _ _ => by dsimp only; split <;> simp⟩
  | bounded_loop _ _ _ poly small => exact poly.imp fun c hc e B h => (small e _ le_rfl).trans (hc e B h)

/-- The variables from `k` on do not matter. -/
theorem LogFun.eq_of_agree (h : LogFun k f) {e e' : Env} (input : e.input = e'.input) (var : ∀ i < k, e.var i = e'.var i) :
    f e = f e' := by
  induction h generalizing e e' with
  | zero => rfl
  | var k => exact var k k.lt_succ_self
  | length => exact congrArg _ input
  | mono _ le ih => exact ih input fun i hi => var i (hi.trans_le le)
  | succ _ ih => exact congrArg (· + 1) (ih input var)
  | bit _ ih => simp only [ih input var, input]
  | @bounded_loop k _ step _ _ _ _ _ _ _ start_eq step_eq n_eq =>
    have (i v : ℕ) : step (e.bind k i v) = step (e'.bind k i v) := step_eq input fun j _ => by grind [Env.bind]
    simp only [start_eq input var, n_eq input var, this]

end MonotoneMatching
