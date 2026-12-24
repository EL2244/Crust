import Shared.Complexity.WordRAM.Hierarchy.Stack
import Shared.Complexity.WordRAM.CompileExpr

/-! # The universal command

The input starts with the length of some straight-line code and then has the code itself. The command repeats this code as
often as it fits into `n ^ e` steps, where `n` is the length of the input, and prints the opposite of the resulting flag. -/

namespace Complexity.WordRAM.Stack

def envOf (e : ℕ) (x : List ℕ) : Env := ⟨x, x.length.log2 + 1, (2 ^ (x.length.log2 + 1)) ^ (e + 3)⟩

/-- The stack and the arrays after `k` instructions. -/
def stateAt (e : ℕ) (x : List ℕ) : ℕ → List ℕ × Mem
  | 0 => ([], fun _ _ => 0)
  | k + 1 => exec (envOf e x) (stateAt e x k) (x.getD (k % x.getD 0 0 + 1) 0)

def diagonal (e : ℕ) (x : List ℕ) : ℕ := 1 - (stateAt e x (x.length ^ e / x.getD 0 0 * x.getD 0 0)).2 0 0

inductive Name | bits | base | top | count | stack | mem
deriving DecidableEq

open Expr

def power (b : Expr Name) : ℕ → Expr Name
  | 0 => const 1
  | k + 1 => power b k * b

@[simp] theorem eval_power (s : State Name) (b : Expr Name) (k : ℕ) : (power b k).eval s = b.eval s ^ k := by
  induction k <;> simp [power, pow_succ, *]

def select (k : Expr Name) : List (Expr Name) → Expr Name
  | [] => const 0
  | a :: l => k.not * a + k.not.not * select (k - const 1) l

theorem eval_select (s : State Name) (k : Expr Name) (l : List (Expr Name)) :
    (select k l).eval s = (l.map (eval s)).getD (k.eval s) 0 := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases h : k.eval s <;> simp [select, ih, h]

def pairing (j i : Expr Name) : Expr Name := (i + j) * (i + j) + j

/-- One instruction of the code. -/
def interpret (e : ℕ) : Cmd Name :=
  let u : Expr Name := input (var .count % input (const 0) + const 1)
  let a : Expr Name := get .stack (var .top)
  let b : Expr Name := get .stack (var .top - const 1)
  let capped (v : Expr Name) := v - (v - power (var .base) (e + 3))
  let push (top v : Expr Name) : Cmd Name := .put .stack (top + const 1) (capped v) ;; .set .top (top + const 1)
  .ite ((u % const 17).eq (const 15)) (push (var .top) (u / const 17)) <|
  .ite ((u % const 17).eq (const 16)) (.put .mem (pairing (u / const 17) a) (capped b) ;; .set .top (var .top - const 2)) <|
  push (var .top - const 2) <| select (u % const 17) <|
    ops.map (op · a b) ++ [input a, get .mem (pairing (u / const 17) a), length, var .bits, var .base]

def universal (e : ℕ) : Cmd Name :=
  .set .bits (const 1) ;; .set .base (const 2) ;;
  .while (length.lt (var .base)).not (.set .bits (var .bits + const 1) ;; .set .base (var .base * const 2)) ;;
  .for .count (power length e / input (const 0) * input (const 0)) (interpret e) ;;
  .print (const 1 - get .mem (const 0))

/-- The state of the command stands for the stack and the arrays `σ`, after at most `k` instructions. -/
structure Stands (x : List ℕ) (k : ℕ) (σ : List ℕ × Mem) (s : State Name) : Prop where
  input : s.input = x
  output : s.output = []
  bits : s.var .bits = x.length.log2 + 1
  base : s.var .base = 2 ^ (x.length.log2 + 1)
  top : s.var .top ≤ k
  stack : ∀ i, s.arr .stack (s.var .top - i) = σ.1.getD i 0
  mem : ∀ j i, s.arr .mem (Compile.address j i) = σ.2 j i

theorem interpret_ends {e k B : ℕ} {x : List ℕ} {σ : List ℕ × Mem} {s : State Name} (h : Stands x k σ s) (lt : k < B)
    (cap : (envOf e x).cap ≤ B) : (interpret e).Ends B s fun s' => s'.var .count = s.var .count ∧ s'.time = s.time ∧
      Stands x (k + 1) (exec (envOf e x) σ (x.getD (s.var .count % x.getD 0 0 + 1) 0)) s' := by
  have top := h.top
  have first := h.stack 0
  have mem := h.mem
  have capped (v c : ℕ) : v - (v - c) = min v c := by omega
  simp only [Nat.sub_zero, Compile.address] at first mem
  simp only [interpret, Cmd.ends_ite, Cmd.ends_seq, Cmd.ends_put, Cmd.ends_set, eval_eq, eval_mod, eval_add, eval_sub, eval_div,
    eval_mul, eval_power, eval_select, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil, pairing, eval,
    NatOp.eval.eq_1, NatOp.eval.eq_2, NatOp.eval.eq_3, NatOp.eval.eq_4, NatOp.eval.eq_5,
    h.input, h.bits, h.base, first, h.stack 1, mem, capped, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  generalize x.getD (s.var .count % x.getD 0 0 + 1) 0 = u
  have push (n v : ℕ) : Stands x (k + 1) (v :: σ.1.drop n, σ.2) ((s.put .stack (s.var .top - n + 1) v).set .top (s.var .top - n + 1)) := by
    refine ⟨h.input, h.output, h.bits, h.base, by simp; omega, ?_, h.mem⟩
    rintro (_ | i)
    · simp
    · simp [show s.var .top - (n + i) ≠ s.var .top - n + 1 by omega, Nat.sub_sub, h.stack]
  refine ⟨fun eq => ?_, fun ne => ⟨fun eq => ?_, fun ne' => ?_⟩⟩ <;>
    refine ⟨(min_le_right ..).trans cap, by simp only [State.put]; omega, rfl, rfl, ?_⟩
  · rw [exec, ite_eq_left eq]
    exact push 0 _
  · rw [exec, ite_eq_right ne, ite_eq_left eq]
    refine ⟨h.input, h.output, h.bits, h.base, by simp; omega, fun i => by simp [Nat.sub_sub, h.stack], fun j i => ?_⟩
    exact if_congr ((and_iff_right rfl).trans Compile.address_inj) rfl (h.mem j i)
  · rw [exec, ite_eq_right ne, ite_eq_right ne']
    exact push 2 _

theorem universal_ends (e : ℕ) (x : List ℕ) : (universal e).Ends (envOf e x).cap (.init x [])
    fun s => s.output = [diagonal e x] ∧ s.time ≤ x.length.log2 + x.length ^ e := by
  have base : 2 ^ (x.length.log2 + 1) ≤ (envOf e x).cap := Nat.le_self_pow (by omega) _
  have fits {k : ℕ} (le : k ≤ x.length.log2) : k + 1 ≤ (envOf e x).cap ∧ 2 ^ (k + 1) ≤ (envOf e x).cap :=
    have h := (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ le)).trans base
    ⟨Nat.lt_two_pow_self.le.trans h, h⟩
  have total : x.length ^ e / x.getD 0 0 * x.getD 0 0 ≤ (envOf e x).cap := (Nat.div_mul_le_self ..).trans
    ((Nat.pow_le_pow_left Nat.lt_log2_self.le e).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)))
  simp only [universal, Cmd.ends_seq, Cmd.ends_set, Cmd.ends_print]
  refine ⟨(fits (Nat.zero_le _)).1, (fits (Nat.zero_le _)).2, .count (fun k s => s =
    { ((State.init x []).set .bits (k + 1)).set .base (2 ^ (k + 1)) with time := k }) x.length.log2 rfl ?_ ?_⟩
  · rintro k lt _ rfl
    have le : 2 ^ (k + 1) ≤ x.length := (Nat.le_log2 fun eq => by simp [eq] at lt).1 lt
    simp only [Cmd.ends_seq, Cmd.ends_set]
    exact ⟨by simp [State.init, le], (fits lt).1, (fits lt).2, State.ext rfl (funext fun v => by cases v <;> rfl) rfl rfl rfl rfl⟩
  rintro _ rfl
  refine ⟨by simp [State.init, Nat.lt_log2_self], .for (fun k s => Stands x k (stateAt e x k) s ∧ s.time = x.length.log2 + k) _ total
    ⟨⟨rfl, rfl, rfl, rfl, le_rfl, fun _ => rfl, fun _ _ => rfl⟩, rfl⟩ (fun k s h => by simp [h.1.input]) ?_ ?_⟩
  · rintro k lt s ⟨h, time⟩ rfl
    refine (interpret_ends (s := s.tick) { h with } (lt.trans_le total) le_rfl).mono ?_
    rintro s' ⟨count, time', h'⟩
    exact ⟨count, { h' with }, time'.trans (congrArg (· + 1) time)⟩
  · rintro s ⟨h, time⟩
    exact ⟨by rw [h.output, diagonal, ← h.mem]; rfl, time.trans_le (Nat.add_le_add_left (Nat.div_mul_le_self ..) _)⟩

end Complexity.WordRAM.Stack
