import Shared.Complexity.WordRAM.Basic

/-! # Ignoring the high bits of the input

A certificate may consist of any words, even ones so large that the verifier cannot calculate with them. So the verifier reduces every
word that it reads modulo a power of `n`, the first entry of its input. -/

namespace RamLinearTime.Truncate

open Complexity.WordRAM

/-- The two instructions that stand for one, in a program that begins at the position `start`. Register 0 holds the modulus, and
the other registers move up by one. -/
def pair (start : ℕ) (i : Instr) : Instr × Instr :=
  let idle : Instr := .op .or 0 0 0
  match i with
  | .input d a => (.input (d + 1) (a + 1), .op .mod (d + 1) (d + 1) 0)
  | .const d c => (idle, .const (d + 1) c)
  | .op o d a b => (idle, .op o (d + 1) (a + 1) (b + 1))
  | .load d a => (idle, .load (d + 1) (a + 1))
  | .store a b => (idle, .store (a + 1) (b + 1))
  | .length d => (idle, .length (d + 1))
  | .draw d => (idle, .draw (d + 1))
  | .print a => (idle, .print (a + 1))
  | .jumpIfZero a target => (idle, .jumpIfZero (a + 1) (start + 2 * target))

/-- Read `n`, square it `k` times, and go on as `p` does. -/
def program (p : Program) (k : ℕ) : Program :=
  (.input 0 0 :: List.replicate k (.op .mul 0 0 0)) ++ p.flatMap fun i => [(pair (k + 1) i).1, (pair (k + 1) i).2]

variable {p : Program} {k w R : ℕ} {x : List ℕ}

theorem getElem?_program (j : ℕ) : (program p k)[k + 1 + 2 * j]? = p[j]?.map (fun i => (pair (k + 1) i).1) ∧
    (program p k)[k + 1 + 2 * j + 1]? = p[j]?.map fun i => (pair (k + 1) i).2 := by
  rw [program, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp; omega), List.length_cons,
    List.length_replicate, Nat.add_assoc (k + 1), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  induction p generalizing j with
  | nil => exact ⟨rfl, rfl⟩
  | cons i p ih =>
    rcases j with _ | j
    exacts [⟨rfl, rfl⟩, ih j]

/-- The configuration that stands for `c` when the modulus is `R`. -/
def lift (k R : ℕ) (c : Config w) : Config w :=
  { c with pc := k + 1 + 2 * c.pc, reg := fun | 0 => .ofNat w R | r + 1 => c.reg r }

theorem run_start (n : ℕ) : (program p k).run w (n :: x) [] (k + 1) = lift k (n ^ 2 ^ k) ⟨0, fun _ => 0, fun _ => 0, [], []⟩ := by
  suffices ∀ j ≤ k, (program p k).run w (n :: x) [] (j + 1) = lift j (n ^ 2 ^ j) ⟨0, fun _ => 0, fun _ => 0, [], []⟩ from this k le_rfl
  intro j le
  induction j with
  | zero =>
    simp only [Program.run, program, List.cons_append, List.getElem?_cons_zero, Instr.exec, Config.assign, lift]
    congr
    ext1 (_ | r) <;> simp
  | succ j ih =>
    have fetch : (program p k)[j + 1]? = some (.op .mul 0 0 0) := by
      rw [program, List.getElem?_append_left (by simpa using le)]
      simp [show j < k from le]
    rw [Program.run_succ, ih (by omega)]
    simp only [Program.next, lift, Nat.mul_zero, Nat.add_zero, fetch, Instr.exec, Config.assign]
    congr
    ext1 (_ | r) <;> simp [Op.eval, pow_succ, pow_mul, BitVec.ofNat_mul]

theorem next_next_lift (fits : R < 2 ^ w) (words : ∀ a ∈ x, a < 2 ^ w) (c : Config w) :
    (program p k).next x ((program p k).next x (lift k R c)) = lift k R (p.next (x.map (· % R)) c) := by
  obtain ⟨first, second⟩ := getElem?_program (p := p) (k := k) c.pc
  have read (i : ℕ) : BitVec.ofNat w (x.getD i 0) % .ofNat w R = .ofNat w ((x.map (· % R)).getD i 0) := by
    rcases eq : x[i]? with _ | a
    · simp [eq]
    have lt := words a (List.mem_of_getElem? eq)
    simp [eq, ← BitVec.toNat_inj, Nat.mod_eq_of_lt, fits, lt, (Nat.mod_le a R).trans_lt lt]
  rcases eq : p[c.pc]? with _ | i <;> simp only [eq, Option.map] at first second
  · simp only [Program.next, lift, first, eq]
  have registers (f g : ℕ → BitVec w) : f = g ↔ f 0 = g 0 ∧ ∀ r, f (r + 1) = g (r + 1) :=
    funext_iff.trans Nat.and_forall_add_one.symm
  cases i <;> simp only [Program.next, lift, first, second, eq, pair, Instr.exec, Config.assign, Config.mk.injEq, and_true] <;>
    simp +arith [registers, Op.eval.eq_7, Op.eval.eq_5, -List.getD_eq_getElem?_getD, read]
  case jumpIfZero => split_ifs <;> omega
  all_goals simp +contextual

end Truncate

theorem map_mod_of_lt {l : List ℕ} {R : ℕ} (h : ∀ a ∈ l, a < R) : l.map (· % R) = l :=
  (List.map_congr_left fun a mem => Nat.mod_eq_of_lt (h a mem)).trans l.map_id

open Complexity.WordRAM in
/-- At twice the cost, a program can be made to read its input modulo `n ^ 2 ^ k`. -/
theorem exists_truncating (p : Program) (k : ℕ) : ∃ p' : Program, ∀ {w n t : ℕ} {x y : List ℕ}, n ^ 2 ^ k < 2 ^ w →
    (∀ a ∈ n :: x, a < 2 ^ w) → p.Outputs w ((n :: x).map (· % n ^ 2 ^ k)) [] y t → p'.Outputs w (n :: x) [] y (k + 1 + 2 * t) := by
  refine ⟨Truncate.program p k, fun {w n t x y} fits words ⟨halted, output⟩ => ?_⟩
  have follows (t : ℕ) : (Truncate.program p k).run w (n :: x) [] (k + 1 + 2 * t) =
      Truncate.lift k (n ^ 2 ^ k) (p.run w ((n :: x).map (· % n ^ 2 ^ k)) [] t) := by
    induction t with
    | zero => exact Truncate.run_start n
    | succ t ih => rw [Program.run_succ (t := t), ← Truncate.next_next_lift fits words, ← ih]; rfl
  rw [Program.Outputs, follows]
  exact ⟨List.getElem?_eq_none_iff.1 ((Truncate.getElem?_program _).1.trans (by rw [List.getElem?_eq_none halted]; rfl)), output⟩

end RamLinearTime
