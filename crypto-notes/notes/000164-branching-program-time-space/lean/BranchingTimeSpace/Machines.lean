import BranchingTimeSpace.Programs
import BranchingTimeSpace.LowerBound
import Shared.Complexity.Definitions.WordRAM
import Shared.LinearAlgebra.Logb

/-!
# Machines and trees are branching programs (Section 1)

The lower bound holds for the word RAM of the shared library and for local decision trees.
-/

namespace BranchingTimeSpace

open Complexity Function

variable {ι : Type}

/-- A machine with configurations `C` reads one bit in each step. A program with space `S` follows it as long as its
configurations are among `2 ^ S` that were named beforehand. -/
theorem exists_program_of_machine {C K : Type} [Fintype K] [Nonempty K] (code : K → C) (query : C → ι) (next : C → Bit → C)
    (start : C) (output : C → Bit) (T : ℕ) {S : ℕ} (space : Fintype.card K ≤ 2 ^ S) :
    ∃ P : Program ι, P.RunsIn T S ∧ ∀ (x : ι → Bit) (state : ℕ → C), state 0 = start →
      (∀ t, state (t + 1) = next (state t) (x (query (state t)))) → (∀ t ≤ T, state t ∈ Set.range code) →
        P.eval x = output (state T) := by
  let step : Layer ι K := ⟨fun k => query (code k), fun k b => invFun code (next (code k) b)⟩
  obtain ⟨P, runs, eval⟩ := exists_program (.replicate T step) (invFun code start) (fun k => output (code k)) space
  refine ⟨P, by simpa using runs, fun x state zero succ named => ?_⟩
  have follows (t) (h : t ≤ T) : code (run (.replicate t step) x (invFun code start)) = state t := by
    induction t with
    | zero => exact zero ▸ invFun_eq (named 0 h)
    | succ t ih =>
      rw [List.replicate_succ', run_append]
      simp only [run, step]
      rw [ih (by omega), ← succ]
      exact invFun_eq (named _ h)
  rw [eval, follows T le_rfl]

open WordRAM in
/-- A word RAM that answers `b` within `T` steps and `s` words of `w` bits, on an input with one bit in each word, is a
program with time `T`. Its space is that of the memory and of `a` registers, and `log (T + 1)` bits for the place in the
stream `r` of random words. -/
theorem ram_program (p : WordRAM.Program) : ∃ a : ℕ,
    ∀ {ι : Type} [Inhabited ι] {n : ℕ} (source : Fin n → ι) (w s T S : ℕ) (r : List ℕ),
      a * (T + 1) * 2 ^ (w * (s + a)) ≤ 2 ^ S → ∃ P : Program ι, P.RunsIn T S ∧ ∀ (x : ι → Bit) (b : Bit),
        let input := List.ofFn fun i => (x (source i)).val
        p.UsesSpace w input r s → p.Outputs w input r [b.val] T → P.eval x = b := by
  -- Registers that are written and targets of jumps have numbers below `m`.
  let target : Instr → ℕ
    | .const d _ | .op _ d _ _ | .load d _ | .input d _ | .length d | .draw d | .jumpIfZero _ d => d
    | _ => 0
  obtain ⟨m, long, bound⟩ : ∃ m, p.length < m ∧ ∀ i ∈ p, target i < m :=
    ⟨p.length + (p.map target).sum + 1, by omega, fun i h => by
      have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := target) h); omega⟩
  refine ⟨3 * m, fun {ι} _ {n} source w s T S r space => ?_⟩
  let code (k : Fin m × Fin (T + 1) × Option Bit × (Fin m → Fin (2 ^ w)) × (Fin s → Fin (2 ^ w))) : Config w :=
    ⟨k.1, fun d => if h : d < m then .ofFin (k.2.2.2.1 ⟨d, h⟩) else 0,
      fun i => if h : i.toNat < s then .ofFin (k.2.2.2.2 ⟨_, h⟩) else 0, r.drop k.2.1, k.2.2.1.toList.map ZMod.val⟩
  let query (c : Config w) : ι := match p[c.pc]? with
    | some (.input _ a) => if h : (c.reg a).toNat < n then source ⟨_, h⟩ else default
    | _ => default
  let next (c : Config w) (b : Bit) : Config w := match p[c.pc]? with
    | some i => i.exec (.replicate n b.val) c
    | none => c
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨P, runs, eval⟩ := exists_program_of_machine code query next (p.run w [] r 0) (fun c => c.output.headD 0) T
    (S := S) (le_trans (by
      have : 2 ^ (w * (s + m)) ≤ 2 ^ (w * (s + 3 * m)) := by gcongr <;> omega
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, ZMod.card, Fintype.card_fun, ← pow_mul, ← pow_add]
      calc _ = 3 * m * (T + 1) * 2 ^ (w * (s + m)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ this) space)
  refine ⟨P, runs, fun x b => ?_⟩
  intro input small outputs
  have step (t) : p.run w input r (t + 1) = next (p.run w input r t) (x (query (p.run w input r t))) := by
    simp only [WordRAM.Program.run, next, query]
    cases p[(p.run w input r t).pc]? with
    | none => rfl
    | some i =>
      cases i with
      | input d a => by_cases h : ((p.run w input r t).reg a).toNat < n <;> simp [Instr.exec, input, h, List.getD_eq_getElem?_getD]
      | length d => simp [Instr.exec, input]
      | _ => rfl
  have keeps (t) : (p.run w input r t).pc < m ∧ (∀ d, m ≤ d → (p.run w input r t).reg d = 0) ∧
      ∃ k ≤ t, (p.run w input r t).stream = r.drop k := by
    induction t with
    | zero => exact ⟨by simp only [WordRAM.Program.run]; omega, fun _ _ => rfl, 0, le_rfl, rfl⟩
    | succ t ih =>
      obtain ⟨pc, reg, k, hk, stream⟩ := ih
      rw [WordRAM.Program.run]
      cases h : p[(p.run w input r t).pc]? with
      | none => exact ⟨pc, reg, k, by omega, stream⟩
      | some i =>
        have inside := (List.getElem?_eq_some_iff.1 h).1
        have below := bound i (List.mem_of_getElem? h)
        cases i with
        | draw d => exact ⟨by grind [Instr.exec, Config.assign], by grind [Instr.exec, Config.assign], k + 1, by omega,
            by simp [Instr.exec, stream]⟩
        | _ => exact ⟨by grind [Instr.exec, Config.assign], by grind [Instr.exec, Config.assign], k, by omega, stream⟩
  have grows (t k) : (p.run w input r t).output <+: (p.run w input r (t + k)).output := by
    induction k with
    | zero => rfl
    | succ k ih =>
      refine ih.trans ?_
      rw [← add_assoc, WordRAM.Program.run]
      cases p[(p.run w input r (t + k)).pc]? with
      | none => rfl
      | some i => cases i <;> simp [Instr.exec, Config.assign]
  rw [eval x (p.run w input r) rfl step fun t h => ?_, outputs.2]
  · simp
  obtain ⟨pc, reg, k, hk, stream⟩ := keeps t
  obtain ⟨o, output⟩ : ∃ o : Option Bit, o.toList.map ZMod.val = (p.run w input r t).output := by
    have := grows t (T - t)
    rw [Nat.add_sub_cancel' h, outputs.2, List.prefix_cons_iff] at this
    obtain nothing | ⟨l, all, rest⟩ := this
    exacts [⟨none, nothing.symm⟩, ⟨some b, by rw [all, List.prefix_nil.1 rest]; rfl⟩]
  refine ⟨(⟨_, pc⟩, ⟨k, by omega⟩, o, fun d => ((p.run w input r t).reg d).toFin,
    fun i => ((p.run w input r t).mem (.ofNat w i)).toFin), ?_⟩
  have memory := small t
  simp only [code, output, ← stream]
  generalize p.run w input r t = c at *
  congr 1
  · funext d; split_ifs with h
    exacts [rfl, (reg d (by omega)).symm]
  · funext i; split_ifs with h
    exacts [by simp, (memory i (by omega)).symm]

open Real in
/-- So the lower bound holds for a word RAM with random words, in whatever order the bits of the factors are listed. -/
theorem ram_time : ∃ c > (0 : ℝ), ∀ p : WordRAM.Program, ∃ a : ℕ,
    ∀ (N : ℕ) [NeZero N] (β : FieldBasis N) {n : ℕ} (source : Fin n → Position N) (w s T S : ℕ) (coins : Law (List ℕ)),
      a * (T + 1) * 2 ^ (w * (s + a)) ≤ 2 ^ S → 1 ≤ S → S ≤ c * (5 * N) →
        (∀ x, let input := List.ofFn fun i => (x (source i)).val
          2 / 3 ≤ coins.pr fun r => p.UsesSpace w input r s ∧ p.Outputs w input r [(prodBit β x).val] T) →
          5 * N * logb 2 (5 * N / S) / 1000 ≤ T := by
  obtain ⟨c, c_pos, bound⟩ := tradeoff (1 / 6) (by norm_num)
  refine ⟨c, c_pos, fun p => ?_⟩
  obtain ⟨a, simulate⟩ := ram_program p
  refine ⟨a, fun N _ β _ source w s T S coins space hS small computes => ?_⟩
  choose P runs eval using fun r => simulate source w s T S r space
  refine bound N β T S (coins.map P) (Nat.one_le_cast.2 hS) small (fun _ drawn => ?_) (Randomized.Computes.le_success fun x => ?_)
  · obtain ⟨r, -, rfl⟩ := Law.mem_support_map.1 drawn
    exact runs r
  · exact (computes x).trans (coins.pr_mono fun r h => eval r x _ h.1 h.2)

/-- A tree of depth `d` asks questions about `ℓ + 1` positions each. The positions and the question depend on the answers
`a` so far. It is a program with time `d(ℓ + 1)` and space `d + ℓ + 1`. -/
theorem tree_program {d ℓ : ℕ} (place : Fin d → (Fin d → Bit) → Fin (ℓ + 1) → ι)
    (question : Fin d → (Fin d → Bit) → (Fin (ℓ + 1) → Bit) → Bit) (output : (Fin d → Bit) → Bit) :
    ∃ P : Program ι, P.RunsIn (d * (ℓ + 1)) (d + (ℓ + 1)) ∧ ∀ x, P.eval x =
      output ((List.finRange d).foldl (fun a i => update a i (question i a fun j => x (place i a j))) 0) := by
  let V := (Fin d → Bit) × (Fin (ℓ + 1) → Bit)
  let store (i : Fin d) (j : Fin (ℓ + 1)) : Layer ι V := ⟨fun v => place i v.1 j, fun v b => (v.1, update v.2 j b)⟩
  let ask (i : Fin d) : List (Layer ι V) := (List.finRange ℓ).map (fun j => store i j.succ) ++
    [⟨fun v => place i v.1 0, fun v b => (update v.1 i (question i v.1 (update v.2 0 b)), 0)⟩]
  have stores (i x a) (l : List (Fin ℓ)) (u) : run (l.map fun j => store i j.succ) x (a, u) =
      (a, fun j => if j ∈ l.map Fin.succ then x (place i a j) else u j) := by
    induction l generalizing u with
    | nil => simp [run]
    | cons k l ih => exact (ih _).trans (congrArg _ (funext fun j => by by_cases h : j = k.succ <;> simp [store, h]))
  have asks (x) (l : List (Fin d)) (a) : run (l.flatMap ask) x (a, 0) =
      (l.foldl (fun a i => update a i (question i a fun j => x (place i a j))) a, 0) := by
    induction l generalizing a with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, run_append, List.foldl_cons, ← ih, run_append, stores]
      simp only [run]
      congr 4
      funext j
      cases j using Fin.cases <;> simp
  obtain ⟨P, runs, eval⟩ := exists_program ((List.finRange d).flatMap ask) (0, 0) (fun v => output v.1) (S := d + (ℓ + 1))
    (by simp [V, pow_add])
  exact ⟨P, by simpa [ask, List.length_flatMap] using runs, fun x => by rw [eval, asks]⟩

open Real in
/-- Time `dℓ` and space `d + ℓ` suffice for the product only if `d = Ω((n/ℓ) log ℓ)`, for large `ℓ ≤ n ^ (1 - δ)`. -/
theorem tree_depth {δ : ℝ} (hδ : 0 < δ) : ∃ c > (0 : ℝ), ∃ ℓ₀ : ℝ,
    ∀ (N : ℕ) [NeZero N] (β : FieldBasis N) (d ℓ : ℝ) (R : Randomized (Position N)),
      let n : ℝ := 5 * N
      ℓ₀ ≤ ℓ → ℓ ≤ n ^ (1 - δ) → 0 ≤ d → R.RunsIn (d * ℓ) (d + ℓ) → R.Computes (prodBit β) → c * (n / ℓ * logb 2 ℓ) ≤ d := by
  obtain ⟨c, c_pos, bound⟩ := tradeoff (1 / 6) (by norm_num)
  obtain ⟨γ, γ_pos, γ_le, γ_half⟩ : ∃ γ > (0 : ℝ), γ ≤ δ ∧ γ ≤ 1 / 2 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨γ / 2000, by positivity, (4 + 2 / c) ^ γ⁻¹, ?_⟩
  intro N _ β d ℓ R n large small hd runs computes
  have one_le_N : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (NeZero.pos N)
  have one_le_n : 1 ≤ n := by unfold n; linarith
  have c_inv : 0 < 2 / c := by positivity
  have one_le_ℓ : 1 ≤ ℓ := (one_le_rpow (by linarith) (by positivity)).trans large
  -- With `y = ℓ ^ γ` we have `ℓ ≤ n / y`. Either `d ≥ n / y`, which is enough, or the space is at most `2n / y`.
  obtain ⟨y, hy⟩ : ∃ y, y = ℓ ^ γ := ⟨_, rfl⟩
  have y_large : 4 + 2 / c ≤ y := by
    rw [hy, ← rpow_inv_rpow (x := 4 + 2 / c) (by linarith) γ_pos.ne']
    exact rpow_le_rpow (by positivity) large γ_pos.le
  have y_pos : 0 < y := by linarith
  have square : y * y ≤ ℓ := by
    rw [hy, ← rpow_add (by linarith)]
    exact (rpow_le_rpow_of_exponent_le one_le_ℓ (by linarith)).trans_eq (rpow_one ℓ)
  have local_small : ℓ * y ≤ n :=
    calc ℓ * y ≤ n ^ (1 - δ) * n ^ δ := by
          refine mul_le_mul small (hy.trans_le ((rpow_le_rpow_of_exponent_le one_le_ℓ γ_le).trans ?_)) y_pos.le (by positivity)
          exact rpow_le_rpow (by linarith) (small.trans (rpow_le_self_of_one_le one_le_n (by linarith))) hδ.le
      _ = n := by rw [← rpow_add (by linarith)]; simp
  have goal : γ / 2000 * (n / ℓ * logb 2 ℓ) = n * logb 2 y / 2000 / ℓ := by
    rw [hy, logb_rpow_eq_mul_logb_of_pos (by linarith)]; ring
  rw [goal, div_le_iff₀ (by linarith)]
  obtain deep | shallow := le_total n (d * y)
  · have : logb 2 y ≤ 2 * y := by
      rw [logb, div_le_iff₀ (log_pos one_lt_two)]
      nlinarith [log_le_self y_pos.le, log_two_gt_d9]
    calc n * logb 2 y / 2000 ≤ d * y * (2 * y) / 2000 := by gcongr; exact logb_nonneg one_lt_two (by linarith)
      _ ≤ d * ℓ := by nlinarith [mul_le_mul_of_nonneg_left square hd, mul_nonneg hd (mul_self_nonneg y)]
  · have ratio : y / 2 ≤ n / (d + ℓ) := by rw [le_div_iff₀ (by linarith)]; linarith
    have space : d + ℓ ≤ c * n := by
      have : 2 / c * (d + ℓ) ≤ 2 * n := by nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ c_pos] at this
      linarith
    have slow : n * logb 2 (n / (d + ℓ)) / 1000 ≤ d * ℓ := bound N β _ _ R (by linarith) space runs computes.le_success
    have close := logb_le_logb_of_le one_lt_two (by linarith) ratio
    have two : (2 : ℕ) ≤ logb 2 y := (le_logb_iff_pow_le one_lt_two y_pos).2 (by linarith)
    rw [logb_div y_pos.ne' two_ne_zero, logb_self_eq_one one_lt_two] at close
    push_cast at two
    nlinarith

end BranchingTimeSpace
