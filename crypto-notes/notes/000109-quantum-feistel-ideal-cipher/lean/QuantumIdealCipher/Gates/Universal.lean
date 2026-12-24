import QuantumIdealCipher.Gates.SharedMemory
import QuantumIdealCipher.Gates.Ciphers
import QuantumIdealCipher.Statements

/-! # One efficient simulator for any number of queries

Its circuit number `j` enlarges the table and the pool, and then runs the compiled simulator for a table with `O(j)`
cells. Up to the errors in rolling the dice, these circuits are the simulator of `growing_simulator_close`. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity Sim Growing
set_option synthInstance.maxSize 4096
variable {α : Type} [Coded α] {net : α → Network} [∀ a, Coded (net a).Key] {n : α → ℕ}

/-- The memory is enlarged, and the work registers are set aside, in polynomial time. -/
theorem Growing.pregisters {N : α × ℕ → ℕ} (hnet : PNetwork enc net) (hn : PTime enc n) (hN : PTime enc N) (c : ℕ) :
    Growth.PRegisters (M := fun a j => Lasting (net a) (((net a).r + 1) * j) (c * j ^ 3) (n a))
      (A := fun a j => Own (net a) (cells (net a) j) (pool c j) (Machine.Stack (N (a, j)) (N (a, j))) (n a))
      (fun _ _ => enlarge 0) (fun _ _ => apart) fun _ => nothing .. := by
  have hnet' := hnet.pull (e' := enc) (fun p : α × ℕ => p.1) (show PTime enc Prod.fst by ptime)
  have hn' : PTime enc fun p : α × ℕ => n p.1 := hn.at (by ptime)
  have hs₀ : PTime enc fun p : α × ℕ => ((net p.1).r + 1) * p.2 := by ptime
  have hL₀ : PTime enc fun p : α × ℕ => c * p.2 ^ 3 := by ptime
  have hs : PTime enc fun p : α × ℕ => ((net p.1).r + 1) * (p.2 + 1) := by ptime
  have hL : PTime enc fun p : α × ℕ => c * (p.2 + 1) ^ 3 := by ptime
  exact
  { memory := stored_lasting hnet' hs₀ hL₀ hn'
    junk := stored_passing hnet' hs hn' (by ptime)
    new := stored_new hs₀ hL₀ hs hL hn'
    blank := ptime_nothing hnet (by ptime) (.const _) hn
    joins := embeds_enlarge hnet' hs₀ hL₀ hs hL hn' (by ptime) (fun _ => cells_grow ..) fun _ => pool_grows ..
    parts := embeds_apart hnet' hs hL }

/-- There are circuits `S` of gates, and compiled programs `T`, such that `S` is close to the simulator that keeps the
first `q` of the programs in one memory. The parameters are `a` for the simulator, and `(a, j)` for its circuit `j`. -/
theorem PRealization.exists_universalSimulator {R : ∀ a, (net a).Realization (n a)} [∀ a, Coded (R a).Z]
    [∀ a, Coded (R a).X] [∀ a, Coded (R a).Y] [∀ a, Layout (R a).X] [∀ a, Layout (R a).Y] [∀ a, Layout (R a).X']
    [∀ a, Layout (R a).Y'] {fixed : α → ℕ} (h : PRealization enc R (fun _ E => E) fixed)
    (h' : PRealization enc (fun p : α × ℕ => R p.1) (fun _ E => E) (fixed ·.1)) (c : ℕ) :
    ∃ (S : α → UniversalSimulator) (N : α × ℕ → ℕ)
      (T : ∀ a, Circuits (net a) c fun j => Machine.Stack (N (a, j)) (N (a, j))),
      (∀ a j, (simulator (net a) (cells (net a) j)).Implemented 0 (T a j)) ∧
      UniversalSimulator.Efficient (fun a => (R a).X × (R a).Y) (fun a => (R a).X') (fun a => (R a).Y') S
        (fun p => 2 * (simulator (net p.1) (cells (net p.1) p.2)).queries) ∧
      ∀ a q s L (hs : ∀ j < q, cells (net a) j ≤ s) (hL : ∀ j < q, pool c j ≤ L) O,
        Growth.Close ((S a).withOracle q ((R a).cipher.function O))
          (sequenceOracle (R a).rounds.registers (fun j z => placed 0 (T a) hs hL j ((R a).request z))
            ((Storage.shared (storages (net a) c (0 : ∀ j, Machine.Stack (N (a, j)) (N (a, j))) q) s L).start (n a)) O)
          q (3 * q / 2 ^ n a) := by
  have hnet := h'.network
  have hs : PTime enc fun p : α × ℕ => ((net p.1).r + 1) * (p.2 + 1) := by ptime
  have hL : PTime enc fun p : α × ℕ => c * (p.2 + 1) ^ 3 := by ptime
  obtain ⟨N, T, hN, implemented, efficient⟩ := h'.exists_efficient hs hL
  obtain ⟨S, hS, close⟩ := exists_universalSimulator_of_reserves (k := n) (U := fun a E j => (R a).call (T (a, j)) E)
    h.layout (pregisters h.network h.bits hN c) (efficient.congr (fun _ _ => rfl) fun p => (implemented p).queries.symm)
    (fun a _ _ => Network.Realization.isUnitary_call _ _ (h.requests.injective a))
    (fun _ _ _ => h.keepsStart_call _ _) (prepared_new (by ptime) (by ptime) hs hL h'.bits h'.bits)
  exact ⟨S, N, fun a j => T (a, j), fun a j => implemented (a, j), hS,
    fun a q s L hs hL O => close a q _ _ _ _ (reserves (h.requests.injective a) _ hs hL O)⟩

/-- **Theorem 7.9**, with Proposition 7.10. -/
theorem feistel_universal : FeistelUniversal := by
  intro r enough
  obtain ⟨c, C, analysis⟩ := growing_simulator_close r
  obtain ⟨C', cost⟩ := simulator_cost r
  have h := Feistel.prealization (e := enc) (n := fun a : ℕ × ℕ => a.1) (κ := (·.2)) enough (by ptime) (by ptime)
  obtain ⟨S, N, T, implemented, hS, close⟩ :=
    h.exists_universalSimulator (Feistel.prealization enough (by ptime) (by ptime)) c
  refine ⟨C + 3 + 2 * C' * (r + 1) ^ 2, S, hS.generated, fun n κ q =>
    ⟨fun j => ⟨hS.uses _ _, ?_⟩, hS.valid (n, κ) q, fun D few => ?_⟩⟩
  · calc ((S (n, κ)).call j).queries
      _ = 2 * (simulator (.feistel r κ enough) ((r + 1) * (j + 1))).queries := hS.queries_eq ..
      _ ≤ 2 * (C' * ((r + 1) * (j + 1)) ^ 2) :=
        Nat.mul_le_mul_left 2 (cost _ _ rfl (Nat.mul_pos r.succ_pos j.succ_pos)).1
      _ = 2 * C' * (r + 1) ^ 2 * (j + 1) ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  obtain ⟨s, L, cells, pool, analysis⟩ := analysis (net := .feistel r κ enough) rfl rfl (implemented (n, κ)) q
  have dice : (3 * q / 2 ^ n : ℝ) ≤ 3 * q ^ 4 / 2 ^ (n / 4 : ℝ) :=
    div_le_div₀ (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 3 (Nat.le_self_pow four_ne_zero q))
      (by positivity) (two_rpow_quarter_le n)
  calc (feistelNetwork r n κ).measuredAdvantage ((S (n, κ)).withOracle q) D
    _ ≤ C * q ^ 4 / 2 ^ (n / 4 : ℝ) + 3 * q / 2 ^ n := by
      refine (abs_sub_le _ _ _).trans (add_le_add (analysis (Feistel.realization n κ enough) D few) ?_)
      rw [(Feistel.cipher n κ enough).law_eq, abs_sub_comm]
      exact Law.abs_ex_sub_le_const _ fun O => close (n, κ) q s L cells pool O _ _ (isUnitary_standardOracle _) D few
    _ ≤ (C + 3) * q ^ 4 / 2 ^ (n / 4 : ℝ) := (add_le_add le_rfl dice).trans_eq (by ring)
    _ ≤ _ := by
      gcongr
      exact_mod_cast Nat.le_add_right ..

end QuantumIdealCipher
