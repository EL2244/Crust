import NoQuantumKEM.Reading.Information
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Concentration.Jensen

/-!
# Reading until no decision tree sees a bias

Given the public key, the unread values of the oracle need not be uniform. If shallow trees can tell, Eve makes their
queries and asks again. Each round exposes a noticeable part of the `S` bits that the key reveals, so she soon stops.

The paper counts the exposed bits by relative entropy. We count them by the winnings of a gambler, who knows the public
key and bets on the outputs of the trees, at odds that are fair for a uniform oracle. A bias of `δ` lets her raise the
expected logarithm of her capital by `δ² / 4`, whereas inequality (9.1) keeps her expected capital below `2 ^ S`. The
bias is averaged over the public key and the leaf, so the number of rounds is bounded in the worst case.
-/

noncomputable section
namespace NoQuantumKEM
open Cryptography (QueryAlg)

variable {X Y : Register}

/-! ## A fair bet -/

section
variable (T : DecisionTree X Y) (g : Table X Y → QueryAlg X Y ℝ)

/-- At the leaf `D` of `T`, run the tree `g D`. This is its output, less its mean over the extensions of `D`. -/
def surprise (H : X → Y) : ℝ :=
  (g (leaf T H)).run H - (unif (X → Y)).ex fun U => (g (leaf T H)).run (reprogram (leaf T H) U)

theorem abs_surprise_le (bounded : ∀ D H, (g D).run H ∈ Set.Icc 0 1) (H : X → Y) : |surprise T g H| ≤ 1 := by
  rw [surprise, abs_sub_comm]
  exact Law.abs_ex_sub_const_le _ fun U => Real.dist_le_of_mem_Icc_01 (bounded _ _) (bounded _ _)

theorem determines_surprise : Determines (graft T g) (surprise T g) := fun H G same => by
  have run : (g (leaf T H)).run G = (g (leaf T H)).run H :=
    QueryAlg.run_congr fun x asked => same x (by simp [asked_graft, asked])
  rw [surprise, (determines_leaf T).of_refines (refines_graft T g) H G same, run, surprise]

/-- With a uniform oracle, no stake that is chosen at the leaf wins anything on average. -/
theorem ex_mul_surprise {stake : (X → Y) → ℝ} (known : Determines T stake) :
    (unif (X → Y)).ex (fun H => stake H * surprise T g H) = 0 := by
  refine (ex_given_leaf T fun _ H => stake H * surprise T g H).trans ?_
  simp only [surprise, known.resample, (determines_leaf T).resample, Law.ex_const_mul, Law.ex_sub, Law.ex_const,
    sub_self, mul_zero]

end

/-! ## The gambler -/

variable {P : Type} {pk : (X → Y) → Law P} {T T' : P → DecisionTree X Y} {S d : ℕ} {δ gain gain' : ℝ}

/-- A gambler starts with one unit, and makes fair bets on the leaf of the tree for the public key. With the real
oracle, the expected logarithm of her capital can reach `gain`. -/
def CanWin (pk : (X → Y) → Law P) (T : P → DecisionTree X Y) (gain : ℝ) : Prop :=
  ∃ capital : P → (X → Y) → ℝ, (∀ p H, 0 < capital p H) ∧ (∀ p, Determines (T p) (capital p)) ∧
    (∀ p, (unif (X → Y)).ex (capital p) = 1) ∧ gain ≤ (joint pk).ex fun ω => Real.log (capital ω.1 ω.2)

theorem canWin_zero : CanWin pk T 0 :=
  ⟨fun _ _ => 1, fun _ _ => one_pos, fun _ _ _ _ => rfl, fun _ => Law.ex_const _ _, by simp⟩

theorem CanWin.mono (h : CanWin pk T gain) (finer : ∀ p, Refines (T' p) (T p)) (less : gain' ≤ gain) :
    CanWin pk T' gain' :=
  let ⟨capital, positive, known, fair, wins⟩ := h
  ⟨capital, positive, fun p => (known p).of_refines (finer p), fair, less.trans wins⟩

/-- If further trees have the bias `b`, she stakes the fraction `b / 2` of her capital on their outputs. -/
theorem CanWin.bet (h : CanWin pk T gain) (g : P → Table X Y → QueryAlg X Y ℝ)
    (bounded : ∀ p D H, (g p D).run H ∈ Set.Icc 0 1) :
    CanWin pk (fun p => graft (T p) (g p)) (gain + (joint pk).ex (fun ω => surprise (T ω.1) (g ω.1) ω.2) ^ 2 / 4) := by
  obtain ⟨capital, positive, known, fair, wins⟩ := h
  have small (p : P) := abs_surprise_le (T p) (g p) (bounded p)
  have bias_le := (joint pk).abs_ex_le_const fun ω => small ω.1 ω.2
  generalize bias : (joint pk).ex (fun ω => surprise (T ω.1) (g ω.1) ω.2) = b at bias_le
  have swing (p H) : |b / 2 * surprise (T p) (g p) H| ≤ |b| / 2 := by
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_of_le_one_right (by positivity) (small p H)
  have solvent (p H) : -(1 / 2) ≤ b / 2 * surprise (T p) (g p) H := by linarith [(abs_le.1 (swing p H)).1]
  refine ⟨fun p H => capital p H * (1 + b / 2 * surprise (T p) (g p) H),
    fun p H => mul_pos (positive p H) (by linarith [solvent p H]), fun p H G same => ?_, fun p => ?_, ?_⟩
  · simp only [(known p).of_refines (refines_graft (T p) (g p)) H G same, determines_surprise (T p) (g p) H G same]
  · simp only [mul_add, mul_one, mul_left_comm _ (b / 2)]
    rw [Law.ex_add, Law.ex_const_mul, ex_mul_surprise _ _ (known p), fair p, mul_zero, add_zero]
  · have grows (p H) : Real.log (capital p H) + b / 2 * surprise (T p) (g p) H - b ^ 2 / 4 ≤
        Real.log (capital p H * (1 + b / 2 * surprise (T p) (g p) H)) := by
      have square := pow_le_pow_left₀ (abs_nonneg _) (swing p H) 2
      rw [div_pow, sq_abs, sq_abs] at square
      rw [Real.log_mul (positive p H).ne' (ne_of_gt (by linarith [solvent p H]))]
      linarith [Real.sub_sq_le_log_one_add (solvent p H)]
    refine le_trans ?_ ((joint pk).ex_mono fun ω => grows ω.1 ω.2)
    rw [Law.ex_sub, Law.ex_add, Law.ex_const_mul, Law.ex_const, bias]
    linarith

variable [Fintype P]

/-- She cannot win more than `S` bits, and a bit is less than 3/4 of a nat. -/
theorem CanWin.gain_le (h : CanWin pk T gain) (reveals : RevealsAtMost pk S) : gain ≤ S * (3 / 4) := by
  obtain ⟨capital, positive, -, fair, wins⟩ := h
  have bit : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  calc gain ≤ Real.log ((joint pk).ex fun ω => capital ω.1 ω.2) :=
        wins.trans ((joint pk).jensen_log fun _ _ => positive _ _)
    _ ≤ Real.log (2 ^ S * 1) := Real.log_le_log (Law.ex_pos _ fun _ => positive _ _)
        (reveals.ex_le (fun p H => (positive p H).le) fun p => (fair p).le)
    _ ≤ _ := by rw [mul_one, Real.log_pow]; exact mul_le_mul_of_nonneg_left bit S.cast_nonneg

/-! ## The reading stops -/

/-- No trees of depth `d` that know the public key and the leaf can tell the oracle from a uniform extension of the
leaf, by more than `δ`. -/
def FoolsTrees (pk : (X → Y) → Law P) (T : P → DecisionTree X Y) (d : ℕ) (δ : ℝ) : Prop :=
  ∀ g : P → Table X Y → QueryAlg X Y ℝ, (∀ p D, (g p D).AtMost d) → (∀ p D H, (g p D).run H ∈ Set.Icc 0 1) →
    |(joint pk).ex fun ω => surprise (T ω.1) (g ω.1) ω.2| ≤ δ

/-- In each round, make the queries of trees that see a bias, and then any other queries that an invariant calls for.
This ends within `3S / δ²` rounds. -/
theorem RevealsAtMost.exists_foolsTrees (reveals : RevealsAtMost pk S) (hδ : 0 < δ)
    (Invariant : ℕ → (P → DecisionTree X Y) → Prop) (start : ∃ T, Invariant 0 T)
    (restore : ∀ m T (g : P → Table X Y → QueryAlg X Y ℝ), Invariant m T → (∀ p D, (g p D).AtMost d) →
      ∃ T', Invariant (m + 1) T' ∧ ∀ p, Refines (T' p) (graft (T p) (g p))) :
    ∃ (m : ℕ) (T : P → DecisionTree X Y), m ≤ 3 * S / δ ^ 2 ∧ Invariant m T ∧ FoolsTrees pk T d δ := by
  by_contra never
  have few {m : ℕ} {T} (wins : CanWin pk T (m * (δ ^ 2 / 4))) : m ≤ 3 * S / δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [wins.gain_le reveals]
  have rounds (m : ℕ) : ∃ T, Invariant m T ∧ CanWin pk T (m * (δ ^ 2 / 4)) := by
    induction m with
    | zero => exact start.imp fun T holds => ⟨holds, by simpa using canWin_zero⟩
    | succ m ih =>
      obtain ⟨T, holds, wins⟩ := ih
      have seen : ¬FoolsTrees pk T d δ := fun fools => never ⟨m, T, few wins, holds, fools⟩
      simp only [FoolsTrees, not_forall, not_le] at seen
      obtain ⟨g, depth, bounded, biased⟩ := seen
      obtain ⟨T', holds', finer⟩ := restore m T g holds depth
      refine ⟨T', holds', (wins.bet g bounded).mono finer ?_⟩
      push_cast
      linarith [(pow_le_pow_left₀ hδ.le biased.le 2).trans_eq (sq_abs _)]
  obtain ⟨m, many⟩ := exists_nat_gt (3 * S / δ ^ 2)
  obtain ⟨T, -, wins⟩ := rounds m
  exact not_le.2 many (few wins)

end NoQuantumKEM
