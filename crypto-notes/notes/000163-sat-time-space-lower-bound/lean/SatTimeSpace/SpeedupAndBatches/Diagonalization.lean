import SatTimeSpace.Background.Nondeterminism
import SatTimeSpace.SpeedupAndBatches.ThreeProperties
import SatTimeSpace.LocalReduction
/-!
# The diagonalization

The paper repeats speedup and slowdown until they contradict the time hierarchy. Here the speedup is
used once, on the algorithm itself. Two programs are given their own descriptions. Each verifies what
the algorithm answers on the formulas of the two programs, and accepts if it names the other one.
-/
namespace SatTimeSpace.Diagonalization

/-- The input of the two programs: the description of the algorithm, their own tables, and the
logarithm of their time. -/
abbrev Input := Tree × Tree × Tree × Unary

/-- They have no long input. -/
def noArray : BitArray := ⟨0, fun _ => false, fun _ _ => rfl⟩

/-- The run of program `b` on the input `p`. -/
def ownRun (p : Input) (b : Bool) : RunDescription := (cond b p.2.1 p.2.2.1, enc p, ⟨0⟩, p.2.2.2)

/-- The parameter of the algorithm, for formulas that are q^K times as long as that run. -/
def parameter (K : ℕ) (p : Input) : Tree × Unary := (p.1, ⟨p.2.2.2.val + K * lg p⟩)

@[pt] theorem ownRun_pt {α : Type} [Enc α] {p : α → Input} {b : α → Bool} (hp : PolyTime p)
    (hb : PolyTime b) : PolyTime fun x => ownRun (p x) (b x) := by unfold ownRun; pt

@[pt] theorem parameter_pt {α : Type} [Enc α] {K : ℕ} {p : α → Input} (hp : PolyTime p) :
    PolyTime fun x => parameter K (p x) := by unfold parameter; pt

variable {c ν : ℚ}

/-- The answer of the algorithm on the formulas of the two runs. -/
def answer (W : Algorithm c) (clause : RunDescription → ℕ → Bool → Clause) (K : ℕ) (p : Input) :
    Bool :=
  W.answer p.1 (p.2.2.2.val + K * lg p) fun b i => clause (ownRun p b) i false

/-- For runs of T steps the algorithm takes T^c steps, on a short input. So the speedup verifies its
answer in time T^(c ν). -/
theorem answer_accepted (W : Algorithm c) (hν : 0 ≤ ν) (speedup : Speedup W ν)
    {clause : RunDescription → ℕ → Bool → Clause} (hclause : PolyTime3 clause) (K : ℕ) (b : Bool) :
    NTime (fun z : Input × BitArray => W.Correct z.1.1) (fun z => answer W clause K z.1 = b)
      (fun z => c * ν * (z.1.2.2.2.val : ℚ)) := by
  have := W.start_pt
  have := W.ask_pt
  have := W.step_pt
  have := W.ans_pt
  have := W.clock_small
  have := W.size_small
  let run (p : Input) := W.run (parameter K p) fun b i => clause (ownRun p b) i false
  have space (p j) : sz (run p j) ≤ W.size (parameter K p) := W.run_short ..
  have result := speedup Input Tree (fun p => p.1) (fun p => W.clock (parameter K p))
    (fun p => W.size (parameter K p)) (fun p => W.start (parameter K p))
    (fun p C => W.step (parameter K p) C
      (clause (ownRun p (W.ask (parameter K p) C).1) (W.ask (parameter K p) C).2 false))
    (by pt) (by pt) (by pt) (by pt) (by pt) fun p j _ => space p j
  have verified := NTime.of_graph (ok := fun p : Input => W.Correct p.1)
    (n := fun p => ν * (W.clock (parameter K p) : ℚ)) (S := fun p => W.size (parameter K p))
    (F := fun p => run p (2 ^ W.clock (parameter K p))) (R := fun p C => W.ans (parameter K p) C = b)
    result (by pt) (fun p => space p _) (by pt)
  have time : (fun p : Input => ν * (W.clock (parameter K p) : ℚ)) ≼
      fun p => c * ν * (p.2.2.2.val : ℚ) :=
    (LogLe.smul hν (W.clock_le.comp (parameter_pt PolyTime.id))).trans <|
      LogLe.of_rat (c * ν * K) 0 fun p => by simp only [parameter]; push_cast; linarith
  exact (verified.mono time).comp (φ := fun z : Input × BitArray => z.1) (by pt)

/-- If d < 1, then for a large `K` the time q^(d K) q^M is at most q^K. Here q = 2^l. -/
theorem exists_room {d : ℚ} (less : d < 1) (M : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ l : ℕ, ∃ N : ℕ, d * ((K * l : ℕ) : ℚ) ≤ N ∧ N + M * l ≤ K * l := by
  obtain ⟨n, large⟩ := exists_nat_ge (d * (M + 1) / (1 - d))
  rw [div_le_iff₀ (sub_pos.2 less)] at large
  refine ⟨n + M + 1, by omega, fun l => ⟨n * l, ?_, by nlinarith⟩⟩
  push_cast
  linarith [mul_le_mul_of_nonneg_right large (Nat.cast_nonneg l)]

/-- There are two formulas such that each is satisfiable exactly if the algorithm names the
other. -/
theorem contrary_formulas (W : Algorithm c) (hν : 0 ≤ ν) (fast : c * ν < 1) (speedup : Speedup W ν) :
    ∃ K L : ℕ, ∀ g : Tree, L ≤ lg g → (∀ la ≤ K * lg g, W.Correct g la) →
      ∃ (la : ℕ) (F : Bool → ℕ → Clause), lg g ≤ la ∧ la ≤ K * lg g ∧
        (∀ b i, (F b i).Below la) ∧ ∀ b, Satisfiable (F b) la ↔ W.answer g la F = !b := by
  obtain ⟨table, addr, clause, k, -, hclause, reduction⟩ := local_reduction
  -- Each constant k… is the exponent of one of the paper's factors q^O(1).
  obtain ⟨kFormula, overhead⟩ : ∃ kFormula, ∀ p b, k * lg (ownRun p b) ≤ kFormula * lg p := by
    choose kRun short using fun b : Bool => (ownRun_pt PolyTime.id (PolyTime.const (c := b))).lg_le
    refine ⟨k * (kRun false + kRun true), fun p b => ?_⟩
    rw [Nat.mul_assoc, Nat.add_mul]
    exact Nat.mul_le_mul_left k ((short b p).trans (by cases b <;> omega))
  -- Program `b` accepts if the answer is not `b`.
  choose program kProgram accepts using fun b => answer_accepted W hν speedup hclause kFormula (!b)
  obtain ⟨kTime, both⟩ : ∃ kTime, ∀ b, kProgram b ≤ kTime :=
    ⟨kProgram false + kProgram true, fun b => by cases b <;> omega⟩
  obtain ⟨kInput, input⟩ := Poly.lg_le (β := Input × BitArray)
    (B := fun g : Tree => sz g + (sz g + 2) + (sz g + 2) * (sz g + 2)) (Small.poly (by pt))
  -- As c ν < 1, there is a time q^K that is enough to verify the answer for runs of q^K steps.
  obtain ⟨K, positive, room⟩ := exists_room fast (kTime * kInput)
  refine ⟨kTime * (K + kInput) + (K + kFormula * kInput),
    K + sz (table (program true)) + sz (table (program false)) + 5, fun g long correct => ?_⟩
  obtain ⟨N, needed, enough⟩ := room (lg g)
  let p : Input := (g, table (program true), table (program false), ⟨K * lg g⟩)
  have short : lg (p, noArray) ≤ kInput * lg g := input _ _ <| by
    have := (lg g).lt_two_pow_self.trans_le (two_pow_lg_le g)
    have : K * lg g ≤ (sz g + 2) * (sz g + 2) := Nat.mul_le_mul (by omega) (by omega)
    show sz g + (sz (table (program true)) + (sz (table (program false)) + K * lg g + 1) + 1)
      + 1 + 2 ≤ _
    omega
  have formula (b : Bool) : (∀ i, (clause (ownRun p b) i false).Below (K * lg g + kFormula * lg p)) ∧
      (Satisfiable (fun i => clause (ownRun p b) i false) (K * lg g + kFormula * lg p) ↔
        answer W clause kFormula p = !b) := by
    obtain ⟨below, complete, sound⟩ := reduction (program b) (enc p) noArray (K * lg g) (ownRun p b)
      (by cases b <;> rfl) (Nat.zero_le _) _ (Nat.add_le_add_left (overhead p b) _)
    obtain ⟨quick, only⟩ := accepts b (p, noArray) N needed fun j hj => correct j <| by
      have : kProgram b * (N + lg (p, noArray)) ≤ kTime * ((K + kInput) * lg g) :=
        Nat.mul_le_mul (both b) (by rw [Nat.add_mul]; omega)
      rw [Nat.add_mul, Nat.mul_assoc]
      omega
    refine ⟨below, fun satisfiable => ?_, fun other => ?_⟩
    · obtain ⟨output, t, path⟩ := sound satisfiable
      exact only output t path
    · obtain ⟨output, t, within, path⟩ := quick other
      exact complete ⟨output, t, within.trans (Nat.pow_le_pow_right (by decide)
        (by linarith [Nat.mul_le_mul (both b) short])), path⟩
  refine ⟨_, fun b i => clause (ownRun p b) i false, ?_, ?_, fun b => (formula b).1,
    fun b => (formula b).2⟩
  · exact (Nat.le_mul_of_pos_left _ positive).trans (Nat.le_add_right _ _)
  · have := Nat.mul_le_mul_left kFormula ((lg_le_pair_left p noArray).trans short)
    rw [Nat.add_mul, Nat.add_mul K, Nat.mul_assoc kFormula]
    omega

end SatTimeSpace.Diagonalization
