import ShannonKEM.Quantum.Solver.Machine
import ShannonKEM.Quantum.Solver.Plan
/-!
# The solver as a circuit

The machine carries out the plan: the search, and then one count for each column. Its cost is the number
of batches times the cost of a batch, with one more update of the registers for each.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Sum Machine
variable {B ρ ν ι : Type} {T : Plan} {L : ℕ}

/-- The cost of one batch, and of one more update. -/
def roundCost (batch : ℕ) : ℕ := 2 ^ 57 + batchCost batch

/-- The gates add about a 512th to the cost of the runs. -/
theorem Plan.cost_le (T : Plan) (batch0 : 0 < T.batch) (n : ℕ) :
    (((T.batches + n * (T.counts + 1)) * roundCost T.batch + 2 : ℕ) : ℝ) ≤
      T.runs n * (513 / 512 + 1 / (64 * T.batch)) * 2 ^ 66 := by
  have pos : (0 : ℝ) < T.batch := Nat.cast_pos.2 batch0
  have each : (T.batch * (513 / 512 + 1 / (64 * T.batch)) : ℝ) = 513 / 512 * T.batch + 1 / 64 := by
    field_simp
  rw [Plan.runs, Nat.cast_mul _ T.batch, mul_assoc _ (T.batch : ℝ), each, roundCost, batchCost]
  push_cast
  linarith [show (0 : ℝ) ≤ T.batches by positivity, show (0 : ℝ) ≤ n by positivity,
    show (0 : ℝ) ≤ n * T.counts by positivity, show (0 : ℝ) ≤ n * T.batch by positivity]

/-! ## The machine follows the walk -/

def Machine.phase {up : ℕ} (x : Machine ρ ν ι up L) : Phase :=
  if x.waiting then .waiting else .walking x.level x.left

section
variable (fits : ∀ u : Fin T.walk.up, u + T.length * T.walk.up + T.length < 2 ^ L)

/-- When a walk gives up, coins decide whether the machine waits, and where a new walk starts. -/
def Machine.anew (coins : Bool × Fin T.walk.up) :
    Machine ρ ν ι T.walk.up L → Machine ρ ν ι T.walk.up L :=
  if coins.1 then pause else reset none coins.2 T.length (fits coins.2)

theorem afterRuns_walk (r : ℝ) (F : (ι ↪ ν) → (ν → Bits ρ) → Bits ρ → Phase → ℝ) (n : ℕ) (x) :
    afterRuns r ((coin T.quit).prod (unif _)) climb (fun ω => reject T.walk.down (anew fits ω))
      (fun x => F x.selection x.H x.s x.phase) n x = T.after r (F x.selection x.H x.s) n x.phase := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have accepted (φ) : T.walk.move φ true x.phase = (climb x).phase := by
      obtain ⟨H, s, σ, _ | _, level, _ | left, errors, _, _⟩ := x <;> rfl
    have rejected (G : (ι ↪ ν) → (ν → Bits ρ) → Bits ρ → Phase → ℝ) (ω) :
        let x' := reject T.walk.down (anew fits ω) x
        G x'.selection x'.H x'.s x'.phase = G x.selection x.H x.s
          (T.walk.move (if ω.1 then .waiting else .walking ω.2 T.length) false x.phase) := by
      obtain ⟨H, s, σ, waiting, level, _ | left, errors, _, idle⟩ := x
      · cases waiting <;> simp [reject, descend, phase, Walk.move]
      obtain rfl : waiting = false := by simpa using idle
      obtain ⟨drop, u⟩ := ω
      rcases lt_or_ge level (T.walk.up + T.walk.down) with h | h
      · cases drop <;> simp [reject, anew, pause, reset, phase, Walk.move, h, h.not_ge]
      · simp [reject, descend, phase, Walk.move, h, h.not_gt]
    simp only [afterRuns, ih, Plan.after, accepted, Law.ex_add, Law.ex_const_mul,
      Law.ex_const, rejected fun σ H s => T.after r (F σ H s) n]
    refine congrArg₂ (· + (1 - r) * ·) rfl ?_
    rw [Law.ex_prod, Plan.anew, Law.ex_bind]
    exact Law.ex_congr _ fun | false => rfl | true => by simp [Law.ex_const]

end

/-! ## The circuit -/

variable [Fintype ρ] [Fintype ν] [Fintype ι] [DecidableEq ν] {test : Bits B → ℝ} {bound : ℕ}
  (mem : ∀ x, 0 ≤ test x ∧ test x ≤ 1) (short : L ≤ 1000)
  (few : Fintype.card (ν × ρ ⊕ ρ ⊕ ι × ν ⊕ Unit ⊕ Fin L ⊕ Fin L ⊕ ν) ≤ 2 ^ 39)
  (below : T.Below bound) (room : bound + bound * bound + bound < 2 ^ L)
  {rate : (ι ↪ ν) → (ν → Bits ρ) → Bits ρ → ℝ} {resampled : (ι ↪ ν) → (ν → Bits ρ) → Bits ρ → ν → ℝ}
  (tosses : Tosses test (wires (up := T.walk.up) (L := L)) fun x => rate x.selection x.H x.s)
  (resamples : ∀ j,
    Tosses test (wires (up := T.walk.up) (L := L)) fun x => resampled x.selection x.H x.s j)
include mem short few below room resamples

/-- Counting for one column, in `n` batches. The rest of the solver does not read the counters. -/
theorem achieves_count {c : ℕ} {value : (ι ↪ ν) → (ν → Bits ρ) → Bits ρ → Bits ν → Bits ν → ℝ}
    (rest : Achieves test T.batch c (wires (up := T.walk.up) (L := L))
      fun x => value x.selection x.H x.s x.errors) (j : ν) (n : ℕ) :
    Achieves test T.batch ((n + 1) * roundCost T.batch + c) (wires (up := T.walk.up) (L := L)) fun x y =>
      fewer (resampled x.selection x.H x.s j) (n * T.batch) x.left *
          value x.selection x.H x.s (Function.update x.errors j 1) y +
        (1 - fewer (resampled x.selection x.H x.s j) (n * T.batch) x.left) *
          value x.selection x.H x.s (Function.update x.errors j 0) y := by
  have one : 1 < 2 ^ L := by have := T.walk.up_pos; have := below.1; omega
  have update : 2 ^ 57 + batchCost T.batch = roundCost T.batch := by rw [roundCost]
  induction n with
  | zero =>
    refine (rest.gates (n := 2 ^ 57) (record j) (.of_bits (cheap_record short one j) (by omega))).mono
      (by omega) fun x y => ?_
    by_cases h : x.left = 0 <;> simp [fewer, record, h]
  | succ n ih =>
    refine (ih.runs mem few (resamples j) (.pure ()) (descend 0) (fun _ => id)
      (cheap_descend short one (by omega)).mono fun _ => cheap_id).mono
      (by rw [Nat.succ_mul (n + 1)]; omega) fun x y => le_of_eq ?_
    rw [Nat.succ_mul]
    generalize n * T.batch = later
    generalize T.batch = k
    obtain ⟨r, hr⟩ : ∃ r, resampled x.selection x.H x.s j = r := ⟨_, rfl⟩
    rw [hr]
    induction k generalizing x with
    | zero => rw [afterRuns, hr]; rfl
    | succ k ih =>
      rw [afterRuns, Law.ex_pure, ← ih (descend 0 x) hr, ← ih (id x) hr, ← Nat.add_assoc, fewer]
      simp only [descend, id]
      ring

/-- Counting for all columns. -/
theorem achieves_marks : Achieves test T.batch (Fintype.card ν * (T.counts + 1) * roundCost T.batch)
    (wires (up := T.walk.up) (L := L)) fun x y => T.marks (resampled x.selection x.H x.s) (y · = 1) := by
  let mark (r : ℝ) (b : Bit) : ℝ := if b = 1 then fewer r (T.counts * T.batch) T.threshold
    else 1 - fewer r (T.counts * T.batch) T.threshold
  let value (todo : Finset ν) σ H s (errors y : Bits ν) : ℝ :=
    ∏ j, if j ∈ todo then mark (resampled σ H s j) (y j) else if errors j = y j then 1 else 0
  suffices ∀ todo : Finset ν, Achieves test T.batch (todo.card * (T.counts + 1) * roundCost T.batch)
      (wires (up := T.walk.up) (L := L)) fun x => value todo x.selection x.H x.s x.errors from
    (this Finset.univ).mono le_rfl fun x y => le_of_eq <|
      Finset.prod_congr rfl fun j _ => by by_cases h : y j = 1 <;> simp [mark, h]
  intro todo
  induction todo using Finset.induction_on with
  | empty =>
    refine (Achieves.out wires fun j => inr (inr (inr (inr (inr (inr j)))))).mono (Nat.zero_le _)
      fun x y => ?_
    split_ifs with h
    · obtain rfl : x.errors = y := h
      simp [value]
    · obtain ⟨j, ne⟩ : ∃ j, x.errors j ≠ y j := Function.ne_iff.1 h
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ne])).le
  | insert j todo new ih =>
    have fits : 0 + T.threshold * T.walk.up + T.threshold < 2 ^ L := by
      obtain ⟨steps, -, threshold⟩ := below
      have := Nat.mul_le_mul threshold (show T.walk.up ≤ bound by omega)
      omega
    refine ((achieves_count mem short few below room resamples ih j T.counts).gates (n := 0) _
      (.of_bits (cheap_reset (n := 0) none 0 T.threshold fits) le_rfl)).mono (le_of_eq ?_)
      fun x y => le_of_eq ?_
    · rw [Finset.card_insert_of_notMem new]
      ring
    have others (b : Bit) : ∏ i ∈ Finset.univ.erase j,
          (if i ∈ todo then mark (resampled x.selection x.H x.s i) (y i)
            else if Function.update x.errors j b i = y i then 1 else 0) =
        ∏ i ∈ Finset.univ.erase j, if i ∈ insert j todo then mark (resampled x.selection x.H x.s i) (y i)
          else if x.errors i = y i then 1 else 0 :=
      Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    simp only [value, reset, Option.getD_none, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    rw [others, others]
    rcases bit_cases (y j) with h | h <;> simp [h, new, mark]

include tosses

/-- **The whole solver.** -/
theorem achieves_solver {X κ : Type} {a : X → Bits κ} {H : X → ν → Bits ρ} {s : X → Bits ρ}
    (hH : ∀ j i, Has (vec a) fun x => H x j i) (hs : ∀ i, Has (vec a) fun x => s x i)
    (μ : Law (ι ↪ ν)) (σ : ι ↪ ν) :
    Achieves test T.batch ((T.batches + Fintype.card ν * (T.counts + 1)) * roundCost T.batch) a
      fun x y => T.outputs μ σ (rate · (H x) (s x)) (resampled · (H x) (s x)) (y · = 1) := by
  have steps := below.1
  have one : 1 < 2 ^ L := by have := T.walk.up_pos; omega
  have fits (u : Fin T.walk.up) : u + T.length * T.walk.up + T.length < 2 ^ L := by
    have length := below.2.1
    have := Nat.mul_le_mul length (show T.walk.up ≤ bound by omega)
    omega
  have searching (n : ℕ) :
      Achieves test T.batch ((n + Fintype.card ν * (T.counts + 1)) * roundCost T.batch)
        (wires (up := T.walk.up) (L := L)) fun x y => T.search μ (rate · x.H x.s)
          (fun σ => T.marks (resampled σ x.H x.s) (y · = 1)) n x.selection x.phase := by
    induction n with
    | zero =>
      exact (achieves_marks mem short few below room resamples).mono (by simp) fun _ _ => by
        rw [Plan.search]
    | succ n ih =>
      have batch := ih.runs mem few tosses ((coin T.quit).prod (unif _)) climb
        (fun ω => reject T.walk.down (anew fits ω)) (cheap_climb short one).mono fun ω =>
          cheap_reject short one (by omega) (by
            unfold anew; split_ifs; exacts [cheap_pause, cheap_reset _ _ _ _])
      -- A waiting machine first draws a new selection.
      refine (Achieves.coins μ fun σ => .coins (unif (Fin T.walk.up)) fun u => batch.gates (n := 2 ^ 57) _
        (.of_bits (Cheap.ite (n := 0) has_waiting (cheap_reset (some σ) u T.length (fits u)) cheap_id)
          (by omega))).mono (le_of_eq (by rw [roundCost]; ring)) fun x y => le_of_eq ?_
      simp only [afterRuns_walk fits _ fun σ H s =>
        T.search μ (rate · H s) (fun σ => T.marks (resampled σ H s) (y · = 1)) n σ]
      obtain ⟨H, s, σ, _ | _, level, left, errors, _, _⟩ := x
      · simp [phase, Plan.search, Law.ex_const]
      · rfl
  refine ((searching T.batches).gates (n := 0)
    (fun x => ⟨H x, s x, σ, true, 0, 0, 0, by omega, fun _ => rfl⟩)
    (.of_bits (n := 0) (fun i => Has.c1 ?_) le_rfl)).mono (by omega) fun _ _ => le_rfl
  rcases i with p | i | p | _ | i | i | _
  exacts [hH p.1 p.2, hs i, Has.const (bit (p.2 = σ p.1)), Has.const (bit (true = true)),
    Has.const (bit (Nat.testBit 0 i = true)), Has.const (bit (Nat.testBit 0 i = true)), Has.const 0]

end ShannonKEM.KEM.Solver
