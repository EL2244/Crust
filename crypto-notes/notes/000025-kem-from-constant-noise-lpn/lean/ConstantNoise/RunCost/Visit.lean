import ConstantNoise.Background.Parameters
import ConstantNoise.RunCost.BandProgram
import ConstantNoise.RunCost.Digits

/-! # The cost of visiting a node

The tree is fixed, so the program has a piece of text for each of its nodes. A scaled bias has eight bits, and all
arithmetic on biases is done by look-ups. What costs most is solving the band systems of the coded leaves, and drawing
the digits for the right children. -/

noncomputable section
namespace ConstantNoise.CompressCost
open Complexity
variable {α γ Env : Type} [Bits α] [Bits γ] [Bits Env] {β : Env → Tape} {a b d l μ : ℕ}

@[fun_prop] theorem isProj_front {f : α → Fin (a + b) → γ} (h : IsProj f) : IsProj fun x => front (f x) := .pi fun _ => h.at _

@[fun_prop] theorem isProj_back {f : α → Fin (a + b) → γ} (h : IsProj f) : IsProj fun x => back (f x) := .pi fun _ => h.at _

theorem computes_merge : Computes (fun p : Str l × Str l => merge p.1 p.2) l :=
  .of_program (program% (u, u') =>
    let sum ← computes_plus at (u, u')
    return Fin.append sum u') (by rw [len_str]; omega)

/-! ## Scaled biases -/

/-- A scaled bias, plus 64. -/
abbrev Bias : Type := Fin 129

def Bias.value (t : Bias) : ℤ := t.val - 64

def Bias.of (x : ℤ) : Bias := Fin.ofNat 129 (x + 64).toNat

theorem len_bias : len Bias ≤ 8 := len_fin_le (by norm_num)

theorem Bias.abs_value (t : Bias) : |t.value| ≤ 64 := abs_le.2 (by unfold value; omega)

/-- Rounding does not leave the range of the biases. -/
theorem Bias.value_round {x : ℤ} {digit : ℕ} (range : |x| ≤ 64 * b) (below : digit ≤ b - 1) :
    (Bias.of (roundWith x b digit)).value = roundWith x b digit := by
  rw [abs_le] at range
  have : (x.natAbs + digit) / b ≤ 64 := by
    rcases b.eq_zero_or_pos with rfl | pos
    · simp
    · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  rw [roundWith]
  generalize (x.natAbs + digit) / b = q at this
  rcases Int.sign_trichotomy x with e | e | e <;> simp only [e, value, of, Fin.ofNat] <;> omega

/-! ## What is claimed of a node -/

/-- The public string and the coins, the word Z, the biases, and the registers. -/
abbrev VisitInput (Env : Type) (l : ℕ) : Type := Env × Str l × (Fin l → Bias) × Registers

/-- A bit that is 0 if the visit aborts, the parts, the returned word, and the registers. -/
abbrev VisitOutput (parts l : ℕ) : Type := F2 × Str parts × Str l × Registers

/-- Wherever the offsets and the coins are read, some routine visits this node in this time. -/
def VisitCosts (β : Env → Tape) (node : Tree d) (time : ℕ) : Prop :=
  ∀ o, WiredTape o → ∀ c : Cursor Env,
    ∃ (c' : Cursor Env) (run : VisitInput Env (positions d) → VisitOutput node.partsLength (positions d)), Computes run time ∧
      ∀ env Z t registers, node.visit (β env) (o env) Z (fun i => (t i).value) (c.state env registers) =
        let (ok, y, u, registers') := run (env, Z, t, registers)
        if ok = 1 then some (y, u, c'.state env registers') else none

/-! ## A plain leaf -/

theorem visit_plain : VisitCosts β (.plain : Tree d) (20 * positions d) := fun o _ c => by
  have := len_bias
  have noiseBit (i : Fin (positions d)) :=
    (Computes.table (fun p : Str 7 × Bias => if num p.1 < 64 - p.2.value then (1 : F2) else 0) 15 1
      (by count_bits; omega)).comp_proj (.of fun p : Env × (Fin (positions d) → Bias) => (c.byte 7 i p.1, p.2 i))
  have program : Computes (α := VisitInput Env (positions d)) (β := VisitOutput (positions d) (positions d)) _ _ :=
    program% (env, Z, t, registers) =>
      let e ← Computes.pi noiseBit at (env, t)
      let y ← computes_plus at (Z, e)
      return (1, y, e, registers)
  refine ⟨c.skip (8 * positions d), _, program.mono (by count_bits; omega), fun env Z t registers => ?_⟩
  simp only [Tree.visit]
  rfl

/-! ## A coded leaf -/

/-- The window of row `i` of the band matrix. -/
def window (β : Tape) (μ i : ℕ) : Str 192 := (β.drop (i + windowStart μ i)).take 192

theorem isProj_window (wired : WiredTape β) (μ i : ℕ) : IsProj fun env => window (β env) μ i := (wired.drop _).take 192

theorem windowStart_mono (μ : ℕ) : Monotone (windowStart μ) := fun _ _ h => by unfold windowStart; gcongr

theorem windowEnd_le (μ : ℕ) (i : Fin l) : windowStart μ i + 192 ≤ bandColumns μ l :=
  Nat.add_le_add_right (windowStart_mono μ (by omega)) _

theorem vector_window (β : Tape) (μ : ℕ) (i : Fin l) (side : F2) :
    Band.vector (windowStart μ i) (window β μ i, side) = (tape (bandMatrix β μ l i), side) := by
  have := windowEnd_le μ i
  refine Prod.ext (funext fun p => ?_) rfl
  simp only [Band.vector, tape_str, window, bandMatrix, Tape.take_apply, Tape.drop_apply]
  split_ifs <;> first | rfl | omega | exact congrArg β (by omega)

/-- A row of the band matrix has only 192 entries that count. -/
theorem bandMatrix_dot (β : Tape) (i : Fin l) (z : Str (bandColumns μ l)) :
    bandMatrix β μ l i ⬝ᵥ z = window β μ i ⬝ᵥ ((tape z).drop (windowStart μ i)).take 192 := by
  rw [← Band.vector_dot z _ (window β μ i, 0), vector_window, take_tape]

theorem computes_bandProduct (wired : WiredTape β) (μ l : ℕ) :
    Computes (fun (p : Env × Str (bandColumns μ l)) i => bandMatrix (β p.1) μ l i ⬝ᵥ p.2) (l * 384) := by
  simp only [bandMatrix_dot]
  refine (Computes.pi fun i : Fin l => (Binary.hasCirc_dot ?_ ?_).computes).mono (by simp)
  · exact (isProj_window wired μ i).comp IsProj.id.fst
  · exact (IsProj.id.snd.wiredTape.drop _).take 192

/-- Equation `i` of the system G z = side. -/
def bandEquation (narrow : bandColumns μ l < 2 ^ 21) (β : Tape) (i : Fin l) (side : F2) : Band.Equation :=
  (⟨windowStart μ i, by have := windowEnd_le μ i; omega⟩, window β μ i, side)

theorem describes_band (narrow : bandColumns μ l < 2 ^ 21) (β : Tape) (side : Str l) :
    Band.Describes (fun i => bandEquation narrow β i (side i)) (bandMatrix β μ l) side :=
  ⟨fun i => vector_window _ μ i _, fun _ _ h => windowStart_mono μ h, fun i => (windowEnd_le μ i).trans_lt narrow⟩

/-- Decide whether position `i` is forced, and if so write down its equation. The word in the input is Z plus the offset. -/
theorem computes_forcedEquation (wired : WiredTape β) (narrow : bandColumns μ l < 2 ^ 21) (c : Cursor Env) (i : Fin l) :
    Computes (fun ((env, word, t) : Env × Str l × (Fin l → Bias)) =>
      if num (c.byte 6 i env) < (t i).value.natAbs then
        some (bandEquation narrow (β env) i (word i + if (t i).value < 0 then 1 else 0))
      else none) 240 := by
  have := len_bias
  have decide := Computes.table (fun ((coin, t, x) : Str 6 × Bias × F2) =>
    ((if num coin < t.value.natAbs then 1 else 0 : F2), x + if t.value < 0 then 1 else 0)) 15 2 (by count_bits; omega)
  refine .of_program (program% (env, word, t) =>
    let (forced, side) ← decide at (c.byte 6 i env, t i, word i)
    let row ← (isProj_window wired μ i).computes at env
    let result ← computes_guard at (forced, (bandEquation narrow 0 i 0).1, row, side)
    return result) ?_ fun _ => if_congr (by simp) rfl rfl
  simp only [len_prod, len_str, len_F2, Band.len_column]
  omega

theorem visit_coded (wired : WiredTape β) (short : positions d < 2 ^ 21) (narrow : bandColumns μ (positions d) < 2 ^ 21) :
    VisitCosts β (.coded μ : Tree d) (1200 * positions d + 134200 * bandColumns μ (positions d) + 300) := fun o offsets c => by
  let c' := c.skip (8 * positions d)
  have program : Computes (α := VisitInput Env (positions d))
      (β := VisitOutput (bandColumns μ (positions d)) (positions d)) _ _ :=
    program% (env, Z, t, registers) =>
      let offset ← (offsets.take (positions d)).computes at env
      let word ← computes_plus at (Z, offset)
      let equations ← Computes.pi (computes_forcedEquation wired narrow c) at (env, word, t)
      let coins ← (c'.wired.take (bandColumns μ (positions d))).computes at env
      let (ok, z) ← Band.computes_solve short narrow at (equations, fun j => coins j.rev)
      let product ← computes_bandProduct wired μ (positions d) at (env, z)
      let u ← computes_plus at (word, product)
      return (ok, fun j => z j.rev, u, registers)
  refine ⟨c'.skip (bandColumns μ (positions d)), _, program.mono (by count_bits; omega), fun env Z t registers => ?_⟩
  have solved := (describes_band narrow (β env) fun i => Z i + o env i + if (t i).value < 0 then 1 else 0).solve narrow.le
    (Finset.univ.filter fun i => num (c.byte 6 i env) < (t i).value.natAbs) fun j => c'.unread env j.rev
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at solved
  simp only [Tree.visit, Pi.add_apply, Tape.take_apply]
  rcases solved with ⟨flag, dependent⟩ | ⟨result, independent⟩
  · exact (ite_eq_left dependent).trans (ite_eq_right (flag.trans_ne zero_ne_one)).symm
  · exact (ite_eq_right independent).trans (by simp only [result]; rfl)

/-! ## An inner node -/

/-- The bias of a position of the left child, from the two biases above it and six coins. -/
def leftBias (t t' : Bias) (coins : Str 6) : Bias := .of (roundWith (t.value * t'.value) 64 (num coins))

theorem value_leftBias (t t' : Bias) (coins : Str 6) :
    (leftBias t t' coins).value = roundWith (t.value * t'.value) 64 (num coins) := by
  refine Bias.value_round ?_ (Nat.le_sub_one_of_lt (num_lt _))
  rw [abs_mul]
  exact mul_le_mul t.abs_value t'.abs_value (abs_nonneg _) (by norm_num)

/-- The first bias, with its sign turned if the left child has returned 1. -/
def turned (u : F2) (t : Bias) : ℤ := if u = 0 then t.value else -t.value

/-- The denominator of the bias of a position of the right child. A digit below it is drawn for the rounding. -/
def denominator (u : F2) (t t' : Bias) : ℕ := (4096 + turned u t * t'.value).toNat

def rightBias (u : F2) (t t' : Bias) (digit : ℕ) : ℤ := roundWith (4096 * (turned u t + t'.value)) (denominator u t t') digit

theorem denominator_range (u : F2) (t t' : Bias) :
    denominator u t t' < 2 ^ 14 ∧ |4096 * (turned u t + t'.value)| ≤ 64 * denominator u t t' := by
  have range : |turned u t| ≤ 64 := by unfold turned; split <;> simp [t.abs_value]
  obtain ⟨_, _⟩ := abs_le.1 range
  obtain ⟨_, _⟩ := abs_le.1 t'.abs_value
  have : turned u t * t'.value ≤ 4096 := by nlinarith
  have : 64 * (turned u t + t'.value) ≤ 4096 + turned u t * t'.value := by nlinarith
  have : -(64 * (turned u t + t'.value)) ≤ 4096 + turned u t * t'.value := by nlinarith
  rw [abs_le, denominator]
  omega

/-- A routine computes the biases of the right child, from the word `u` that the left child has returned. -/
theorem Cursor.exists_rightBiases (c : Cursor Env) (whole : l % 32 = 0) : ∃ (c' : Cursor Env)
    (run : Env × (Fin l → F2 × Bias × Bias) × Registers → (Fin l → Bias) × Registers),
    Computes run (1480 * l) ∧ ∀ env (u : Str l) (t t' : Fin l → Bias) registers,
      let drawn := (c.state env registers).digits (l / 32) fun i =>
        if h : i < l then denominator (u ⟨i, h⟩) (t ⟨i, h⟩) (t' ⟨i, h⟩) else 1
      let result := run (env, fun i => (u i, t i, t' i), registers)
      drawn.2 = c'.state env result.2 ∧ ∀ i, (result.1 i).value = rightBias (u i) (t i) (t' i) (drawn.1 i) := by
  have := len_bias
  obtain ⟨c', draw, draws, spec⟩ := c.exists_digits whole
  have bound := Computes.table (fun ((u, t, t') : F2 × Bias × Bias) => bin 14 (denominator u t t')) 17 14 (by count_bits; omega)
  have round := Computes.table (fun (((u, t, t'), digit) : (F2 × Bias × Bias) × Str 14) =>
    Bias.of (rightBias u t t' (num digit))) 31 8 (by count_bits; omega)
  refine ⟨c', _, Computes.mono (program% (env, above, registers) =>
    let bounds ← bound.each l at above
    let (digits, registers') ← draws at (env, bounds, registers)
    let biases ← round.each l at fun i => (above i, digits i)
    return (biases, registers')) (by omega), fun env u t t' registers => ?_⟩
  obtain ⟨final, digits⟩ := spec env (fun i => bin 14 (denominator (u i) (t i) (t' i))) registers
  simp only [num_bin (denominator_range _ _ _).1] at final digits
  refine ⟨final, fun i => ?_⟩
  rw [(digits i).1]
  exact Bias.value_round (denominator_range ..).2 (digits i).2

theorem visit_inner {left right : Tree d} {s s' : ℕ} (hl : VisitCosts β left s) (hr : VisitCosts β right s') :
    VisitCosts β (.inner left right) (1520 * positions d + 1 + s + s') := fun o offsets c => by
  have := len_bias
  obtain ⟨c₁, runLeft, visitLeft, leftSpec⟩ := hl o offsets (c.skip (8 * positions d))
  obtain ⟨c₂, runBiases, rightBiases, biasSpec⟩ := c₁.exists_rightBiases (l := positions d) (by rw [positions_eq]; omega)
  obtain ⟨c₃, runRight, visitRight, rightSpec⟩ := hr _ (offsets.drop left.offsetsLength) c₂
  have multiply := Computes.table (fun ((t, t', coins) : Bias × Bias × Str 6) => leftBias t t' coins) 22 8 (by count_bits; omega)
  have program : Computes (α := VisitInput Env (positions d + positions d))
      (β := VisitOutput (left.partsLength + right.partsLength) (positions d + positions d)) _ _ :=
    program% (env, Z, t, registers) =>
      let word ← computes_plus at (front Z, back Z)
      let biases ← multiply.each (positions d) at fun i => (front t i, back t i, c.byte 6 i env)
      let (ok, y, u, registers₁) ← visitLeft at (env, word, biases, registers)
      let (biases', registers₂) ← rightBiases at (env, fun i => (u i, front t i, back t i), registers₁)
      let (ok', y', u', registers₃) ← visitRight at (env, back Z, biases', registers₂)
      let both ← computes_gate (· * ·) at (ok, ok')
      let merged ← computes_merge at (u, u')
      return (both, Fin.append y y', merged, registers₃)
  refine ⟨c₃, _, program.mono (by count_bits; omega), fun env Z t registers => ?_⟩
  -- The results of the three calls, and what is known of them.
  let biases (i : Fin (positions d)) := leftBias (front t i) (back t i) (c.byte 6 i env)
  let first := runLeft (env, front Z + back Z, biases, registers)
  let middle := runBiases (env, fun i => (first.2.2.1 i, front t i, back t i), first.2.2.2)
  let second := runRight (env, back Z, middle.1, middle.2)
  have leftVisit := leftSpec env (front Z + back Z) biases registers
  obtain ⟨state, values⟩ := biasSpec env first.2.2.1 (front t) (back t) first.2.2.2
  have rightVisit := rightSpec env (back Z) middle.1 middle.2
  rw [funext fun i => value_leftBias (front t i) (back t i) (c.byte 6 i env)] at leftVisit
  rw [funext values, ← state] at rightVisit
  -- Together they are the visit of the node.
  rw [Tree.visit]
  refine (congrArg (Option.bind · _) leftVisit).trans ?_
  change Option.bind (if first.1 = 1 then _ else _) _ = if first.1 * second.1 = 1 then _ else _
  rcases F2.eq_zero_or_one first.1 with aborts | goesOn
  · rw [ite_eq_right (by simp [aborts]), ite_eq_right (by simp [aborts])]; rfl
  · rw [ite_eq_left goesOn]
    refine (congrArg (Option.map _) rightVisit).trans ((apply_ite _ (second.1 = 1) _ _).trans (if_congr ?_ rfl rfl))
    rw [goesOn, one_mul]

/-! ## A whole tree -/

/-- In each coded leaf, the positions and the columns can be numbered with 21 bits. -/
def leavesFit : {d : ℕ} → Tree d → Bool
  | _, .plain => true
  | d, .coded μ => positions d < 2 ^ 21 && bandColumns μ (positions d) < 2 ^ 21
  | _, .inner left right => leavesFit left && leavesFit right

def visitCost : {d : ℕ} → Tree d → ℕ
  | d, .plain => 20 * positions d
  | d, .coded μ => 1200 * positions d + 134200 * bandColumns μ (positions d) + 300
  | d + 1, .inner left right => 1520 * positions d + 1 + visitCost left + visitCost right

theorem visit_costs (wired : WiredTape β) (node : Tree d) (fit : leavesFit node) : VisitCosts β node (visitCost node) := by
  induction node with simp only [visitCost, leavesFit, Bool.and_eq_true, decide_eq_true_eq] at fit ⊢
  | plain => exact visit_plain
  | coded μ => exact visit_coded wired fit.1 fit.2
  | inner left right ihl ihr => exact visit_inner (ihl fit.1) (ihr fit.2)

end ConstantNoise.CompressCost
