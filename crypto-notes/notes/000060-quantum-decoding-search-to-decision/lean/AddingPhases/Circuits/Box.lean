import AddingPhases.Circuits.Coins
import AddingPhases.Definitions.BoxCircuits
import Shared.Quantum.Definitions.Queries

/-!
# Counting the runs of a black box

The rules for building circuits hold whatever a query costs, and for all values of the oracle at once. So we can count runs by
putting a price on them. If a run counts as `g` gates and `d` layers, then a circuit of size `q * g` makes at most `q` runs, and one
of depth below `(k + 1) * d` makes them in `k` rounds.
-/

noncomputable section
namespace AddingPhases
open Complexity Matrix Function Finset Shared.Quantum

variable {B X Y ι : Type} [Register B] [Register X] [Register Y] {g d q k depth : ℕ}

/-- The box, when a run counts as `g` gates and `d` layers. -/
abbrev priced (B : Type) [Bits B] (g d : ℕ) : Unit → OracleKind := fun _ => ⟨len B, 1, g, d⟩

/-! ## One run -/

/-- The function that has the table `T`. -/
def boxOf (T : (boxKind B).Table) (x : B) : F2 := if T (toQubits x ∘ (Finite.equivFin (Idx B)).symm) 0 then 1 else 0

theorem boxOf_boxTable (f : B → F2) : boxOf (boxTable f) = f := funext fun x => by
  have value : boxTable f (toQubits x ∘ (Finite.equivFin (Idx B)).symm) 0 ↔ f x = 1 := by
    have same : (toQubits x ∘ (Finite.equivFin (Idx B)).symm) ∘ Finite.equivFin (Idx B) = toQubits x := by ext; simp
    exact (@decide_eq_true_iff _ (_)).trans ⟨fun ⟨x', bits, h⟩ => toQubits_bijective.1 (bits.trans same) ▸ h, fun h => ⟨x, same.symm, h⟩⟩
  exact (if_congr value rfl rfl).trans (F2.eq_ite _).symm

variable (B) in
/-- The qubits of a run hold an argument and an answer. -/
def boxWires : (boxKind B).Qubits ≃ Idx (B × F2) := (Finite.equivFin (Idx B)).symm.sumCongr (Equiv.ofUnique (Fin 1) Unit)

/-- The gate of a run is the evaluation in superposition of Section 5. -/
theorem standardOracle_boxOf (T : (boxKind B).Table) (y x : B × F2) :
    standardOracle (boxOf T) y x = xorOracle T (toQubits y ∘ boxWires B) (toQubits x ∘ boxWires B) := by
  refine if_congr ((toQubits_comp_bijective (boxWires B)).1.eq_iff.symm.trans (Eq.congr_right (funext ?_))) rfl rfl
  rintro (i | i)
  · rfl
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (by decide : ∀ (b : F2) (v : Bool), decide (b + (if v then 1 else 0) = 1) = xor (decide (b = 1)) v) x.2 _

/-- One run computes the value of the box. -/
theorem samples_box : Samples (priced B g d) (fun o (x : B) => .pure (boxOf (o ()) x)) (g + 1) d := by
  have run : Runs (priced B g d) (oracles · ()) g d :=
    ⟨[.query () (.refl _)], le_rfl, .single _, fun _ => (Matrix.one_mul _).trans (onWires_refl _)⟩
  have applies : Applies (priced B g d) (fun o => standardOracle (boxOf (B := B) (o ()))) g d :=
    ⟨_, _, _, boxWires B, boxWires B, _, run, fun o => standardOracle_boxOf (o ())⟩
  refine .of_dilates ((applies.encodes.mul (.fresh F2)).mono (by simp) le_rfl) Prod.snd (fun b => ⟨(0, b), rfl⟩)
    fun o => dilates_iff.2 fun φ x x' => ?_
  rw [standardOracle, basisMap_mul_basisMap]
  by_cases same : x = x' <;> simp [basisMap_apply, Law.cex_pure, same, eq_comm (a := x')]

/-! ## From size and depth to runs and rounds -/

theorem queries_mul_le_size (C : List (Gate (priced B g d) ι)) : QOracleCircuit.queries C * g ≤ (C.map Gate.size).sum := by
  induction C with
  | nil => simp
  | cons gate C ih => cases gate <;> simp [Gate.size, add_mul] <;> omega

theorem length_le_size (pos : 0 < g) (C : List (Gate (priced B g d) ι)) : C.length ≤ (C.map Gate.size).sum := by
  induction C with
  | nil => simp
  | cons gate C ih => cases gate <;> simp [Gate.size] <;> omega

/-- A gate that starts in the layer `s` goes into the round `⌊s / d⌋`. -/
theorem FitsInLayers.fitsInRounds {C : List (Gate (priced B g d) ι)} (h : FitsInLayers C depth) (shallow : depth < (k + 1) * d) :
    FitsInRounds (kind := fun _ => boxKind B) C k := by
  have pos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have round (gate : Gate (priced B g d) ι) {s s' : ℕ} (ends : s + gate.layers ≤ s') :
      s / d + Gate.rounds (kind := fun _ => boxKind B) gate ≤ s' / d := by
    cases gate
    · exact Nat.div_le_div_right (Nat.le_of_succ_le ends)
    · exact (Nat.add_div_right s pos).ge.trans (Nat.div_le_div_right ends)
  have qubits (gate : Gate (priced B g d) ι) : Gate.qubits (kind := fun _ => boxKind B) gate = gate.qubits := by cases gate <;> rfl
  obtain ⟨start, ends, order⟩ := h
  exact ⟨(start · / d), fun i => (round _ (ends i)).trans (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).2 shallow)),
    fun i j lt shared => round _ (order i j lt (qubits (C.get i) ▸ qubits (C.get j) ▸ shared))⟩

/-- A faster run makes no gate end later. -/
theorem FitsInLayers.unpriced {C : List (Gate (priced B g d) ι)} (h : FitsInLayers C depth) (pos : 0 < d) :
    FitsInLayers (kind := fun _ => boxKind B) C depth := by
  have layers (gate : Gate (priced B g d) ι) : Gate.layers (kind := fun _ => boxKind B) gate ≤ gate.layers := by
    cases gate
    exacts [le_rfl, pos]
  have qubits (gate : Gate (priced B g d) ι) : Gate.qubits (kind := fun _ => boxKind B) gate = gate.qubits := by cases gate <;> rfl
  obtain ⟨start, ends, order⟩ := h
  exact ⟨start, fun i => (Nat.add_le_add_left (layers _) _).trans (ends i), fun i j lt shared =>
    (Nat.add_le_add_left (layers _) _).trans (order i j lt (qubits (C.get i) ▸ qubits (C.get j) ▸ shared))⟩

theorem BoxCircuit.Within.mono {C : BoxCircuit B X Y} {runs runs' layers layers' : ℝ} (h : C.Within runs k (runs * g) layers)
    (le : runs ≤ runs') (deeper : layers ≤ layers') : C.Within runs' k (runs' * g) layers' := fun A chosen =>
  let ⟨few, rounds, small, d, shallow, fits⟩ := h A chosen
  ⟨few.trans le, rounds, small.trans (mul_le_mul_of_nonneg_right le g.cast_nonneg), d, shallow.trans deeper, fits⟩

/-- The probabilities of the outputs add up to one. -/
theorem BoxCircuit.sum_prob (C : BoxCircuit B X Y) (f : B → F2) (x : X) : ∑ y, C.prob f x y = 1 := by
  have total (A : Algorithm (fun _ : Unit => boxKind B) X Y) :
      ∑ y : Y, A.prob (fun _ => xorOracle (boxTable f)) (toQubits x) (· = toQubits y) = 1 :=
    (toQubits_bijective.sum_comp fun v => A.prob _ (toQubits x) (· = v)).trans
      ((sum_outcomeProb _ (· ∘ A.output)).trans (A.isState (fun _ => boxTable f) x))
  simp only [BoxCircuit.prob, ← Law.ex_sum, total, Law.ex_const]

/-- A random choice among experiments that are cheap at a high price for each run is a circuit with few runs. -/
theorem exists_boxCircuit {Ω : Type} (coins : Law Ω) {μ : Ω → (B → F2) → X → Law Y}
    (h : ∀ ω, Samples (priced B g d) (fun o => μ ω (boxOf (o ()))) (q * g) depth) (pos : 0 < g) (shallow : depth < (k + 1) * d) :
    ∃ C : BoxCircuit B X Y, C.Within q k (q * g) depth ∧ ∀ f x y, C.prob f x y = coins.ex fun ω => (μ ω f x).mass y := by
  choose A size layers prob using fun ω => (h ω).exists_algorithm
  refine ⟨⟨coins.map A⟩, fun _ chosen => ?_, fun f x y => ?_⟩
  · obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 chosen
    have few := Nat.le_of_mul_le_mul_right ((queries_mul_le_size (A ω).circuit).trans (Nat.le_of_add_right_le (size ω))) pos
    have small := (Nat.add_le_add_right (length_le_size pos (A ω).circuit) _).trans (size ω)
    exact ⟨Nat.cast_le.2 few, (layers ω).fitsInRounds shallow, (Nat.cast_le.2 small).trans_eq (Nat.cast_mul q g), depth, le_rfl,
      (layers ω).unpriced (Nat.pos_of_ne_zero (by rintro rfl; omega))⟩
  · refine ((sum_eq_sum_iff_of_le (f := (coins.bind (μ · f x)).mass) fun y _ => ?_).1
      ((Law.sum_mass _).trans (BoxCircuit.sum_prob _ f x).symm) y (mem_univ y)).symm
    exact coins.ex_mono fun ω => le_of_eq_of_le (by rw [boxOf_boxTable]; rfl) (prob ω (fun _ => boxTable f) x y)

end AddingPhases
