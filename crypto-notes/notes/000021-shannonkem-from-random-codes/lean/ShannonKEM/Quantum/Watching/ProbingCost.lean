import ShannonKEM.Quantum.Watching.Probing
/-!
# Probes are cheap

They add a few gates to each query, and four layers to its 194.
-/
namespace ShannonKEM.KEM

/-- Queries are not free, and a hash query has an answer and takes 194 layers. -/
structure QuantumInterface.IsOrdinary (I : QuantumInterface) : Prop where
  layers : I.hashLayers = 194
  cost : ∀ k, 1 ≤ I.cost k
  answer : Nonempty (I.Answer I.hash)

namespace Watching
open Classical Sum Instruction
variable {I : QuantumInterface} {Answer : I.Kind → Type} {In Out W Q : Type} {n : ℕ}
  (ρ : Reflection) (e : ∀ k, Answer k ≃ I.Answer k ⊕ Fin n) (a₀ : I.Answer I.hash)
  (verdicts : List (Fin n × Bool))

private theorem sum_flatMap_const {α β : Type} {T : α → List β} {w : β → ℕ} {c : ℕ} (l : List α)
    (h : ∀ a, ((T a).map w).sum = c) : ((l.flatMap T).map w).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, h, ih,
      List.length_cons]; ring

/-- The weight of a translated query, if a classical gate weighs `g` and `m` measurements `u m`. -/
private theorem weights (w : Instruction (answering I Answer) (In ⊕ W ⊕ Extra) (Q ⊕ Q × Fin n) → ℕ)
    (g : ℕ) (u : ℕ → ℕ) (gate : ∀ op a b c, w (.classical (.gate op a b c)) = g)
    (measure : ∀ m q o, w (.measure m q o) = u m) :
    (∀ k query answer, (((probing ρ e a₀ verdicts).ask k query answer).map w).sum =
      w (.classical (.ask k (oldWire ∘ query) (flaggedAnswer e answer))) + verdicts.length * (g + g)) ∧
    ∀ m registers, (((probing ρ e a₀ verdicts).queries m registers).map w).sum =
      2 * w (.gates _ (reflections_disjoint ρ a₀ registers)) +
        w (.queries m (probedRegisters (e I.hash) a₀ registers)) +
        verdicts.length * (u m + m * (g + g)) := by
  have one (v i) : ((record v i).map (w ∘ .classical)).sum = g + g := by simp [record, gate]
  refine ⟨fun k query answer => ?_, fun m registers => ?_⟩
  · simp only [probing, List.map_cons, List.sum_cons, List.map_map]
    rw [sum_flatMap_const _ fun _ => one _ _]
  · simp only [probing, List.map_cons, List.sum_cons]
    rw [sum_flatMap_const (c := u m + m * (g + g)) _ fun _ => by
      rw [readout, List.map_cons, List.sum_cons, List.map_map, measure, sum_flatMap_const _ (one _),
        List.length_range]]
    ring

private theorem sum_map_combination {α : Type} (l : List α) (u v : α → ℕ) (a b : ℕ) :
    (l.map fun i => a * u i + b * v i).sum = a * (l.map u).sum + b * (l.map v).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem one_instruction (ordinary : I.IsOrdinary) (few : n ≤ 3 ∧ verdicts.length ≤ 2)
    (i : Instruction I (In ⊕ W) Q) :
    let l := (probing ρ e a₀ verdicts).instruction i
    (l.map classicalCost).sum ≤ 13 * i.classicalCost ∧ (l.map askedCost).sum ≤ i.askedCost ∧
      (l.map plainGates).sum ≤ i.plainGates + 32 * i.queryCount ∧
      (l.map queryCount).sum ≤ i.queryCount ∧ 20 * (l.map layers).sum ≤ 21 * i.layers := by
  have weights := weights (In := In) (W := W) (Q := Q) ρ e a₀ verdicts
  have w₁ := weights classicalCost 1 (fun m => m) (fun _ _ _ _ => rfl) fun _ _ _ => rfl
  have w₂ := weights askedCost 0 (fun _ => 0) (fun _ _ _ _ => rfl) fun _ _ _ => rfl
  have w₃ := weights plainGates 0 (fun m => m) (fun _ _ _ _ => rfl) fun _ _ _ => rfl
  have w₄ := weights queryCount 0 (fun _ => 0) (fun _ _ _ _ => rfl) fun _ _ _ => rfl
  have w₅ := weights layers 0 (fun _ => 1) (fun _ _ _ _ => rfl) fun _ _ _ => rfl
  cases i with
  | classical step =>
    cases step with
    | ask k query answer =>
      simp only [Translation.instruction, w₁.1, w₂.1, w₃.1, w₄.1, w₅.1]
      simp only [classicalCost, askedCost, plainGates, queryCount, layers, Step.cost]
      have := ordinary.cost k
      omega
    | _ =>
      simp [Translation.instruction, classicalCost, askedCost, plainGates, queryCount, layers,
        Step.cost] <;> omega
  | queries m registers =>
    simp only [Translation.instruction, w₁.2, w₂.2, w₃.2, w₄.2, w₅.2]
    have := Nat.mul_le_mul_left m few.1
    obtain h | h | h : verdicts.length = 0 ∨ verdicts.length = 1 ∨ verdicts.length = 2 := by omega
    all_goals
      simp [classicalCost, askedCost, plainGates, queryCount, layers, reflections, Function.comp_def,
        ordinary.layers, h, List.map_const']
      omega
  | _ =>
    simp only [Translation.instruction]
    (try split_ifs) <;>
      simp [classicalCost, askedCost, plainGates, queryCount, layers, Placement.layer,
        Function.comp_def] <;> omega

theorem probedProgram_within {E : QuantumProgram I In Out} {r : Resources} (hE : E.Within r)
    (ordinary : I.IsOrdinary) (few : n ≤ 3 ∧ verdicts.length ≤ 2) (output) :
    (probedProgram ρ e a₀ verdicts E output).Within r.watched := by
  let T := (probing (In := In) (W := E.Wire) (Q := E.Qubit) ρ e a₀ verdicts).instruction
  have one := one_instruction (In := In) (W := E.Wire) (Q := E.Qubit) ρ e a₀ verdicts ordinary few
  have total {w : _ → ℕ} {w' : _ → ℕ} (h : ∀ i, ((T i).map w').sum ≤ w i) :
      ((((E.instructions.flatMap T).map w').sum : ℕ) : ℝ) ≤ ((E.instructions.map w).sum : ℕ) :=
    Nat.cast_le.2 (sum_flatMap_le fun i _ => h i)
  refine ⟨(total (w := fun i => 13 * i.classicalCost + 0 * i.classicalCost) fun i =>
      (one i).1.trans (by simp)).trans ?_,
    (total fun i => (one i).2.1).trans hE.asked,
    (total (w := fun i => 1 * i.plainGates + 32 * i.queryCount) fun i =>
      (one i).2.2.1.trans (by simp)).trans ?_,
    (total fun i => (one i).2.2.2.1).trans hE.queries, ?_⟩
  iterate 2
    rw [sum_map_combination]
    simp only [Resources.watched, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
    have steps := hE.steps
    rw [QuantumProgram.classicalCost] at steps
    linarith [hE.plainGates, hE.queries]
  have depth : 20 * (probedProgram ρ e a₀ verdicts E output).depth ≤ 21 * E.depth :=
    longestPhase_flatMap_le (T := T) rfl (fun i _ h => ⟨by
      rcases i with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;>
        simp [T, Translation.instruction, probing, readout] at h ⊢, (one i).2.2.2.2⟩) le_rfl
  have depth : (20 * (probedProgram ρ e a₀ verdicts E output).depth : ℝ) ≤ 21 * E.depth := by
    exact_mod_cast depth
  simp only [Resources.watched]
  linarith [hE.depth]

end Watching
end ShannonKEM.KEM
