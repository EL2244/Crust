import Superlinear.Definitions.Wires
import Superlinear.Wires.Dyads
import Superlinear.Sanity.Channels

/-! # Running a wired circuit one gate at a time

The probabilities of a wired circuit are defined by one sum over all its wires. Its terms are the entries of a matrix,
the *history*, which remembers the wires that were read as well as those that are still open. The history can be built
gate by gate. So a circuit of channels on a fixed register has the same probabilities if, at every time, the register
holds a suitable view of the history (`Simulates.prob_eq`). This serves to compare the two models in both directions. -/

noncomputable section
namespace Superlinear.WiredCircuit
open Shared.Quantum Wires Matrix Function Finset

variable {In Out κ : Type} (C : WiredCircuit In Out)

abbrev Wire : Type := QWire In C.adviceQubits C.size

/-- The two output wires of a gate. -/
def writes (g : Fin C.size) : Fin 2 ↪ C.Wire := ⟨.gate g, fun _ _ same => (QWire.gate.inj same).2⟩

/-- The two strings agree on the wires that are measured or discarded. -/
def Agree (y z : C.Wire → Bool) : Prop := ∀ w, C.IsClassical w ∨ (∀ g i, C.reads g i ≠ w) → y w = z w

/-- The wires before any gate has run, if the advice is the basis state `u`. -/
def initial (x : In → Bool) (u : Fin C.adviceQubits → Bool) : C.Wire → Bool
  | .input i => x i
  | .constant b => b
  | .advice j => u j
  | .gate _ _ => false

/-- What gate `g` contributes at the time `t`. Until it has run, its output wires are in the state |00⟩. -/
def factor (t : ℕ) (g : Fin C.size) (y z : C.Wire → Bool) : ℂ :=
  (if g.val < t then C.channel g (dyad (y ∘ C.reads g) (z ∘ C.reads g)) else dyad (fun _ => false) fun _ => false)
    (y ∘ C.writes g) (z ∘ C.writes g)

/-- At the time when a gate runs, no other factor looks at its output wires. -/
theorem factor_overwrite {g g' : Fin C.size} (other : g' ≠ g) (p q y z) :
    C.factor g g' (overwrite (C.writes g) p y) (overwrite (C.writes g) q z) = C.factor (g + 1) g' y z := by
  have apart (p y) : overwrite (C.writes g) p y ∘ C.writes g' = y ∘ C.writes g' :=
    overwrite_comp_of_disjoint _ _ _ fun _ _ same => other (QWire.gate.inj same).1.symm
  have ne : g'.val ≠ g.val := fun same => other (Fin.ext same)
  rw [factor, factor, apart, apart]
  by_cases earlier : g'.val < g.val
  · have unread (p y) : overwrite (C.writes g) p y ∘ C.reads g' = y ∘ C.reads g' :=
      overwrite_comp_of_disjoint _ _ _ fun _ _ same => Nat.lt_asymm earlier (C.reads_earlier _ _ _ _ same.symm)
    rw [ite_eq_left earlier, ite_eq_left (by omega), unread, unread]
  · rw [ite_eq_right earlier, ite_eq_right (by omega)]

variable [Fintype In]

/-- The product of the coefficients of the input, the advice and the first `t` gates. -/
def history (x : In → Bool) (t : ℕ) : Op (C.Wire → Bool) := of fun y z =>
  (if (y ∘ .input = x ∧ y ∘ .constant = id) ∧ z ∘ .input = x ∧ z ∘ .constant = id
    then C.advice (y ∘ .advice) (z ∘ .advice) else 0) * ∏ g, C.factor t g y z

theorem factor_ne_zero {x t y z} (occurs : C.history x t y z ≠ 0) (g) : C.factor t g y z ≠ 0 :=
  fun zero => right_ne_zero_of_mul occurs (prod_eq_zero (mem_univ g) zero)

theorem sources_eq {x t y z} (occurs : C.history x t y z ≠ 0) :
    y ∘ .input = z ∘ .input ∧ y ∘ .constant = z ∘ .constant := by
  obtain ⟨⟨hy, hz⟩, -⟩ := ite_ne_right_iff.1 (left_ne_zero_of_mul occurs)
  exact ⟨hy.1.trans hz.1.symm, hy.2.trans hz.2.symm⟩

variable [DecidableEq In]

open Classical in
theorem prob_eq_sum_history (x : In → Bool) (E : (Out → Bool) → Prop) :
    C.prob x E = (∑ y, ∑ z, if E (y ∘ C.output) ∧ C.Agree y z then C.history x C.size y z else 0).re := by
  refine congrArg Complex.re (sum_congr (by congr!) fun y _ => sum_congr (by congr!) fun z _ => ?_)
  by_cases counted : E (y ∘ C.output) ∧ C.Agree y z
  · have inputs : z ∘ .input = y ∘ .input := funext fun i => (counted.2 _ (.inl (C.input_classical i))).symm
    have constants : z ∘ .constant = y ∘ .constant := funext fun b => (counted.2 _ (.inl (C.constant_classical b))).symm
    rw [ite_eq_left counted, history, of_apply, inputs, constants, ite_mul, zero_mul]
    by_cases given : y ∘ .input = x ∧ y ∘ .constant = id
    · rw [ite_eq_left ⟨given.1, given.2, counted⟩, ite_eq_left ⟨given, given⟩]
      refine congrArg _ (prod_congr rfl fun g _ => ?_)
      rw [factor, ite_eq_left g.is_lt]
      rfl
    · rw [ite_eq_right fun h => given ⟨h.1, h.2.1⟩, ite_eq_right fun h => given h.1]
  · rw [ite_eq_right counted, ite_eq_right fun h => counted h.2.2]

theorem history_zero (x : In → Bool) : C.history x 0 = relabel (C.initial x) C.advice := by
  classical
  let Fresh (y : C.Wire → Bool) := (y ∘ .input = x ∧ y ∘ .constant = id) ∧ ∀ g, y ∘ C.writes g = fun _ => false
  have split (y u) : y = C.initial x u ↔ Fresh y ∧ y ∘ .advice = u := by
    refine ⟨fun same => same ▸ ⟨⟨⟨rfl, rfl⟩, fun _ => rfl⟩, rfl⟩, fun ⟨⟨⟨input, constant⟩, gate⟩, advice⟩ => ?_⟩
    funext w
    cases w
    exacts [congrFun input _, congrFun constant _, congrFun advice _, congrFun (gate _) _]
  ext y z
  trans if Fresh y ∧ Fresh z then C.advice (y ∘ .advice) (z ∘ .advice) else 0
  · simp only [history, factor, of_apply, Nat.not_lt_zero, ite_false, dyad_apply, prod_boole, mem_univ, true_implies,
      forall_and, ite_zero_mul_ite_zero, mul_one]
    exact if_congr and_and_and_comm rfl rfl
  · by_cases hy : Fresh y <;> by_cases hz : Fresh z <;> simp [relabel, expand_apply, dyad_apply, split, hy, hz, ite_and]

/-- **One gate.** In each term of the history, it writes the result of its channel on its output wires. -/
theorem history_succ (x : In → Bool) (g : Fin C.size) : C.history x (g + 1) = expand (C.history x g) fun y z =>
    written (C.writes g) (C.channel g (dyad (y ∘ C.reads g) (z ∘ C.reads g))) y z := by
  classical
  ext Y Z
  -- Only one term contributes to an entry: the one in which these wires were blank and all others are the same.
  let blank := overwrite (C.writes g) fun _ => false
  have kept {μ : Type} (u : μ → C.Wire) (other : ∀ j m, .gate g j ≠ u m) (y) : blank y ∘ u = y ∘ u :=
    overwrite_comp_of_disjoint _ _ _ other
  have unread := kept (C.reads g) fun _ _ same => Nat.lt_irrefl _ (C.reads_earlier _ _ _ _ same.symm)
  rw [expand_apply, ← Fintype.sum_prod_type', Fintype.sum_eq_single (blank Y, blank Z)]
  · have same (y) : AgreeOutside (C.writes g) y (blank y) := fun _ outside => (overwrite_of_notMem _ _ _ outside).symm
    have before : C.factor g g (blank Y) (blank Z) = 1 := by simp [factor, blank, dyad_apply]
    have others :
        ∏ g' ∈ univ.erase g, C.factor g g' (blank Y) (blank Z) = ∏ g' ∈ univ.erase g, C.factor (g + 1) g' Y Z :=
      prod_congr rfl fun g' other => C.factor_overwrite (ne_of_mem_erase other) ..
    simp only [written_apply, same, and_self, ite_true, history, of_apply, unread, kept .input (by simp),
      kept .constant (by simp), kept .advice (by simp), ← prod_erase_mul _ _ (mem_univ g), before, others]
    rw [factor, ite_eq_left (Nat.lt_succ_self _), mul_one, mul_assoc]
  · rintro ⟨y, z⟩ other
    by_contra occurs
    have wasBlank := C.factor_ne_zero (left_ne_zero_of_mul occurs) g
    have same := right_ne_zero_of_mul occurs
    rw [factor, ite_eq_right (Nat.lt_irrefl _), dyad_apply, ite_ne_right_iff] at wasBlank
    rw [written_apply, ite_ne_right_iff] at same
    exact other (Prod.ext ((overwrite_eq_iff ..).2 ⟨same.1.1, wasBlank.1.1.symm⟩).symm
      ((overwrite_eq_iff ..).2 ⟨same.1.2, wasBlank.1.2.symm⟩).symm)

/-- The channel `gate` does to a view of the wires what the gate `g` does to the wires themselves. -/
def KeepsStep {ι : Type} [Fintype ι] (view : ℕ → (C.Wire → Bool) → ι → Bool) (g : Fin C.size)
    (gate : Op (ι → Bool) → Op (ι → Bool)) : Prop :=
  ∀ y z, y ∘ C.writes g = z ∘ C.writes g → gate (dyad (view g y) (view g z)) =
    expand (C.channel g (dyad (y ∘ C.reads g) (z ∘ C.reads g))) fun p q =>
      dyad (view (g + 1) (overwrite (C.writes g) p y)) (view (g + 1) (overwrite (C.writes g) q z))

variable [Fintype κ] [DecidableEq κ]

/-- A circuit of channels on a fixed register runs in step with `C`. When `t` gates have run and the wires carry `y`,
the register holds `view t y`. -/
structure Simulates (advice : Op (κ → Bool)) (gate : Fin C.size → Op (In ⊕ κ → Bool) → Op (In ⊕ κ → Bool))
    (output : Out → In ⊕ κ) (view : ℕ → (C.Wire → Bool) → In ⊕ κ → Bool) : Prop where
  start : ∀ x, relabel (Sum.elim x) advice = relabel (view 0 ∘ C.initial x) C.advice
  isChannel : ∀ g, IsChannel (gate g)
  step : ∀ g, C.KeepsStep view g (gate g)
  /-- At the end the register holds the wires that are measured or discarded. -/
  measured : ∀ x y z, C.history x C.size y z ≠ 0 → (view C.size y = view C.size z ↔ C.Agree y z)
  output : ∀ y, view C.size y ∘ output = y ∘ C.output

/-- Then the two circuits have the same probabilities. -/
theorem Simulates.prob_eq {C : WiredCircuit In Out} {advice : Op (κ → Bool)} {gate output view}
    (h : C.Simulates advice gate output view) (x : In → Bool) (E : (Out → Bool) → Prop) :
    C.prob x E = expectation (proj fun z => E (z ∘ output))
      ((List.ofFn gate).foldl (fun ρ gate => gate ρ) (inputDensity x advice)) := by
  classical
  have runs (t : ℕ) (ht : t ≤ C.size) :
      ((List.ofFn gate).take t).foldl (fun ρ gate => gate ρ) (inputDensity x advice) =
        relabel (view t) (C.history x t) := by
    induction t with
    | zero => rw [history_zero, relabel_relabel, ← h.start, ← inputDensity_eq_relabel]; rfl
    | succ t ih =>
      rw [List.take_succ_eq_append_getElem (by rwa [List.length_ofFn]), List.foldl_append, ih (by omega),
        List.getElem_ofFn, C.history_succ x ⟨t, ht⟩]
      simp only [List.foldl, relabel, written, map_expand (h.isChannel _).hasKraus, expand_expand, dyad_expand]
      refine expand_congr fun y z occurs => h.step ⟨t, ht⟩ y z ?_
      have blank := C.factor_ne_zero occurs ⟨t, ht⟩
      rw [factor, ite_eq_right (Nat.lt_irrefl _), dyad_apply, ite_ne_right_iff] at blank
      exact blank.1.1.trans blank.1.2.symm
  have final := runs C.size le_rfl
  rw [List.take_of_length_le List.length_ofFn.le] at final
  rw [final, prob_eq_sum_history, expectation, relabel, expand]
  simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]
  refine congrArg Complex.re (sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_)
  by_cases occurs : C.history x C.size y z = 0
  · simp [occurs]
  have diagonal (F : (In ⊕ κ → Bool) → Prop) (a b) : (proj F * dyad a b).trace = if F a ∧ a = b then 1 else 0 := by
    by_cases same : a = b <;> simp [Matrix.trace, proj, dyad_apply, ite_and, same]
  rw [diagonal, mul_ite, mul_one, mul_zero]
  exact if_congr (by rw [h.output, h.measured x y z occurs]) rfl rfl

end Superlinear.WiredCircuit
