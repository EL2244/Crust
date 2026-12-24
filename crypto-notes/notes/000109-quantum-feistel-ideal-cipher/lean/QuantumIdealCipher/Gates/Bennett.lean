import QuantumIdealCipher.Gates.Flips
import Shared.Complexity.Definitions.Netlist

/-! # From Boolean circuits to reversible circuits

This is Bennett's method. A circuit is evaluated gate by gate, its outputs are added to a second register, and the
evaluation is undone (`addValue`). With a circuit for the inverse map, the input can then be erased (`inPlace`).

The first `2w` bits are the two registers, of `w` bits each. The others are clean ancillas: two for the constants, and
then one for each gate. -/

noncomputable section
namespace QuantumIdealCipher.Bennett
open Complexity (Gates Netlist)
variable {w s : ℕ} (C : Gates (Fin w) (Fin w) s) (src dst : ℕ)

/-- An input, a constant or the output of a gate. -/
abbrev Wire (w s : ℕ) : Type := Fin w ⊕ F2 ⊕ Fin s

/-- Where a constant is kept. -/
def constant (w : ℕ) (c : F2) : ℕ := if c = 0 then 2 * w else 2 * w + 1

/-- Where a wire is found when the first `g` gates have been evaluated. The later gates count as zero. -/
def wire (g : ℕ) (v : Wire w s) : ℕ :=
  v.elim (fun i => src + i.val) (Sum.elim (constant w) fun j => if j.val < g then 2 * w + 2 + j.val else constant w 0)

/-- Evaluates gate number `g`, as a polynomial `c₀ + c₁ x + c₂ y + c₃ x y` in its two arguments. -/
def evaluateGate (g : Fin s) : List Flip :=
  [(.inr (.inl (C.op g 0 0)), .inr (.inl 1)),
    (.inr (.inl (C.op g 0 0 + C.op g 1 0)), C.left g),
    (.inr (.inl (C.op g 0 0 + C.op g 0 1)), C.right g),
    (if C.op g 0 0 + C.op g 1 0 + C.op g 0 1 + C.op g 1 1 = 0 then .inr (.inl 0) else C.left g, C.right g)].map
    fun p : Wire w s × Wire w s => (2 * w + 2 + g.val, some (wire src g p.1, wire src g p.2))

/-- Sets the constant 1, and evaluates all the gates on the register at `src`. -/
def evaluate : List Flip := (2 * w + 1, none) :: (List.finRange s).flatMap (evaluateGate C src)

/-- Adds to the register at `dst` the value of the circuit on the register at `src`. -/
def addValue : List Flip := evaluate C src ++ copyBits (fun k => wire src s (C.out k)) dst ++ (evaluate C src).reverse

/-- Replaces the first register by the value of `F`, where `G` computes the inverse map. -/
def inPlace (F G : Netlist (Fin w) (Fin w)) : List Flip :=
  addValue F.2 0 w ++ addValue G.2 w 0 ++ copyBits (fun k : Fin w => w + k.val) 0 ++ copyBits (fun k : Fin w => k.val) w

/-! ## Which bits are touched -/

theorem wire_range (g : ℕ) (v : Wire w s) :
    src ≤ wire src g v ∧ wire src g v < src + w ∨ 2 * w ≤ wire src g v ∧ wire src g v < 2 * w + 2 + g := by
  rcases v with i | c | j <;> simp only [wire, constant, Sum.elim_inl, Sum.elim_inr, ite_true]
  · omega
  all_goals split_ifs <;> omega

/-- The evaluation writes to ancillas, and reads the input and earlier ancillas. -/
theorem evaluate_range : ∀ g ∈ evaluate C src, (2 * w < g.1 ∧ g.1 < 2 * w + 2 + s) ∧
    g.Reads fun i => src ≤ i ∧ i < src + w ∨ 2 * w ≤ i ∧ i < g.1 := by
  refine List.forall_mem_cons.2 ⟨⟨by omega, trivial⟩, ?_⟩
  simp only [List.forall_mem_flatMap, evaluateGate, List.forall_mem_map]
  exact fun g _ p _ => ⟨by omega, wire_range .., wire_range ..⟩

variable {src dst}

theorem valid_evaluate (inside : src ≤ w) : ∀ g ∈ evaluate C src, g.Valid (2 * w + 2 + s) := fun g hg =>
  have ⟨writes, reads⟩ := evaluate_range C src g hg
  ⟨writes.2, reads.mono fun i _ => by omega⟩

theorem valid_addValue (registers : src = 0 ∧ dst = w ∨ src = w ∧ dst = 0) :
    ∀ g ∈ addValue C src dst, g.Valid (2 * w + 2 + s) := by
  have valid := valid_evaluate C (src := src) (by omega)
  simp only [addValue, List.forall_mem_append, List.mem_reverse]
  refine ⟨⟨valid, valid_copyBits (fun k => ?_) (fun k => ?_) (by omega)⟩, valid⟩
  all_goals
    have := wire_range src s (C.out k)
    omega

theorem valid_inPlace (F G : Netlist (Fin w) (Fin w)) {N : ℕ} (room : 2 * w + 2 + F.1 + G.1 ≤ N) :
    ∀ g ∈ inPlace F G, g.Valid N := by
  simp only [inPlace, List.forall_mem_append]
  refine ⟨⟨⟨fun g hg => ?_, fun g hg => ?_⟩, ?_⟩, ?_⟩
  · exact (valid_addValue _ (.inl ⟨rfl, rfl⟩) g hg).mono (by omega)
  · exact (valid_addValue _ (.inr ⟨rfl, rfl⟩) g hg).mono (by omega)
  all_goals exact valid_copyBits (fun _ => by omega) (fun _ => by omega) (by omega)

/-! ## What is computed -/

/-- In the row `y`, the first `g` gates have been evaluated on the input `x`. -/
structure Evaluated (src : ℕ) (x : Fin w → F2) (g : ℕ) (y : ℕ → F2) : Prop where
  clean : ∀ i, 2 * w + 2 + g ≤ i → y i = 0
  wires : ∀ v, y (wire src g v) = v.elim x (Sum.elim id fun j : Fin s => if j.val < g then C.value x j else 0)

section Evaluation
variable {C} {x : Fin w → F2} {y z : ℕ → F2} {g : Fin s} (inside : src ≤ w)
include inside

theorem wire_lt (g : ℕ) (v : Wire w s) : wire src g v < 2 * w + 2 + g := by
  have := wire_range src g v
  omega

/-- The next gate's ancilla receives its value, and nothing else changes. -/
theorem Evaluated.flips_evaluateGate (h : Evaluated C src x g y) (i : ℕ) :
    flips (evaluateGate C src g) y i = if 2 * w + 2 + g.val = i then C.value x g else y i := by
  have parallel : ∀ f ∈ evaluateGate C src g, ¬f.1 < 2 * w + 2 + g.val ∧ f.Reads (· < 2 * w + 2 + g.val) :=
    List.forall_mem_map.2 fun p _ => ⟨lt_irrefl _, wire_lt inside .., wire_lt inside ..⟩
  rw [flips_parallel (· < 2 * w + 2 + g.val) parallel, evaluateGate]
  obtain rfl | other := eq_or_ne (2 * w + 2 + g.val) i
  swap
  · simp [other]
  rw [ite_eq_left rfl, Gates.value, h.clean _ le_rfl]
  simp only [List.map, List.sum_cons, List.sum_nil, ite_true, Flip.value, Option.elim_some, h.wires,
    apply_ite (Sum.elim x _), Sum.elim_inl, Sum.elim_inr, id, Fin.val_fin_lt]
  -- The polynomial has the truth table of the gate.
  generalize Sum.elim x _ (C.left g) = a, Sum.elim x _ (C.right g) = b
  rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl
  all_goals
    generalize C.op g 0 0 = c₀, C.op g 1 0 = c₁, C.op g 0 1 = c₂, C.op g 1 1 = c₃
    revert c₀ c₁ c₂ c₃
    decide

theorem Evaluated.succ (h : Evaluated C src x g y) : Evaluated C src x (g + 1) (flips (evaluateGate C src g) y) where
  clean i hi := by rw [h.flips_evaluateGate inside, ite_eq_right (by omega), h.clean i (by omega)]
  wires v := by
    rw [h.flips_evaluateGate inside]
    by_cases new : v = .inr (.inr g)
    · simp [new, wire]
    have earlier (j : Fin s) (hj : v = .inr (.inr j)) : j.val < g + 1 ↔ j.val < g := by
      have : j.val ≠ g := fun e => new (by rw [hj, Fin.ext e])
      omega
    have stays : wire src (g + 1) v = wire src g v := by
      rcases v with _ | _ | j
      exacts [rfl, rfl, if_congr (earlier j rfl) rfl rfl]
    rw [stays, ite_eq_right (wire_lt inside ..).ne', h.wires]
    rcases v with _ | _ | j
    exacts [rfl, rfl, if_congr (earlier j rfl).symm rfl rfl]

theorem evaluated_zero (clean : ∀ i, 2 * w ≤ i → z i = 0) :
    Evaluated C src (fun i => z (src + i.val)) 0 (Flip.run (2 * w + 1, none) z) where
  clean i hi := by simp [Flip.run, clean i (by omega), show 2 * w + 1 ≠ i by omega]
  wires := by
    rintro (i | c | j)
    · simp [Flip.run, wire, show 2 * w + 1 ≠ src + i by omega]
    · rcases F2.eq_zero_or_one c with rfl | rfl <;> simp [Flip.run, Flip.value, wire, constant, clean]
    · simp [Flip.run, wire, constant, clean]

/-- After the evaluation, the output wires hold the value of the circuit. -/
theorem flips_evaluate (clean : ∀ i, 2 * w ≤ i → z i = 0) (k : Fin w) :
    flips (evaluate C src) z (wire src s (C.out k)) = C.run (fun i => z (src + i.val)) k := by
  have upTo (g) (hg : g ≤ s) : Evaluated C src (fun i => z (src + i.val)) g
      (flips (((List.finRange s).take g).flatMap (evaluateGate C src)) (Flip.run (2 * w + 1, none) z)) := by
    induction g with
    | zero => exact evaluated_zero inside clean
    | succ g ih =>
      rw [List.take_succ_eq_append_getElem (by simpa using hg), List.flatMap_append, flips_append,
        List.flatMap_singleton, List.getElem_finRange]
      exact (ih (by omega)).succ (g := ⟨g, hg⟩) inside
  have output := (upTo s le_rfl).wires (C.out k)
  rw [List.take_of_length_le (by simp)] at output
  simpa only [Fin.is_lt, ite_true, evaluate, flips_cons, Gates.run] using output

end Evaluation

/-- Compute, copy and uncompute. The sole effect is to add the row `y` that has the value at `dst`. -/
theorem flips_addValue (registers : src = 0 ∧ dst = w ∨ src = w ∧ dst = 0) {z y : ℕ → F2}
    (clean : ∀ i, 2 * w ≤ i → z i = 0) (inside : C.run (fun i => z (src + i.val)) = fun k => y (dst + k.val))
    (outside : ∀ i, i < dst ∨ dst + w ≤ i → y i = 0) : flips (addValue C src dst) z = z + y := by
  have copied : flips (copyBits (fun k => wire src s (C.out k)) dst) (flips (evaluate C src) z) =
      flips (evaluate C src) z + y := by
    refine flips_copyBits (fun k => ?_) (fun k => (flips_evaluate (by omega) clean k).trans (congrFun inside k)) outside
    have := wire_range src s (C.out k)
    omega
  have unread : ∀ g ∈ (evaluate C src).reverse, g.Reads fun i => y i = 0 := fun g hg =>
    (evaluate_range C src g (List.mem_reverse.1 hg)).2.mono fun i _ => outside i (by omega)
  rw [addValue, flips_append, flips_append, copied, flips_add unread, flips_reverse (valid_evaluate C (by omega))]

/-- **Bennett's theorem.** If `F` takes `x` to `y` and `G` takes `y` to `x`, then `x` is replaced by `y`, and the
ancillas are left clean. -/
theorem flips_inPlace {F G : Netlist (Fin w) (Fin w)} {x y : ℕ → F2} (hx : ∀ i, w ≤ i → x i = 0)
    (hy : ∀ i, w ≤ i → y i = 0) (forward : F.run (x ·) = (y ·.val)) (backward : G.run (y ·) = (x ·.val)) :
    flips (inPlace F G) x = y := by
  -- The row with `y` in the second register.
  let y' (i : ℕ) : F2 := if w ≤ i then y (i - w) else 0
  have outside (i) (h : i < w ∨ w + w ≤ i) : y' i = 0 := ite_eq_right_iff.2 fun _ => hy _ (by omega)
  have inside (i) : y' (w + i) = y i := by simp [y']
  have compute : flips (addValue F.2 0 w) x = x + y' := by
    refine flips_addValue F.2 (.inl ⟨rfl, rfl⟩) (fun i _ => hx i (by omega)) ?_ outside
    simp only [zero_add, inside]
    exact forward
  have erase : flips (addValue G.2 w 0) (x + y') = x + y' + x := by
    refine flips_addValue G.2 (.inr ⟨rfl, rfl⟩) (fun i _ => ?_) ?_ fun i _ => hx i (by omega)
    · simp [hx i (by omega), outside i (by omega)]
    · simp only [Pi.add_apply, hx _ (Nat.le_add_right ..), zero_add, inside]
      exact backward
  have copy : flips (copyBits (fun k : Fin w => w + k.val) 0) y' = y' + y :=
    flips_copyBits (fun _ => by omega) (fun k => by rw [inside, zero_add]) fun i _ => hy i (by omega)
  have clear : flips (copyBits (fun k : Fin w => k.val) w) (y' + y) = y' + y + y' :=
    flips_copyBits (fun _ => by omega) (fun k => by simp [inside, outside k (.inl k.2)]) outside
  rw [inPlace, flips_append, flips_append, flips_append, compute, erase, add_comm x, add_add_cancel_right, copy, clear,
    add_comm y', add_add_cancel_right]

end QuantumIdealCipher.Bennett
