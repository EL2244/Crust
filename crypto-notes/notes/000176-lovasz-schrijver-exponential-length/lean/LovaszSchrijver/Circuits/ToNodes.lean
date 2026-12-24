import LovaszSchrijver.Circuits.Duality
import LovaszSchrijver.Circuits.Values

/-!
# From gates to nodes (Section 7.2)

Let each row and each column be an input of a circuit. The node of a gate compares its values on the two. An input gives a
leaf, and a monotone real gate gives a union node. The node of a linear programming gate fails only where an auxiliary
conical node fails. So each gate costs two nodes.
-/

noncomputable section

namespace LSLowerBound
open Filter Finset Matrix ProofSystems
variable {V X Y ι : Type} {k m : ℕ}

/-- The node `g` fails only where some node fails that can be inferred from the premises. -/
def Node.Covered (violates : V → X → Y → Prop) (m : ℕ) (premises : List (Node X Y)) (g : Node X Y) : Prop :=
  ∃ g', Node.Infers violates m premises g' ∧ ∀ x y, g.Fails x y → g'.Fails x y

theorem add_mulVec_mono {n : ℕ} (b : Fin n → ℝ) {B : Matrix (Fin n) (Fin k) ℝ} (nonneg : ∀ i l, 0 ≤ B i l)
    {w w' : Fin k → ℝ} (le : w ≤ w') : b + B *ᵥ w ≤ b + B *ᵥ w' :=
  fun i => add_le_add le_rfl (dotProduct_le_dotProduct_of_nonneg_left le (nonneg i))

namespace Program
variable (P : Program k) {w w' : Fin k → ℝ} {input : Fin k → EReal}

theorem feasible_mono {p : Fin P.unknowns → ℝ} (h : P.Feasible w p) (le : w ≤ w') : P.Feasible w' p :=
  ⟨h.1, h.2.trans (add_mulVec_mono P.b P.B_nonneg le)⟩

theorem objective_mono {p : Fin P.unknowns → ℝ} (h : 0 ≤ p) (le : w ≤ w') : P.objective w p ≤ P.objective w' p :=
  dotProduct_le_dotProduct_of_nonneg_right (add_mulVec_mono P.c P.C_nonneg le) h

theorem le_maximum {p : Fin P.unknowns → ℝ} (below : ∀ l, w l ≤ input l) (h : P.Feasible w p) :
    P.objective w p ≤ P.maximum input :=
  le_sSup ⟨w, p, below, h.1, h.2, rfl⟩

/-- One feasible point beats all of finitely many values that lie below the maximum, once `Λ` is large. -/
theorem eventually_beats [Finite Y] (input : Fin k → EReal) (v : Y → EReal) :
    ∀ᶠ Λ in atTop, ∃ p, ∀ y, v y < P.maximum input → P.Feasible (fun l => clip Λ (input l)) p ∧
      (∀ l, 1 - Λ ≤ clip Λ (input l)) ∧ clip Λ (v y) < P.objective (fun l => clip Λ (input l)) p := by
  rcases isEmpty_or_nonempty {y // v y < P.maximum input} with none | _
  · exact .of_forall fun _ => ⟨0, fun y h => none.elim ⟨y, h⟩⟩
  obtain ⟨top, le_top⟩ := Finite.exists_max fun y : {y // v y < P.maximum input} => v y
  obtain ⟨_, ⟨w, p, below, nonneg, feasible, rfl⟩, beats⟩ := lt_sSup_iff.1 top.2
  filter_upwards [eventually_all.2 fun l => eventually_clip_le_clip (below l),
    eventually_all.2 fun l => eventually_ge_atTop (1 - w l),
    eventually_all.2 fun y => eventually_clip_lt_clip ((le_top y).trans_lt beats)] with Λ le large beats
  simp only [clip_coe] at le beats
  exact ⟨p, fun y h => ⟨P.feasible_mono ⟨nonneg, feasible⟩ le, fun l => by linarith [le l, large l],
    (beats ⟨y, h⟩).trans_le (P.objective_mono nonneg le)⟩⟩

/-- The dual program, written as a maximization in the negated inputs. -/
def dual : Program k := ⟨P.unknowns, P.constraints, -P.Aᵀ, -P.c, -P.b, P.C, P.B, P.C_nonneg, P.B_nonneg⟩

theorem maximum_dual (input : Fin k → EReal) : P.dual.maximum (fun l => -input l) = -P.minimum input := by
  have feasible (w q) : (-P.Aᵀ) *ᵥ q ≤ -P.c + P.C *ᵥ (-w) ↔ P.c + P.C *ᵥ w ≤ P.Aᵀ *ᵥ q := by
    rw [neg_mulVec, mulVec_neg, ← neg_add, neg_le_neg_iff]
  have objective (w q) : (-P.b + P.B *ᵥ (-w)) ⬝ᵥ q = -((P.b + P.B *ᵥ w) ⬝ᵥ q) := by
    rw [mulVec_neg, ← neg_add, neg_dotProduct]
  refine le_antisymm (sSup_le ?_) (EReal.neg_le.1 (le_sInf ?_))
  · rintro _ ⟨w, q, below, nonneg, h, rfl⟩
    obtain ⟨w, rfl⟩ := neg_surjective w
    refine (congrArg Real.toEReal (objective w q)).trans_le ((EReal.coe_neg _).trans_le (EReal.neg_le_neg_iff.2 ?_))
    exact sInf_le ⟨w, q, fun l => EReal.neg_le_neg_iff.1 (below l), nonneg, (feasible w q).1 h, rfl⟩
  · rintro _ ⟨w, q, above, nonneg, h, rfl⟩
    exact EReal.neg_le.1 (le_sSup ⟨-w, q, fun l => EReal.neg_le_neg_iff.2 (above l), nonneg, (feasible w q).2 h,
      congrArg Real.toEReal (objective w q).symm⟩)

variable [Finite X] [Finite Y] (violates : V → X → Y → Prop) (u : X → Fin k → EReal) (v : Y → Fin k → EReal)

/-- **A gate that maximizes.** The auxiliary node compares a nearly optimal point of the row with the optimum of the
column. It is made to hold in each row and each column in which the node of the gate never fails. -/
theorem maximum_covered (size : 3 * (1 + k + P.constraints + P.unknowns) ≤ m) : ∀ᶠ Λ in atTop,
    (comparison Λ (fun x => P.maximum (u x)) fun y => P.maximum (v y)).Covered violates m
      (List.ofFn fun l => comparison Λ (u · l) (v · l)) := by
  classical
  filter_upwards [eventually_all.2 fun x => P.eventually_beats (u x) fun y => P.maximum (v y),
    eventually_fails_iff (fun x => P.maximum (u x)) fun y => P.maximum (v y)] with Λ beats fails_iff
  choose p hp using beats
  obtain ⟨g, on_rectangle, fails⟩ := Node.exists_restriction
    ⟨fun x => P.objective (fun l => clip Λ (u x l)) (p x), fun y => clip Λ (P.maximum (v y))⟩
    (fun x => ∃ y, P.maximum (v y) < P.maximum (u x)) fun y => P.maximum (v y) ≠ ⊤
  refine ⟨g, P.conical (fun l => comparison Λ (u · l) (v · l)) p (1 - Λ) size (fun l => List.mem_ofFn.2 ⟨l, rfl⟩)
    (fun x y h => ?_) (fun x y h => ?_), fun x y h => ?_⟩
  · obtain ⟨⟨y', lt⟩, bounded⟩ := fails x y h
    exact ⟨(hp x y' lt).1, (hp x y' lt).2.1, (on_rectangle x y ⟨y', lt⟩ bounded).1⟩
  · obtain ⟨hx, bounded⟩ := fails x y h
    by_cases low : ∃ l, v y l = ⊥
    · exact .inr (low.imp fun l hl => by simp only [comparison, hl, clip_bot]; linarith)
    · refine .inl fun p' feasible => ?_
      rw [(on_rectangle x y hx bounded).2]
      exact EReal.coe_le_coe_iff.1 ((P.le_maximum (fun l => clip_le Λ fun hl => low ⟨l, hl⟩) feasible).trans
        (le_clip Λ bounded))
  · have lt := (fails_iff x y).1 h
    obtain ⟨ha, hb⟩ := on_rectangle x y ⟨y, lt⟩ lt.ne_top
    rw [Node.Fails, ha, hb]
    exact (hp x y lt).2.2

/-- **A gate that minimizes** is one that maximizes, after all values are negated and rows are exchanged with columns. -/
theorem minimum_covered (size : 3 * (1 + k + P.constraints + P.unknowns) ≤ m) : ∀ᶠ Λ in atTop,
    (comparison Λ (fun x => P.minimum (u x)) fun y => P.minimum (v y)).Covered violates m
      (List.ofFn fun l => comparison Λ (u · l) (v · l)) := by
  refine (P.dual.maximum_covered (m := m) (fun w y x => violates w x y) (fun y l => -v y l)
    (fun x l => -u x l) (by simp only [dual]; omega)).mono fun Λ ⟨g, infers, covers⟩ => ⟨g.transpose, ?_, ?_⟩
  · simpa only [List.map_ofFn, Function.comp_def, transpose_comparison] using infers.transpose
  · rw [← transpose_comparison]
    exact fun x y => by simpa only [maximum_dual, Node.fails_transpose] using covers y x

end Program

variable [Finite X] [Finite Y] {violates : V → X → Y → Prop} {row : X → ι → Bool} {column : Y → ι → Bool}

/-- The node of each gate follows from the nodes of the earlier gates. -/
theorem Gate.covered (leaves : ∀ i, ∃ w, ∀ x y, row x i = true → column y i = false → violates w x y) {s : ℕ}
    (gate : Gate ι s) (size : 3 * gate.size ≤ m) (u : X → Fin s → EReal) (v : Y → Fin s → EReal) :
    ∃ (k : ℕ) (wires : Fin k → Fin s), ∀ᶠ Λ in atTop,
      (comparison Λ (fun x => gate.eval (row x) (u x)) fun y => gate.eval (column y) (v y)).Covered violates m
        (List.ofFn fun l => comparison Λ (u · (wires l)) (v · (wires l))) := by
  cases gate with
  | input i =>
    obtain ⟨w, hw⟩ := leaves i
    refine ⟨s, id, .of_forall fun Λ => ⟨_, .leaf w fun x y fails => ?_, fun _ _ h => h⟩⟩
    simp only [Node.Fails, comparison, Gate.eval] at fails
    split_ifs at fails with hy hx hx <;> norm_num at fails
    exact hw x y hx (by simpa using hy)
  | const c =>
    refine ⟨s, id, .of_forall fun Λ => ⟨_, .conical [] (Nat.zero_le m) (by simp) fun _ _ fails => ?_, fun _ _ h => h⟩⟩
    exact (lt_irrefl (clip Λ c) fails).elim
  | real f monotone left right =>
    refine ⟨s, id, ?_⟩
    filter_upwards [eventually_fails_iff (u · left) (v · left), eventually_fails_iff (u · right) (v · right),
      eventually_fails_iff (fun x => f (u x left, u x right)) fun y => f (v y left, v y right)] with Λ hl hr h
    refine ⟨_, .union (List.mem_ofFn.2 ⟨left, rfl⟩) (List.mem_ofFn.2 ⟨right, rfl⟩) fun x y fails => ?_, fun _ _ h => h⟩
    refine Or.imp (hl x y).2 (hr x y).2 ?_
    by_contra! le
    exact ((h x y).1 fails).not_ge (monotone le)
  | maximize P wires => exact ⟨_, wires, P.maximum_covered violates (u · ∘ wires) (v · ∘ wires) size⟩
  | minimize P wires => exact ⟨_, wires, P.minimum_covered violates (u · ∘ wires) (v · ∘ wires) size⟩

/-- **From circuits to nodes.** Suppose that each input bit can be 1 in the row and 0 in the column only if one fixed
vertex is violated. Then the nodes of all the gates of a circuit can be derived, in twice as many steps as its size. -/
theorem Circuit.toNodes (leaves : ∀ i, ∃ w, ∀ x y, row x i = true → column y i = false → violates w x y) {s : ℕ}
    (C : Circuit ι s) (size : 3 * C.size ≤ m) :
    ∀ᶠ Λ in atTop, ∃ nodes, Derivation (Node.Infers violates m) nodes ∧ nodes.length ≤ 2 * C.size ∧
      ∀ i, (comparison Λ (fun x => C.eval (row x) i) fun y => C.eval (column y) i) ∈ nodes := by
  induction C with
  | nil => exact .of_forall fun _ => ⟨[], .nil, Nat.zero_le _, fun i => i.elim0⟩
  | snoc C gate ih =>
    rw [Circuit.size] at size ⊢
    have positive : 1 ≤ gate.size := by cases gate <;> simp only [Gate.size] <;> omega
    obtain ⟨k, wires, covered⟩ :=
      gate.covered (m := m) leaves (by omega) (fun x => C.eval (row x)) fun y => C.eval (column y)
    filter_upwards [ih (by omega), covered] with Λ ⟨nodes, derivation, short, mem⟩ ⟨g, infers, covers⟩
    have earlier := derivation.cons infers fun _ h => by obtain ⟨l, rfl⟩ := List.mem_ofFn.1 h; exact mem _
    refine ⟨_, earlier.cons (.union List.mem_cons_self List.mem_cons_self fun x y h => .inl (covers x y h))
      (List.Subset.refl _), by simp only [List.length_cons]; omega, Fin.lastCases ?_ fun i => ?_⟩
    · simp [Circuit.eval]
    · simp [Circuit.eval, mem i]

end LSLowerBound
