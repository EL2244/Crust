import LovaszSchrijver.Proofs.LowerBound
import LovaszSchrijver.Explicit.Expander
import Shared.Complexity.PolyTime.Tactic
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# The explicit formulas of Theorem 1.1

To print the lifted Tseitin formula of a Margulis graph, we number its variables and list its clauses in a fixed order.
The origin has charge 1 and the other vertices have charge 0. A clause runs through the eight ports of a vertex, so a loop
is read twice and drops out of the sum.
-/

noncomputable section

namespace LSLowerBound
open ProofSystems Complexity Finset
variable {m t : ℕ}

/-! ## Names for the variables -/

/-- The variables of one edge: the bits of the address, the last bit of the pointer, and the entries of the table. -/
abbrev Slot (t : ℕ) := Fin t ⊕ Unit ⊕ Address t

def Var.name {E : Type} : Var E t → E × Slot t
  | .address e i => (e, .inl i)
  | .bit e => (e, .inr (.inl ()))
  | .entry e a => (e, .inr (.inr a))

theorem Var.name_injective {E : Type} : Function.Injective (Var.name : Var E t → _) := by
  rintro (_ | _ | _) (_ | _ | _) <;> simp [name]

/-- The name of a variable in the formula of a Margulis graph. -/
abbrev VarName (m t : ℕ) := (Fin 4 × ZMod m × ZMod m) × Slot t

/-! ## The formula of one graph -/

/-- The clause that excludes the pointers and entries `p` at the ports of `u`. -/
def margulisClause (number : VarName m t → ℕ) (u : ZMod m × ZMod m) (p : Port → Address t × Bool × Bool) : Clause ℕ :=
  (allOf Port).flatMap fun j => (differsFrom (edgeAt u j) (p j)).map fun w => (number w.1.name, w.2)

/-- The values that a row and a column give to the numbered variables. -/
def numberedAssignment (number : VarName m t → ℕ) (x : Row (Fin 4 × ZMod m × ZMod m) t)
    (y : Column (Fin 4 × ZMod m × ZMod m) t) : ℕ → Bool :=
  Function.extend (number ∘ Var.name) (assignment x y) fun _ => false

def originCharge (u : ZMod m × ZMod m) : ZMod 2 := if u = (0, 0) then 1 else 0

variable {number : VarName m t → ℕ}

theorem numberedAssignment_apply (injective : number.Injective) (x y) (v : Var _ t) :
    numberedAssignment number x y (number v.name) = assignment x y v :=
  (injective.comp Var.name_injective).extend_apply _ _ v

theorem splitsVariables_numberedAssignment (injective : number.Injective) :
    SplitsVariables (numberedAssignment number) := by
  intro i
  by_cases used : ∃ v, (number ∘ Var.name) v = i
  · obtain ⟨v, rfl⟩ := used
    simpa only [Function.comp_apply, numberedAssignment_apply injective] using splitsVariables_assignment v
  · exact .inl ⟨fun _ => false, fun _ _ => Function.extend_apply' _ _ _ used⟩

theorem holds_margulisClause {w : ℕ → Bool} {x y} (h : ∀ v : Var _ t, w (number v.name) = assignment x y v) {u p} :
    (margulisClause number u p).Holds w ↔ (fun j => view x y (edgeAt u j)) ≠ p := by
  simp only [Function.ne_iff, ← holds_differsFrom, Clause.Holds, margulisClause, List.mem_flatMap, mem_allOf, true_and,
    List.mem_map, ← h]
  constructor
  · rintro ⟨_, ⟨j, l, hl, rfl⟩, holds⟩
    exact ⟨j, l, hl, holds⟩
  · rintro ⟨j, l, hl, holds⟩
    exact ⟨_, ⟨j, l, hl, rfl⟩, holds⟩

variable [NeZero m]

/-- The lifted Tseitin formula of the Margulis graph, with numbered variables. -/
def margulisFormula (number : VarName m t → ℕ) : CNF ℕ :=
  ((allOf ((ZMod m × ZMod m) × (Port → Address t × Bool × Bool))).filter fun q =>
    ∑ j, (((q.2 j).2.1 ^^ (q.2 j).2.2).toNat : ZMod 2) ≠ originCharge q.1).map fun q => margulisClause number q.1 q.2

theorem mem_margulisFormula {C : Clause ℕ} : C ∈ margulisFormula number ↔
    ∃ (u : ZMod m × ZMod m) (p : Port → Address t × Bool × Bool),
      ∑ j, (((p j).2.1 ^^ (p j).2.2).toNat : ZMod 2) ≠ originCharge u ∧ margulisClause number u p = C := by
  simp [margulisFormula]

/-- Each clause is false only where its vertex is violated. -/
theorem exists_vertex_of_mem_margulisFormula (injective : number.Injective) {C : Clause ℕ}
    (hC : C ∈ margulisFormula number) :
    ∃ u, ∀ x y, ¬C.Holds (numberedAssignment number x y) → Violates (Margulis.graph m) originCharge u x y := by
  obtain ⟨u, p, wrong, rfl⟩ := mem_margulisFormula.1 hC
  refine ⟨u, fun x y fails => ?_⟩
  obtain rfl := not_not.1 ((holds_margulisClause (numberedAssignment_apply injective x y)).not.1 fails)
  rwa [violates_iff, sum_cut_margulis]

theorem not_satisfiable_margulisFormula : ¬(margulisFormula number).Satisfiable := by
  rintro ⟨w, holds⟩
  obtain ⟨x, y, h⟩ := exists_assignment fun v => w (number v.name)
  refine Tseitin.not_satisfiable (G := Margulis.graph m) (charge := originCharge) (by simp [originCharge])
    ⟨hidden x y, Tseitin.holds_formula.2 fun u => not_not.1 fun violated => ?_⟩
  have wrong := violates_iff.1 violated
  rw [sum_cut_margulis] at wrong
  exact (holds_margulisClause fun v => (congrFun h v).symm).1
    (holds _ (mem_margulisFormula.2 ⟨u, fun j => view x y (edgeAt u j), wrong, rfl⟩)) rfl

theorem widthAtMost_margulisFormula : (margulisFormula number).WidthAtMost (8 * (t + 2)) := by
  intro C hC
  obtain ⟨u, p, -, rfl⟩ := mem_margulisFormula.1 hC
  simp [margulisClause, length_differsFrom, length_allOf]
  omega

theorem length_margulisFormula_le : (margulisFormula number).length ≤ m * m * (2 ^ (t + 2)) ^ 8 := by
  rw [margulisFormula, List.length_map]
  refine (List.length_filter_le _ _).trans_eq ?_
  simp [length_allOf, pow_add]

/-! ## The family -/

/-- The formulas can be printed in polynomial time, with their variables numbered consecutively. -/
theorem polyTime_margulisFormula {side : ℕ → ℕ} [∀ n, NeZero (side n)] (computed : PolyTime side) (t : ℕ) :
    ∃ number : ∀ n, VarName (side n) t ≃ Fin (Fintype.card (VarName (side n) t)),
      PolyTime fun n => margulisFormula fun v => (number n v : ℕ) := by
  have := computed.ptime
  obtain ⟨number, numbered, -⟩ := Listed.exists_equivFin (e := enc) (ι := fun n => VarName (side n) t) (by polytime)
  refine ⟨number, ?_⟩
  simp only [margulisFormula, margulisClause, differsFrom, List.map_cons, List.map_ofFn, Function.comp_def, Var.name,
    edgeAt_eq]
  polytime

/-- **Theorem 1.1.** The `n`th formula is that of a Margulis graph with about `n` vertices. -/
theorem exponential_length : ExponentialLength := by
  obtain ⟨t, m₀, setting⟩ := exists_setting_margulis
  obtain ⟨side, computed, large, lower, upper⟩ : ∃ side : ℕ → ℕ, PolyTime side ∧ (∀ n, m₀ < side n) ∧
      (∀ n, n ≤ side n * side n) ∧ ∀ n ≥ 1, side n * side n ≤ (m₀ + 2) ^ 2 * n := by
    refine ⟨fun n => n.sqrt + 1 + m₀, by polytime, fun n => by dsimp only; omega, fun n => ?_, fun n hn => ?_⟩
    · exact n.lt_succ_sqrt.le.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    · have : n.sqrt + 1 + m₀ ≤ (m₀ + 2) * n.sqrt := by nlinarith [Nat.sqrt_pos.2 hn]
      calc _ ≤ (m₀ + 2) * n.sqrt * ((m₀ + 2) * n.sqrt) := Nat.mul_le_mul this this
        _ = (m₀ + 2) ^ 2 * (n.sqrt * n.sqrt) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ n.sqrt_le
  have (n : ℕ) : NeZero (side n) := ⟨Nat.ne_zero_of_lt (large n)⟩
  obtain ⟨number, explicit⟩ := polyTime_margulisFormula computed t
  -- One constant bounds the width, and the numbers of clauses and of variables for each vertex.
  obtain ⟨c, width, clauses, slots⟩ : ∃ c, 8 * (t + 2) ≤ c ∧ (2 ^ (t + 2)) ^ 8 ≤ c ∧ 4 * Fintype.card (Slot t) ≤ c :=
    ⟨8 * (t + 2) + (2 ^ (t + 2)) ^ 8 + 4 * Fintype.card (Slot t), by generalize (2 ^ (t + 2)) ^ 8 = s; omega⟩
  refine ⟨_, (m₀ + 2) ^ 2 * c, explicit, fun n hn => ?_⟩
  have linear {a : ℕ} (ha : a ≤ c) : side n * side n * a ≤ (m₀ + 2) ^ 2 * c * n :=
    (Nat.mul_le_mul (upper n hn) ha).trans_eq (by ring)
  have injective : Function.Injective fun v => (number n v : ℕ) := Fin.val_injective.comp (number n).injective
  refine ⟨fun C hC => ?_, length_margulisFormula_le.trans (linear clauses), fun C hC w hw => ?_,
    not_satisfiable_margulisFormula, ?_⟩
  · exact (widthAtMost_margulisFormula C hC).trans (width.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  · obtain ⟨u, p, -, rfl⟩ := mem_margulisFormula.1 hC
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hw
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hj
    refine (Fin.is_lt _).trans_le ((linear slots).trans_eq' ?_)
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    ring
  · refine ((setting _ (large n).le).needsMoreLines (splitsVariables_numberedAssignment injective)
      fun _ => exists_vertex_of_mem_margulisFormula injective).mono
      ((Nat.pow_le_pow_right Nat.two_pos ?_).trans (Nat.pow_le_pow_left (by decide) _))
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    linarith [lower n, n.zero_le]

end LSLowerBound
