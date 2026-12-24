import Superlinear.Universal.Fetching
import Superlinear.Sums.Cells

/-! # One array count that simulates all others (Step 3 of Proposition 8.4)

The simulated count has the sites `Word k`, and we write it as cells. The cells and slots of each of its sites are
divided into `2 ^ r` *shares*, and the simulator has one site for each share of each simulated site. This site holds the
input bits of its share and a *description* of it, which does not depend on the simulated site.

The simulator guesses all slots, sends them through the permutation network, tests that they have not changed, and
multiplies the tables. -/

noncomputable section
namespace Superlinear.Universal
open Complexity Finset Translations
-- The data of the simulator is nested so deeply that its `Bits` instance exceeds the usual size.
set_option synthInstance.maxSize 1024

/-- A site of the simulator consists of the name of a share and a simulated site. -/
abbrev Site (r k : ℕ) : Type := Word r × Word k

/-- A share stands for about `2 ^ m` gates and at most `2 ^ m` input bits. It has four times as many cells. -/
abbrev Cell (m : ℕ) : Type := Word (m + 2)

/-- The slots of a share: four for each cell, one for each input bit, and more to reach a power of two. -/
abbrev Slot (m : ℕ) : Type := Word (m + 5)

/-- The number of layers of the permutation network on the slots. -/
def depth (k r m : ℕ) : ℕ := k + 2 * (r + (m + 5))

/-- The description of a share: the control bits of each slot, for `T` layers, and the table of each cell. -/
abbrev Description (m T : ℕ) : Type := (Slot m → Word T) × (Cell m → Word 3 → F2 × F2)

section
variable {r k m T : ℕ} {E : Type} [Fintype E] [DecidableEq E] (direction : Fin T → Site r k × Slot m)
  (slot : E ⊕ Cell m × Option (Fin 3) ↪ Slot m)

/-- The simulator, for shares with the input bits `E`. Its three factors are the copy constraints, the tables, and the
test that the input slots hold the input. -/
def simulator (input : Site r k → E → F2) (description : Site r k → Description m T) : ℝ :=
  ∑ Z : Site r k → Slot m → F2,
    𝟙[fetch direction (fun a => (description a).1) Z = Z] *
      ((∏ a, ∏ q, signedValue ((description a).2 q fun i => Z a (slot (.inr (q, some i))))) *
        𝟙[∀ a e, Z a (slot (.inl e)) = input a e])

/-- The simulator is an array count, with a constant number of gates for each slot and each layer. -/
theorem isArrayCount_simulator (few : Fintype.card E ≤ 2 ^ m) :
    IsArrayCount (arrays (Site r k) ((E → F2) × Description m T))
      (fun D => simulator direction slot (fun a => (D a).1) fun a => (D a).2) ((T + 3) * (200 * 2 ^ m)) := by
  -- A site finds its input and its description in `x.1 0`, and its slots in `x.2 0`.
  let A := (arrays (Site r k) ((E → F2) × Description m T)).withArray (Slot m → F2)
  have fetched := isArrayMap_fetch A direction (control := fun x => (x.1 0).2.1) (item := fun x => x.2 0)
    (by gates) (by gates)
  have unchanged := fetched.use (IsArrayCount.check A (g := fun x => x.2 0) (t := 0) (by gates))
  have tables := IsArrayCount.values A (σ := fun x q => (x.1 0).2.2 q fun i => x.2 0 (slot (.inr (q, some i))))
    (s := 2 ^ (m + 2) * 56) (by gates)
  have inputs := IsArrayCount.test A (P := fun x => ∀ e, x.2 0 (slot (.inl e)) = (x.1 0).1 e)
    (s := 3 * 2 ^ m) (by gates)
  refine ((unchanged.mul (tables.mul inputs)).sum.congr fun D => ?_).mono ?_
  · simp only [simulator, A, prod_act, arrays_act, zero_add]
  · lengths
    simp only [pow_add]
    linarith [Nat.two_pow_pos m, Nat.le_mul_of_pos_right T (Nat.two_pow_pos m)]

/-- If the descriptions hold the tables of some cells, and control bits for their copy constraints, then the simulator
has the value of these cells. This is only a matter of grouping the slots by simulated sites. -/
theorem simulator_eq_cells (table : Word r × Cell m → Word 3 → F2 × F2) {next : Word r × Slot m → Word r × Slot m}
    {jump : Word r × Slot m → Word k} {control : Word r × Slot m → Word T}
    (routes : route direction (fun q => control (q.1.1, q.2)) =
      fun q => (((next (q.1.1, q.2)).1, q.1.2 + jump (q.1.1, q.2)), (next (q.1.1, q.2)).2))
    (input : Site r k → E → F2) :
    simulator direction slot input (fun a => (fun p => control (a.1, p), fun q => table (a.1, q))) =
      ∑ Z : Word k → Word r × Slot m → F2, 𝟙[Consistent next jump Z] *
        ((∏ b, ∏ q, signedValue (table q fun i => Z b (q.1, slot (.inr (q.2, some i))))) *
          𝟙[(fun b (j : Word r × E) => Z b (j.1, slot (.inl j.2))) = fun b j => input (j.1, b) j.2]) := by
  refine Fintype.sum_equiv ⟨fun Z b p => Z (p.1, b) p.2, fun Z a p => Z a.2 (a.1, p), fun _ => rfl, fun _ => rfl⟩ _ _
    fun Z => ?_
  unfold fetch
  simp only [routes, Equiv.coe_fn_mk]
  refine congrArg₂ _ (ind_congr ?copies) (congrArg₂ _ ?tables (ind_congr ?inputs))
  case copies =>
    exact ⟨fun h b p => congrFun (congrFun h (p.1, b)) p.2, fun h => funext fun a => funext fun p => h a.2 (a.1, p)⟩
  case tables =>
    rw [Fintype.prod_prod_type, prod_comm]
    exact prod_congr rfl fun b _ => by rw [Fintype.prod_prod_type]
  case inputs =>
    exact ⟨fun h => funext fun b => funext fun j => h (j.1, b) j.2, fun h a e => congrFun (congrFun h a.2) (a.1, e)⟩

end

/-- With suitable descriptions, `U` has the value of any count of size below `2 * 2 ^ (r + m)`. -/
def Simulates {r k m T : ℕ} {E : Type} [Fintype E] (U : (Site r k → (E → F2) × Description m T) → ℝ) : Prop :=
  ∀ (Φ : (Word k → Word r × E → F2) → ℝ) (s : ℕ), IsArrayCount (arrays _ _) Φ s → s < 2 * 2 ^ (r + m) →
    ∃ description : Word r → Description m T, ∀ input : Site r k → E → F2,
      U (fun a => (input a, description a.1)) = Φ fun b j => input (j.1, b) j.2

/-- **Step 3.** In total size, the simulator exceeds what it simulates by a factor of the order of the depth. -/
theorem exists_simulator (k r m : ℕ) (E : Type) [Fintype E] [DecidableEq E] (few : Fintype.card E ≤ 2 ^ m) :
    ∃ U : (Site r k → (E → F2) × Description m (depth k r m)) → ℝ,
      IsArrayCount (arrays _ _) U ((depth k r m + 3) * (200 * 2 ^ m)) ∧ Simulates U := by
  -- The network permutes the slots of all shares of a simulated site together.
  let regroup : Site r k × Slot m ≃+ (Word r × Slot m) × Word k :=
    ⟨⟨fun q => ((q.1.1, q.2), q.1.2), fun q => ((q.1.1, q.2), q.1.2), fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨direction, network⟩ := permutation_network regroup (T := depth k r m) (by unfold depth; lengths)
  obtain ⟨slot⟩ : Nonempty (E ⊕ Cell m × Option (Fin 3) ↪ Slot m) :=
    Function.Embedding.nonempty_of_card_le (by simp [pow_add]; omega)
  refine ⟨_, isArrayCount_simulator direction slot few, fun Φ s count small => ?_⟩
  -- Write `Φ` as cells, and set the switches for its copy constraints.
  let slots : (Word r × E) ⊕ (Word r × Cell m) × Option (Fin 3) ↪ Word r × Slot m :=
    ⟨Sum.elim (fun j => (j.1, slot (.inl j.2))) fun x => (x.1.1, slot (.inr (x.1.2, x.2))), by
      rintro (x | x) (y | y) <;> simp +contextual [Prod.ext_iff, slot.injective.eq_iff]⟩
  obtain ⟨table, next, jump, cells⟩ := count.cells slots (by lengths; simp only [pow_add] at small ⊢; linarith)
  obtain ⟨control, routes⟩ := network next jump
  refine ⟨fun share => (fun p => control (share, p), fun q => table (share, q)), fun input => ?_⟩
  have value := cells fun D => 𝟙[D = fun b j => input (j.1, b) j.2]
  rw [sum_congr rfl fun D _ => mul_comm (Φ D) _, sum_ind_eq] at value
  rw [value]
  exact simulator_eq_cells direction slot table (next := next) (jump := jump) (control := control) routes input

end Superlinear.Universal
