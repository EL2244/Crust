import QuantumIdealCipher.Convert.Memory

/-! # Reading entries from registers

A program names an entry by a tag and by sums of registers. Such a `View` is control data, and `values` gives the
entries that it stands for. -/

noncomputable section
namespace QuantumIdealCipher.Convert
open Program Closure
variable {net : Network} {τ : Shape} {s : ℕ} {V ι κ : Type} [AddCommGroup V]

/-! ## Views -/

/-- The cells of a table with these labels. -/
def tableView (T : TableAt τ s (Control net s) (Reg net s)) (labels : Labels τ s) : View net s τ (Fin s) :=
  Table.cell (labels, fun k => .reg (T.cell k))

/-- A view as slots that a program can search or store. -/
def slotsOf (view : Control net s → View net s τ ι) : Slots τ (Control net s) (Reg net s) ι :=
  ⟨fun c i => (view c i).map Entry.tag, fun c i => wordOf (view c i)⟩

variable [Module F2 V] (x : Reg net s → V)

/-- The entries that a view shows when the registers hold `x`. -/
def values (view : View net s τ ι) (i : ι) : Option (Entry τ V) := (view i).map (Entry.map (combine x))

theorem values_tag (view : View net s τ ι) (i : ι) : (view i).map Entry.tag = (values x view i).map Entry.tag := by
  unfold values
  cases view i <;> rfl

theorem values_word (view : View net s τ ι) (i : ι) (p : τ.Part) :
    combine x (wordOf (view i) p) = wordOf (values x view i) p :=
  map_wordOf (combine x) _ p

theorem values_tableView (T : TableAt τ s (Control net s) (Reg net s)) (labels : Labels τ s) :
    values x (tableView T labels) = Table.cell (labels, fun k => x (T.cell k)) := by
  funext k
  cases tag : labels.1 k <;> simp [values, tableView, Table.cell, Entry.map, tag]

theorem entry_slotsOf (view : Control net s → View net s τ ι) (state : Control net s × (Reg net s → V)) :
    (slotsOf view).entry state = values state.2 (view state.1) := by
  funext i
  simp only [Slots.entry, slotsOf, values]
  cases view state.1 i <;> rfl

/-! ## Tests -/

/-- Two entries are compared by their tags and by one equality test for each word. -/
theorem values_eq_iff (a : View net s τ ι) (b : View net s τ κ) (i : ι) (k : κ) :
    ((a i).map Entry.tag = (b k).map Entry.tag ∧ ∀ p, combine x (wordOf (a i) p + wordOf (b k) p) = 0) ↔
      values x a i = values x b k := by
  rw [eq_iff_wordOf (e := values x a i), ← values_tag, ← values_tag]
  simp only [map_add, values_word, xor_eq_zero]

/-- One equality test tells whether three entries are consecutive rounds of a cycle. -/
theorem combine_link (view : View net s net.roundShape ι) (a b c : ι) :
    combine x (Sim.link (wordOf (view a)) (wordOf (view b)) (wordOf (view c))) =
      Sim.link (wordOf (values x view a)) (wordOf (values x view b)) (wordOf (values x view c)) := by
  simp only [Sim.link, map_add, apply_ite (combine x), values_word]

/-- Without an oracle, a uniformity test sees only `K` and the registers. -/
theorem uniform_iff {W : Type} {K : Submodule F2 V} {x : W → V} {u : Form W} :
    Uniform Oracle.absent K x u ↔ ∃ f : V →ₗ[F2] F2, K ≤ LinearMap.ker f ∧ ∀ i, f (x i) = u i := by
  refine exists_congr fun f => and_congr_right fun _ => and_iff_left ?_
  simp [Oracle.held_eq_empty (σ := .absent) rfl]

end QuantumIdealCipher.Convert
