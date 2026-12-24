import ShannonKEM.SquareRootBound.Trial.OneInstance
import ShannonKEM.SquareRootBound.Trial.ResampledColumns
/-! This file defines a trial deletion of columns from a decoding instance: `hole σ m` takes the
columns chosen by `σ` and replaces those that satisfy `m` by new columns without errors. By
`clean_hole`, the result covers all the errors exactly when the chosen columns do and no replaced
column has an error. By `has_view`, if the matrix, the syndrome and the chosen columns are available
on a program's wires, then so are the resulting columns and their syndrome, for fixed `m` and fixed
new columns. -/
noncomputable section
namespace ShannonKEM
open Classical Sum
variable {B Ω Θ X κ κ' μ ρ J A : Type} {t G T L : ℕ} {bx : Ω → (B → Bit) → Prop} [Fintype Ω] [Nonempty Ω]

variable [Fintype κ] [Fintype μ] [Fintype ρ] [Fintype J]
/-- A matrix with the rows `ρ` and the columns `μ`, and a vector of `t` errors. -/
abbrev Instance (ρ μ : Type) (t : ℕ) : Type := Table ρ μ × OfWeight μ t
/-- The columns of a trial. Position `j` gets a fresh column if `m j` holds, and otherwise column
`σ j` of the instance. -/
def hole (σ : κ ↪ μ) (m : κ → Prop) : κ ↪ μ ⊕ κ := ⟨fun j => if m j then inr j else inl (σ.1 j), fun a b q => by
  by_cases ha : m a <;> by_cases hb : m b <;> simp_all⟩
/-- The errors, with zeros at the fresh columns. -/
def OfWeight.pad (e : OfWeight μ t) : OfWeight (μ ⊕ κ) t := ⟨Sum.elim e.1 fun _ => 0, (wt_iff _).2 (by
  rw [Fintype.sum_sum_type]; exact (congrArg (_ + ·) (Fintype.sum_eq_zero _ (α := κ) fun _ => ind_neg (show ¬ (0 : Bit) = 1 by decide))).trans ((Rat.add_zero _).trans ((wt_iff _).1 e.2)))⟩
/-- A trial keeps all errors exactly if the chosen columns have them all and no replaced column has
one. -/
theorem clean_hole (e : OfWeight μ t) (σ : κ ↪ μ) (m : κ → Prop) : Covers e.pad.1 (hole σ m).1 ↔ Covers e.1 σ.1 ∧ ∀ j, e.1 (σ.1 j) = 1 → ¬ m j := by
  have k (j l) : (hole σ m).1 j = inl l ↔ σ.1 j = l ∧ ¬ m j := by by_cases h : m j <;> simp [hole, h]
  refine ⟨fun c => ⟨fun l z => (c (inl l) z).imp fun j q => ((k _ _).1 q).1, fun j z => ?_⟩, fun c l z => ?_⟩
  · obtain ⟨j', q⟩ := c (inl (σ.1 j)) z
    exact σ.2 ((k _ _).1 q).1 ▸ ((k _ _).1 q).2
  · cases l with
    | inl l => obtain ⟨j, rfl⟩ := c.1 l z; exact ⟨j, (k _ _).2 ⟨rfl, c.2 j z⟩⟩
    | inr l => exact absurd z (show ¬ (0 : Bit) = 1 by decide)
/-- The probability, over the fresh columns, that `g` accepts in this trial. -/
def trialRate (g : Augmented ρ κ → ℚ) (x : Instance ρ μ t) (σ : κ ↪ μ) (m : κ → Prop) : ℚ := rate g x.2.pad.1 (hole σ m).1 x.1
/-- The bits `cols x σ` hold the columns of the matrix of `x` that `σ` chooses, each with its index
written below it as a unit vector. -/
def cols (x : Instance ρ μ t) (σ : κ ↪ μ) (p : κ × (ρ ⊕ μ)) : Bit := Sum.elim (fun i => x.1 i (σ.1 p.1)) (unit (σ.1 p.1)) p.2
/-- Once the replaced positions and the fresh columns are fixed, the input of a trial costs no
gates. -/
theorem has_view {W : Wires X} {inst : X → Instance ρ μ t} {σ : X → κ ↪ μ} (hb : HasM W fun x => view (inst x).2.1 id (inst x).1)
    (hs : HasV W fun x => cols (inst x) (σ x)) (m : κ → Prop) (K : Table ρ κ) : HasM W fun x => view (inst x).2.pad.1 (hole (σ x) m).1 (join (inst x).1 K) := by
  intro i o
  cases o with
  | none =>
    have e (x) : view (inst x).2.pad.1 (hole (σ x) m).1 (join (inst x).1 K) i none = view (inst x).2.1 id (inst x).1 i none :=
      (dot_sum ..).trans (by rw [dot_zero (z := _ ∘ inr) fun _ => rfl]; exact add_zero _)
    simpa only [e] using hb i none
  | some j =>
    by_cases h : m j <;> simp only [view, Option.elim, hole, h, ite_true, ite_false]
    · exact .const (K i j)
    · exact hs (j, inl i)
end ShannonKEM
