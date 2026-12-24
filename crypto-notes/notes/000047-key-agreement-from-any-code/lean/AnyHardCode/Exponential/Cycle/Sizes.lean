import AnyHardCode.Calculus.Counting.Sizes
import AnyHardCode.Calculus.Sizes.Long
import AnyHardCode.Exponential.Cycle.Ends
import AnyHardCode.Tactic.Small

/-! # The cost of deriving a 3-cycle

The paper counts codes, and its `n` is about `h²`. So `small 7` means that a derivation has polylogarithmic length, and
that each of its rounds sends `Õ(n^3.5)` codes. -/

noncomputable section
namespace AnyHardCode
open Complexity Derivation

namespace Setting
variable {α : Type} {c : ℕ} {S : α → Setting c}

@[size] theorem soft_logH : Soft (fun a => (S a).logH) (fun a => (S a).logH) fun _ => 0 := .self

@[size] theorem soft_h : Soft (fun a => (S a).logH) (fun a => (S a).h) fun a => (S a).logH :=
  Soft.two_pow.of_le fun a => (S a).h_eq.le

theorem soft_square {f : α → ℕ} (le : ∀ a, f a ≤ (S a).h * (S a).h) : Soft (fun a => (S a).logH) f fun a => 2 * (S a).logH :=
  Soft.two_pow.of_le fun a => (le a).trans (S a).h_mul_h.le

@[size] theorem soft_power {k : α → ℕ} : Soft (fun a => (S a).logH) (fun a => (S a).power (k a)) fun a => 2 * (S a).logH :=
  soft_square fun _ => Nat.div_le_self ..

@[size] theorem count_points : Count (fun a => (S a).logH) (fun a => (S a).P) fun a => 2 * (S a).logH :=
  ⟨fun _ => inferInstance, soft_square fun a => Nat.card_eq_fintype_card.trans_le (S a).few_points.le⟩

@[size] theorem count_options {C : ∀ a, Cell (S a).h (S a).logH} :
    Count (fun a => (S a).logH) (fun a => {w // (S a).role w = .inr (C a)}) fun _ => 0 :=
  ⟨fun _ => inferInstance, c, fun a => by simpa using (S a).small_cells (C a)⟩

@[size] theorem soft_field : Soft (fun a => (S a).logH) (fun a => (S a).holes.E.dim) fun _ => 0 :=
  ⟨c, fun a => by simpa using (S a).small_field⟩

@[size] theorem soft_objects : Soft (fun a => (S a).logH) (fun a => width (S a).X) fun a => 4 * (S a).logH :=
  ⟨c, fun a => (S a).small_objects.trans (by gcongr ?_ ^ _ * _; omega)⟩

/-! ## The short derivations

The attribute states and proves a theorem for each definition in this table. -/

attribute [small 0] claim widen divide invert multiply pullBack commutator swapPair swapAnchor pullKept movePivot
attribute [small 1] goods
attribute [small 2] extend background counted setApart useCount stage
attribute [small 3] firstCount
attribute [small 4] eitherKept exchange innerPair innerOption likePivot rename goodOfKept
attribute [small 5] secondCount manyImages countOnce pivotKept
attribute [small 6] row batch
attribute [small 7] reach oneOfTwo exchanges beginStage endStage

/-! ## The long ones -/

variable {B : ∀ a, Finset (S a).P} {p : ∀ a, (S a).P}

/-- **Lemma 13.11** has length `Õ(n)` and sends `Õ(n^3.5)` codes. -/
theorem orbits_costs :
    Costs (fun a => (S a).logH) (fun a => (S a).orbits (B a) (p a)) (fun a => 2 * (S a).logH) fun a => 11 * (S a).logH := by
  refine (Costs.induct (k := fun a => 9 * (S a).logH) (l := fun _ => 0) (w := fun a => 9 * (S a).logH) count_points ?_
    (Small.costs ?_) (by simp)).mono <;> size

/-- **Proposition 13.4.** The same holds for a whole stage. -/
theorem nextStage_costs :
    Costs (fun a => (S a).logH) (fun a => (S a).nextStage (B a) (p a)) (fun a => 2 * (S a).logH) fun a => 11 * (S a).logH :=
  beginStage.small.costs.mono.trans (orbits_costs.trans endStage.small.costs.mono)

/-- **Theorem 13.1** has length `Õ(n²)` and sends `Õ(n^4.5)` codes, which are `Õ(n^6.5)` bits. -/
theorem deriveCycle_costs :
    Costs (fun a => (S a).logH) (fun a => (S a).deriveCycle) (fun a => 4 * (S a).logH) fun a => 13 * (S a).logH := by
  refine .trans (Costs.induct (k := fun a => 6 * (S a).logH) (l := fun a => 2 * (S a).logH) (w := fun a => 11 * (S a).logH)
    count_points ?_ nextStage_costs fun _ => by omega).mono (Small.costs (k := fun a => 6 * (S a).logH) ?_).mono <;> size

/-- Theorem 13.1 is a refutation, in any setting where a test tells that the 3-cycle is no symmetry. -/
theorem exists_refutation {e : α → Tree} {logH : α → ℕ} (hS : Setting.Efficient e S) (same : ∀ a, (S a).logH = logH a)
    (test : ∀ a, (S a).X → Prop) (htest : PDec (ext e fun a => (S a).X) fun p => test p.1 p.2)
    (reads : ∀ a, (S a).Refutes (test a)) :
    ∃ d : ∀ a, (S a).stage ∅ ⊢ .clear F2, Derivation.Efficient e d ∧
      Line.Small logH (fun a => (S a).stage ∅) (fun a => 13 * logH a) ∧
      Costs logH d (fun a => 4 * logH a) fun a => 13 * logH a := by
  obtain rfl := funext same
  exact ⟨fun a => (S a).deriveCycle ≫ (S a).readCycle (test a) (reads a), by by_parts, by size,
    deriveCycle_costs.trans (Small.costs (k := fun a => 4 * (S a).logH) (by size)).mono⟩

end Setting

end AnyHardCode
