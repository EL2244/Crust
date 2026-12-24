import CircuitMinimization.Identity.FanOut
import CircuitMinimization.Identity.Grid
import CircuitMinimization.Identity.Placement

/-! # One layout fits all circuits

A description puts one constraint on the tail of each arc, in terms of what its cell sees. It stands for the function that counts,
modulo 2, the consistent assignments that satisfy all constraints. The paper has one constraint for each node; here a node repeats its
gate on each of its outgoing arcs. -/

noncomputable section
namespace CircuitMinimization.Identity
open Pke Finset Classical

-- The finiteness of nested products and function types takes many instances.
set_option synthInstance.maxSize 512

/-- What a cell can see: an input, a constant, or the head of an arc. -/
abbrev Source (n Q J n₀ : ℕ) : Type := (Idx (V n) ⊕ F2) ⊕ Cell Q J × Fin n₀

/-- A condition on the bit of a tail and two bits that its cell sees. -/
abbrev Constraint (n Q J n₀ : ℕ) : Type := (F2 × F2 × F2 → F2) × (Bool → Source n Q J n₀)

variable {n Q J n₀ : ℕ}

def see (x : V n) (ports : Port Q J n₀ → F2) : Source n Q J n₀ → F2
  | .inl input => wire input x
  | .inr arc => ports (arc, false)

/-- Whether the constraint on the arc a is satisfied, given the bits of the ends in the cell of its tail. -/
def holds (D : Constraint n Q J n₀) (a : Arc Q J n₀) (ports : Port Q J n₀ → F2) (x : V n) : F2 :=
  D.1 (ports (a.2, true), see x ports (D.2 false), see x ports (D.2 true))

theorem hasCirc_holds (D : Constraint n Q J n₀) (a : Arc Q J n₀) (ports : Port Q J n₀ → F2) : HasCirc (holds D a ports) 1 := by
  have reads : ∀ source : Source n Q J n₀, IsProj fun x => see x ports source
    | .inl input => fun _ => wire_mem_inputs input
    | .inr _ => IsProj.const _
  exact IsProj.op (fun l r => D.1 (ports (a.2, true), l, r)) (reads _) (reads _)

/-- The function with the description d. -/
def described (d : Arc Q J n₀ → Constraint n Q J n₀) (x : V n) : F2 :=
  ∑ α : End Q J n₀ → F2, (if Consistent α then 1 else 0) * ∏ a, holds (d a) a (fun port => α (a.1, port)) x

/-- Suppose that every arc carries a function of x, which its cell computes from earlier arcs. Then only one assignment is right, so
each of these functions has a description. -/
theorem exists_description_of_carries (carries : Arc Q J n₀ → V n → F2) (time : Arc Q J n₀ → ℕ) (out : Arc Q J n₀)
    (gate : ∀ a, ∃ (op : F2 → F2 → F2) (arg : Bool → Source n Q J n₀), ∀ x (α : End Q J n₀ → F2),
      (∀ a', time a' < time a → α (head a') = carries a' x) →
      op (see x (fun port => α (a.1, port)) (arg false)) (see x (fun port => α (a.1, port)) (arg true)) = carries a x) :
    ∃ d : Arc Q J n₀ → Constraint n Q J n₀, described d = carries out := by
  choose op arg gate using gate
  refine ⟨fun a => (fun b => (if b.1 = op a b.2.1 b.2.2 then 1 else 0) * if a = out then b.1 else 1, arg a), funext fun x => ?_⟩
  let right (e : End Q J n₀) : F2 := bif e.2.2 then carries (e.1, e.2.1) x else carries (e.2.1.1, e.1, e.2.1.2) x
  rw [described, Fintype.sum_eq_single right]
  · rw [ite_eq_left (show Consistent right from fun _ => rfl), one_mul]
    refine (prod_congr rfl (g := fun a => if a = out then carries a x else 1) fun a _ => ?_).trans (by simp)
    simp only [holds]
    rw [gate a x right fun _ _ => rfl]
    exact (congrArg (· * _) (ite_eq_left rfl)).trans (one_mul _)
  intro α wrong
  by_contra counted
  have consistent : Consistent α := by_contra fun h => counted (by rw [ite_eq_right h, zero_mul])
  have tails (t : ℕ) : ∀ a, time a < t → α (tail a) = carries a x := by
    induction t with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ t ih =>
      intro a early
      rw [← gate a x α fun a' earlier => (consistent a').trans (ih a' (by omega))]
      by_contra fails
      refine counted (mul_eq_zero.2 (.inr (prod_eq_zero (mem_univ a) ?_)))
      exact (congrArg (· * _) (ite_eq_right fails)).trans (zero_mul _)
  refine wrong (funext fun ⟨c, ⟨c', j⟩, isTail⟩ => ?_)
  cases isTail
  · exact (consistent (c', c, j)).trans (tails _ _ (Nat.lt_succ_self _))
  · exact tails _ (c, c', j) (Nat.lt_succ_self _)

variable {f : V n → F2} {E : ℕ} (G : Network f E)

/-- The nodes of a network can be placed in cells so that each edge gets an arc of its own. -/
theorem Network.exists_embedding (room : (E : ℝ) / (4 ^ (J * Q) : ℕ) + √(12 * E) ≤ n₀) :
    ∃ (place : Fin G.nodes → Cell Q J) (number : G.Edge → Fin n₀),
      Function.Injective fun e => ((place (G.source e), place (G.target e), number e) : Arc Q J n₀) := by
  obtain ⟨place, even⟩ := exists_even_placement (Cell := Cell Q J) G.source G.target
    (fun e same => (G.forward e).ne (congrArg Fin.val same)) G.degree
  have few : (Fintype.card G.Edge : ℝ) ≤ E := Nat.cast_le.2 G.few
  have number (cells : Cell Q J × Cell Q J) : {e // (place (G.source e), place (G.target e)) = cells} ↪ Fin n₀ := by
    refine (Function.Embedding.nonempty_of_card_le ?_).some
    rw [Fintype.card_fin, Fintype.card_subtype, ← Nat.cast_le (α := ℝ)]
    refine (even cells).trans (le_trans (add_le_add ?_ (Real.sqrt_le_sqrt (by push_cast; linarith))) room)
    rw [card_cell_pairs]
    exact div_le_div_of_nonneg_right few (Nat.cast_nonneg _)
  have distinct (cells cells' e e') (same : cells = cells') : number cells e = number cells' e' → e.1 = e'.1 := by
    subst same
    exact fun h => congrArg _ ((number cells).injective h)
  refine ⟨place, fun e => number _ ⟨e, rfl⟩, fun e e' same => ?_⟩
  obtain ⟨tails, rest⟩ := Prod.mk.inj same
  exact distinct _ _ ⟨e, rfl⟩ ⟨e', rfl⟩ (Prod.ext tails (Prod.mk.inj rest).1) (Prod.mk.inj rest).2

include G in
/-- Every network that is small enough for the layout has a description. The idle arcs carry 0. -/
theorem Network.exists_description (room : (E : ℝ) / (4 ^ (J * Q) : ℕ) + √(12 * E) ≤ n₀) :
    ∃ d : Arc Q J n₀ → Constraint n Q J n₀, described d = f := by
  obtain ⟨place, number, distinct⟩ := G.exists_embedding room
  let arc (e : G.Edge) : Arc Q J n₀ := (place (G.source e), place (G.target e), number e)
  have distinct : Function.Injective arc := distinct
  obtain ⟨carries, used, idle⟩ : ∃ carries : Arc Q J n₀ → V n → F2, (∀ e, carries (arc e) = G.value (G.source e)) ∧
      ∀ a, (¬∃ e, arc e = a) → carries a = 0 :=
    ⟨Function.extend arc (fun e => G.value (G.source e)) 0, distinct.extend_apply _ _, Function.extend_apply' _ _⟩
  obtain ⟨time, timed⟩ : ∃ time : Arc Q J n₀ → ℕ, ∀ e, time (arc e) = (G.source e).val :=
    ⟨Function.extend arc (fun e => (G.source e).val) 0, distinct.extend_apply _ _⟩
  refine (exists_description_of_carries carries time (arc G.output) fun a => ?_).imp fun d h => h.trans ((used _).trans G.computes)
  by_cases busy : ∃ e, arc e = a
  swap
  · exact ⟨fun _ _ => 0, fun _ => .inl (.inr 0), fun x _ _ => (congrFun (idle a busy) x).symm⟩
  obtain ⟨e, rfl⟩ := busy
  obtain ⟨op, arg, value, origin⟩ := G.gate (G.source e)
  have seen (b : Bool) : ∃ source : Source n Q J n₀, ∀ x (α : End Q J n₀ → F2),
      (∀ a', time a' < time (arc e) → α (head a') = carries a' x) → see x (fun port => α ((arc e).1, port)) source = arg b x := by
    obtain input | ⟨e', arrives, eq⟩ := origin b
    · obtain ⟨input, eq⟩ := mem_inputs_iff.1 input
      exact ⟨.inl input, fun x _ _ => congrFun eq x⟩
    · refine ⟨.inr (place (G.source e'), number e'), fun x α earlier => ?_⟩
      rw [← eq, ← used, ← earlier (arc e') (by rw [timed, timed, ← arrives]; exact G.forward e')]
      simp only [see, head, arc, arrives]
  choose source seen using seen
  exact ⟨op, source, fun x α earlier => by rw [seen _ x α earlier, seen _ x α earlier, used, value]⟩

end CircuitMinimization.Identity
