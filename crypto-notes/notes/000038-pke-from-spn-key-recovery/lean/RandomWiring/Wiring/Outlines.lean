import RandomWiring.Wiring.DoublePath
import Shared.Probability.Birthday

/-!
# The places where a double path might be

We exhibit many outlines, and compute the probability that a random wiring has the wires of one outline, or of two
disjoint ones.
-/

namespace RandomWiring
open Finset Function

variable {a h K : ℕ} {route : Route a} {W : Wiring a h}

namespace Outline
variable (c c' : Outline h route)

/-- The input at which wire number `k` of path number `p` ends. -/
def reads (p : Fin 2) (k : ℕ) : Position a h := (c.column p (k + 1), c.input p (k + 1))

/-- The output at which it starts. -/
def writes (p : Fin 2) (k : ℕ) : Position a h := (c.column p k, c.output p k)

/-- Each wire of `c` is also the wire of `c'` with the same number. -/
def SameWires : Prop := ∀ p k, k < c.length → c.reads p k = c'.reads p k ∧ c.writes p k = c'.writes p k

theorem present_iff : c.Present W ↔ ∀ x : Fin 2 × Fin c.length, W (c.reads x.1 x.2) = c.writes x.1 x.2 :=
  ⟨fun present x => present x.1 x.2 x.2.isLt, fun present p k lt => present (p, ⟨k, lt⟩)⟩

theorem reads_injective : Injective fun x : Fin 2 × Fin c.length => c.reads x.1 x.2 := by
  rintro ⟨p, k, lt⟩ ⟨p', k', lt'⟩ same
  have which := (c.column_eq_iff p p' (k + 1) (k' + 1) lt lt').1 (congrArg Prod.fst same)
  grind [reads, c.input_sink p, c.input_sink p']

theorem writes_injective : Injective fun x : Fin 2 × Fin c.length => c.writes x.1 x.2 := by
  rintro ⟨p, k, lt⟩ ⟨p', k', lt'⟩ same
  have which := (c.column_eq_iff p p' k k' lt.le lt'.le).1 (congrArg Prod.fst same)
  grind [writes, c.output_source p, c.output_source p']

theorem pr_present : (unif (Wiring a h)).pr c.Present = 1 / ((h * a).descFactorial (2 * c.length) : ℝ) :=
  (Law.pr_congr _ fun _ => c.present_iff).trans <|
    (pr_perm_forall_eq c.reads_injective c.writes_injective).trans (by simp)

theorem pr_both_present (apart : Disjoint c.seed.columns c'.seed.columns) :
    ((unif (Wiring a h)).pr fun W => c.Present W ∧ c'.Present W) =
      1 / ((h * a).descFactorial (2 * c.length + 2 * c'.length) : ℝ) := by
  have reads := c.reads_injective.sumElim c'.reads_injective fun x x' same =>
    apart.forall_ne_finset (c.column_mem _ x.2.isLt) (c'.column_mem _ x'.2.isLt) (congrArg Prod.fst same)
  have writes := c.writes_injective.sumElim c'.writes_injective fun x x' same =>
    apart.forall_ne_finset (c.column_mem _ x.2.isLt.le) (c'.column_mem _ x'.2.isLt.le) (congrArg Prod.fst same)
  refine Eq.trans (Law.pr_congr _ fun W => ?_) ((pr_perm_forall_eq reads writes).trans (by simp))
  rw [Sum.forall, present_iff, present_iff]
  rfl

end Outline

namespace Exploration

/-! ## Counting outlines -/

/-- A numbering of the `2 K` nodes of a double path. -/
def nodeNumber (pos : 0 < K) (p : Fin 2) (k : ℕ) : Fin (2 * K) :=
  ⟨if p.val = 0 ∨ k = 0 ∨ K ≤ k then min k K else K + k, by split <;> omega⟩

/-- The outline with the given columns, and the given ports at the first `n` inner nodes of each path. -/
def outlineOf (two_le : 2 ≤ a) {n : ℕ} (length : K = n + route.nodes + 1) (columns : Fin (2 * K) ↪ Fin h)
    (ports : Fin 2 × Fin n → Fin a × Fin a) : Outline h route where
  length := K
  long := by omega
  column p k := columns (nodeNumber (by omega) p k)
  input p k := if free : k - 1 < n then (ports (p, ⟨k - 1, free⟩)).1 else if k < K then route.input else ⟨p, by omega⟩
  output p k := if k = 0 then ⟨p, by omega⟩ else if free : k - 1 < n then (ports (p, ⟨k - 1, free⟩)).2 else route.output
  column_eq_iff p p' k k' le le' := by
    rw [columns.injective.eq_iff]
    simp only [nodeNumber, Fin.ext_iff]
    split <;> split <;> omega
  output_source _ := rfl
  input_sink p := by rw [dite_eq_right (by omega), ite_eq_right (lt_irrefl K)]
  follows_route p k late lt := ⟨by rw [dite_eq_right (by omega), ite_eq_left lt], by rw [ite_eq_right (by omega), dite_eq_right (by omega)]⟩

/-- There are at least `h (h - 1) ⋯ (h - 2 K + 1) · a ^ (4 n)` outlines with different wires, if the ports of `n` inner
nodes of each path are not prescribed. -/
theorem exists_outlines (two_le : 2 ≤ a) {n : ℕ} (length : K = n + route.nodes + 1) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → Outline h route), Fintype.card ι = h.descFactorial (2 * K) * a ^ (4 * n) ∧
      (∀ i, (c i).length = K) ∧ ∀ i j, (c i).SameWires (c j) → i = j := by
  refine ⟨(Fin (2 * K) ↪ Fin h) × (Fin 2 × Fin n → Fin a × Fin a), inferInstance,
    fun i => outlineOf two_le length i.1 i.2, ?_, fun _ => rfl, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_two, ← pow_mul, show 2 * (2 * n) = 4 * n by omega]
  rintro ⟨columns, ports⟩ ⟨columns', ports'⟩ same
  have read (p k) (lt : k < K) := Prod.mk.inj (same p k lt).1
  have write (p k) (lt : k < K) := Prod.mk.inj (same p k lt).2
  refine Prod.ext (DFunLike.ext _ _ fun x => ?_) (funext fun ⟨p, k, lt⟩ => Prod.ext ?_ ?_)
  · obtain ⟨p, k, le, rfl⟩ : ∃ p k, k ≤ K ∧ nodeNumber (by omega) p k = x := by
      by_cases first : x.val ≤ K
      · refine ⟨0, x, first, Fin.ext ?_⟩
        simp only [nodeNumber, Fin.val_zero, true_or, ite_true]
        omega
      · exact ⟨1, x - K, by omega, Fin.ext ((ite_eq_right (by simp; omega)).trans (by omega))⟩
    cases k with
    | zero => exact (write p 0 (by omega)).1
    | succ k => exact (read p k le).1
  · simpa [outlineOf, lt] using (read p k (by omega)).2
  · simpa [outlineOf, lt] using (write p (k + 1) (by omega)).2

end RandomWiring.Exploration
