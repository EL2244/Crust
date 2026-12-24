import Shared.Algebra.Graphs.Multigraph
import Shared.ProofSystems.Tseitin.Basic
import LovaszSchrijver.Circuits.ToNodes
import LovaszSchrijver.NodeTheorem
import LovaszSchrijver.Statements

/-!
# The lower bound for circuits (Theorem 7.2)

A row chooses the equations which say that the hidden bits violate no vertex. They add up to `0 = 1`. A column chooses all
the equations that its tables satisfy. So the output of the circuit is larger on every row than on every column, and its
node fails everywhere. By the theorem on nodes, the circuit cannot be small.
-/

noncomputable section

namespace LSLowerBound
open Finset ProofSystems
variable {V E ι : Type} [Fintype E] {G : Multigraph V E} {d t : ℕ} {h : ℝ} {charge : V → ZMod 2}

def VertexEquation.Holds (q : VertexEquation G t) (y : E → Address t → ZMod 2) : Prop :=
  ∑ e, y e.1 (q.address e) = q.value

variable (G charge) in
/-- The equation which says, for the pointers `x`, that the vertex `u` is not violated. -/
def equationAt (x : Row E t) (u : V) : VertexEquation G t :=
  ⟨u, fun e => (x e).1, charge u - ∑ e ∈ G.cut {u}, ((x e).2.toNat : ZMod 2)⟩

theorem holds_equationAt {x : Row E t} {u : V} {y : E → Address t → ZMod 2} :
    (equationAt G charge x u).Holds y ↔ ∑ e ∈ G.cut {u}, (y e (x e).1 + (x e).2.toNat) = charge u := by
  rw [sum_add_distrib, ← eq_sub_iff_add_eq, ← sum_coe_sort (G.cut {u}) fun e => y e (x e).1]
  rfl

theorem violates_of_not_holds {x : Row E t} {y : Column E t} {u : V}
    (fails : ¬(equationAt G charge x u).Holds fun e a => (y e a).toNat) : Violates G charge u x y := by
  refine fun holds => fails (holds_equationAt.2 (Eq.trans ?_ holds))
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  unfold hidden
  cases (x e).2 <;> cases y e (x e).1 <;> rfl

variable [Fintype V]

/-- The equations of a row have no common solution, since each edge occurs in two of them. -/
theorem not_forall_holds (odd : ∑ u, charge u = 1) (x : Row E t) (y : E → Address t → ZMod 2) :
    ¬∀ u, (equationAt G charge x u).Holds y := by
  intro holds
  rw [← sum_congr rfl fun u _ => holds_equationAt.1 (holds u), Tseitin.sum_sum_cut] at odd
  exact absurd odd (by decide)

/-- The lower bound, for any family of constraints on the tables that includes the vertex equations. The input bit `i`
chooses the constraint `holds i`, which belongs to the vertex `vertex i`. -/
theorem lt_size_of_separates (setting : Setting G d h t) (vertex : ι → V) (holds : ι → (E → Address t → ZMod 2) → Prop)
    (includes : ∀ q : VertexEquation G t, ∃ i, vertex i = q.vertex ∧ holds i = q.Holds) {f : (ι → Bool) → Bool}
    (hf : ∀ chosen, f chosen = true ↔ ¬∃ y, ∀ i, chosen i = true → holds i y)
    {s : ℕ} {C : Circuit ι (s + 1)} (separates : C.Separates f) : 2 ^ Fintype.card E < C.size := by
  classical
  have vertices : 4 ≤ Fintype.card V := by
    have := (one_le_div setting.expansion_pos).2 setting.expansion_le
    exact_mod_cast (show (4 : ℝ) ≤ Fintype.card V by linarith [setting.many_vertices])
  have edges : 2 ≤ Fintype.card E := by
    have handshake := G.sum_degrees_eq_twice_card_edges
    rw [sum_congr rfl fun u _ => setting.regular u, sum_const, card_univ, smul_eq_mul] at handshake
    have := Nat.le_mul_of_pos_right (Fintype.card V) setting.degree_pos
    omega
  obtain ⟨charge, odd⟩ : ∃ charge : V → ZMod 2, ∑ u, charge u = 1 := by
    obtain ⟨u₀⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    exact ⟨fun u => if u = u₀ then 1 else 0, by simp⟩
  let row (x : Row E t) (i : ι) : Bool := holds i = (equationAt G charge x (vertex i)).Holds
  let column (y : Column E t) (i : ι) : Bool := holds i fun e a => (y e a).toNat
  have accepted (x) : f (row x) = true := (hf _).2 fun ⟨y, solves⟩ => not_forall_holds odd x y fun u => by
    obtain ⟨i, hu, hi⟩ := includes (equationAt G charge x u)
    exact hi ▸ solves i (decide_eq_true (by rw [hu]; exact hi))
  have rejected (y) : f (column y) = false :=
    Bool.eq_false_iff.2 fun accepted => (hf _).1 accepted ⟨_, fun _ => of_decide_eq_true⟩
  have leaves (i) : ∃ u, ∀ x y, row x i = true → column y i = false → Violates G charge u x y :=
    ⟨vertex i, fun x y hx hy => violates_of_not_holds (by
      rw [← of_decide_eq_true hx]; exact of_decide_eq_false hy)⟩
  by_contra! small
  have size : 4 * C.size ≤ 4 ^ Fintype.card E :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos edges) small).trans_eq (mul_pow 2 2 _).symm
  obtain ⟨Λ, ⟨nodes, derivation, short, mem⟩, fails_iff⟩ :=
    ((C.toNodes (m := 4 ^ Fintype.card E) leaves (by omega)).and
      (eventually_fails_iff (fun x => C.eval (row x) (Fin.last s)) fun y => C.eval (column y) (Fin.last s))).exists
  obtain ⟨x, y, not_fails⟩ := node_holds_somewhere setting charge derivation (by omega) _ (mem (Fin.last s))
  exact not_fails ((fails_iff x y).2 (separates _ _ (accepted x) (rejected y)))

/-- **Theorem 7.2.** -/
theorem unsolvability_is_hard : UnsolvabilityIsHard := fun _ _ _ _ _ _ _ _ setting _ _ separates =>
  lt_size_of_separates setting VertexEquation.vertex VertexEquation.Holds (fun q => ⟨q, rfl, rfl⟩)
    (fun _ => by simp only [unsolvable, decide_eq_true_eq, VertexEquation.Holds]) separates

end LSLowerBound
