import BuiltCircuits.Assignment.Blocks1
import BuiltCircuits.Assignment.Blocks2
import BuiltCircuits.Assignment.Blocks3
import BuiltCircuits.Assignment.Blocks4
import BuiltCircuits.Assignment.Blocks5
import BuiltCircuits.Value
/-! An assignment of the prototype meets the constraints of P, so value_built is not void. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace SealedCell.Check.Built
open TowerField RowChecker Leaf Recursion KernelRun
theorem fours : ∀ k < 29, Four k := by
  intro k h; interval_cases k
  exacts [four0, four1, four2, four3, four4, four5, four6, four7, four8, four9, four10, four11, four12, four13, four14, four15, four16, four17, four18, four19, four20, four21, four22, four23, four24, four25, four26, four27, four28]
theorem all_ok (i) (h : i < 113) : Toy.Ok ((nth Assignment.distinct i).getD []) := by
  have l : Assignment.distinct.length = 113 := by decide +kernel
  refine fours (i / 4) (by omega) _ (List.mem_of_getElem? (i := i % 4) ?_)
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.div_add_mod, nth_eq, List.getElem?_eq_getElem (by omega)]; rfl
theorem blocks_full (b) (p : 32 ≤ b) (q : b < 200) : Cell.Full (blk assignment b) := by
  have a : ∀ b < 168, (nth Assignment.places b).getD 0 < 113 := by decide +kernel
  refine (all_ok _ (a (b - 32) (by omega))).full fun j h => ?_
  rw [blk, assignment, show (256 * b + j) / 256 = b by omega, show (256 * b + j) % 256 = j by omega]; rfl
/-- products, bit by bit of the second factor -/
noncomputable def times (a b : K) : K := .ofNat 64 (Fast.mul 64 a.toNat b.toNat)
theorem times_eq (a b) : times a b = kmul a b := by
  have := Fast.mul_eq b 64 a 0; rw [Nat.shiftRight_zero] at this
  rw [times, this, show kmul a b = go b 64 a 0 by unfold kmul; rfl]; simp
noncomputable def value (l : Lc) : T := l.foldr (fun e s => let x := assignment e.1; fadd ⟨times x e.2.c0, times x e.2.c1, times x e.2.c2⟩ s) T.zero
theorem value_eq : ∀ l, value l = lcv assignment l
  | [] => rfl
  | e :: l => by
    have z (a : K) : kmul a 0#64 = 0#64 := by unfold kmul; exact Fast.go_zero _ _ _ _ rfl
    have c (a b : K) : kmul a b = kmul b a := by kf; ring
    show fadd _ (value l) = _
    rw [lcv, value_eq l]; simp only [times_eq, fmul, z, BitVec.xor_zero, BitVec.zero_xor, c (assignment e.1)]
noncomputable def product (a b : T) : T := let p := times a.c1 b.c2 ^^^ times a.c2 b.c1; let q := times a.c2 b.c2
  ⟨times a.c0 b.c0 ^^^ p, times a.c0 b.c1 ^^^ times a.c1 b.c0 ^^^ p ^^^ q, times a.c0 b.c2 ^^^ times a.c1 b.c1 ^^^ times a.c2 b.c0 ^^^ q⟩
theorem products_hold : (Sealed15.rows.mul.all fun r => eqT (product (value r.1) (value r.2.1)) (value r.2.2)) = true := by decide +kernel
theorem sums_hold : (Sealed15.rows.lin.all fun r => eqT (value r) T.zero) = true := by decide +kernel
theorem valid : sealed15.Valid assignment := by
  refine ⟨by decide +kernel, blocks_full, fun r m => ?_, fun r m => ?_, nofun⟩
  · have := eqT_iff.1 (List.all_eq_true.1 products_hold r m); simpa only [product, fmul, times_eq, value_eq] using this
  · rw [← value_eq]; exact eqT_iff.1 (List.all_eq_true.1 sums_hold r m)
/-- The root is the cell's fact, not a use of the trapdoor. Two notes worth 1,000 are spent, notes worth 1,491 and 500 are made, and 9 leave. -/
def Spends {β} (f : Frame K β) (x : SealedCell.Stmt × PWit) : Prop := f.root = f.out ∧ x.2.a0.n.val = 1000 ∧ x.2.a1.n.val = 1000 ∧ x.2.a0.v' = 1491 ∧ x.2.a1.v' = 500 ∧ x.1.out = 9
instance {β} (f : Frame K β) (x) : Decidable (Spends f x) := by unfold Spends; infer_instance
theorem spends : ((checkP (par Sealed15.params) Toy.noRows (entry Sealed15.params) sealed15 (tableB sealed15.g)).toOption.any fun r => decide (Spends (r.1.1.e assignment) (r.1.2 assignment))) = true := by
  rw [checkP.over_eq _ steps, tableB_eq]; decide +kernel
/-- The checker accepts the circuit and the assignment meets it, so the values that the checker reads meet the relation of P. They are those of a payment. -/
theorem value_met : let P := par Sealed15.params; ∃ f x s, checkP P Toy.noRows (entry Sealed15.params) sealed15 (tableB sealed15.g) = .ok ((f, x), s) ∧ sealed15.Valid assignment ∧
    PRel (E P Toy.noRows) (x assignment).1 (x assignment).2 ∧ Spends (f.e assignment) (x assignment) := by
  have ⟨f, x, s, e, h⟩ := value_built (p := Sealed15.params) (i := sealed15) (.head _) Toy.noRows
  have a := spends; rw [e] at a
  exact ⟨f, x, s, e, valid, (h _ valid).2.1, of_decide_eq_true a⟩
end SealedCell.Check.Built
#print axioms SealedCell.Check.Built.value_met
