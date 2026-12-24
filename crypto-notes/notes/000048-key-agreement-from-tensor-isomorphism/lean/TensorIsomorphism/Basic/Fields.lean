import Shared.Algebra.Counting.RandomMatrix
import TensorIsomorphism.Basic.Efficiency
import TensorIsomorphism.Definitions.Assumptions

/-!
# Computing in a field that is given by its tables

With these rules, `polytime` computes with field elements and matrices, and draws them uniformly, given only the tables.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Matrix

namespace GF
variable (F : GF) {n : ℕ}

@[simp] theorem card : Fintype.card F = F.q := Fintype.card_fin _
@[simp] theorem natCard : Nat.card F = F.q := by rw [Nat.card_eq_fintype_card, card]
theorem two_le : 2 ≤ F.q := F.card ▸ Fintype.one_lt_card
theorem two_le_cast : (2 : ℝ) ≤ F.q := by exact_mod_cast F.two_le
theorem cast_pos : (0 : ℝ) < F.q := two_pos.trans_le F.two_le_cast

theorem inv_pow_pos (n : ℕ) : 0 < 1 / (F.q : ℝ) ^ n := one_div_pos.2 (pow_pos F.cast_pos n)

theorem inv_pow_anti {m : ℕ} (le : m ≤ n) : 1 / (F.q : ℝ) ^ n ≤ 1 / (F.q : ℝ) ^ m :=
  one_div_pow_le_one_div_pow_of_le (one_le_two.trans F.two_le_cast) le

theorem inv_pow_le (n : ℕ) : 1 / (F.q : ℝ) ^ n ≤ 1 / 2 ^ n :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ zero_le_two F.two_le_cast n)

theorem inv_pow_le_half (pos : 1 ≤ n) : 1 / (F.q : ℝ) ^ n ≤ 1 / 2 :=
  (F.inv_pow_anti pos).trans ((F.inv_pow_le 1).trans_eq (by rw [pow_one]))

theorem negligible : Negligible fun n => 1 / (F.q : ℝ) ^ n :=
  Negligible.inv_two_pow.of_le (.of_forall fun n => (abs_of_pos (F.inv_pow_pos n)).trans_le (F.inv_pow_le n))

instance : Faithful F := inferInstanceAs (Faithful (Fin F.q))
instance : Faithful (GLn F n) := ⟨fun _ _ h => Units.ext (Faithful.inj h)⟩
instance : Coded (Idx F) := inferInstanceAs (Coded (Idx (Fin F.q)))
instance : Coded (Idx (GLn F n)) := inferInstanceAs (Coded (Idx (Mat F n n)))

/-- The operations of the field are those of its tables. -/
theorem add_eq (x y : F) : x + y = F.add x y := congrFun (congrFun F.isField.choose_spec.1 x) y
theorem mul_eq (x y : F) : x * y = F.mul x y := congrFun (congrFun F.isField.choose_spec.2 x) y

end GF

theorem measures_field : Measures GF.q := by
  have q : PTime (fun F : GF => enc F.q) GF.q := PTree.self
  have table : Bounded (fun F : GF => enc F.q) fun F => Fin F.q → Fin F.q → Fin F.q := by ptime
  exact q.size.pair ((table.psize GF.add).pair (table.psize GF.mul))

variable {α : Type} {e : α → Tree} {F : α → GF} {n : α → ℕ} {R : ∀ a, GLn (F a) (n a)}

/-! ## Field elements -/

@[ptime] theorem ptime_q (hF : PTime e F) : PTime e fun a => (F a).q := PTree.fst hF
@[ptime] theorem listed_field (hF : PTime e F) : Listed e fun a => (F a).Element := Listed.fin (ptime_q hF)
@[ptime] theorem bounded_field (hF : PTime e F) : Bounded e fun a => (F a).Element := (listed_field hF).bounded
@[ptime] theorem pspace_field (hF : PTime e F) : PSpace e fun a => (F a).Element := pspace_fin (ptime_q hF)

@[ptime] theorem pUniform_field (hF : PTime e F) : PUniform e fun a => (F a).Element :=
  pUniform_fin (ptime_q hF) fun a => Nat.zero_lt_two.trans_le (F a).two_le

/-- An operation is computed by looking it up. -/
private theorem ptime_lookUp {op : ∀ a, F a → F a → F a} (table : PTime e op) :
    PTime (ext e fun a => F a × F a) fun p => op p.1 p.2.1 p.2.2 := by
  ptime

@[ptime] theorem pAdd_field (hF : PTime e F) : PAdd e fun a => (F a).Element := by
  have add : PTime (ext e fun a => F a × F a) fun p => p.2.1 + p.2.2 :=
    (ptime_lookUp (op := fun a => (F a).add) (PTree.snd hF).fst).congr fun _ => GF.add_eq ..
  have double : PTime (ext e fun a => F a) fun p => p.2 + p.2 :=
    add.pull (fun p : Σ a, F a => ⟨p.1, p.2, p.2⟩) (PTree.node ptree_ext (PTime.var.pair .var))
  exact ⟨(listed_field hF).bounded,
    .of_unique (p := fun _ x => x + x = x) (listed_field hF) (.eq double .var) (by simp), add⟩

@[ptime] theorem pMul_field (hF : PTime e F) : PMul e fun a => (F a).Element := by
  have mul : PTime (ext e fun a => F a × F a) fun p => p.2.1 * p.2.2 :=
    (ptime_lookUp (op := fun a => (F a).mul) (PTree.snd hF).snd).congr fun _ => GF.mul_eq ..
  have square : PTime (ext e fun a => F a) fun p => p.2 * p.2 :=
    mul.pull (fun p : Σ a, F a => ⟨p.1, p.2, p.2⟩) (PTree.node ptree_ext (PTime.var.pair .var))
  exact ⟨(listed_field hF).bounded,
    .of_unique (p := fun _ x => x ≠ 0 ∧ x * x = x) (listed_field hF) (.and (by ptime) (.eq square .var))
      fun _ x => ⟨fun h => mul_left_cancel₀ h.1 (h.2.trans (mul_one x).symm), by rintro rfl; simp⟩, mul⟩

@[ptime] theorem pField_field (hF : PTime e F) : PField e fun a => (F a).Element :=
  .of_listed (listed_field hF) (pAdd_field hF) (pMul_field hF)

@[ptime] theorem pNeg_field (hF : PTime e F) : PNeg e fun a => (F a).Element := (pField_field hF).neg

/-! ## Invertible matrices and nonzero scalars -/

@[ptime] theorem ptime_gl_val (hR : PTime e R) : PTime e fun a => (R a).val := hR

@[ptime] theorem ptime_gl_inv (hF : PTime e F) (hR : PTime e R) : PTime e fun a => (R a)⁻¹ :=
  show PTime e fun a => (R a)⁻¹.val from
    (PTime.matrixInv (pField_field hF) (ptime_gl_val hR)).congr fun _ => coe_units_inv _

@[ptime] theorem bounded_units {M : α → Type} [∀ a, Monoid (M a)] [∀ a, Coded (M a)] (h : Bounded e M) :
    Bounded e fun a => (M a)ˣ :=
  h.of_codes (fun _ => Units.val) fun _ _ => rfl

@[ptime] theorem pspace_gl (hF : PTime e F) (hn : PTime e n) : PSpace e fun a => GLn (F a) (n a) :=
  have h : PSpace e fun a => Mat (F a) (n a) (n a) := by polytime
  ⟨h.idx,
    PTime.pull h.read (fun p : Σ a, GLn (F a) (n a) × Idx (GLn (F a) (n a)) => ⟨p.1, p.2.1.val, p.2.2⟩) PTree.self,
    PTime.pull h.write (fun p : Σ a, GLn (F a) (n a) => ⟨p.1, p.2.val⟩) PTree.self⟩

@[ptime] theorem pUniform_gl (hF : PTime e F) (hn : PTime e n) : PUniform e fun a => GLn (F a) (n a) :=
  pUniform_units (by polytime) (by polytime) (by polytime) fun _ => quarter_lt_pr_isUnit.le

@[ptime] theorem pUniform_nonzero (hF : PTime e F) : PUniform e fun a => (F a).Elementˣ := by
  refine pUniform_units (by polytime) (PDec.congr (p := fun p => p.2 ≠ 0) (by polytime) fun _ => isUnit_iff_ne_zero)
    (by polytime) fun a => ?_
  have half := (F a).inv_pow_le_half le_rfl
  rw [pow_one] at half
  rw [Law.pr_congr _ fun _ => isUnit_iff_ne_zero, Law.pr_not, pr_unif_eq, GF.card]
  linarith

/-! ## Default values -/

@[ptime] theorem ptime_default_field (hF : PTime e F) : PTime e fun a => (default : (F a).Element) :=
  PTime.zero (pAdd_field hF)

@[ptime] theorem ptime_default_mat {m : α → ℕ} (hF : PTime e F) (hm : PTime e m) (hn : PTime e n) :
    PTime e fun a => (default : Mat (F a) (m a) (n a)) :=
  show PTime e fun a => (0 : Mat (F a) (m a) (n a)) by polytime

@[ptime] theorem ptime_default_gl (hF : PTime e F) (hn : PTime e n) : PTime e fun a => (default : GLn (F a) (n a)) :=
  show PTime e fun a => (1 : Mat (F a) (n a) (n a)) by polytime

end TensorIsomorphism
