import LpnToLwe.Basic.Instances
import LpnToLwe.Circuits.Checked
import LpnToLwe.Garbling.Hiding

/-!
# The garbled matrix

Construction 8.5 turns a circuit into a linear system whose solutions are the records of its computations. Each gate
gets a shared instance, and the `i`-th term of the instance is subtracted from the columns in the `i`-th check, times
their coefficients. All terms enter the column of the gate and hide it. But the value of a check is 0 or 1, so only
the few terms whose checks fail enter the equations, each of them once.
-/

noncomputable section
namespace LpnToLwe
open Complexity Matrix Finset

variable {Q : ℕ} {ι Y In O W : Type}

/-- The shares that are paired with the checks in `F`. -/
def SharedInstance.paired (I : SharedInstance Q ι) (F : Finset ℕ) : Finset I.Share :=
  univ.filter fun i => (Fintype.equivFin I.Share i).val ∈ F

theorem SharedInstance.card_paired_le (I : SharedInstance Q ι) (F : Finset ℕ) : #(I.paired F) ≤ #F :=
  card_le_card_of_injOn (fun i => (Fintype.equivFin I.Share i).val) (fun _ h => (mem_filter.1 h).2)
    (Fin.val_injective.comp (Equiv.injective _)).injOn

@[simp] theorem SharedInstance.paired_empty (I : SharedInstance Q ι) : I.paired ∅ = ∅ := by simp [paired]

/-- A matrix and its shares. -/
abbrev SharedInstance.Sample (I : SharedInstance Q ι) : Type :=
  Matrix ι I.Col (ZMod Q) × (I.Share → (I.Col → ZMod Q) × (ι → ZMod Q))

/-- The term `H xᵢ + eᵢ`. -/
def SharedInstance.term (I : SharedInstance Q ι) (p : I.Sample) (i : I.Share) : ι → ZMod Q :=
  p.1 *ᵥ (p.2 i).1 + (p.2 i).2

variable (Q) in
/-- The values of all wires at `y`. -/
def record (wire : In → Y → Prop) (gate : W → Gate Y) (y : Y) : In ⊕ W → ZMod Q :=
  Sum.elim (fun ν => 𝟙[wire ν y]) fun w => 𝟙[(gate w).wire y]

namespace Garbled
variable {I : W → SharedInstance Q ι}

/-- The matrix that has, for each gate, the matrix of its instance and its own column. -/
def arrange (blocks : ∀ w, Matrix ι (I w).Col (ZMod Q) × (ι → ZMod Q)) : Matrix ι (W ⊕ Σ w, (I w).Col) (ZMod Q) :=
  fromCols (of fun w => (blocks w).2)ᵀ (of fun r c => (blocks c.1).1 r c.2)

theorem arrange_affine : Affine (arrange (I := I)) := fun _ _ _ => by ext r (_ | _) <;> rfl

theorem arrange_surjective : Function.Surjective (arrange (I := I)) := fun A =>
  ⟨fun w => (fun r c => A r (.inr ⟨w, c⟩), fun r => A r (.inl w)), by ext r (_ | _) <;> rfl⟩

/-- The values of the gates, and the secrets of the shares whose checks fail. -/
def secret (gate : W → Gate Y) (ω : ∀ w, (I w).Sample) (y : Y) : (W ⊕ Σ w, (I w).Col) → ZMod Q :=
  Sum.elim (fun w => 𝟙[(gate w).wire y]) fun c => (∑ i ∈ (I c.1).paired ((gate c.1).fails y), ((ω c.1).2 i).1) c.2

variable [Fintype W] [Fintype O] [LinearOrder W]

/-- The errors of the shares whose checks fail. -/
def error (gate : W → Gate Y) (ω : ∀ w, (I w).Sample) (y : Y) : ι → ZMod Q :=
  ∑ w, ∑ i ∈ (I w).paired ((gate w).fails y), ((ω w).2 i).2

open Classical in
/-- The column of a wire. We attach `P o` to the form `out o`, and minus the `i`-th term of the gate `w` to its check
`u w i - w`. -/
def column (ω : ∀ w, (I w).Sample) (u : ∀ w, (I w).Share → In ⊕ W → ZMod Q) (out : O → In ⊕ W → ZMod Q)
    (P : O → ι → ZMod Q) (c : In ⊕ W) : ι → ZMod Q :=
  ∑ o, out o c • P o - ∑ w, ∑ i, (u w i c - if c = .inr w then 1 else 0) • (I w).term (ω w) i

variable {wire : In → Y → Prop} {gate : W → Gate Y} {u : ∀ w, (I w).Share → In ⊕ W → ZMod Q} {y : Y}

/-- The terms of the shared instances cancel. -/
theorem solves [Fintype In] (ω : ∀ w, (I w).Sample) (out : O → In ⊕ W → ZMod Q) (P : O → ι → ZMod Q)
    (value : ∀ w i, u w i ⬝ᵥ record Q wire gate y = 𝟙[(gate w).wire y] + 𝟙[i ∈ (I w).paired ((gate w).fails y)]) :
    ∑ ν, (𝟙[wire ν y] : ZMod Q) • column ω u out P (.inl ν) +
        arrange (fun w => ((ω w).1, column ω u out P (.inr w))) *ᵥ secret gate ω y + error gate ω y =
      ∑ o, (out o ⬝ᵥ record Q wire gate y) • P o := by
  classical
  -- A vector attached to a form enters the product times the value of the form.
  have attach (a : In ⊕ W → ZMod Q) (z : ι → ZMod Q) :
      ∑ c, record Q wire gate y c • a c • z = (a ⬝ᵥ record Q wire gate y) • z := by
    rw [dotProduct_comm, dotProduct, sum_smul]
    exact sum_congr rfl fun _ _ => smul_smul _ _ _
  have check (w i) : (fun c => u w i c - if c = .inr w then 1 else 0) ⬝ᵥ record Q wire gate y =
      if i ∈ (I w).paired ((gate w).fails y) then 1 else 0 := by
    rw [← Pi.sub_def, sub_dotProduct, value, ind_eq (i ∈ _)]
    simp [dotProduct, record]
  have product : ∑ c, record Q wire gate y c • column ω u out P c = ∑ o, (out o ⬝ᵥ record Q wire gate y) • P o -
      ∑ w, ∑ i ∈ (I w).paired ((gate w).fails y), (I w).term (ω w) i := by
    simp only [column, smul_sub, smul_sum, sum_sub_distrib, sum_comm (s := (univ : Finset (In ⊕ W))), attach, check,
      ite_smul, one_smul, zero_smul, sum_ite_mem, univ_inter]
  have blocks (col : W → ι → ZMod Q) : arrange (fun w => ((ω w).1, col w)) *ᵥ secret gate ω y =
      ∑ w, (𝟙[(gate w).wire y] : ZMod Q) • col w +
        ∑ w, (ω w).1 *ᵥ ∑ i ∈ (I w).paired ((gate w).fails y), ((ω w).2 i).1 := by
    rw [arrange, secret, fromCols_mulVec_sumElim, mulVec_transpose, vecMul_eq_sum]
    exact congrArg _ (funext fun r => by rw [Finset.sum_apply]; exact Fintype.sum_sigma _)
  rw [← eq_sub_iff_add_eq.1 product, blocks]
  simp only [SharedInstance.term, sum_add_distrib, mulVec_sum, Fintype.sum_sum_type, error, record, Sum.elim_inl,
    Sum.elim_inr, add_assoc]

/-- The columns are affine in the coefficients of the forms. -/
theorem column_affine (ω : ∀ w, (I w).Sample) (P : O → ι → ZMod Q) :
    Affine fun a : (∀ w, (I w).Share → In ⊕ W → ZMod Q) × (O → In ⊕ W → ZMod Q) => column ω a.1 a.2 P := by
  have scale (z : ι → ZMod Q) : Affine fun c : ZMod Q => c • z := .pi fun r => Affine.id.mul_const (z r)
  exact .pi fun c => .sub (.sum _ fun o => (scale _).comp fun _ _ _ => rfl)
    (.sum _ fun w => .sum _ fun i => (scale _).comp (.sub (fun _ _ _ => rfl) (.const _)))

/-- **Lemma 8.6.** The terms of a gate add up to the right-hand side of its instance in its own column, and otherwise go
only to earlier columns. -/
theorem hides [NeZero Q] [Fintype ι] {S : ℕ} {ε : W → ℝ} {j : W → ℕ} (secure : ∀ w, (I w).Secure (j w) S (ε w))
    (order : ∀ w, #((gate w).fails y) ≤ j w) (earlier : ∀ w i v, w ≤ v → u w i (.inr v) = 0)
    (out : O → In ⊕ W → ZMod Q) (P : O → ι → ZMod Q) :
    RandomGiven S (∑ w, ε w) ((Law.pi fun w => (I w).law).map fun ω =>
      ((secret gate ω y, error gate ω y), arrange fun w => ((ω w).1, column ω u out P (.inr w)))) := by
  have blocks := RandomGiven.triangular
    (fun w => secure w ((I w).paired ((gate w).fails y)) (((I w).card_paired_le _).trans (order w)))
    (fun w p v => (0, -∑ i, u w i (.inr v) • (I w).term p i)) fun w p v le => by simp [earlier w _ v le]
  let shift (v) : Matrix ι (I v).Col (ZMod Q) × (ι → ZMod Q) := (0, ∑ o, out o (.inr v) • P o)
  convert blocks.map (fun shares => (Sum.elim (fun w => (𝟙[(gate w).wire y] : ZMod Q))
      fun c : Σ w, (I w).Col => (shares c.1).1 c.2, ∑ w, (shares w).2)) (fun b => arrange (b + shift))
    (.prodMk (.pi ((Affine.const _).sumElim fun _ _ _ => rfl)) (.sum _ fun _ _ _ _ => rfl))
    (arrange_affine.comp (Affine.id.add (.const _))) (arrange_surjective.comp (add_right_surjective shift)) using 1
  rw [Law.map_map]
  refine Law.map_congr _ fun ω => Prod.ext (by simp only [secret, error, Prod.fst_sum, Prod.snd_sum])
    (congrArg arrange (funext fun v => Prod.ext (by simp [shift, Prod.fst_sum]) ?_))
  simp only [column, SharedInstance.term, shift, Pi.add_apply, Prod.snd_add, Prod.snd_sum, sub_smul, sum_sub_distrib,
    sum_neg_distrib, Sum.inr.injEq, ite_smul, one_smul, zero_smul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ,
    ite_true]
  abel

omit [LinearOrder W] in
open Classical in
/-- Only the active gates add to the weight of the solution. -/
theorem weight_le {ω : ∀ w, (I w).Sample} {γ : W → ℕ∞}
    (light : ∀ w, weight (∑ i ∈ (I w).paired ((gate w).fails y), ((ω w).2 i).1) ≤ γ w) :
    weight (secret gate ω y) ≤ ∑ w, if (gate w).Active y then 1 + γ w else 0 := by
  rw [secret, weight_sumElim, weight_sigma, weight, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  by_cases active : (gate w).Active y
  · rw [ite_eq_left active]
    refine add_le_add ?_ (light w)
    by_cases h : (gate w).wire y <;> simp only [h, ind_true, ind_false] <;> split_ifs <;> simp
  · obtain ⟨off, none⟩ := not_or.1 active
    simp only [off, not_nonempty_iff_eq_empty.1 none]
    simp [weight]

end Garbled
end LpnToLwe
