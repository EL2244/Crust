import CipherToDecoding.Programs.Calls

/-!
# Reading the seed one bit at a time

The cycle runs a program in the form that the paper gives it: each step multiplies the state by a matrix that depends on
the public text and on a single bit of the seed. Any program can be put in this form. The state has one coordinate for
the product of each node with each bit of the seed, and these coordinates are filled in one after another.
-/

namespace CipherToDecoding
open Complexity Fintype Matrix

/-- A program with a seed indexed by `I`, the coordinates `A` and the outputs `F`. States are row vectors. -/
structure Oblivious (I Text A F : Type) [Bits Text] where
  /-- The bit of the seed that a step reads. -/
  position : ℕ → I
  step : ℕ → F2 → Text → Matrix A A F2
  affine : ∀ t b a a', IsAffine fun text => step t b text a a'
  /-- The only coordinate that is 1 at the start. -/
  one : A
  out : Matrix A F F2

variable {I Text A F : Type} [Bits Text]

/-- The state after `t` steps. -/
def Oblivious.run [Fintype A] [DecidableEq A] (O : Oblivious I Text A F) (x : I → F2) (text : Text) : ℕ → A → F2
  | 0 => Pi.single O.one 1
  | t + 1 => O.run x text t ᵥ* O.step t (x (O.position t)) text

variable [Fintype I] {c m : ℕ}

namespace Oblivious

/-- An affine label is a combination of 1 and the bits of the seed, with coefficients that are affine in the text. -/
theorem exists_coefficients {ℓ : (I → F2) × Text → F2} (h : IsAffine ℓ) :
    ∃ coeff : Option I → Text → F2, (∀ i, IsAffine (coeff i)) ∧
      ∀ z, ℓ z = ∑ i : Option I, i.elim 1 z.1 * coeff i z.2 := by
  obtain ⟨ℓ₁, ℓ₂, h₁, h₂, split⟩ := h.exists_add
  obtain ⟨b, a, e⟩ := isAffine_iff.1 h₁
  refine ⟨fun i text => i.elim (b + ℓ₂ text) fun i => a ⟨i, ()⟩, ?_, fun z => ?_⟩
  · rintro (_ | i)
    exacts [(IsAffine.const b).add h₂, .const (a ⟨i, ()⟩)]
  · rw [split z.1 z.2, e, Fintype.sum_option, add_right_comm]
    exact congrArg₂ _ (one_mul _).symm
      (Fintype.sum_equiv (ι := Idx (I → F2)) (Equiv.sigmaPUnit I) _ _ fun i => mul_comm _ _)

variable (P : Program ((I → F2) × Text) c m)

/-- The step after which a coordinate is filled in. -/
noncomputable def time (a : Option P.Node × Option I) : ℕ :=
  a.1.elim 0 (P.depth · + 1) * (card I + 1) + a.2.elim 0 fun i => (equivFin I i).val + 1

/-- The state that the program should have after `t` steps. -/
noncomputable def filled (z : (I → F2) × Text) (t : ℕ) (a : Option P.Node × Option I) : F2 :=
  a.1.elim 1 (P.value z) * if time P a ≤ t then a.2.elim 1 z.1 else 0

theorem weight_filled_le (z : (I → F2) × Text) (t : ℕ) : hammingNorm (filled P z t) ≤ (c + 1) * (card I + 1) := by
  have nodes : (hammingNorm fun u : Option P.Node => u.elim 1 (P.value z)) ≤ c + 1 := by
    rw [hammingNorm_eq_sum, Fintype.sum_option, add_comm]
    exact Nat.add_le_add ((hammingNorm_eq_sum (P.value z)).ge.trans (P.sparse z)) (by simp)
  have := Weight.tensor_le (b := fun u (i : Option I) => if time P (u, i) ≤ t then i.elim 1 z.1 else 0)
    (w := card I + 1) nodes fun _ => hammingNorm_le_card_fintype.trans card_option.le
  unfold filled
  exact this

/-- A node is an affine combination of the coordinates that are filled in before it. -/
theorem exists_column_of_node (v : P.Node) {t : ℕ} (now : time P (some v, none) = t + 1) :
    ∃ column : Option P.Node × Option I → Text → F2, (∀ a, IsAffine (column a)) ∧
      ∀ z, P.value z v = ∑ a, filled P z t a * column a z.2 := by
  choose coeff affine sum using fun u => exists_coefficients (P.affine v u)
  refine ⟨fun a => coeff a.1 a.2, fun a => affine _ _, fun z => ?_⟩
  have now : P.depth v * (card I + 1) + (card I + 1) = t + 1 := (Nat.succ_mul _ _).symm.trans now
  have edge (u) : ∑ i, filled P z t (u, i) * coeff u i z.2 = P.label v u z * u.elim 1 (P.value z) := by
    by_cases earlier : u.elim 0 (P.depth · + 1) ≤ P.depth v
    · rw [sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := Nat.mul_le_mul_right (card I + 1) earlier
      have : (i.elim 0 fun i => (equivFin I i).val + 1) ≤ card I := by
        cases i
        exacts [Nat.zero_le _, Fin.is_lt _]
      rw [filled, ite_eq_left (by simp only [time]; omega)]
      ring
    · rcases u with _ | u
      · exact (earlier (Nat.zero_le _)).elim
      have later : P.depth v ≤ P.depth u := Nat.le_of_not_lt earlier
      have := Nat.mul_le_mul_right (card I + 1) later
      rw [P.acyclic v u z later, zero_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [filled, ite_eq_right (by simp only [time, Option.elim_some, Nat.succ_mul]; omega), mul_zero, zero_mul]
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun u _ => edge u, Fintype.sum_option, P.value_eq]
  exact congrArg₂ _ (mul_one _).symm rfl

variable [Nonempty I]

/-- The bits are read in cyclic order, with one idle step in each cycle. -/
noncomputable def cyclic (t : ℕ) : I := Function.invFun (fun i => (equivFin I i).val) (t % (card I + 1))

/-- One column of the matrix of step `t`. A coordinate is copied, or computed as a node, or obtained from a node by
multiplying it with the bit that is being read. -/
theorem exists_column (t : ℕ) (a : Option P.Node × Option I) :
    ∃ column : F2 → Option P.Node × Option I → Text → F2, (∀ b a', IsAffine (column b a')) ∧
      ∀ z, filled P z (t + 1) a = ∑ a', filled P z t a' * column (z.1 (cyclic t)) a' z.2 := by
  classical
  by_cases now : time P a = t + 1
  · rcases a with ⟨u, _ | i⟩
    · rcases u with _ | v
      · simp [time] at now
      obtain ⟨column, affine, sum⟩ := exists_column_of_node P v now
      exact ⟨fun _ => column, fun _ => affine, fun z => by rw [← sum, filled, ite_eq_left now.le]; exact mul_one _⟩
    · have split : t = (equivFin I i).val + u.elim 0 (P.depth · + 1) * (card I + 1) := by
        simp only [time, Option.elim_some] at now
        omega
      have read : cyclic t = i := by
        rw [cyclic, split, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        exact Function.leftInverse_invFun (Fin.val_injective.comp (equivFin I).injective) i
      have before : time P (u, none) ≤ t := by simp only [time, Option.elim_none]; omega
      refine ⟨fun b a' _ => if a' = (u, none) then b else 0, fun _ _ => .const _, fun z => ?_⟩
      rw [Finset.sum_eq_single (u, none) (fun _ _ ne => by simp only [ite_eq_right ne, mul_zero]) (by simp)]
      simp [filled, now, before, read]
  · refine ⟨fun _ a' _ => if a' = a then 1 else 0, fun _ _ => .const _, fun z => ?_⟩
    rw [Finset.sum_eq_single a (fun _ _ ne => by simp only [ite_eq_right ne, mul_zero]) (by simp)]
    simp only [filled, show time P a ≤ t + 1 ↔ time P a ≤ t by omega, ite_true, mul_one]

end Oblivious

open Oblivious in
/-- Every program can be made to read its seed one bit at a time, at the price of a factor `|I| + 1`. -/
theorem HasProgram.oblivious [Nonempty I] {f : (I → F2) × Text → F → F2} (h : HasProgram f c m) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (O : Oblivious I Text A F), card A ≤ (m + 1) * (card I + 1) ∧
      ∀ x text, (∀ t, hammingNorm (O.run x text t) ≤ (c + 1) * (card I + 1)) ∧ (∀ t, O.run x text t O.one = 1) ∧
        O.run x text (c * (card I + 1) + 1) ᵥ* O.out = f (x, text) := by
  classical
  obtain ⟨P, out, e⟩ := h
  choose column affine sum using exists_column P
  let O : Oblivious I Text (Option P.Node × Option I) F :=
    { position := cyclic
      step := fun t b text => .of fun a' a => column t a b a' text
      affine := fun t b a' a => affine t a b a'
      one := (none, none)
      out := .of fun a k => a.1.elim 0 (out k) * a.2.elim 1 0 }
  have run (x text t) : O.run x text t = filled P (x, text) t := by
    induction t with
    | zero => exact funext (by rintro ⟨_ | u, _ | i⟩ <;> simp [Oblivious.run, O, filled, time])
    | succ t ih => exact (congrArg (· ᵥ* _) ih).trans (funext fun a => (sum t a (x, text)).symm)
  refine ⟨_, inferInstance, inferInstance, O, ?_, fun x text => ⟨fun t => ?_, fun t => ?_, ?_⟩⟩
  · rw [card_prod, card_option, card_option]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ P.card_le)
  · rw [run]
    exact weight_filled_le P _ t
  · rw [run]
    simp [O, filled, time]
  · have done (v) : time P (some v, none) ≤ c * (card I + 1) + 1 :=
      Nat.le_succ_of_le (Nat.mul_le_mul_right (card I + 1) (P.depth_lt v))
    rw [run, e]
    funext k
    rw [mulVec, dotProduct_comm]
    simp [O, vecMul, dotProduct, Fintype.sum_prod_type, filled, done]

end CipherToDecoding
