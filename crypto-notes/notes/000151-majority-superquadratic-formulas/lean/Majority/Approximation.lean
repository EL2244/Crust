import Majority.Statements.Formulas
import Majority.Approximation.Gadgets
import Majority.Approximation.Walk

/-!
# Approximating polynomials of small weight (Section 9)

As in the quantum algorithms for formulas, we turn the formula into an electrical network, with AND in series and OR in
parallel. Alternating a reflection R that belongs to the network with one that reads the input tells the two values
apart in O(√m) steps, and each step raises the degree by one. It multiplies the weight by about the norm of |R|, the
matrix of absolute values, so the whole task is to keep that norm bounded.

A Hardy inequality does this for a network that grows one edge at a time. So at each gate we detach the network of the
smaller input and connect a single edge in its place. This cuts the formula into its heavy paths, and raises the cost
only by a constant factor.

The construction is the paper's, but we build it by induction on the formula and not path by path, and we use the
reflection R = 2Λ - I in place of the projection Λ. The intermediate constants are therefore different.

* `Networks` and `Readers` build the two reflections, and `Gadgets` the witnesses.
* `Hardy` bounds the norm of |R|.
* `Walk` defines the polynomial and bounds its error, degree and weight.
-/

namespace Majority.Approximation
open Complexity Matrix

variable {ι : Type} {f g : BoolFn ι} {l m : ℕ}

/-! ## A formula has a gadget of linear cost -/

/-- The square root of the cost that we allow for `m` leaves. The subtracted constant leaves room for detaching. -/
noncomputable def allowance (m : ℕ) : ℝ := 5.25 * √m - 4.25

theorem one_le_allowance (hm : 1 ≤ m) : 1 ≤ allowance m := by
  have : (1 : ℝ) ≤ √m := Real.one_le_sqrt.2 (by exact_mod_cast hm)
  unfold allowance; linarith

/-- **Step 2.** We can afford to detach the smaller input. -/
theorem allowance_add (hl : 1 ≤ l) (hlm : l ≤ m) : allowance m ^ 2 + (allowance l + 2) ^ 2 ≤ allowance (m + l) ^ 2 := by
  have one : (1 : ℝ) ≤ √l := Real.one_le_sqrt.2 (by exact_mod_cast hl)
  have smaller : √l ≤ √m := Real.sqrt_le_sqrt (by exact_mod_cast hlm)
  have square (n : ℕ) : √n ^ 2 = n := Real.sq_sqrt n.cast_nonneg
  have root : √(m + l : ℕ) ≤ √m + 0.4143 * √l := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [square, Nat.cast_add]
    linarith [square m, square l, mul_le_mul_of_nonneg_left smaller (Real.sqrt_nonneg l), sq_nonneg √l]
  unfold allowance
  linarith [square m, square l, square (m + l), Nat.cast_add (R := ℝ) m l]

/-- The function is constant, or it has a gadget within the allowance for `m` leaves. -/
def Affordable (f : BoolFn ι) (m : ℕ) : Prop := IsConstant f ∨ ∃ l, 1 ≤ l ∧ l ≤ m ∧ HasGadget 2 f (allowance l ^ 2)

theorem Affordable.gate_constant (hf : IsConstant f) (hg : Affordable g l) (hl : l ≤ m) (c : Bool) :
    Affordable (gate c f g) m := by
  obtain ⟨b, rfl⟩ := hf.exists_eq
  unfold gate
  by_cases h : b = c
  · exact .inl fun x y => by simp only [h, ite_true]
  · simp only [h, ite_false]
    exact hg.imp_right fun ⟨k, hk⟩ => ⟨k, hk.1, hk.2.1.trans hl, hk.2.2⟩

theorem Affordable.gate (hf : Affordable f m) (hg : Affordable g l) (c : Bool) : Affordable (gate c f g) (m + l) := by
  rcases id hf with constant | ⟨a, a1, am, A⟩
  · exact .gate_constant constant hg (by omega) c
  rcases hg with constant | ⟨b, b1, bl, B⟩
  · exact gate_comm c g f ▸ .gate_constant constant hf (by omega) c
  have pos {k : ℕ} (hk : 1 ≤ k) : 0 < allowance k := one_pos.trans_le (one_le_allowance hk)
  rcases le_total b a with h | h
  · exact .inr ⟨a + b, by omega, by omega, (A.gate (B.detach (pos b1)) c).mono (allowance_add b1 h)⟩
  · rw [gate_comm]
    exact .inr ⟨b + a, by omega, by omega, (B.gate (A.detach (pos a1)) c).mono (allowance_add a1 h)⟩

theorem affordable_formula : ∀ F : DeMorganFormula ι, F.IsMonotone → Affordable F.eval F.size
  | .const _, _ => .inl fun _ _ => rfl
  | .lit i b, h => by
    obtain rfl : b = true := h
    rw [show (DeMorganFormula.lit i true).eval = fun z => z i from funext fun z => by simp [DeMorganFormula.eval]]
    exact .inr ⟨1, le_rfl, le_rfl, (HasGadget.bit i).mono (one_le_pow₀ (one_le_allowance le_rfl))⟩
  | .and F G, h => by
    have := (affordable_formula F h.1).gate (affordable_formula G h.2) false
    rwa [gate_false] at this
  | .or F G, h => by
    have := (affordable_formula F h.1).gate (affordable_formula G h.2) true
    rwa [gate_true] at this

/-! ## A gadget gives a polynomial -/

/-- `φ` has its values in [0, 1] and is within 1/3 of `f`. -/
def Approximates (φ : (ι → Bool) → ℝ) (f : BoolFn ι) : Prop :=
  ∀ z, 0 ≤ φ z ∧ φ z ≤ 1 ∧ |φ z - (if f z then 1 else 0)| ≤ 1 / 3

/-- **Steps 5 and 7.** We close the network, and walk from the return edge for about √(6σ) steps. -/
theorem HasGadget.polynomial {σ : ℝ} (h : HasGadget 2 f σ) {d : ℕ} (hd : 3 * (2 * σ + 1) ≤ (d + 1) ^ 2) :
    ∃ φ, HasPolynomial d (19 ^ d) φ ∧ Approximates φ f := by
  obtain ⟨V, _, N, P, size, margin, hf, cost⟩ := h
  obtain ⟨θ, witness⟩ := hf.loop (size' := fun b => if b then 1 / 2 else 2 * σ) (by simp) (by simpa using cost)
  let U : Walk ι (V ⊕ Unit) :=
    { toReader := P.sum .one
      R := N.loop θ
      R_symm := Network.isSymm_load _ _
      R_R := Network.load_one_load_one _
      abs_le := margin.opNorm_loop_le θ
      start := Sum.elim 0 1
      start_unit := by simp [dotProduct, Fintype.sum_sum_type]
      proj_start z := by rw [Reader.sum_mulVec, mulVec_zero, Reader.one_mulVec] }
  refine ⟨_, U.hasPolynomial_value d, fun z => ⟨U.value_nonneg z _, U.value_le_one z _, ?_⟩⟩
  obtain ⟨u, uP, uS, uN⟩ := witness z
  have read (r : ℝ) : U.proj z *ᵥ Sum.elim u (fun _ => r) = Sum.elim (if f z then u else 0) fun _ => r := by
    rw [← uP]; exact (P.sum_mulVec .one z _ _).trans (by rw [Reader.one_mulVec])
  have length : Sum.elim u (fun _ : Unit => sign (f z)) ⬝ᵥ Sum.elim u (fun _ => sign (f z)) = u ⬝ᵥ u + 1 := by
    rw [sumElim_dotProduct_sumElim]; cases f z <;> simp [dotProduct]
  have nonneg := U.value_nonneg z (d + 1)
  generalize f z = b at *
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at uS read ⊢
  · have small := U.rejects z (uN.trans (neg_one_smul ℝ _)) ((read _).trans (by funext i; cases i <;> simp [U])) (d + 1)
    rw [sub_zero, abs_of_nonneg nonneg]
    refine small.trans ((div_le_iff₀ (by positivity)).2 ?_)
    push_cast; linarith
  · have large := U.accepts z (uN.trans (one_smul ℝ _)) (read _) (by simp [U, dotProduct, Fintype.sum_sum_type]) d.succ_pos
    rw [length] at large
    rw [abs_of_nonpos (sub_nonpos.2 (U.value_le_one z _))]
    linarith [mul_le_mul_of_nonneg_left uS nonneg]

/-! ## The theorem -/

theorem Affordable.polynomial (h : Affordable f m) :
    ∃ φ, HasPolynomial ⌊12.9 * √m⌋₊ (19 ^ ⌊12.9 * √m⌋₊) φ ∧ Approximates φ f := by
  rcases h with constant | ⟨l, hl, hlm, gadget⟩
  · obtain ⟨b, rfl⟩ := constant.exists_eq
    refine ⟨_, (HasPolynomial.const (if b then 1 else 0)).mono le_rfl (le_trans ?_ (one_le_pow₀ (by norm_num))),
      fun z => ?_⟩ <;> cases b <;> simp
  · refine gadget.polynomial (le_trans ?_ (pow_le_pow_left₀ (a := 12.9 * √l) (by positivity)
      (le_trans (by gcongr) (Nat.lt_floor_add_one _).le) 2))
    have : (1 : ℝ) ≤ √l := Real.one_le_sqrt.2 (by exact_mod_cast hl)
    unfold allowance
    linarith [sq_nonneg √l]

theorem nineteen_pow_le {d : ℕ} {r : ℝ} (h : d ≤ 12.9 * r) : (19 : ℝ) ^ d ≤ 2 ^ (55 * r) := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  calc ((19 : ℝ) ^ d) ^ 4 = (19 ^ 4) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (2 ^ 17) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    _ = 2 ^ ((17 * d : ℕ) : ℝ) := by rw [Real.rpow_natCast, pow_mul]
    _ ≤ 2 ^ (55 * r * (4 : ℕ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith [d.cast_nonneg (α := ℝ)])
    _ = _ := by rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]

end Majority.Approximation

open Majority.Approximation in
/-- **Theorem 3.2.** -/
theorem Majority.low_weight_approximation : LowWeightApproximation := by
  intro ι F monotone
  obtain ⟨φ, ⟨a, degree, weight, value⟩, close⟩ := (affordable_formula F monotone).polynomial
  have steps : (⌊12.9 * √F.size⌋₊ : ℝ) ≤ 12.9 * √F.size := Nat.floor_le (by positivity)
  refine ⟨a, ((Nat.cast_le.2 degree).trans steps).trans ?_, weight.trans (nineteen_pow_le steps), fun z => value z ▸ close z⟩
  rw [Real.sqrt_mul (by norm_num)]
  exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by norm_num)) (Real.sqrt_nonneg _)
