import Mathlib
import Shared.Complexity.PolyTime.Binary.ZMod

/-! The determinant in polynomial time, without division.

The rows of `A` are switched on one at a time, and the coefficients of `det (1 - X A)` are kept up to date. A diagonal
entry of the adjugate of `1 - X A` is the same determinant with that row switched off, and this gives a recurrence for the
coefficients of the adjugate. Over the integers the computation is done modulo a large number. -/

noncomputable section

namespace Complexity

universe u v

open Matrix Polynomial

section Algorithm
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The matrix `1 - X B`. -/
private def pencil (B : Matrix ι ι R) : Matrix ι ι R[X] := Matrix.of fun i j => (if i = j then 1 else 0) - X * C (B i j)

/-- The coefficients of `X B adj(1 - X B)`, given those of the entry `(k, k)` of the adjugate. -/
private def adjugateTail (B : Matrix ι ι R) (k : ι) (p : List R) : ℕ → Matrix ι ι R
  | 0 => 0
  | m + 1 => B * (adjugateTail B k p m + Matrix.diagonal fun _ => p.getD m 0 + -adjugateTail B k p m k k)

private theorem coeff_det_pencil (B : Matrix ι ι R) (k : ι) (p : List R) (m : ℕ)
    (hp : ∀ t ≤ m, p.getD t 0 = ((pencil B).adjugate k k).coeff t) :
    (pencil B).det.coeff m = p.getD m 0 + -adjugateTail B k p m k k := by
  let D (i j) : R[X] := X * ∑ l, C (B i l) * (pencil B).adjugate l j
  have adj (i j) : (pencil B).adjugate i j = D i j + if i = j then (pencil B).det else 0 := by
    have := congrFun (congrFun (mul_adjugate (pencil B)) i) j
    have entry (l) : pencil B i l = (if i = l then 1 else 0) - X * C (B i l) := rfl
    simp only [Matrix.mul_apply, entry, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at this
    simpa [D, Matrix.one_apply, sub_eq_iff_eq_add'] using this
  have det (t) (ht : t ≤ m) : (pencil B).det.coeff t = p.getD t 0 + -(D k k).coeff t := by
    rw [hp t ht, adj, ite_eq_left rfl, coeff_add]
    ring
  have tail (t) (ht : t ≤ m) (i j) : (D i j).coeff t = adjugateTail B k p t i j := by
    induction t generalizing i j with
    | zero => simp [D, adjugateTail]
    | succ t ih =>
      have le := Nat.le_of_succ_le ht
      rw [adjugateTail, Matrix.mul_apply, ← ih le, ← det t le]
      conv_lhs => simp only [D, coeff_X_mul, finsetSum_coeff, coeff_C_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [adj, coeff_add, ih le, Matrix.add_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
  rw [det m le_rfl, tail m le_rfl]

/-- `A` with the rows outside `s` set to zero. -/
private def onRows (A : Matrix ι ι R) (s : List ι) : Matrix ι ι R := Matrix.of fun i j => if i ∈ s then A i j else 0

private theorem adjugate_onRows (A : Matrix ι ι R) {k : ι} {s : List ι} (h : k ∉ s) :
    (pencil (onRows A (k :: s))).adjugate k k = (pencil (onRows A s)).det := by
  rw [adjugate_apply]
  refine congrArg _ (Matrix.ext fun i j => ?_)
  by_cases hi : i = k
  · simp [pencil, onRows, hi, h, Pi.single_apply, eq_comm]
  · simp [pencil, onRows, hi]

private theorem coeff_det_pencil_card (A : Matrix ι ι R) : (pencil (-A)).det.coeff (Fintype.card ι) = A.det := by
  refine .trans (congrArg (fun B : Matrix ι ι R[X] => B.det.coeff _) (Matrix.ext fun i j => ?_)) (coeff_det_X_add_C_card A 1)
  by_cases h : i = j <;> simp [pencil, h, add_comm]

end Algorithm

variable {α : Type u} {e : α → Tree} {ι R : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]

section Ring
variable [∀ a, Coded (R a)] [∀ a, CommRing (R a)] {A : ∀ a, Matrix (ι a) (ι a) (R a)}

private theorem ptime_adjugateTail {k : ∀ a, ι a} {p : ∀ a, List (R a)} {m : α → ℕ} (add : PAdd e R) (mul : PMul e R)
    (neg : PNeg e R) (hA : PTime e A) (hk : PTime e k) (hp : PTime e p) (hm : PTime e m) :
    PTime e fun a => adjugateTail (A a) (k a) (p a) (m a) :=
  have hι := hA.rows.listed
  .recurrence (σ := fun a => adjugateTail (A a) (k a) (p a))
    (f := fun a m D => A a * (D + Matrix.diagonal fun _ => (p a).getD m 0 + -D (k a) (k a))) (.matrix hι hι add.bounded)
    (fun _ _ _ => rfl) hm (PAdd.matrix hι hι add).zero (by polytime [PTime.neg'])

/-- The determinant over any commutative ring whose elements have short codes. -/
@[ptime] protected theorem PTime.det (add : PAdd e R) (mul : PMul e R) (neg : PNeg e R) (hA : PTime e A) :
    PTime e fun a => (A a).det := by
  have hι := hA.rows.listed
  have hB : PTime e fun a => -A a := .neg' (.matrix hι hι neg) hA
  have hn := PTime.fintypeCard hι
  let σ (a) (s : List (ι a)) := (List.range (Fintype.card (ι a) + 1)).map (pencil (onRows (-A a) s)).det.coeff
  have read (a s t) (ht : t ≤ Fintype.card (ι a)) : (σ a s).getD t 0 = (pencil (onRows (-A a) s)).det.coeff t := by
    simp [σ, Nat.lt_succ_of_le ht]
  have all : PTime e fun a => σ a (Complexity.allOf (ι a)) := by
    refine .listRecursion (fun a k s p => if k ∈ s then p else (List.range (Fintype.card (ι a) + 1)).map fun m =>
      p.getD m 0 + -adjugateTail (onRows (-A a) (k :: s)) k p m k k) (fun a k s => ?_)
      (.length_le hn.succ.pbound add.bounded) (fun _ _ _ => by simp [σ]) hι ?_ (by polytime [ptime_adjugateTail, PTime.neg'])
    · split_ifs with h
      · have : onRows (-A a) (k :: s) = onRows (-A a) s :=
          Matrix.ext fun i j => if_congr (List.mem_cons.trans (or_iff_right_of_imp fun eq => eq ▸ h)) rfl rfl
        simp only [σ, this]
      · exact List.map_congr_left fun m hm => coeff_det_pencil _ _ _ _ fun t ht => by
          rw [adjugate_onRows _ h, read a s t (ht.trans (Nat.le_of_lt_succ (List.mem_range.1 hm)))]
    · refine PTime.congr (f := fun a => (List.range (Fintype.card (ι a) + 1)).map fun m => if m = 0 then (1 : R a) else 0)
        (by polytime) fun a => List.map_congr_left fun m _ => ?_
      rw [show pencil (onRows (-A a) []) = 1 from Matrix.ext fun i j => by simp [pencil, onRows, Matrix.one_apply], det_one,
        coeff_one]
  refine (all.getD hn add.zero).congr fun a => ?_
  rw [read _ _ _ le_rfl, ← coeff_det_pencil_card,
    show onRows (-A a) (Complexity.allOf (ι a)) = -A a from Matrix.ext fun i j => ite_eq_left (mem_allOf i)]
end Ring

/-- The determinant of a matrix of integers in binary. -/
@[ptime] theorem BTime.detInt {A : ∀ a, Matrix (ι a) (ι a) ℤ} (hι : Listed e ι)
    (hA : BTime (ext (ext e ι) fun p => ι p.1) fun p => A p.1.1 p.1.2 p.2) : BTime e fun a => (A a).det := by
  obtain ⟨b, hb, le⟩ : ∃ b : α → ℕ, BTime e b ∧ ∀ a, |(A a).det| ≤ b a := by
    have total : BTime e fun a => ∑ i, ∑ j, (A a i j).natAbs :=
      .sumNat (.univ hι) (.sumNat (.univ (hι.pull _ ptree_ext)) hA.natAbs)
    refine ⟨_, (BTime.factorial (.fintypeCard hι)).mulNat (total.powNat (.fintypeCard hι)), fun a => ?_⟩
    have entry (i j) : |A a i j| ≤ (∑ i, ∑ j, (A a i j).natAbs : ℕ) := by
      rw [← Int.natCast_natAbs, Nat.cast_le]
      exact (Finset.single_le_sum (f := fun j => (A a i j).natAbs) (by simp) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, (A a i j).natAbs) (by simp) (Finset.mem_univ i))
    generalize ∑ i, ∑ j, (A a i j).natAbs = T at entry
    simpa using det_le (abv := AbsoluteValue.abs) entry
  let _ (a) := Binary.code (ZMod (2 * b a + 1))
  have hq : BTime e fun a => 2 * b a + 1 := ((BTime.const 2).mulNat hb).addNat (.const 1)
  have det : BTime e fun a => ((A a).map (Int.cast : ℤ → ZMod (2 * b a + 1))).det :=
    PTime.det (.binaryCode hq) (.binaryCode hq) (.binaryCode hq) <| PTime.matrixOf (f := fun a i j => (A a i j : ZMod (2 * b a + 1)))
      (.lam hι (.lam (hι.pull _ ptree_ext) (BTime.intCastZMod hq.weaken.weaken hA)))
  refine .of_sub (hq.addZMod det (hq.natCastZMod hb)).zmodVal hb fun a => ?_
  have cast : ((A a).map (Int.cast : ℤ → ZMod (2 * b a + 1))).det + b a = (((A a).det + b a : ℤ) : ZMod (2 * b a + 1)) := by
    rw [Int.cast_add, Int.cast_natCast]
    exact congrArg (· + _) ((Int.castRingHom (ZMod (2 * b a + 1))).map_det (A a)).symm
  have := abs_le.1 (le a)
  rw [cast, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega), add_sub_cancel_right]

/-- The determinant of a matrix of rational numbers in binary. Each row is brought to a common denominator. -/
@[ptime] theorem BTime.detRat {A : ∀ a, Matrix (ι a) (ι a) ℚ} (hι : Listed e ι)
    (hA : BTime (ext (ext e ι) fun p => ι p.1) fun p => A p.1.1 p.1.2 p.2) : BTime e fun a => (A a).det := by
  have hd : BTime (ext e ι) fun p => ∏ j, (A p.1 p.2 j).den := .prodNat (.univ (hι.pull _ ptree_ext)) hA.ratDen
  refine .of_div (.detInt (A := fun a => Matrix.of fun i j => (((∏ j, (A a i j).den : ℕ) : ℚ) * A a i j).num) hι
    (hd.weaken.natCastRat.mulRat hA).ratNum) (.prodNat (f := fun a i => ∏ j, (A a i j).den) (.univ hι) hd) fun a => ?_
  rw [eq_div_iff (by simp [Finset.prod_eq_zero_iff]), mul_comm, Nat.cast_prod, ← det_mul_column]
  refine Eq.trans (congrArg _ (Matrix.ext fun i j => ?_)) ((Int.castRingHom ℚ).map_det _).symm
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => (A a i j).den) (Finset.mem_univ j)
  have : ((∏ j, (A a i j).den : ℕ) : ℚ) * A a i j = ((A a i j).num * c : ℤ) := by
    rw [hc]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  change _ * A a i j = (((_ * A a i j : ℚ).num : ℤ) : ℚ)
  rw [this, Rat.num_intCast]

end Complexity
