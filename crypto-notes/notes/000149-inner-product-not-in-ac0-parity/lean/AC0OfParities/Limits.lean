import AC0OfParities.Granularity
import Shared.Probability.Concentration.Binomial
import Shared.Probability.Concentration.Chebyshev

/-!
# Where the method stops (Section 5)

Two facts limit the argument. If the signs of all quadratic polynomials in `x` and in `y` have small denominators, then so does
the sign of inner product. And granularity `O(√m)` is enough to approximate inner product, so the threshold that the random walk
gives is the true one.
-/

noncomputable section

namespace AC0OfParities

open Finset

/-! ## Nonlinear preprocessing of both vectors -/

section
variable {Ω : Type} {A : Set (Ω → ZMod 2)}

/-- A product of signs is the sign of a sum. -/
def SumClosed.signs (hA : SumClosed A) : Submonoid (Ω → ℝ) where
  carrier := (fun a z => bitSign (a z)) '' A
  one_mem' := ⟨_, hA.const_mem 0, funext fun _ => bitSign_zero⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨_, hA.add_mem a ha b hb, funext fun _ => bitSign_add _ _⟩

/-- The ring that the signs generate. -/
def SumClosed.signRing (hA : SumClosed A) : Subring (Ω → ℝ) := .closure hA.signs

/-- Its members are just the integer combinations of the signs. -/
theorem SumClosed.mem_signRing (hA : SumClosed A) {F : Ω → ℝ} :
    F ∈ hA.signRing ↔ F ∈ AddSubgroup.closure ((fun a z => bitSign (a z)) '' A) := by
  rw [signRing, Subring.mem_closure_iff, Submonoid.closure_eq]
  rfl

/-- With the values 0 and 1, twice a member of `A` is one minus its sign. -/
theorem SumClosed.two_mul_mem_signRing (hA : SumClosed A) {a : Ω → ZMod 2} (ha : a ∈ A) :
    (fun z => 2 * ((a z).val : ℝ)) ∈ hA.signRing := by
  have sign : (fun z => bitSign (a z)) ∈ hA.signRing := Subring.subset_closure ⟨a, ha, rfl⟩
  convert sub_mem hA.signRing.one_mem sign using 1
  exact funext fun z => by simp [bitSign_eq_one_sub]

end

/-- Expand `∏ (1 - t i)` and regroup the factors of each term two at a time. The terms with an even number of factors lie in the
ring. The others do so after they are multiplied by 2 or by one more factor. -/
theorem two_mul_prod_mem {R ι : Type} [CommRing R] (Λ : Subring R) {t : ι → R} (twice : ∀ i, 2 * t i ∈ Λ)
    (pair : ∀ i j, t i * t j ∈ Λ) (S : Finset ι) : 2 * ∏ i ∈ S, (1 - t i) ∈ Λ := by
  suffices ∃ even odd, ∏ i ∈ S, (1 - t i) = even + odd ∧ even ∈ Λ ∧ ∀ c, (∀ i, c * t i ∈ Λ) → c * odd ∈ Λ by
    obtain ⟨even, odd, eq, he, ho⟩ := this
    rw [eq, mul_add, two_mul]
    exact add_mem (add_mem he he) (ho 2 twice)
  induction S using Finset.cons_induction with
  | empty => exact ⟨1, 0, by simp, one_mem _, by simp⟩
  | cons j S _ ih =>
    obtain ⟨even, odd, eq, he, ho⟩ := ih
    refine ⟨even - t j * odd, odd - t j * even, by rw [prod_cons, eq]; ring, sub_mem he (ho _ (pair j)), fun c hc => ?_⟩
    rw [mul_sub, ← mul_assoc]
    exact sub_mem (ho c hc) (mul_mem (hc j) he)

private theorem val_mul : ∀ a b : ZMod 2, (a * b).val = a.val * b.val := by decide

/-- The factors are `t i = 2 xᵢ yᵢ`, with `2 t i = (2 xᵢ)(2 yᵢ)` and `t i * t j = (2 xᵢ xⱼ)(2 yᵢ yⱼ)`. -/
theorem two_sided_barrier : TwoSidedBarrier := fun m => by
  have hA := sumClosed_splitPolynomials m 2 2
  have split {p q} (hp : p ∈ polynomials (Fin m) 2) (hq : q ∈ polynomials (Fin m) 2) {F : _ → ℝ}
      (eq : ∀ z : _ → ZMod 2, F z = 2 * (p (z ∘ Sum.inl)).val * (2 * (q (z ∘ Sum.inr)).val)) : F ∈ hA.signRing := by
    rw [funext eq]
    exact mul_mem (hA.two_mul_mem_signRing ⟨p, hp, _, HasDegreeLEIn.const 0, by simp⟩)
      (hA.two_mul_mem_signRing ⟨_, HasDegreeLEIn.const 0, q, hq, by simp⟩)
  have one (i : Fin m) := (hasDegreeLE_apply (R := ZMod 2) i).mono (Nat.le_succ 1)
  have two (i j : Fin m) := (hasDegreeLE_apply (R := ZMod 2) i).mul (hasDegreeLE_apply j)
  let t (i : Fin m) (z : Fin m ⊕ Fin m → ZMod 2) : ℝ := 2 * ((z (.inl i)).val * (z (.inr i)).val)
  have expand : (fun z => 2 * bitSign (IP m z)) = 2 * ∏ i, (1 - t i) := funext fun z => by
    rw [IP, bitSign_sum]
    simp [t, bitSign_eq_one_sub, val_mul]
  rw [← hA.mem_signRing, expand]
  exact two_mul_prod_mem hA.signRing (fun i => split (one i) (one i) fun z => by simp [t]; ring)
    (fun i j => split (two i j) (two i j) fun z => by simp [t, val_mul]; ring) univ

/-! ## Granularity `√m` is enough to approximate inner product -/

/-- Any integers at `d + 1` consecutive points are interpolated by a function whose `d`-th difference is constant. Such
functions stand for the paper's integer combinations of the `t.choose i`, `i ≤ d`. -/
theorem exists_interpolation (f : ℕ → ℤ) (a d : ℕ) :
    ∃ (g : ℕ → ℤ) (c : ℤ), (∀ t, (fwdDiff 1)^[d] g t = c) ∧ ∀ i ≤ d, g (a + i) = f (a + i) := by
  induction d generalizing f with
  | zero => exact ⟨fun _ => f a, _, fun _ => rfl, by simp⟩
  | succ d ih =>
    obtain ⟨g, c, degree, agree⟩ := ih (fwdDiff 1 f)
    have difference (b : ℤ) : fwdDiff 1 (fun t => b + ∑ i ∈ range t, g i) = g := funext fun t => by simp [fwdDiff, sum_range_succ]
    refine ⟨fun t => f a - ∑ i ∈ range a, g i + ∑ i ∈ range t, g i, c, by rwa [Function.iterate_succ_apply, difference],
      fun i le => ?_⟩
    induction i with
    | zero => simp
    | succ i hi =>
      simp only [← add_assoc, sum_range_succ] at hi ⊢
      rw [hi (by omega), agree i (by omega), fwdDiff, add_sub_cancel]

variable {m : ℕ}

/-- The inner product over the integers, of the coordinates in `S`. -/
def overlap (S : Finset (Fin m)) (z : Fin m ⊕ Fin m → ZMod 2) : ℕ := #{j ∈ S | z (.inl j) * z (.inr j) = 1}

theorem bitSign_IP (z : Fin m ⊕ Fin m → ZMod 2) : bitSign (IP m z) = (-1) ^ overlap univ z := by
  rw [IP, bitSign_sum, overlap, ← prod_const, prod_filter]
  exact prod_congr rfl fun _ _ => bitSign_zmod _

/-- A new coordinate adds `xⱼ yⱼ` times the difference of `g`. So each unit of degree costs two factors of 2. -/
theorem granular_comp_overlap {d : ℕ} {g : ℕ → ℤ} {c : ℤ} (hg : ∀ t, (fwdDiff 1)^[d] g t = c)
    (S : Finset (Fin m)) : Granular (2 * d) fun z => g (overlap S z) := by
  induction S using Finset.cons_induction generalizing d g with
  | empty => exact .const (g 0)
  | cons j S _ ih =>
    cases d with
    | zero => exact (Granular.const c).congr fun z => congrArg _ (hg _)
    | succ d =>
      have bit (v : Fin m ⊕ Fin m) := granular_parity (hasDegreeLE_apply v)
      refine ((ih hg).add (((ih (d := d) hg).mul (bit (.inl j))).mul (bit (.inr j)))).congr fun z => ?_
      simp only [overlap, card_filter, sum_cons]
      obtain hx | hx := bit_cases (z (.inl j)) <;> obtain hy | hy := bit_cases (z (.inr j)) <;> simp [hx, hy, fwdDiff, Nat.add_comm]

/-- The coordinates contribute independently. -/
theorem law_overlap : law (overlap (m := m) univ) = binomial m (1 / 4) := by
  let e : (Fin m → ZMod 2 × ZMod 2) ≃ (Fin m ⊕ Fin m → ZMod 2) :=
    (Equiv.arrowProdEquivProdArrow ..).trans (Equiv.sumArrowEquivProdArrow ..).symm
  have quarter : ((unif (ZMod 2 × ZMod 2)).pr fun p => p.1 * p.2 = 1) = 1 / 4 := by
    rw [pr_unif, show #{p : ZMod 2 × ZMod 2 | p.1 * p.2 = 1} = 1 by decide]
    norm_num
  have count := (unif (ZMod 2 × ZMod 2)).iid_map_count (univ : Finset (Fin m)) fun p => p.1 * p.2 = 1
  rw [quarter, card_univ, Fintype.card_fin, ← unif_fun] at count
  exact (law_equiv e _).symm.trans count

/-- By Chebyshev's inequality, a binomial variable lies in an interval of length `10 √m` with probability at least 0.99. -/
theorem exists_interval (m : ℕ) : ∃ a, 99 / 100 ≤ (binomial m (1 / 4)).pr fun t => ∃ i ≤ ⌊10 * √m⌋₊, t = a + i := by
  have h0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have h1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  obtain rfl | hm := m.eq_zero_or_pos
  · exact ⟨0, le_trans (by rw [mass_binomial h0 h1]; norm_num) (Law.mass_le_pr _ (a := 0) ⟨0, Nat.zero_le _, rfl⟩)⟩
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  have far : ((binomial m (1 / 4)).pr fun t : ℕ => 5 * √m ≤ |(t - m * (1 / 4) : ℝ)|) ≤ 1 / 100 := by
    rw [← ex_binomial_cast h0 h1]
    refine (Law.chebyshev _ _ (by positivity)).trans ?_
    rw [variance_binomial h0 h1, mul_pow, Real.sq_sqrt pos.le, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨⌈m * (1 / 4) - 5 * √m⌉₊, le_trans (by rw [Law.pr_not]; linarith)
    (Law.pr_mono _ (E := fun t : ℕ => ¬5 * √m ≤ |(t - m * (1 / 4) : ℝ)|) fun t near => ?_)⟩
  rw [not_le, abs_lt] at near
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.ceil_le.2 (by linarith) : ⌈m * (1 / 4) - 5 * √m⌉₊ ≤ t)
  push_cast at near
  exact ⟨i, Nat.le_floor (by linarith [Nat.le_ceil (m * (1 / 4) - 5 * √m)]), rfl⟩

/-- **Proposition 5.1.** Interpolate `(-1) ^ t` on the interval where the integer `t = ∑ xⱼ yⱼ` is concentrated. -/
theorem granularity_is_tight : GranularityIsTight := ⟨20, fun m => by
  obtain ⟨a, likely⟩ := exists_interval m
  obtain ⟨g, c, degree, agree⟩ := exists_interpolation (fun t => (-1) ^ t) a ⌊10 * √m⌋₊
  refine ⟨_, _, ?_, granular_comp_overlap degree univ, likely.trans ?_⟩
  · push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 10 * √m)]
  · rw [← law_overlap, pr_law]
    exact Law.pr_mono _ fun z ⟨i, le, eq⟩ => by simp [bitSign_IP, eq, agree i le]⟩

/-! ## Agreement in sign is not enough -/

/-- A `0`-granular function can have the sign of inner product everywhere. -/
theorem granular_zero_scaled (m : ℕ) : Granular 0 fun z => 2 ^ m * bitSign (IP m z) := fun a => by
  simpa only [Cube.coeffAt_const_mul, pow_zero, one_mul] using (granular_sign_IP_iff m m).2 le_rfl a

end AC0OfParities
