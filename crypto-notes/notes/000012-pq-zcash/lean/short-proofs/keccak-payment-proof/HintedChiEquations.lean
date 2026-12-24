import Mathlib
import Words.Chi
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open Finset Polynomial
namespace KeccakPayment

/-! ## The hinted chi equations -/
section HintedChi
variable {R : Type} [CommRing R]
/-- Keccak chi on one row. -/
def chi (a : Fin 5 → R) : Fin 5 → R := fun i => a i + (a (i+1) + 1) * a (i+2)
/-- On bits it is the step of FIPS 202. -/
theorem chi_standard (A : Standards.Fips202.StateArray 1600) (y z) :
    chi (Words.row A y z) = Words.row (Standards.Fips202.χ A) y z := funext fun x => (Words.row_chi A y z x).symm
/-- The equations E0..E6. -/
def E (a b : Fin 5 → R) (h g : R) : Fin 7 → R :=
  ![a 0 + b 0 + b 2 + b 4 + g + b 1 * (b 2 + b 3) + b 4 * (b 1 + b 3 + g),
    a 1 + b 0 + b 1 + b 3 + h + b 4 * (b 0 + h) + b 3 * (b 1 + g),
    a 1 + a 2 + b 0 + b 2 + b 3 + b 4 + h + b 0 * (b 4 + b 1 + g) + b 3 * (b 1 + b 4),
    a 3 + b 0 + b 2 + b 3 + g + b 0 * b 4 + b 1 * (b 2 + g),
    a 4 + b 1 + b 3 + b 4 + h + b 0 * (b 1 + b 3 + h),
    h + b 0 * b 2 + b 3 * b 2,
    g + b 1 * b 3 + b 4 * b 2]
def hintH (b : Fin 5 → R) : R := b 2 * (b 0 + b 3)
def hintG (b : Fin 5 → R) : R := b 1 * b 3 + b 2 * b 4

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem chi_hint_bits : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 h g : ZMod 2,
    (a0 + b0 + b2 + b4 + g + b1 * (b2 + b3) + b4 * (b1 + b3 + g) = 0 ∧
     a1 + b0 + b1 + b3 + h + b4 * (b0 + h) + b3 * (b1 + g) = 0 ∧
     a1 + a2 + b0 + b2 + b3 + b4 + h + b0 * (b4 + b1 + g) + b3 * (b1 + b4) = 0 ∧
     a3 + b0 + b2 + b3 + g + b0 * b4 + b1 * (b2 + g) = 0 ∧
     a4 + b1 + b3 + b4 + h + b0 * (b1 + b3 + h) = 0 ∧
     h + b0 * b2 + b3 * b2 = 0 ∧ g + b1 * b3 + b4 * b2 = 0) ↔
    ((b0 = a0 + (a1 + 1) * a2 ∧ b1 = a1 + (a2 + 1) * a3 ∧ b2 = a2 + (a3 + 1) * a4 ∧
      b3 = a3 + (a4 + 1) * a0 ∧ b4 = a4 + (a0 + 1) * a1) ∧
      h = b2 * (b0 + b3) ∧ g = b1 * b3 + b2 * b4) := by
  decide +kernel

/-- The seven equations characterise chi and the hints. -/
theorem chi_hint_equations (a b : Fin 5 → ZMod 2) (h g : ZMod 2) :
    E a b h g = 0 ↔ b = chi a ∧ h = hintH b ∧ g = hintG b := by
  have := chi_hint_bits (a 0) (a 1) (a 2) (a 3) (a 4) (b 0) (b 1) (b 2) (b 3) (b 4) h g
  simp only [funext_iff, Fin.forall_fin_succ, E, chi, hintH, hintG]
  simpa using this

/-- The batched equation is linear in a with constant coefficients, and its products are
covered by b0,b1,b3,b4. Any commutative ring. -/
theorem hint_equations_cover (a b : Fin 5 → R) (h g : R) (k : Fin 7 → R) :
    ∑ e, k e * E a b h g e =
      (k 0 * a 0 + (k 1 + k 2) * a 1 + k 2 * a 2 + k 3 * a 3 + k 4 * a 4)
      + (k 0 * (b 0 + b 2 + b 4 + g) + k 1 * (b 0 + b 1 + b 3 + h) + k 2 * (b 0 + b 2 + b 3 + b 4 + h)
         + k 3 * (b 0 + b 2 + b 3 + g) + k 4 * (b 1 + b 3 + b 4 + h) + k 5 * h + k 6 * g)
      + (b 0 * (k 2 * (b 4 + b 1 + g) + k 3 * b 4 + k 4 * (b 1 + b 3 + h) + k 5 * b 2)
         + b 1 * (k 0 * (b 2 + b 3) + k 3 * (b 2 + g) + k 6 * b 3)
         + b 3 * (k 1 * (b 1 + g) + k 2 * (b 1 + b 4) + k 5 * b 2)
         + b 4 * (k 0 * (b 1 + b 3 + g) + k 1 * (b 0 + h) + k 6 * b 2)) := by
  simp [Fin.sum_univ_succ, E]; ring

/-- chi cover: three pairs and the linear part U_x+U_(x-2) (x-2=x+3 mod 5). -/
theorem chi_cover (A U : Fin 5 → R) :
    ∑ x, U x * chi A x = ∑ x, (U x + U (x + 3)) * A x
      + (A 1 * (U 0 * A 2 + U 4 * A 0) + A 3 * (U 1 * A 2 + U 2 * A 4) + A 0 * (U 3 * A 4)) := by
  simp [Fin.sum_univ_five, chi]
  ring

/-- Row-wise chi on a state with any set of rows. -/
def chiS {ρ : Type} (s : ρ × Fin 5 → R) : ρ × Fin 5 → R := fun p => chi (fun i => s (p.1, i)) p.2

theorem two_rounds {ρ : Type} [Fintype ρ] (L : Matrix (ρ × Fin 5) (ρ × Fin 5) (ZMod 2))
    (s rc0 rc1 s' : ρ × Fin 5 → ZMod 2) :
    s' = chiS (L.mulVec (chiS (L.mulVec s) + rc0)) + rc1 ↔
    ∃ h g : ρ → ZMod 2, ∀ y, E (fun i => L.mulVec (chiS (L.mulVec s) + rc0) (y, i))
      (fun i => (s' - rc1) (y, i)) (h y) (g y) = 0 := by
  simp only [chi_hint_equations]
  constructor
  · rintro rfl
    exact ⟨_, _, fun y => ⟨by funext i; simp [chiS], rfl, rfl⟩⟩
  · rintro ⟨h, g, H⟩
    rw [← sub_eq_iff_eq_add]
    funext p
    exact congrFun (H p.1).1 p.2

open MvPolynomial in
theorem deg_add {σ : Type} {p q : MvPolynomial σ R} {d : ℕ} (hp : p.totalDegree ≤ d)
    (hq : q.totalDegree ≤ d) : (p + q).totalDegree ≤ d := (totalDegree_add _ _).trans (max_le hp hq)
open MvPolynomial in
theorem deg_mul {σ : Type} {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ 1)
    (hq : q.totalDegree ≤ 1) : (p * q).totalDegree ≤ 2 := (totalDegree_mul _ _).trans (by omega)

theorem E_deg {σ : Type} (a b : Fin 5 → MvPolynomial σ R) (h g : MvPolynomial σ R)
    (ha : ∀ i, (a i).totalDegree ≤ 2) (hb : ∀ i, (b i).totalDegree ≤ 1)
    (hh : h.totalDegree ≤ 1) (hg : g.totalDegree ≤ 1) (e : Fin 7) :
    (E a b h g e).totalDegree ≤ 2 := by
  have hb2 : ∀ i, (b i).totalDegree ≤ 2 := fun i => (hb i).trans (by omega)
  have hh2 : h.totalDegree ≤ 2 := by omega
  have hg2 : g.totalDegree ≤ 2 := by omega
  fin_cases e <;> simp only [E] <;> simp <;>
    (repeat' with_reducible (first | apply deg_add | apply deg_mul | exact ha _ | exact hb _ | exact hb2 _ | assumption))

theorem lin_deg {σ ι : Type} [Fintype ι] (L : Matrix ι ι R) (v : ι → MvPolynomial σ R) (d : ℕ)
    (hv : ∀ i, (v i).totalDegree ≤ d) (i : ι) :
    ((L.map MvPolynomial.C).mulVec v i).totalDegree ≤ d := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simpa using hv j

/-- With the committed bits (s, s', h, g) as variables (any degree <=1 forms), each of the seven
equations of a two-round segment has total degree <=2. -/
theorem two_rounds_deg {σ ρ : Type} [Fintype ρ] (L : Matrix (ρ × Fin 5) (ρ × Fin 5) R)
    (s s' : ρ × Fin 5 → MvPolynomial σ R) (rc0 rc1 : ρ × Fin 5 → R) (h g : ρ → MvPolynomial σ R)
    (hs : ∀ p, (s p).totalDegree ≤ 1) (hs' : ∀ p, (s' p).totalDegree ≤ 1)
    (hh : ∀ y, (h y).totalDegree ≤ 1) (hg : ∀ y, (g y).totalDegree ≤ 1) (y : ρ) (e : Fin 7) :
    (E (fun i => (L.map MvPolynomial.C).mulVec
          (chiS ((L.map MvPolynomial.C).mulVec s) + fun p => MvPolynomial.C (rc0 p)) (y, i))
      (fun i => s' (y, i) + MvPolynomial.C (-rc1 (y, i))) (h y) (g y) e).totalDegree ≤ 2 := by
  refine E_deg _ _ _ _ (fun i => lin_deg L _ 2 (fun p => ?_) _) (fun i => deg_add (hs' _) ?_) (hh y) (hg y) e
  · have := lin_deg L s 1 hs
    refine deg_add (deg_add ((this _).trans (by omega)) (deg_mul (deg_add (this _) (by simp)) (this _))) (by simp)
  · rw [MvPolynomial.totalDegree_C]; omega
end HintedChi

/-! ## One hint is not enough -/
section OneHint
def bitsOf (n : Fin 32) : Fin 5 → ZMod 2 := fun i => if n.val.testBit i.val then 1 else 0
def chiInv (b : Fin 5 → ZMod 2) : Fin 5 → ZMod 2 :=
  fun i => b i + (b (i+1) + 1) * (b (i+2) + (b (i+3) + 1) * b (i+4))
theorem chi_chiInv : ∀ n : Fin 32, ∀ i, chi (chiInv (bitsOf n)) i = bitsOf n i := by decide +kernel
/-- 1, b0..b4. -/
def xx (b : Fin 5 → ZMod 2) (m : Option (Fin 5)) : ZMod 2 := match m with | none => 1 | some i => b i
def aff (l : Option (Fin 5) → ZMod 2) (b : Fin 5 → ZMod 2) : ZMod 2 := ∑ m, l m * xx b m
def quad (Q : Option (Fin 5) → Option (Fin 5) → ZMod 2) (b : Fin 5 → ZMod 2) : ZMod 2 :=
  ∑ m, ∑ m', Q m m' * (xx b m * xx b m')
/-- Sum over the subcube b_k=0: kills degree <=3. -/
def DD (k : Fin 5) (F : Fin 32 → ZMod 2) : ZMod 2 := ∑ n, (1 + bitsOf n k) * F n
theorem DD_mono : ∀ k m m' p, DD k (fun n => xx (bitsOf n) m * xx (bitsOf n) m' * xx (bitsOf n) p) = 0 := by
  decide +kernel
theorem DD_a : ∀ k i p, DD k (fun n => chiInv (bitsOf n) i * xx (bitsOf n) p) =
    if (k = i ∧ p = some (i+2)) ∨ (k = i+2 ∧ p = some i) then 1 else 0 := by
  decide +kernel
theorem DD_add (k : Fin 5) (F G : Fin 32 → ZMod 2) : DD k (fun n => F n + G n) = DD k F + DD k G := by
  simp only [DD, mul_add, sum_add_distrib]
theorem DD_sum {ι : Type} [Fintype ι] (k : Fin 5) (c : ι → ZMod 2) (F : ι → Fin 32 → ZMod 2) :
    DD k (fun n => ∑ i, c i * F i n) = ∑ i, c i * DD k (F i) := by
  simp only [DD, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem DD_aff (k : Fin 5) (F : Fin 32 → ZMod 2) (l : Option (Fin 5) → ZMod 2) :
    DD k (fun n => F n * aff l (bitsOf n)) = ∑ p, l p * DD k (fun n => F n * xx (bitsOf n) p) := by
  rw [← DD_sum]; congr 1; funext n; simp only [aff, mul_sum]
  exact sum_congr rfl fun _ _ => by ring
theorem DD_quad (k : Fin 5) (Q) (l : Option (Fin 5) → ZMod 2) :
    DD k (fun n => quad Q (bitsOf n) * aff l (bitsOf n)) = 0 := by
  rw [DD_aff]
  refine sum_eq_zero fun p _ => ?_
  have : (fun n => quad Q (bitsOf n) * xx (bitsOf n) p) = fun n => ∑ mm : Option (Fin 5) × Option (Fin 5),
      Q mm.1 mm.2 * (xx (bitsOf n) mm.1 * xx (bitsOf n) mm.2 * xx (bitsOf n) p) := by
    funext n; simp only [quad, Fintype.sum_prod_type, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [this, DD_sum]; simp [DD_mono]
theorem DD_al (k i : Fin 5) (l : Option (Fin 5) → ZMod 2) :
    DD k (fun n => chiInv (bitsOf n) i * aff l (bitsOf n)) =
      (if k = i then l (some (i+2)) else 0) + (if k = i+2 then l (some i) else 0) := by
  rw [DD_aff]; simp only [DD_a]
  fin_cases k <;> fin_cases i <;> simp [Fintype.sum_option, Fin.sum_univ_five]

/-- No hint bit h (any function of the row) gives a_i = q_i(b) + h·l_i(b), with b = chi(a), for all four i ≠ o. -/
theorem one_hint (h : (Fin 5 → ZMod 2) → ZMod 2) (Q : Fin 5 → Option (Fin 5) → Option (Fin 5) → ZMod 2)
    (l : Fin 5 → Option (Fin 5) → ZMod 2) (o : Fin 5) :
    ¬ ∀ a i, i ≠ o → a i = quad (Q i) (chi a) + h a * aff (l i) (chi a) := by
  intro H
  have z2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have sq : ∀ x : ZMod 2, x * x = x := by decide
  have H' : ∀ n i, i ≠ o → chiInv (bitsOf n) i =
      quad (Q i) (bitsOf n) + h (chiInv (bitsOf n)) * aff (l i) (bitsOf n) := by
    intro n i hi; have := H (chiInv (bitsOf n)) i hi
    rwa [show chi (chiInv (bitsOf n)) = bitsOf n from funext (chi_chiInv n)] at this
  -- T i t k := DD k (h . l_i . t) for an affine t
  have T : ∀ i, i ≠ o → ∀ t k, DD k (fun n => h (chiInv (bitsOf n)) * aff (l i) (bitsOf n) * aff t (bitsOf n))
      = (if k = i then t (some (i+2)) else 0) + (if k = i+2 then t (some i) else 0) := by
    intro i hi t k
    rw [← DD_al, ← zero_add (DD k _), ← DD_quad k (Q i) t, ← DD_add]
    congr 1; funext n; rw [H' n i hi]; ring
  have one : ∀ b, aff (fun m => if m = none then 1 else 0) b = 1 := by intro b; simp [aff, xx]
  have P : ∀ i j, i ≠ o → j ≠ o → ∀ k,
      (if k = i then l j (some (i+2)) else 0) + (if k = i+2 then l j (some i) else 0) =
      (if k = j then l i (some (j+2)) else 0) + (if k = j+2 then l i (some j) else 0) := by
    intro i j hi hj k
    rw [← T i hi, ← T j hj]; congr 1; funext n; ring
  have S : ∀ i, i ≠ o → ∀ k,
      (if k = i then l i (some (i+2)) else 0) + (if k = i+2 then l i (some i) else 0) = 0 := by
    intro i hi k
    have := T i hi (fun m => if m = none then 1 else 0) k
    rw [← T i hi]; simp only [one] at this
    simp only [mul_assoc, sq]; simpa using this
  -- the two ends i=o+2, j=o+3 of the remaining path have constant l
  have const : ∀ i, (i = o + 2 ∨ i = o + 3) → ∀ m, l i (some m) = 0 := by
    intro i hi m
    have hio : i ≠ o := by rcases hi with rfl | rfl <;> (clear * -; revert o; decide)
    have h1 : i + 1 ≠ o := by rcases hi with rfl | rfl <;> (clear * -; revert o; decide)
    have h4 : i + 4 ≠ o := by rcases hi with rfl | rfl <;> (clear * -; revert o; decide)
    have a1 := S i hio i; have a2 := S i hio (i+2)
    have a3 := P (i+1) i h1 hio (i+1); have a4 := P (i+1) i h1 hio (i+3)
    have a5 := P (i+4) i h4 hio (i+1)
    clear * - a1 a2 a3 a4 a5
    fin_cases i <;> fin_cases m <;> simp_all
  have caff : ∀ i, (i = o + 2 ∨ i = o + 3) → ∀ b, aff (l i) b = l i none := by
    intro i hi b; simp [aff, Fintype.sum_option, xx, const i hi]
  have t1 := T (o+2) (by clear * -; revert o; decide) (fun _ => 1) (o+2)
  have t2 := T (o+3) (by clear * -; revert o; decide) (fun _ => 1) (o+2)
  have t3 := T (o+3) (by clear * -; revert o; decide) (fun _ => 1) (o+3)
  simp only [caff _ (Or.inl rfl), caff _ (Or.inr rfl)] at t1 t2 t3
  have e1 : ¬ (o + 2 = o + 2 + 2) := by clear * -; revert o; decide
  have e2 : ¬ (o + 2 = o + 3) := by clear * -; revert o; decide
  have e3 : ¬ (o + 2 = o + 3 + 2) := by clear * -; revert o; decide
  have e4 : ¬ (o + 3 = o + 3 + 2) := by clear * -; revert o; decide
  simp only [e1, e2, e3, e4, if_true, if_false, add_zero] at t1 t2 t3
  have c : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases c (l (o+2) none) with c2 | c2
  · simp [c2, DD] at t1
  rcases c (l (o+3) none) with c3 | c3
  · simp [c3, DD] at t3
  rw [c2] at t1; rw [c3, t1] at t2; exact one_ne_zero t2
end OneHint

/-- Equations linear in a with constant coefficients M that determine a (N M = 1), one hint: impossible. -/
theorem one_hint_comb {e : Type} [Fintype e] (M : e → Fin 5 → ZMod 2) (N : Fin 5 → e → ZMod 2)
    (hN : ∀ (a : Fin 5 → ZMod 2) i, ∑ j, N i j * (M j ⬝ᵥ a) = a i)
    (h : (Fin 5 → ZMod 2) → ZMod 2) (Q : e → Option (Fin 5) → Option (Fin 5) → ZMod 2) (l : e → Option (Fin 5) → ZMod 2) :
    ¬ ∀ a j, M j ⬝ᵥ a = quad (Q j) (chi a) + h a * aff (l j) (chi a) := by
  intro H
  refine one_hint h (fun i m m' => ∑ j, N i j * Q j m m') (fun i m => ∑ j, N i j * l j m) 0 fun a i _ => ?_
  rw [← hN a i]
  simp only [H, mul_add, sum_add_distrib]
  congr 1
  · simp only [quad, mul_sum, sum_mul]
    rw [sum_comm]; refine sum_congr rfl fun m _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun m' _ => sum_congr rfl fun j _ => by ring
  · simp only [aff, mul_sum, sum_mul]
    rw [sum_comm]; exact sum_congr rfl fun m _ => sum_congr rfl fun j _ => by ring

/-! ## Masking the row opening: diagonal cells -/
section RowMasking
variable {K : Type} [Field K]

/-- Weight rows B0 (anything), plus cd on the cell (i, e i). -/
def addDiag {n m : Type} [DecidableEq m] (B0 : n → m → K) (e : n → m) (cd : K) : n → m → K :=
  fun i k => B0 i k + if k = e i then cd else 0

theorem mask_surj {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (B : n → m → K) (e : n → m) (hdet : (Matrix.of fun i j => B i (e j)).det ≠ 0) (t : n → K) :
    ∃ M : m → K, ∀ j, M ⬝ᵥ B j = t j := by
  set N : Matrix n n K := Matrix.of fun i j => B i (e j)
  refine ⟨∑ i, Pi.single (e i) ((N⁻¹.mulVec t) i), fun j => ?_⟩
  have h : N.mulVec (N⁻¹.mulVec t) = t := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
  rw [← congrFun h j, sum_dotProduct]
  simp only [single_dotProduct]
  simp [Matrix.mulVec, dotProduct, N, mul_comm]

open Classical in
/-- Independence: for every B0, at most n values of cd leave some target <M,B_j>=t_j unreachable. -/
theorem mask_rank_free {n m : Type} [Fintype n] [Fintype m] [Fintype K]
    (B0 : n → m → K) (e : n → m) (he : Function.Injective e) :
    (univ.filter fun cd : K => ¬ ∀ t : n → K, ∃ M : m → K, ∀ j, M ⬝ᵥ addDiag B0 e cd j = t j).card
      ≤ Fintype.card n := by
  set N : Matrix n n K := Matrix.of fun i j => - B0 i (e j)
  have hm := N.charpoly_monic
  calc _ ≤ N.charpoly.roots.toFinset.card := by
        apply card_le_card
        intro cd hcd
        simp only [mem_filter, mem_univ, true_and] at hcd
        rw [Multiset.mem_toFinset, mem_roots hm.ne_zero, IsRoot, Matrix.eval_charpoly]
        by_contra hne
        apply hcd
        apply mask_surj _ e
        convert hne using 2
        ext i j
        by_cases hij : i = j
        · subst hij; simp [addDiag, N, add_comm]
        · have : e j ≠ e i := fun h => hij (he h).symm
          simp [addDiag, N, hij, this, Matrix.diagonal_apply_ne _ hij]
    _ ≤ _ := (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw [Matrix.charpoly_natDegree_eq_dim]))
end RowMasking

/-! ## Two-round masking (rows i=8j+p; radix 4 then 8) -/
section TwoRoundMasking
variable {K : Type} [Field K] {m : Type} [Fintype m]
/-- Coefficient d of a Laurent round with Gram values G i j = <A_i,B_j>. -/
def lau {R : ℕ} (G : Fin R → Fin R → K) (d : ℕ) : K :=
  ∑ i : Fin R, ∑ j : Fin R, if i.val + (R-1) = d + j.val then G i j else 0
theorem lau_mid {R : ℕ} (G : Fin R → Fin R → K) : lau G (R-1) = ∑ i, G i i := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [if_pos (by omega)]
  · intro b _ hb; rw [if_neg]; intro h; apply hb; ext; omega
  · simp
theorem lau_eval {R : ℕ} (G : Fin R → Fin R → K) (r : K) :
    ∑ d ∈ range (2*R-1), lau G d * r^d = ∑ i : Fin R, ∑ j : Fin R, r^i.val * r^(R-1-j.val) * G i j := by
  simp only [lau, sum_mul]
  rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
  have := i.2; have := j.2
  rw [sum_eq_single (i.val + (R-1-j.val))]
  · rw [if_pos (by omega), pow_add]; ring
  · intro b _ hb; rw [if_neg (by omega), zero_mul]
  · intro h; exfalso; apply h; simp only [mem_range]; omega
theorem lau_add {R : ℕ} (G G' : Fin R → Fin R → K) (d : ℕ) :
    lau (fun i j => G i j + G' i j) d = lau G d + lau G' d := by
  simp only [lau, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

abbrev Rows (K m : Type) := Fin 4 → Fin 8 → m → K
def fA (r : K) (A : Rows K m) (p : Fin 8) : m → K := ∑ j : Fin 4, r^j.val • A j p
def fB (r : K) (B : Rows K m) (p : Fin 8) : m → K := ∑ j : Fin 4, r^(4-1-j.val) • B j p
def H1 (A B : Rows K m) : ℕ → K := lau fun j j' => ∑ p, A j p ⬝ᵥ B j' p
def H2 (r : K) (A B : Rows K m) : ℕ → K := lau fun p p' => fA r A p ⬝ᵥ fB r B p'
def yy (r r2 : K) (A : Rows K m) : m → K := ∑ p : Fin 8, r2^p.val • fA r A p
def BB (r r2 : K) (B : Rows K m) : m → K := ∑ p : Fin 8, r2^(8-1-p.val) • fB r B p
/-- M0, M2, M1 at rows 0, 1, 31. -/
def mk (M0 M2 M1 : m → K) : Rows K m := ![![M0, M2, 0, 0, 0, 0, 0, 0], 0, 0, ![0, 0, 0, 0, 0, 0, 0, M1]]

theorem two_round_check (r r2 : K) (A B : Rows K m) :
    H1 A B 3 = ∑ j, ∑ p, A j p ⬝ᵥ B j p ∧ H2 r A B 7 = ∑ d ∈ range 7, H1 A B d * r^d ∧
    ∑ d ∈ range 15, H2 r A B d * r2^d = yy r r2 A ⬝ᵥ BB r r2 B := by
  refine ⟨lau_mid (R := 4) _, ?_, ?_⟩
  · refine (lau_mid (R := 8) _).trans (Eq.trans ?_ (lau_eval (R := 4) _ r).symm)
    simp only [fA, fB, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_sum]
    rw [sum_comm]; conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring
  · refine (lau_eval (R := 8) _ r2).trans ?_
    simp only [yy, BB, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring

theorem two_round_kernel (r r2 : K) (hr : r ≠ 0) (B : Rows K m)
    (hB : ∀ t : Fin 4 → Fin 8 → K, t 0 0 = 0 → t 0 1 = 0 → t 3 7 = 0 → ∃ M, ∀ j p, M ⬝ᵥ B j p = t j p)
    (h1 h2 : ℕ → K) (c1 : h1 3 = 0) (c2 : h2 7 = ∑ d ∈ range 7, h1 d * r^d)
    (c3 : ∑ d ∈ range 15, h2 d * r2^d = 0) :
    ∃ M0 M2 M1, (∀ d < 7, H1 (mk M0 M2 M1) B d = h1 d) ∧ (∀ d < 15, H2 r (mk M0 M2 M1) B d = h2 d) ∧
      yy r r2 (mk M0 M2 M1) = 0 := by
  obtain ⟨M1, hM1⟩ := hB ![![0,0,0,0,0,0,0,h1 6], ![0,0,0,0,0,0,0,h1 5], ![0,0,0,0,0,0,0,h1 4],
    ![h2 14/r^3, h2 13/r^3, h2 12/r^3, h2 11/r^3, h2 10/r^3, h2 9/r^3, 0, 0]] rfl rfl rfl
  obtain ⟨g1, e1⟩ : ∃ g, g = r^2 * h1 2 + r * h1 1 + h1 0 + r2 * h2 8 + r2^7 * h2 14 := ⟨_, rfl⟩
  obtain ⟨g2, e2⟩ : ∃ g, g = h2 6 + r2 * g1 + r2^7 * h2 13 := ⟨_, rfl⟩
  obtain ⟨g3, e3⟩ : ∃ g, g = h2 5 + r2 * g2 + r2^7 * h2 12 := ⟨_, rfl⟩
  obtain ⟨g4, e4⟩ : ∃ g, g = h2 4 + r2 * g3 + r2^7 * h2 11 := ⟨_, rfl⟩
  obtain ⟨g5, e5⟩ : ∃ g, g = h2 3 + r2 * g4 + r2^7 * h2 10 := ⟨_, rfl⟩
  obtain ⟨g6, e6⟩ : ∃ g, g = h2 2 + r2 * g5 + r2^7 * h2 9 := ⟨_, rfl⟩
  obtain ⟨g7, e7⟩ : ∃ g, g = h2 1 + r2 * g6 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ := hB ![0, ![0,h1 2,0,0,0,0,0,0], ![0,h1 1,0,0,0,0,0,g7/r],
    ![h2 8, h1 0 + r2 * h2 8 + r2^7 * h2 14, g2, g3, g4, g5, g6, 0]] rfl rfl rfl
  have hf : ∀ M0 M2 M1 : m → K, fA r (mk M0 M2 M1) = ![M0, M2, 0, 0, 0, 0, 0, r^3 • M1] := by
    intro M0 M2 M1; funext p; fin_cases p <;> simp [fA, mk, Fin.sum_univ_four]
  have k2 : ∀ p, M2 ⬝ᵥ fB r B p = ![h2 8, g1, g2, g3, g4, g5, g6, g7] p := by
    intro p
    simp only [fB, dotProduct_add, dotProduct_smul, smul_eq_mul, hM2, Fin.sum_univ_four]
    fin_cases p <;> simp
    · rw [e1]; ring
    · field_simp
  have k1 : ∀ p, r^3 * (M1 ⬝ᵥ fB r B p) = ![h2 14, h2 13, h2 12, h2 11, h2 10, h2 9, 0,
      r^6 * h1 6 + r^5 * h1 5 + r^4 * h1 4] p := by
    intro p
    simp only [fB, dotProduct_add, dotProduct_smul, smul_eq_mul, hM1, Fin.sum_univ_four]
    fin_cases p <;> simp <;> field_simp
  refine ⟨(-r2) • M2 + (-r2^7) • r^3 • M1, M2, M1, ?_, ?_, ?_⟩
  · intro d hd
    simp only [H1, lau, Fin.sum_univ_four, Fin.sum_univ_eight, mk]
    interval_cases d <;> simp [hM1, hM2, c1]
    field_simp; ring
  · intro d hd
    simp only [sum_range_succ, range_zero, sum_empty] at c2 c3
    simp only [H2, lau, hf, Fin.sum_univ_eight]
    interval_cases d <;> simp [k1, k2]
    · subst e7 e6 e5 e4 e3 e2 e1; linear_combination (-1 : K) * c3 + r2^7 * c2 + r2^7 * r^3 * c1
    · rw [e7]; ring
    · rw [e6]; ring
    · rw [e5]; ring
    · rw [e4]; ring
    · rw [e3]; ring
    · rw [e2]; ring
    · rw [e1]; linear_combination (-1 : K) * c2 - r^3 * c1
  · simp [yy, hf, Fin.sum_univ_eight]

theorem fA_add (r : K) (A A' : Rows K m) (p) : fA r (A + A') p = fA r A p + fA r A' p := by
  simp [fA, sum_add_distrib]
theorem H1_add (A A' B : Rows K m) (d) : H1 (A + A') B d = H1 A B d + H1 A' B d := by
  simp only [H1, ← lau_add, Pi.add_apply, add_dotProduct, sum_add_distrib]
theorem H2_add (r : K) (A A' B : Rows K m) (d) : H2 r (A + A') B d = H2 r A B d + H2 r A' B d := by
  simp only [H2, ← lau_add, fA_add, add_dotProduct]
theorem yy_add (r r2 : K) (A A' : Rows K m) : yy r r2 (A + A') = yy r r2 A + yy r r2 A' := by
  simp [yy, fA_add, sum_add_distrib]
theorem mk_add (a b c a' b' c' : m → K) : mk (a + a') (b + b') (c + c') = mk a b c + mk a' b' c' := by
  funext j p; fin_cases j <;> fin_cases p <;> simp [mk]

/-- Two-round view statement: the reachable views (round 1, round 2, y) are exactly those passing the
chain of checks (20 sent elements, y, one equation); only r != 0 is used, r2 is arbitrary. -/
theorem two_round_view (r r2 : K) (hr : r ≠ 0) (W B : Rows K m) (z0 : B 0 0 = 0) (z1 : B 0 1 = 0) (z2 : B 3 7 = 0)
    (hB : ∀ t : Fin 4 → Fin 8 → K, t 0 0 = 0 → t 0 1 = 0 → t 3 7 = 0 → ∃ M, ∀ j p, M ⬝ᵥ B j p = t j p)
    (h1 h2 : ℕ → K) (y : m → K) :
    (∃ M0 M2 M1, (∀ d < 7, H1 (W + mk M0 M2 M1) B d = h1 d) ∧
      (∀ d < 15, H2 r (W + mk M0 M2 M1) B d = h2 d) ∧ yy r r2 (W + mk M0 M2 M1) = y) ↔
    (h1 3 = ∑ j, ∑ p, W j p ⬝ᵥ B j p ∧ h2 7 = ∑ d ∈ range 7, h1 d * r^d ∧
      ∑ d ∈ range 15, h2 d * r2^d = y ⬝ᵥ BB r r2 B) := by
  have mid : ∀ a b c : m → K, H1 (W + mk a b c) B 3 = ∑ j, ∑ p, W j p ⬝ᵥ B j p := by
    intro a b c
    rw [H1_add, (two_round_check r r2 W B).1, (two_round_check r r2 _ B).1]
    simp [mk, Fin.sum_univ_four, Fin.sum_univ_eight, z0, z1, z2]
  constructor
  · rintro ⟨M0, M2, M1, a1, a2, rfl⟩
    obtain ⟨-, b2, b3⟩ := two_round_check r r2 (W + mk M0 M2 M1) B
    refine ⟨by rw [← a1 3 (by omega), mid], ?_, ?_⟩
    · rw [← a2 7 (by omega), b2]; exact sum_congr rfl fun d hd => by rw [a1 d (mem_range.1 hd)]
    · rw [← b3]; exact sum_congr rfl fun d hd => by rw [a2 d (mem_range.1 hd)]
  · rintro ⟨a1, a2, a3⟩
    set W0 := W + mk (y - yy r r2 W) 0 0 with hW0
    have hy : yy r r2 W0 = y := by
      rw [hW0, yy_add]; simp [yy, fA, mk, Fin.sum_univ_four, Fin.sum_univ_eight]
    obtain ⟨-, b2, b3⟩ := two_round_check r r2 W0 B
    obtain ⟨M0, M2, M1, k1, k2, k3⟩ := two_round_kernel r r2 hr B hB (fun d => h1 d - H1 W0 B d)
      (fun d => h2 d - H2 r W0 B d) (by simp only [hW0, mid, a1, sub_self])
      (by simp only [sub_mul, sum_sub_distrib, a2, b2])
      (by simp only [sub_mul, sum_sub_distrib, a3, b3, hy, sub_self])
    refine ⟨(y - yy r r2 W) + M0, 0 + M2, 0 + M1, ?_⟩
    rw [mk_add, ← add_assoc, ← hW0]
    refine ⟨fun d hd => by rw [H1_add, k1 d hd]; ring, fun d hd => by rw [H2_add, k2 d hd]; ring, by
      rw [yy_add, k3, hy, add_zero]⟩
end TwoRoundMasking

/-! ## Counting kit: Bd K p k means Pr[p] <= k/|K| -/
section Kit
open Classical
def Bd (K : Type) [Fintype K] {α : Type} [Fintype α] (p : α → Prop) (k : ℕ) : Prop :=
  (univ.filter p).card * Fintype.card K ≤ k * Fintype.card α
variable {K : Type} [Field K] [Fintype K]
theorem Bd.mono {α : Type} [Fintype α] {p q : α → Prop} {k : ℕ} (h : Bd K q k) (hpq : ∀ x, p x → q x) : Bd K p k :=
  (Nat.mul_le_mul_right _ (card_le_card fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hpq _ hx.2⟩)).trans h
theorem Bd.stage {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) (bad : α → Prop) {x y : ℕ}
    (h1 : Bd K bad x) (h2 : ∀ a, ¬ bad a → Bd K (fun b => p (a, b)) y) : Bd K p (x + y) := by
  unfold Bd at *
  have e : (univ.filter p).card = ∑ a, (univ.filter fun b => p (a, b)).card := by
    simp only [card_filter, Fintype.sum_prod_type]
  calc _ = ∑ a, (univ.filter fun b => p (a, b)).card * Fintype.card K := by rw [e, sum_mul]
    _ ≤ ∑ a, ((if bad a then Fintype.card K * Fintype.card β else 0) + y * Fintype.card β) := by
        refine sum_le_sum fun a _ => ?_
        by_cases ha : bad a
        · rw [if_pos ha, mul_comm]
          exact (Nat.mul_le_mul_left _ (card_le_univ _)).trans (Nat.le_add_right _ _)
        · rw [if_neg ha, zero_add]; exact h2 a ha
    _ = (univ.filter bad).card * Fintype.card K * Fintype.card β + y * (Fintype.card α * Fintype.card β) := by
        rw [sum_add_distrib, ← sum_filter]; simp; ring
    _ ≤ _ := by
        rw [Fintype.card_prod]; nlinarith [Nat.mul_le_mul_right (Fintype.card β) h1]
theorem Bd.union {α ι : Type} [Fintype α] [Fintype ι] (p : ι → α → Prop) {k : ℕ} (h : ∀ i, Bd K (p i) k) :
    Bd K (fun x => ∃ i, p i x) (Fintype.card ι * k) := by
  unfold Bd at *
  calc _ ≤ (∑ i, (univ.filter (p i)).card) * Fintype.card K := by
        apply Nat.mul_le_mul_right; refine le_trans (card_le_card ?_) card_biUnion_le; intro x; simp
    _ ≤ ∑ i : ι, k * Fintype.card α := by rw [sum_mul]; exact sum_le_sum fun i _ => h i
    _ = _ := by simp; ring
theorem bd_aff {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → K) (c : K) (h : d ≠ 0 ∨ c ≠ 0) :
    Bd K (fun v : ι → K => d ⬝ᵥ v + c = 0) 1 := by
  unfold Bd
  by_cases hd : d = 0
  · have hc := h.resolve_left (not_not.2 hd)
    simp [hd, hc]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hd
  rw [one_mul, ← card_univ (α := K), ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun z => z.1 + Pi.single j z.2) (fun _ _ => mem_univ _) ?_
  rintro ⟨v, t⟩ h1 ⟨v', t'⟩ h2 e
  simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_setOf_eq, mem_univ, true_and] at h1 h2 e
  have := congrArg (fun w => d ⬝ᵥ w) e
  simp only [dotProduct_add, dotProduct_single] at this
  have ht : t = t' := mul_left_cancel₀ hj (by linear_combination this - h1.1 + h2.1)
  subst ht
  simpa using e
theorem bd_poly (k : ℕ) (c : ℕ → K) (d0 : ℕ) (hd : d0 ≤ k) (hc : c d0 ≠ 0) :
    Bd K (fun r : K => ∑ d ∈ range (k+1), c d * r^d = 0) k := by
  set p : K[X] := ∑ d ∈ range (k+1), monomial d (c d) with hp
  have hne : p ≠ 0 := fun h => hc (by
    have := congrArg (fun q => coeff q d0) h
    simpa [hp, coeff_monomial, Nat.lt_succ_of_le hd, hd] using this)
  have hdeg : p.natDegree ≤ k := natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_monomial_le _).trans (by simpa [Nat.lt_succ_iff] using hi)
  apply Nat.mul_le_mul_right
  refine le_trans (card_le_card ?_) ((Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans hdeg))
  intro r hr
  simp only [mem_filter, mem_univ, true_and] at hr
  rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, hp, eval_finset_sum]; simpa using hr
theorem bd_line (a b : K) (h : a ≠ 0 ∨ b ≠ 0) : Bd K (fun r : K => a + b * r = 0) 1 := by
  rcases h with h | h
  · exact (bd_poly 1 (fun d => if d = 0 then a else b) 0 (by omega) (by simpa)).mono fun r hr => by
      simpa [sum_range_succ] using hr
  · exact (bd_poly 1 (fun d => if d = 0 then a else b) 1 (by omega) (by simpa)).mono fun r hr => by
      simpa [sum_range_succ] using hr
/-- Bilinear test (tensor hash collision, Freivalds): 2/|K| for every target e. -/
theorem bd_bilin {α β : Type} [Fintype α] [Fintype β] (M : α → β → K) (hM : M ≠ 0) (e : K) :
    Bd K (fun z : (α → K) × (β → K) => ∑ a, ∑ b, M a b * (z.1 a * z.2 b) = e) 2 := by
  obtain ⟨a0, ha⟩ := Function.ne_iff.1 hM
  obtain ⟨b0, hb⟩ := Function.ne_iff.1 ha
  refine Bd.stage _ (fun r1 => (fun a => M a b0) ⬝ᵥ r1 + 0 = 0) (x := 1) (y := 1)
    (bd_aff _ _ (Or.inl (Function.ne_iff.2 ⟨a0, hb⟩))) fun r1 h => ?_
  refine (bd_aff (fun b => (fun a => M a b) ⬝ᵥ r1) (-e) (Or.inl (Function.ne_iff.2 ⟨b0, by simpa using h⟩))).mono
    fun r2 hr => ?_
  rw [← hr, sum_comm]; simp [dotProduct, sum_mul, mul_assoc]
end Kit

/-! ## Further counting steps and links for the masking lemmas -/
section CountingSteps
open Classical
variable {K : Type} [Field K] [Fintype K]
def phi {R : Type} [CommRing R] (r : R) : Fin 5 → R := ![1 + r^3, r + r^2 + r^3, r + r^4, r + r^2, r^2 + r^3]
/-- Three copies combined with the weights (1+r, r, r+r^2), for the quadratic form v ↦ be v v in characteristic 2. -/
theorem polar {K : Type} [CommRing K] [CharP K 2] {V : Type} [AddCommGroup V] [Module K V] (be : V →ₗ[K] V →ₗ[K] K) (li : V →ₗ[K] K)
    (a b c : V) (r : K) (f : V) (hf : f = (1 + r) • a + r • b + (r + r^2) • c) :
    be f f + (1 + r + r^2) * li f = ∑ i, ![be a a + li a, be b b + li b, be c c + li c,
      be (a+b) (a+b) + be (a+c) (a+c), be (b+c) (b+c) + be (a+c) (a+c)] i * phi r i := by
  have h2 : (2:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  subst hf
  simp [Fin.sum_univ_five, phi]
  linear_combination (-(be a) a * (r^2 + r^3) - (be b) b * (r + r^2 + r^3) - (be c) c * (r + r^2)
    + li a * (r + r^2) + li c * (r^2 + r^3)) * h2
/-- The monomial coefficients h of ∑ t_i φ_i, and the claim read from them with the weights (1,τ,τ,τ,τ^2). -/
theorem copies_claim {K : Type} [CommRing K] [CharP K 2] (t : Fin 5 → K) (τ : K) :
    let h : Fin 5 → K := ![t 0, t 1 + t 2 + t 3, t 1 + t 3 + t 4, t 0 + t 1 + t 4, t 2]
    (∀ r : K, ∑ i, t i * phi r i = ∑ k : Fin 5, h k * r ^ k.val) ∧
    (1 + τ) * t 0 + τ * t 1 + (τ + τ^2) * t 2 = ∑ k, ![1, τ, τ, τ, τ^2] k * h k := by
  have h2 : (2:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  refine ⟨fun r => ?_, ?_⟩
  · simp [Fin.sum_univ_five, phi]; ring
  · simp [Fin.sum_univ_five]; linear_combination (-τ * (t 1 + t 3 + t 4)) * h2
theorem phi_root (t : Fin 5 → K) (ht : t ≠ 0) : Bd K (fun r : K => ∑ i, t i * phi r i = 0) 4 := by
  set c : ℕ → K := fun d => if d = 0 then t 0 else if d = 1 then t 1 + t 2 + t 3 else if d = 2 then t 1 + t 3 + t 4
    else if d = 3 then t 0 + t 1 + t 4 else t 2 with hc
  have : ∃ d ≤ 4, c d ≠ 0 := by
    by_contra h; push Not at h
    have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
    have h3 := h 3 (by omega); have h4 := h 4 (by omega)
    simp [hc] at h0 h1 h2 h3 h4
    have e4 : t 4 = 0 := by linear_combination h2 - h1 + h4
    have e1 : t 1 = 0 := by linear_combination h3 - h0 - e4
    have e3 : t 3 = 0 := by linear_combination h1 - e1 - h4
    apply ht; funext i; fin_cases i <;> simp [*]
  obtain ⟨d, hd, hne⟩ := this
  refine (bd_poly 4 c d hd hne).mono fun r hr => ?_
  rw [← hr]; simp [sum_range_succ, hc, Fin.sum_univ_five, phi]; ring
/-- Hint-polynomial step: any nonzero difference d(pt,s,i) survives the three challenges z except 6/|K|. -/
theorem hint_fold_bound (d : Fin 2 → Fin 2 → Fin 5 → K) (hd : d ≠ 0) :
    Bd K (fun z : K × K × K => ∑ pt : Fin 2, ∑ s : Fin 2,
      ![1, z.2.1] pt * ![1 + z.2.2, z.2.2] s * ∑ i, d pt s i * phi z.1 i = 0) 6 := by
  obtain ⟨p0, hp⟩ := Function.ne_iff.1 hd
  obtain ⟨s0, hs⟩ := Function.ne_iff.1 hp
  refine Bd.stage _ _ (x := 4) (y := 2) (phi_root _ hs) fun rg h => ?_
  set x : Fin 2 → Fin 2 → K := fun pt s => ∑ i, d pt s i * phi rg i with hx
  have hx0 : x p0 s0 ≠ 0 := h
  refine Bd.stage _ _ (x := 1) (y := 1) (bd_line (x 0 s0) (x 1 s0) (by fin_cases p0; exact Or.inl hx0; exact Or.inr hx0))
    fun ch h' => ?_
  refine (bd_line (x 0 0 + x 1 0 * ch) (x 0 0 + x 1 0 * ch + (x 0 1 + x 1 1 * ch)) ?_).mono fun ts hr => ?_
  · by_cases h0 : x 0 0 + x 1 0 * ch = 0
    · right; rw [h0, zero_add]; fin_cases s0
      · exact absurd h0 h'
      · exact h'
    · exact Or.inl h0
  · rw [← hr]; simp [Fin.sum_univ_two, hx]; ring
theorem univariate_fold_bound [CharP K 2] (lam h hs : ℕ → K) (v : K) (hv : v ≠ hs 0 + ∑ i ∈ range 4, lam (i+1) * hs (i+1)) :
    Bd K (fun r : K => v + ∑ i ∈ range 4, (r^(i+1) + lam (i+1)) * h (i+1) = ∑ i ∈ range 5, hs i * r^i) 4 := by
  have h2 : (2:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  set c : ℕ → K := fun d => if d = 0 then v + ∑ i ∈ range 4, lam (i+1) * h (i+1) - hs 0 else h d - hs d with hc
  have : ∃ d ≤ 4, c d ≠ 0 := by
    by_contra hh; push Not at hh
    have h0 := hh 0 (by omega); have h1 := hh 1 (by omega); have h2' := hh 2 (by omega)
    have h3 := hh 3 (by omega); have h4 := hh 4 (by omega)
    simp [hc, sum_range_succ] at h0 h1 h2' h3 h4 hv
    apply hv
    linear_combination h0 + lam 1 * h1 + lam 2 * h2' + lam 3 * h3 + lam 4 * h4
      - (lam 1 * h 1 + lam 2 * h 2 + lam 3 * h 3 + lam 4 * h 4) * h2
  obtain ⟨d, hd, hne⟩ := this
  refine (bd_poly 4 c d hd hne).mono fun r hr => ?_
  simp [sum_range_succ, hc] at hr ⊢; linear_combination hr
/-- Laurent(R): a false claim h(R-1)=v survives except (2R-2)/|K|, for any sent h_d. -/
theorem laurent_sound {R : ℕ} (hR : 0 < R) (G : Fin R → Fin R → K) (h : ℕ → K) (hv : h (R-1) ≠ ∑ i, G i i) :
    Bd K (fun r : K => ∑ d ∈ range (2*R-1), h d * r^d =
      ∑ i : Fin R, ∑ j : Fin R, r^i.val * r^(R-1-j.val) * G i j) (2*R-2) := by
  refine (bd_poly (2*R-2) (fun d => h d - lau G d) (R-1) (by omega) (by rw [lau_mid]; exact sub_ne_zero.2 hv)).mono
    fun r hr => ?_
  rw [show 2*R-2+1 = 2*R-1 by omega]
  simp only [sub_mul, sum_sub_distrib, hr, lau_eval, sub_self]
theorem ratio_check_bound (err da b S : K) (he : err ≠ 0) (hS : S ≠ 0) :
    Bd K (fun rho : K => (err + da * b) / S + da * rho = 0) 1 :=
  bd_line _ _ (by by_cases h : da = 0; left; simp [h, he, hS]; exact Or.inr h)
theorem transpose_bound {ι : Type} [Fintype ι] (err z : K) (ds : ι → K) (g : (ι → K) → K) (g0 : g 0 = 0) (he : err ≠ 0) :
    Bd K (fun w : Option ι → K => err + g ds + ∑ u, w (some u) * ds u + w none * z = 0) 1 := by
  refine (bd_aff (fun o => o.elim z ds) (err + g ds) ?_).mono fun w hw => ?_
  · by_cases h : ds = 0
    · right; simp [h, g0, he]
    · obtain ⟨u, hu⟩ := Function.ne_iff.1 h; exact Or.inl (Function.ne_iff.2 ⟨some u, hu⟩)
  · rw [← hw]; simp [dotProduct, Fintype.sum_option, mul_comm]; ring

/-- The test: (D,q) != 0 passes for at most 3/|K| of (s,r1,r2), for every c and right-hand side e. -/
theorem table_check_sound {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] (c : ι → K) (D : α → β → ι → K)
    (q : α → β → K) (e : K) (h : D ≠ 0 ∨ q ≠ 0) :
    Bd K (fun z : (ι → K) × (α → K) × (β → K) =>
      ∑ a, ∑ b, ((c + z.1) ⬝ᵥ D a b + q a b) * (z.2.1 a * z.2.2 b) = e) 3 := by
  obtain ⟨a, b, hab⟩ : ∃ a b, D a b ≠ 0 ∨ q a b ≠ 0 := by
    by_contra hh; push Not at hh
    rcases h with h | h <;> apply h <;> funext a b
    · exact (hh a b).1
    · exact (hh a b).2
  refine Bd.stage _ _ (x := 1) (y := 2) (bd_aff (D a b) (c ⬝ᵥ D a b + q a b) ?_) fun s hs => ?_
  · by_cases h0 : D a b = 0
    · right; simpa [h0] using hab
    · exact Or.inl h0
  · refine bd_bilin (fun a b => (c + s) ⬝ᵥ D a b + q a b) (fun h0 => hs ?_) e
    have := congrFun (congrFun h0 a) b
    simp only [add_dotProduct, Pi.zero_apply] at this
    rw [dotProduct_comm]; linear_combination this
/-- One hint serves three outputs. -/
theorem three_tight : ∀ a0 a1 a2 a3 a4 : ZMod 2, let b := chi ![a0, a1, a2, a3, a4]; let h := b 0 * b 2 * b 4 + b 1 * b 3
    a0 = b 0 + b 2 + b 4 + b 1 * b 2 + b 1 * b 4 + b 3 * b 4 + b 1 * b 3 + h * (b 4 + 1) ∧
    a1 = b 1 + b 3 + b 0 + b 2 * b 3 + b 0 * b 2 + b 0 * b 4 + b 1 * b 3 + h * 1 ∧
    a2 = b 2 + b 4 + b 1 + b 3 * b 4 + b 0 * b 1 + h * (b 0 + 1) := by decide +kernel

theorem fib_eq {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] (f : G → H)
    (hf : ∀ x y, f (x + y) + f 0 = f x + f y) (x : G) :
    (univ.filter fun z => f z = f x).card = (univ.filter fun z => f z = f 0).card := by
  refine card_bij' (fun z _ => z - x) (fun z _ => z + x) ?_ ?_ (by simp) (by simp)
  · intro z hz; simp only [mem_filter, mem_univ, true_and] at hz ⊢
    have := hf (z - x) x; rw [sub_add_cancel, hz, add_comm] at this; exact (add_right_cancel this).symm
  · intro z hz; simp only [mem_filter, mem_univ, true_and] at hz ⊢
    have := hf z x; rw [hz, add_comm (f 0)] at this; exact add_right_cancel this
/-- All reachable views are equally likely. -/
theorem two_round_uniform {m : Type} [Fintype m] (B W : Rows K m) (r r2 : K) (x : (m → K) × (m → K) × (m → K)) :
    let f := fun z : (m → K) × (m → K) × (m → K) =>
      (H1 (W + mk z.1 z.2.1 z.2.2) B, H2 r (W + mk z.1 z.2.1 z.2.2) B, yy r r2 (W + mk z.1 z.2.1 z.2.2))
    (univ.filter fun z => f z = f x).card = (univ.filter fun z => f z = f 0).card := by
  intro f
  convert fib_eq f (fun x y => ?_) x
  have m0 : mk (0 : m → K) 0 0 = 0 := by funext j p; fin_cases j <;> fin_cases p <;> simp [mk]
  refine Prod.ext (funext fun d => ?_) (Prod.ext (funext fun d => ?_) ?_)
  · simp [f, mk_add, m0, H1_add]; ring
  · simp [f, mk_add, m0, H2_add]; ring
  · have y0 : yy r r2 (0 : Rows K m) = 0 := by simp [yy, fA]
    simp only [f, mk_add, m0, yy_add, y0, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, add_zero]; abel
/-- The view of steps 14 to 16 for data rows W and masks z. -/
def view {m : Type} [Fintype m] (r r2 : K) (B W : Rows K m) (z : (m → K) × (m → K) × (m → K)) :
    (Fin 7 → K) × (Fin 15 → K) × (m → K) :=
  (fun d => H1 (W + mk z.1 z.2.1 z.2.2) B d, fun d => H2 r (W + mk z.1 z.2.1 z.2.2) B d, yy r r2 (W + mk z.1 z.2.1 z.2.2))
/-- Data rows with the same claim give every view with the same number of masks. -/
theorem two_round_hides {m : Type} [Fintype m] (r r2 : K) (hr : r ≠ 0) (B W W' : Rows K m)
    (z0 : B 0 0 = 0) (z1 : B 0 1 = 0) (z2 : B 3 7 = 0)
    (hB : ∀ t : Fin 4 → Fin 8 → K, t 0 0 = 0 → t 0 1 = 0 → t 3 7 = 0 → ∃ M, ∀ j p, M ⬝ᵥ B j p = t j p)
    (hv : ∑ j, ∑ p, W j p ⬝ᵥ B j p = ∑ j, ∑ p, W' j p ⬝ᵥ B j p) (v) :
    (univ.filter fun z => view r r2 B W z = v).card = (univ.filter fun z => view r r2 B W' z = v).card := by
  obtain ⟨c1, c2, c3⟩ := two_round_check r r2 W B
  obtain ⟨a, b, c, k1, k2, k3⟩ := (two_round_view r r2 hr W' B z0 z1 z2 hB (H1 W B) (H2 r W B) (yy r r2 W)).2
    ⟨c1.trans hv, c2, c3⟩
  have e : ∀ z, view r r2 B W' ((a, b, c) + z) = view r r2 B W z := fun z => by
    simp only [view, Prod.fst_add, Prod.snd_add, mk_add, ← add_assoc]
    refine Prod.ext (funext fun d => ?_) (Prod.ext (funext fun d => ?_) ?_)
    · simp only [H1_add (W' + _), H1_add W, k1 d d.2]
    · simp only [H2_add r (W' + _), H2_add r W, k2 d d.2]
    · simp only [yy_add r r2 (W' + _), yy_add r r2 W, k3]
  exact card_equiv (Equiv.addLeft (a, b, c)) fun z => by simp only [mem_filter, mem_univ, true_and, Equiv.coe_addLeft, e]
abbrev Data := {x : Fin 4 × Fin 8 // x ≠ (0, 0) ∧ x ≠ (0, 1) ∧ x ≠ (3, 7)}
noncomputable def ext29 {m : Type} (B : Data → m → K) : Rows K m :=
  fun j p => if h : (j, p) ≠ (0, 0) ∧ (j, p) ≠ (0, 1) ∧ (j, p) ≠ (3, 7) then B ⟨(j, p), h⟩ else 0
/-- The rank hypothesis of two_round_view fails for at most 29 values of cd. -/
theorem two_round_rank_free {m : Type} [Fintype m] (B0 : Data → m → K) (e : Data → m) (he : Function.Injective e) :
    (univ.filter fun cd : K => ¬ ∀ t : Fin 4 → Fin 8 → K, t 0 0 = 0 → t 0 1 = 0 → t 3 7 = 0 →
      ∃ M, ∀ j p, M ⬝ᵥ ext29 (addDiag B0 e cd) j p = t j p).card ≤ 29 := by
  have c29 : Fintype.card Data = 29 := by decide +kernel
  refine le_trans (card_le_card fun cd hcd => ?_) (c29 ▸ mask_rank_free B0 e he)
  simp only [mem_filter, mem_univ, true_and] at hcd ⊢
  intro H; apply hcd; intro t t0 t1 t2
  obtain ⟨M, hM⟩ := H fun x => t x.1.1 x.1.2
  refine ⟨M, fun j p => ?_⟩
  unfold ext29; split_ifs with h
  · exact hM _
  · have h' : (j, p) = (0, 0) ∨ (j, p) = (0, 1) ∨ (j, p) = (3, 7) := by tauto
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [*]
/-- The layout of the proof: tops of 112 cells, with the diagonal cell of row i+2 at position i. -/
def diag (x : Data) : Fin 112 := ⟨8 * x.1.1 + x.1.2 - 2, by omega⟩
theorem diag_inj : Function.Injective diag := by decide +kernel
theorem two_round_rank_layout (B0 : Data → Fin 112 → K) :
    (univ.filter fun cd : K => ¬ ∀ t : Fin 4 → Fin 8 → K, t 0 0 = 0 → t 0 1 = 0 → t 3 7 = 0 →
      ∃ M, ∀ j p, M ⬝ᵥ ext29 (addDiag B0 diag cd) j p = t j p).card ≤ 29 := by
  convert two_round_rank_free B0 diag diag_inj
end CountingSteps

/-! ## Packed-word and two-variable fold steps; the triangular map and opened columns -/
section FoldSteps
open Classical
variable {K : Type} [Field K] [Fintype K]
def al (t : K) : Fin 3 → K := ![1 + t, t, t + t^2]
theorem al_root (x : Fin 3 → K) (hx : x ≠ 0) : Bd K (fun t : K => ∑ i, al t i * x i = 0) 2 := by
  set c : ℕ → K := fun d => if d = 0 then x 0 else if d = 1 then x 0 + x 1 + x 2 else x 2 with hc
  have : ∃ d ≤ 2, c d ≠ 0 := by
    by_contra h; push Not at h
    have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
    simp [hc] at h0 h1 h2
    have e1 : x 1 = 0 := by linear_combination h1 - h0 - h2
    apply hx; funext i; fin_cases i <;> simp [*]
  obtain ⟨d, hd, hne⟩ := this
  refine (bd_poly 2 c d hd hne).mono fun r hr => ?_
  rw [← hr]; simp [sum_range_succ, hc, Fin.sum_univ_three, al]; ring
/-- Packed error words: if some word is nonzero, the folded value is nonzero except for 7/|K| of the challenges z. -/
theorem packed_word_bound {ι : Type} [Fintype ι] (w : Fin 3 → Fin 3 → Fin 3 → ι → K) (hw : w ≠ 0) :
    Bd K (fun z : (ι → K) × K × K × K => ∑ c3, al z.2.2.2 c3 * ∑ c2, al z.2.2.1 c2 * ∑ c1, al z.2.1 c1 *
      (w c3 c2 c1 ⬝ᵥ z.1) = 0) 7 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hw
  obtain ⟨b, hb⟩ := Function.ne_iff.1 ha
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hb
  refine Bd.stage _ _ (x := 1) (y := 6) (bd_aff (w a b c) 0 (Or.inl hc)) fun k hk => ?_
  rw [add_zero] at hk
  refine Bd.stage _ _ (x := 2) (y := 4) (al_root (fun c1 => w a b c1 ⬝ᵥ k) (Function.ne_iff.2 ⟨c, hk⟩)) fun t1 h1 => ?_
  refine Bd.stage _ _ (x := 2) (y := 2) (al_root (fun c2 => ∑ c1, al t1 c1 * (w a c2 c1 ⬝ᵥ k))
    (Function.ne_iff.2 ⟨b, h1⟩)) fun t2 h2 => ?_
  exact al_root (fun c3 => ∑ c2, al t2 c2 * ∑ c1, al t1 c1 * (w c3 c2 c1 ⬝ᵥ k)) (Function.ne_iff.2 ⟨a, h2⟩)
/-- Two-variable fold: if h and hs differ under the weights l2, l3, their two-variable polynomials agree at a random point except 8/|K|. -/
theorem bivariate_fold_bound (l2 l3 : ℕ → K) (h hs : ℕ → ℕ → K)
    (hv : ∑ j ∈ range 5, ∑ i ∈ range 5, l2 i * l3 j * h i j ≠ ∑ j ∈ range 5, ∑ i ∈ range 5, l2 i * l3 j * hs i j) :
    Bd K (fun z : K × K => ∑ j ∈ range 5, ∑ i ∈ range 5, h i j * (z.1^i * z.2^j) =
      ∑ j ∈ range 5, ∑ i ∈ range 5, hs i j * (z.1^i * z.2^j)) 8 := by
  obtain ⟨j, hj, i, hi, hne⟩ : ∃ j ∈ range 5, ∃ i ∈ range 5, h i j ≠ hs i j := by
    by_contra hh; push Not at hh
    exact hv (sum_congr rfl fun j hj => sum_congr rfl fun i hi => by rw [hh j hj i hi])
  rw [mem_range] at hi hj
  refine Bd.stage _ _ (x := 4) (y := 4) (bd_poly 4 (fun i => h i j - hs i j) i (by omega) (sub_ne_zero.2 hne)) fun r2 h2 => ?_
  refine (bd_poly 4 (fun j => ∑ i ∈ range (4+1), (h i j - hs i j) * r2^i) j (by omega) h2).mono fun r3 hr => ?_
  simp only [sub_mul, sum_sub_distrib, sum_mul, mul_assoc, sub_eq_zero]; exact hr
/-- Step 1, one set of columns: if the syndrome Δ of the rows is nonzero, the six shifted sums are uniform,
so their image under a surjection π onto M hits any target with probability 1/|M|. -/
theorem syndrome_uniform {M : Type} [AddCommGroup M] [Fintype M] (π : (Fin 6 → K) →+ M) (hπ : Function.Surjective π)
    (Δ : Fin 32 → K) (hΔ : Δ ≠ 0) (m : M) :
    (univ.filter fun ρ : Fin 37 → K => π (fun l => ∑ i : Fin 32, ρ ⟨l + i, by omega⟩ * Δ i) = m).card * Fintype.card M
      = Fintype.card (Fin 37 → K) := by
  obtain ⟨i0, h0, hmax⟩ := exists_max_image (univ.filter fun i => Δ i ≠ 0) id
    (let ⟨i, hi⟩ := Function.ne_iff.1 hΔ; ⟨i, by simpa using hi⟩)
  simp only [mem_filter, mem_univ, true_and, id] at h0 hmax
  let B : Fin 6 → Fin 37 → K := fun l k => ∑ i : Fin 32, if k = ⟨l + i, by omega⟩ then Δ i else 0
  have hB : ∀ ρ l, ρ ⬝ᵥ B l = ∑ i : Fin 32, ρ ⟨l + i, by omega⟩ * Δ i := fun ρ l => by
    simp only [B, dotProduct, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]; simp
  have hdet : (Matrix.of fun l j : Fin 6 => B l ⟨i0 + j, by omega⟩).det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular]
    · refine prod_ne_zero_iff.2 fun l _ => ?_
      simp only [B, Matrix.of_apply]
      rw [sum_eq_single i0 (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp only [Fin.mk.injEq] at e; omega))) (by simp),
        if_pos (Fin.ext (by simp; omega))]
      exact h0
    · intro l j hlj
      have hlj : l < j := hlj
      simp only [B, Matrix.of_apply]
      refine sum_eq_zero fun i _ => ?_
      split_ifs with e
      · by_contra hne
        have := hmax i hne
        simp only [Fin.mk.injEq] at e
        omega
      · rfl
  let f : (Fin 37 → K) →+ M := π.comp
    ⟨⟨fun ρ l => ∑ i : Fin 32, ρ ⟨l + i, by omega⟩ * Δ i, by ext; simp⟩, fun a b => by ext; simp [add_mul, sum_add_distrib]⟩
  have hf : Function.Surjective f := fun y => by
    obtain ⟨t, rfl⟩ := hπ y
    obtain ⟨ρ, hρ⟩ := mask_surj B _ hdet t
    exact ⟨ρ, congrArg π (funext fun l => (hB ρ l).symm.trans (hρ l))⟩
  have e : ∀ y, (univ.filter fun ρ => f ρ = y).card = (univ.filter fun ρ => f ρ = m).card := fun y =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf m)
  have s := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (fun _ _ => mem_univ _)
  rw [card_univ, sum_congr rfl fun y _ => e y, sum_const, card_univ, smul_eq_mul, mul_comm] at s
  exact s.symm
/-- Step 1, the union over all sets of 177 columns: at most 2^-132 in the main set and in the faster set. -/
theorem step_one_bits : Nat.choose 640 177 * 2 ^ 132 ≤ 2 ^ (8 * 84) ∧ Nat.choose 576 177 * 2 ^ 132 ≤ 2 ^ (8 * 80) := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
/-- Step 16: the opened points all fall in a set with s seeded and p plain points, s + p ≤ 175, with probability
at most 2^-117 in the main set and 2^-119 in the faster set, before grinding. -/
theorem step_sixteen_bits (s p : ℕ) (hs : s ≤ 64) (h : s + p ≤ 175) :
    s.choose 19 * p.choose 45 * 2 ^ 117 ≤ Nat.choose 64 19 * Nat.choose 576 45 ∧
    s.choose 13 * p.choose 51 * 2 ^ 119 ≤ Nat.choose 64 13 * Nat.choose 512 51 := by
  have k : ∀ s < 65, s.choose 19 * (175 - s).choose 45 * 2 ^ 117 ≤ Nat.choose 64 19 * Nat.choose 576 45 ∧
      s.choose 13 * (175 - s).choose 51 * 2 ^ 119 ≤ Nat.choose 64 13 * Nat.choose 512 51 := by
    simp only [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have hp : p ≤ 175 - s := by omega
  exact ⟨le_trans (by gcongr) (k s (by omega)).1, le_trans (by gcongr) (k s (by omega)).2⟩

/-- A triangular map on K × A × B with u ≠ 0 is bijective. -/
theorem triangular {A B : Type} [AddCommGroup A] [AddCommGroup B] (u : K) (hu : u ≠ 0) (f0 : K) (f1 : A)
    (f2 : K → A → B) : Function.Bijective fun z : K × A × B => (u * z.1 + f0, z.2.1 + f1, z.2.2 + f2 z.1 z.2.1) := by
  constructor
  · rintro ⟨p, m, d⟩ ⟨p', m', d'⟩ h
    simp only [Prod.mk.injEq, add_left_inj, mul_right_inj' hu] at h
    obtain ⟨rfl, rfl, h⟩ := h
    simpa using h
  · rintro ⟨a, s, e⟩
    refine ⟨((a - f0) / u, s - f1, e - f2 ((a - f0) / u) (s - f1)), ?_⟩
    simp; field_simp; ring
/-- Values on the seed set S and values on any opened set T of the same size determine each other
through polynomials of degree < |S|, so uniform seeds give uniform opened values (plus any fixed offset off). -/
theorem columns {F : Type} [Field F] (S T : Finset F) (h : S.card = T.card) (off : F → F) :
    Function.Bijective fun (v : S → F) (t : T) =>
      (Lagrange.interpolate univ (fun s : S => s.val) v).eval t.val + off t := by
  have key : ∀ (S T : Finset F), S.card = T.card → ∀ v : S → F,
      Lagrange.interpolate univ (fun t : T => t.val) (fun t => (Lagrange.interpolate univ (fun s : S => s.val) v).eval t.val)
        = Lagrange.interpolate univ (fun s : S => s.val) v := by
    intro S T h v
    refine (Lagrange.eq_interpolate (Subtype.val_injective.injOn) ?_).symm
    have := Lagrange.degree_interpolate_lt (s := univ) (v := fun s : S => s.val) v Subtype.val_injective.injOn
    simpa [h] using this
  refine Function.bijective_iff_has_inverse.2 ⟨fun w s =>
    (Lagrange.interpolate univ (fun t : T => t.val) (fun t => w t - off t)).eval s.val, fun v => ?_, fun w => ?_⟩
  · funext s; simp only [add_sub_cancel_right]; rw [key S T h]
    exact Lagrange.eval_interpolate_at_node (v := fun s : S => s.val) v Subtype.val_injective.injOn (mem_univ s)
  · funext t; simp only; rw [key T S h.symm,
      Lagrange.eval_interpolate_at_node (v := fun t : T => t.val) _ Subtype.val_injective.injOn (mem_univ t)]
    simp
end FoldSteps

/-! ## Whole test, adaptive host -/
section AdaptiveTableCheck
open Classical
variable {K : Type} [Field K] [Fintype K]
def hist {Qy : Type} (A : List Prop → Qy) (ans : Qy → Prop) : ℕ → List Prop
  | 0 => [] | n+1 => ans (A (hist A ans n)) :: hist A ans n
theorem adaptive {Qy Key : Type} [Fintype Key] (A : List Prop → Qy) (real : Key → Qy → Prop) (ideal : Qy → Prop)
    (c : ℕ) (h : ∀ q, Bd K (fun k => real k q ≠ ideal q) c) (Q : ℕ) :
    Bd K (fun k => hist A (real k) Q ≠ hist A ideal Q) (Q * c) := by
  have := Bd.union (K := K) (fun (i : Fin Q) k => real k (A (hist A ideal i)) ≠ ideal (A (hist A ideal i))) fun i => h _
  rw [Fintype.card_fin] at this
  refine this.mono fun k hk => ?_
  by_contra hh; push Not at hh
  have : ∀ n ≤ Q, hist A (real k) n = hist A ideal n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro hn; simp only [hist]; rw [ih (by omega), hh ⟨n, by omega⟩]
  exact hk (this Q le_rfl)
theorem Bd.equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) {p : β → Prop} {k : ℕ} (h : Bd K p k) :
    Bd K (fun x => p (e x)) k := by
  unfold Bd at h ⊢
  rwa [Fintype.card_congr e, card_equiv (t := univ.filter p) e (by simp)]

variable {ι α β Dg : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype Dg]
/-- The wallet's secret (z, ξ1, ξ2). -/
abbrev Key (K ι α β : Type) := (ι → K) × (α → K) × (β → K)
/-- For each table digest, a pair of pads (o1, o2), or of tags (τ, η). -/
abbrev Pads (K ι α β Dg : Type) := (Dg → ι → K) × (Dg → α → β → K)
/-- A session: a digest, the public vector c, and the host's T', τ', η'. -/
abbrev Session (K ι α β Dg : Type) := Dg × (ι → K) × (α → β → ι → K) × (ι → K) × (α → β → K)
/-- τ = Tξ + o1 and η = zᵀT + o2. -/
def tags (T : Dg → α → β → ι → K) (z : Key K ι α β) (o : Pads K ι α β Dg) : Pads K ι α β Dg :=
  (fun g => ∑ a, ∑ b, (z.2.1 a * z.2.2 b) • T g a b, fun g a b => z.1 ⬝ᵥ T g a b) + o
/-- The wallet's test ⟨(c+z)ᵀT' + η' + o2, ξ⟩ = ⟨c, τ' + o1⟩. -/
def realTest (z : Key K ι α β) (o : Pads K ι α β Dg) : Session K ι α β Dg → Prop
  | (g, c, T', τ', η') => ∑ a, ∑ b, ((c + z.1) ⬝ᵥ T' a b + η' a b + o.2 g a b) * (z.2.1 a * z.2.2 b) = c ⬝ᵥ (τ' + o.1 g)
/-- The ideal test reads only the true tables, the tags t and the session. -/
def idealTest (T : Dg → α → β → ι → K) (t : Pads K ι α β Dg) : Session K ι α β Dg → Prop
  | (g, c, T', τ', η') => T' = T g ∧ η' = t.2 g ∧ c ⬝ᵥ (τ' + t.1 g) = 0

/-- The test is a test on the deviations T' - T and η' - η. -/
theorem table_check_test [CharP K 2] (T : Dg → α → β → ι → K) (z : Key K ι α β) (o : Pads K ι α β Dg) (g c T' τ' η') :
    realTest z o (g, c, T', τ', η') ↔ ∑ a, ∑ b, ((c + z.1) ⬝ᵥ (T' - T g) a b + (η' - (tags T z o).2 g) a b)
      * (z.2.1 a * z.2.2 b) = c ⬝ᵥ (τ' + (tags T z o).1 g) := by
  have h2 : (2:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  set S := ∑ a, ∑ b, (z.2.1 a * z.2.2 b) * (c ⬝ᵥ T g a b) with hS
  have e1 : c ⬝ᵥ (τ' + (tags T z o).1 g) = c ⬝ᵥ (τ' + o.1 g) + S := by
    simp only [tags, Prod.fst_add, Pi.add_apply, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul, hS]; ring
  have e2 : ∑ a, ∑ b, ((c + z.1) ⬝ᵥ (T' - T g) a b + (η' - (tags T z o).2 g) a b) * (z.2.1 a * z.2.2 b)
      = ∑ a, ∑ b, ((c + z.1) ⬝ᵥ T' a b + η' a b + o.2 g a b) * (z.2.1 a * z.2.2 b) + S := by
    simp only [hS, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [tags, Prod.snd_add, Pi.add_apply, Pi.sub_apply, dotProduct_sub, add_dotProduct]
    linear_combination (-(c ⬝ᵥ T g a b + z.1 ⬝ᵥ T g a b + o.2 g a b) * (z.2.1 a * z.2.2 b)) * h2
  rw [e1, e2, add_left_inj]; rfl

/-- A host that holds all the tags and sees each outcome: over Q sessions the wallet's outcomes are the ideal ones,
except for 3Q/|K| of the keys and pads. -/
theorem table_check_game [CharP K 2] (T : Dg → α → β → ι → K)
    (A : Pads K ι α β Dg → List Prop → Session K ι α β Dg) (Q : ℕ) :
    Bd K (fun w : Pads K ι α β Dg × Key K ι α β =>
      hist (A (tags T w.2 w.1)) (realTest w.2 w.1) Q ≠ hist (A (tags T w.2 w.1)) (idealTest T (tags T w.2 w.1)) Q) (Q * 3) := by
  let e : Pads K ι α β Dg × Key K ι α β ≃ Pads K ι α β Dg × Key K ι α β :=
    ⟨fun w => (tags T w.2 w.1, w.2), fun w => (w.1 - tags T w.2 0, w.2), fun w => by simp [tags], fun w => by simp [tags]⟩
  let dev (t : Pads K ι α β Dg) (z : Key K ι α β) : Session K ι α β Dg → Prop := fun (g, c, T', τ', η') =>
    ∑ a, ∑ b, ((c + z.1) ⬝ᵥ (T' - T g) a b + (η' - t.2 g) a b) * (z.2.1 a * z.2.2 b) = c ⬝ᵥ (τ' + t.1 g)
  have h := Bd.stage (K := K) (x := 0) (y := Q * 3)
    (fun w : Pads K ι α β Dg × Key K ι α β => hist (A w.1) (dev w.1 w.2) Q ≠ hist (A w.1) (idealTest T w.1) Q)
    (fun _ => False) (by simp [Bd]) fun t _ => by
      refine adaptive (K := K) (A t) (dev t) (idealTest T t) 3 ?_ Q
      rintro ⟨g, c, T', τ', η'⟩
      by_cases h : T' - T g ≠ 0 ∨ η' - t.2 g ≠ 0
      · refine (table_check_sound c _ _ (c ⬝ᵥ (τ' + t.1 g)) h).mono fun z hz => ?_
        by_contra hn; apply hz
        exact propext ⟨fun x => absurd x hn, fun x => by
          rcases h with h | h; exacts [absurd (sub_eq_zero.2 x.1) h, absurd (sub_eq_zero.2 x.2.1) h]⟩
      · push Not at h
        obtain rfl := sub_eq_zero.1 h.1
        obtain rfl := sub_eq_zero.1 h.2
        simp [Bd, dev, idealTest, eq_comm]
  rw [zero_add] at h
  refine (Bd.equiv e h).mono fun w hw => ?_
  have : realTest w.2 w.1 = dev (tags T w.2 w.1) w.2 :=
    funext fun ⟨g, c, T', τ', η'⟩ => propext (table_check_test T w.2 w.1 g c T' τ' η')
  rwa [this] at hw

/-- Without the blinding vector the bound fails: for every c the host has a change of the table that always passes. -/
theorem unblinded_check_fails [CharP K 2] [Nontrivial ι] [Nonempty α] [Nonempty β] (hK : 3 < Fintype.card K)
    (T : Dg → α → β → ι → K) (g : Dg) (c : ι → K) :
    ∃ T', let lose := fun w : Pads K ι α β Dg × (α → K) × (β → K) =>
        let t := tags T (0, w.2) w.1
        hist (fun _ => (g, c, T', t.1 g, t.2 g)) (realTest (0, w.2) w.1) 1
          ≠ hist (fun _ => (g, c, T', t.1 g, t.2 g)) (idealTest T t) 1
      T' ≠ T g ∧ (∀ w, lose w) ∧ ¬ Bd K lose (1 * 3) := by
  obtain ⟨d, hd, hc⟩ : ∃ d : ι → K, d ≠ 0 ∧ c ⬝ᵥ d = 0 := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    by_cases h : c i = 0
    · exact ⟨Pi.single i 1, by simp, by simp [h]⟩
    · refine ⟨Pi.single i (c j) - Pi.single j (c i), fun e => h ?_, by simp [dotProduct_sub]; ring⟩
      simpa [hij.symm] using congrFun e j
  obtain ⟨a⟩ := ‹Nonempty α›; obtain ⟨b⟩ := ‹Nonempty β›
  have ne : (T g + fun _ _ => d) ≠ T g := fun h1 => hd (by simpa using congrFun (congrFun h1 a) b)
  refine ⟨T g + fun _ _ => d, ?_⟩
  intro lose
  have all : ∀ w, lose w := fun w e => by
    simp only [hist, List.cons.injEq, and_true] at e
    have hr : realTest (0, w.2) w.1 (g, c, T g + fun _ _ => d, (tags T (0, w.2) w.1).1 g, (tags T (0, w.2) w.1).2 g) := by
      rw [table_check_test T]
      simp [hc, CharTwo.add_self_eq_zero]
    exact ne (e ▸ hr).1
  refine ⟨ne, all, fun h => ?_⟩
  have h' : Bd K (fun _ : Pads K ι α β Dg × (α → K) × (β → K) => True) (1 * 3) := h.mono fun w _ => all w
  simp only [Bd, filter_true, card_univ] at h'
  rw [mul_comm] at h'
  have := Nat.le_of_mul_le_mul_right h' Fintype.card_pos
  omega
end AdaptiveTableCheck

/-! ## Causal provers: coins a function of the prefix; causal form of the simulator -/
section CausalProvers
open Classical
theorem run_unique {C M : Type} [Nonempty M] (P : (ℕ → C) → ℕ → M) (G : ℕ → (ℕ → M) → C)
    (hP : ∀ c c' i, (∀ j < i, c j = c' j) → P c i = P c' i)
    (hG : ∀ j t t', (∀ i ≤ j, t i = t' i) → G j t = G j t') : ∃! t, P (fun j => G j t) = t := by
  set F : (ℕ → M) → ℕ → M := fun t => P (fun j => G j t) with hF
  have con : ∀ t t' i, (∀ k < i, t k = t' k) → F t i = F t' i := fun t t' i h =>
    hP _ _ i fun j hj => hG j t t' fun k hk => h k (by omega)
  have it : ∀ n t t', ∀ i < n, F^[n] t i = F^[n] t' i := by
    intro n; induction n with
    | zero => intro _ _ i hi; omega
    | succ n ih =>
      intro t t' i hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact con _ _ i fun k hk => ih t t' k (by omega)
  obtain ⟨m⟩ := ‹Nonempty M›
  refine existsUnique_of_exists_of_unique ⟨fun i => F^[i+1] (fun _ => m) i, funext fun i => ?_⟩ fun t t' h h' => ?_
  · show F _ i = F^[i+1] _ i
    rw [Function.iterate_succ_apply']
    refine con _ _ i fun k hk => ?_
    obtain ⟨d, rfl⟩ : ∃ d, i = (k+1) + d := ⟨i - (k+1), by omega⟩
    rw [Function.iterate_add_apply F (k+1) d]
    exact it (k+1) _ _ k (by omega)
  · funext i
    have := it (i+1) t t' i (by omega)
    rwa [Function.iterate_fixed (f := F) h, Function.iterate_fixed (f := F) h'] at this
/-- Equal mass at fixed coins off N => equal mass when each coin is a function G of the prefix. -/
theorem causal_law {C M Ω Ω' : Type} [Nonempty M] [Fintype Ω] [Fintype Ω'] (P : Ω → (ℕ → C) → ℕ → M)
    (S : Ω' → (ℕ → C) → ℕ → M) (G : ℕ → (ℕ → M) → C)
    (hP : ∀ w c c' i, (∀ j < i, c j = c' j) → P w c i = P w c' i)
    (hS : ∀ w c c' i, (∀ j < i, c j = c' j) → S w c i = S w c' i)
    (hG : ∀ j t t', (∀ i ≤ j, t i = t' i) → G j t = G j t') (N : (ℕ → C) → (ℕ → M) → Prop)
    (hz : ∀ c t, ¬ N c t → (univ.filter fun w => P w c = t).card * Fintype.card Ω' =
      (univ.filter fun w => S w c = t).card * Fintype.card Ω)
    (rP : Ω → ℕ → M) (rS : Ω' → ℕ → M) (h1 : ∀ w, P w (fun j => G j (rP w)) = rP w)
    (h2 : ∀ w, S w (fun j => G j (rS w)) = rS w) (t : ℕ → M) (ht : ¬ N (fun j => G j t) t) :
    (univ.filter fun w => rP w = t).card * Fintype.card Ω' = (univ.filter fun w => rS w = t).card * Fintype.card Ω := by
  convert hz _ t ht using 4
  · exact ⟨fun h => h ▸ h1 _, fun h => (run_unique _ G (hP _) hG).unique (h1 _) h⟩
  · exact ⟨fun h => h ▸ h2 _, fun h => (run_unique _ G (hS _) hG).unique (h2 _) h⟩
/-- y -> <y, BB r r2 B> has equal fibres over every value v, so "elements uniform, y last on the check" is the same law. -/
theorem two_round_causal {K m : Type} [Field K] [Fintype K] [Fintype m] (r r2 : K) (hr : r ≠ 0) (B : Rows K m)
    (hB : ∀ t : Fin 4 → Fin 8 → K, t 0 0 = 0 → t 0 1 = 0 → t 3 7 = 0 → ∃ M, ∀ j p, M ⬝ᵥ B j p = t j p) (v : K) :
    (univ.filter fun y : m → K => y ⬝ᵥ BB r r2 B = v).card = (univ.filter fun y : m → K => y ⬝ᵥ BB r r2 B = 0).card := by
  obtain ⟨M, hM⟩ := hB ![0, 0, ![0,0,0,0,0,0,0,v/r], 0] rfl rfl rfl
  have e : M ⬝ᵥ BB r r2 B = v := by
    simp only [BB, fB, dotProduct_sum, dotProduct_smul, hM]
    simp [Fin.sum_univ_four, Fin.sum_univ_eight]; field_simp
  have := fib_eq (fun y : m → K => y ⬝ᵥ BB r r2 B) (fun x y => by simp) M
  simp only [e, zero_dotProduct] at this
  convert this
end CausalProvers

end KeccakPayment
#print axioms KeccakPayment.chi_hint_equations
#print axioms KeccakPayment.hint_equations_cover
#print axioms KeccakPayment.chi_cover
#print axioms KeccakPayment.two_rounds
#print axioms KeccakPayment.two_rounds_deg
#print axioms KeccakPayment.one_hint
#print axioms KeccakPayment.one_hint_comb
#print axioms KeccakPayment.three_tight
#print axioms KeccakPayment.polar
#print axioms KeccakPayment.copies_claim
#print axioms KeccakPayment.phi_root
#print axioms KeccakPayment.lau_mid
#print axioms KeccakPayment.lau_eval
#print axioms KeccakPayment.laurent_sound
#print axioms KeccakPayment.syndrome_uniform
#print axioms KeccakPayment.step_one_bits
#print axioms KeccakPayment.step_sixteen_bits
#print axioms KeccakPayment.packed_word_bound
#print axioms KeccakPayment.hint_fold_bound
#print axioms KeccakPayment.bivariate_fold_bound
#print axioms KeccakPayment.univariate_fold_bound
#print axioms KeccakPayment.ratio_check_bound
#print axioms KeccakPayment.transpose_bound
#print axioms KeccakPayment.two_round_rank_free
#print axioms KeccakPayment.two_round_rank_layout
#print axioms KeccakPayment.two_round_view
#print axioms KeccakPayment.two_round_uniform
#print axioms KeccakPayment.two_round_hides
#print axioms KeccakPayment.triangular
#print axioms KeccakPayment.columns
#print axioms KeccakPayment.two_round_causal
#print axioms KeccakPayment.run_unique
#print axioms KeccakPayment.causal_law
#print axioms KeccakPayment.table_check_sound
#print axioms KeccakPayment.table_check_test
#print axioms KeccakPayment.table_check_game
#print axioms KeccakPayment.unblinded_check_fails
