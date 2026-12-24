import VrfRefine.Rotatable.Proof.Abs
import Vrf.Transparency.Main.List
/-! # Tables over the cube, by number -/
noncomputable section
namespace VrfRefine.Rotatable
open Vrf.Transparency Vrf.Transparency.Bytes Vrf.Math.Sumcheck Finset Function

/-- The weight of vertex i among n variables, and the weighted sum of a table. -/
def wn (a : ℕ → Bool → K) (n i : ℕ) : K := ∏ k ∈ range n, a k (i.testBit k)
def ws (a : ℕ → Bool → K) (n : ℕ) (f : ℕ → K) : K := ∑ i ∈ range (2 ^ n), wn a n i * f i
def eqs (p : ℕ → K) : ℕ → Bool → K := fun k => eq1 (p k)
def from' {β : Type} (p : ℕ → β) (a : ℕ) : ℕ → β := fun k => p (a + k)
/-- The extension of the table f at the point p, and the table with its first k variables fixed. -/
abbrev ml (n : ℕ) (p f : ℕ → K) : K := ws (eqs p) n f
def pf (k : ℕ) (p f : ℕ → K) (i : ℕ) : K := ml k p fun lo => f (lo + 2 ^ k * i)
def vtx (n i : ℕ) : Fin n → Bool := fun k => i.testBit k

theorem sum_range_mul {M : Type} [AddCommMonoid M] (A B : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (A * B), f i = ∑ hi ∈ range B, ∑ lo ∈ range A, f (lo + A * hi) := by
  induction B with
  | zero => simp
  | succ B ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]; simp only [Nat.add_comm]
theorem wn_split (a : ℕ → Bool → K) (m n : ℕ) {lo : ℕ} (h : lo < 2 ^ m) (hi : ℕ) :
    wn a (m + n) (lo + 2 ^ m * hi) = wn a m lo * wn (from' a m) n hi := by
  rw [wn, prod_range_add, Nat.add_comm lo]
  congr 1 <;> refine prod_congr rfl fun k hk => ?_
  · rw [Nat.testBit_two_pow_mul_add _ h, if_pos (mem_range.1 hk)]
  · rw [Nat.testBit_two_pow_mul_add _ h, if_neg (by omega), Nat.add_sub_cancel_left]; rfl
theorem ws_split (a : ℕ → Bool → K) (m n : ℕ) (f : ℕ → K) :
    ws a (m + n) f = ws (from' a m) n fun hi => ws a m fun lo => f (lo + 2 ^ m * hi) := by
  simp only [ws, pow_add, sum_range_mul, mul_sum]
  exact sum_congr rfl fun hi _ => sum_congr rfl fun lo h => by rw [wn_split a m n (mem_range.1 h)]; ring
theorem wn_congr {a b : ℕ → Bool → K} {n : ℕ} (h : ∀ k < n, a k = b k) (i : ℕ) : wn a n i = wn b n i :=
  prod_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]
theorem ws_congr {a b : ℕ → Bool → K} {n : ℕ} {f g : ℕ → K} (h : ∀ k < n, a k = b k) (h' : ∀ i < 2 ^ n, f i = g i) :
    ws a n f = ws b n g := sum_congr rfl fun i hi => by rw [wn_congr h, h' i (mem_range.1 hi)]
theorem ml_congr {p q f g : ℕ → K} {n : ℕ} (h : ∀ k < n, p k = q k) (h' : ∀ i < 2 ^ n, f i = g i) : ml n p f = ml n q g :=
  ws_congr (fun k hk => by rw [eqs, eqs, h k hk]) h'
@[simp] theorem ws_zero (a : ℕ → Bool → K) (f : ℕ → K) : ws a 0 f = f 0 := by simp [ws, wn]
theorem ws_one (a : ℕ → Bool → K) (f : ℕ → K) : ws a 1 f = a 0 false * f 0 + a 0 true * f 1 := by
  simp [ws, wn, sum_range_succ]
theorem ws_add (a : ℕ → Bool → K) (n : ℕ) (f g : ℕ → K) : ws a n (fun i => f i + g i) = ws a n f + ws a n g := by
  simp [ws, mul_add, sum_add_distrib]
theorem ws_mul (a : ℕ → Bool → K) (n : ℕ) (c : K) (f : ℕ → K) : ws a n (fun i => c * f i) = c * ws a n f := by
  simp [ws, mul_sum, mul_left_comm]
theorem ws_sum {β : Type} (a : ℕ → Bool → K) (n : ℕ) (s : Finset β) (f : β → ℕ → K) :
    ws a n (fun i => ∑ b ∈ s, f b i) = ∑ b ∈ s, ws a n (f b) := by
  simp only [ws, mul_sum]; exact sum_comm
theorem ws_succ (a : ℕ → Bool → K) (n : ℕ) (f : ℕ → K) : ws a (n + 1) f =
    a 0 false * ws (from' a 1) n (fun i => f (2 * i)) + a 0 true * ws (from' a 1) n fun i => f (2 * i + 1) := by
  rw [Nat.add_comm n, ws_split, ← ws_mul, ← ws_mul, ← ws_add]
  simp [ws_one, Nat.add_comm]
@[simp] theorem pf_zero (p f : ℕ → K) : pf 0 p f = f := by funext i; simp [pf]
theorem two_zero : (2 : K) = 0 := CharTwo.two_eq_zero
theorem pf_succ (k : ℕ) (p f : ℕ → K) (i : ℕ) :
    pf (k + 1) p f i = pf k p f (2 * i) + p k * (pf k p f (2 * i) + pf k p f (2 * i + 1)) := by
  rw [pf, ml, ws_split, ws_one]
  simp only [pf, from', eqs, eq1_true, eq1_false, Nat.add_zero, Nat.mul_zero, Nat.mul_one]
  rw [show (fun lo => f (lo + 2 ^ k * (2 * i + 1))) = fun lo => f (lo + 2 ^ k + 2 ^ (k + 1) * i) by funext lo; congr 1; ring,
    show (fun lo => f (lo + 2 ^ k * (2 * i))) = fun lo => f (lo + 2 ^ (k + 1) * i) by funext lo; congr 1; ring]
  linear_combination (-p k * ml k p fun lo => f (lo + 2 ^ (k + 1) * i)) * two_zero
theorem pf_congr {p q : ℕ → K} {k : ℕ} (h : ∀ j < k, p j = q j) (f : ℕ → K) : pf k p f = pf k q f :=
  funext fun _ => ml_congr h fun _ _ => rfl
theorem ml_one (n : ℕ) (p : ℕ → K) : ml n p (fun _ => 1) = 1 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih => rw [ml, ws_succ, show ws (from' (eqs p) 1) n (fun _ => 1) = 1 from ih (from' p 1)]; simp [eqs]
theorem ml_vertex (n : ℕ) {i : ℕ} (h : i < 2 ^ n) (f : ℕ → K) : ml n (fun k => bit (i.testBit k)) f = f i := by
  induction n generalizing i f with
  | zero => obtain rfl : i = 0 := by simpa using h
            simp
  | succ n ih =>
    have e : from' (eqs fun k => (bit (i.testBit k) : K)) 1 = eqs fun k => bit ((i / 2).testBit k) := by
      funext k; simp only [from', eqs, Nat.add_comm 1 k, Nat.testBit_succ]
    have ih := @ih (i / 2) (by omega)
    simp only [ml] at ih
    rw [ml, ws_succ, e, ih, ih]
    rcases Nat.mod_two_eq_zero_or_one i with c | c <;> simp [eqs, c] <;> congr 1 <;> omega

/-! ## The model's sums -/
theorem num_testBit {n : ℕ} (i : Fin n → Bool) (k : Fin n) : (Vrf.Transparency.num i).val.testBit k = i k := by
  have := congrFun (finFunctionFinEquiv.symm_apply_apply fun k => finTwoEquiv.symm (i k)) k
  have e : ((Vrf.Transparency.num i).val / 2 ^ k.val % 2) = (finTwoEquiv.symm (i k)).val := congrArg Fin.val this
  rw [Nat.testBit_eq_decide_div_mod_eq, e]; cases i k <;> rfl
theorem vtx_num {n : ℕ} (i : Fin n → Bool) : vtx n (Vrf.Transparency.num i) = i := funext (num_testBit i)
theorem num_vtx {n i : ℕ} (h : i < 2 ^ n) : (Vrf.Transparency.num (vtx n i)).val = i := by
  rw [show vtx n i = Vrf.Transparency.num.symm ⟨i, h⟩ by rw [← vtx_num (Vrf.Transparency.num.symm _), Equiv.apply_symm_apply],
    Equiv.apply_symm_apply]
theorem sum_cube {n : ℕ} (f : (Fin n → Bool) → K) : ∑ i, f i = ∑ i ∈ range (2 ^ n), f (vtx n i) := by
  rw [sum_range, ← Vrf.Transparency.num.sum_comp]; simp only [vtx_num]
theorem eqw_vtx {n : ℕ} (r : Fin n → K) (i : ℕ) : eqw r (vtx n i) = wn (eqs (read r)) n i := by
  rw [wn, prod_range]; exact prod_congr rfl fun k _ => by simp [eqs, Bytes.read, vtx]
theorem mle_eq {n : ℕ} (f : (Fin n → Bool) → K) (r : Fin n → K) : mle f r = ml n (read r) fun i => f (vtx n i) := by
  rw [mle, sum_cube]; simp only [eqw_vtx]; rfl
/-- The point with the first k coordinates of x and then the bits of i. -/
def pt {n : ℕ} (k : ℕ) (x : Fin n → K) (i : ℕ) : Fin n → K := fun l => if l.val < k then x l else bit (i.testBit (l - k))
theorem part_later {n : ℕ} (a : ℕ → Bool → K) (F : (Fin n → K) → K) (m : ℕ) : ∀ k x, k + m = n →
    part (fun j : Fin n => a j) (later n k) F x = ws (from' a k) m fun i => F (pt k x i) := by
  induction m with
  | zero =>
    intro k x h
    rw [later_end (by omega), part_empty, ws_zero]; congr 1; funext l; rw [pt, if_pos (by omega)]
  | succ m ih =>
    intro k x h
    have e : ∀ (b : Bool) i, pt (k + 1) (update x ⟨k, by omega⟩ (bit b)) i = pt k x (2 * i + b.toNat) := fun b i => by
      funext l; unfold pt
      rcases lt_trichotomy l.val k with c | c | c
      · rw [if_pos (by omega), if_pos c, update_of_ne (by simp [Fin.ext_iff]; omega)]
      · subst c
        cases b <;> simp
      · rw [if_neg (by omega), if_neg (by omega), show l.val - k = l.val - (k + 1) + 1 by omega, Nat.testBit_succ]
        congr 2; cases b <;> simp; omega
    have e0 := e false; have e1 := e true
    simp only [bit_true, bit_false, Bool.toNat_true, Bool.toNat_false, Nat.add_zero] at e0 e1
    have : from' (from' a k) 1 = from' a (k + 1) := by funext j; simp [from', Nat.add_assoc]
    rw [later_succ (⟨k, by omega⟩ : Fin n), part_insert _ _ _ (not_mem_later _), Vrf.Math.Sumcheck.round, Vrf.Math.Sumcheck.round, ih _ _ (by simp; omega),
      ih _ _ (by simp; omega), ws_succ, this]
    simp only [e0, e1]; rfl
theorem ml_pt {n k m : ℕ} (h : k + m = n) (x : Fin n → K) {i : ℕ} (hi : i < 2 ^ m) (f : ℕ → K) :
    ml n (read (pt k x i)) f = pf k (read x) f i := by
  subst h
  rw [ml, ws_split, ← ml_vertex m hi (pf k (read x) f)]
  refine ws_congr (fun j hj => ?_) fun i _ => ml_congr (fun j hj => ?_) fun _ _ => rfl
  · simp [from', eqs, Bytes.read, pt, hj]
  · simp [Bytes.read, pt, hj, show j < k + m by omega]

/-! ## Rounds -/
/-- A table at 0, at 1, or its slope, in the first variable. -/
def cut (d : ℕ) (f : ℕ → K) (i : ℕ) : K := if d = 0 then f (2 * i) else if d = 1 then f (2 * i + 1) else f (2 * i) + f (2 * i + 1)
/-- The polynomial of round k at 0, 1 or ∞, for a sum of G products with m variables to come. -/
def rd (a : ℕ → Bool → K) (G : ℕ) (A B : ℕ → ℕ → K) (p : ℕ → K) (k m d : ℕ) : K :=
  ws (from' a (k + 1)) m fun i => ∑ g ∈ range G, cut d (pf k p (A g)) i * cut d (pf k p (B g)) i
section
variable {n : ℕ} (a : ℕ → Bool → K) {G : ℕ} {A B : ℕ → ℕ → K} {F : (Fin n → K) → K}
  (hF : ∀ y, F y = ∑ g ∈ range G, ml n (read y) (A g) * ml n (read y) (B g)) (x : Fin n → K) (k : Fin n) {m : ℕ} (h : k + 1 + m = n)
include hF h
theorem round_eq (T : K) : round (fun j : Fin n => a j) (later n (k + 1)) F x k T = rd a G A B (read x) k m 0 +
    T * (rd a G A B (read x) k m 0 + rd a G A B (read x) k m 1 + rd a G A B (read x) k m 2 + T * rd a G A B (read x) k m 2) := by
  rw [Vrf.Math.Sumcheck.round, part_later a F m _ _ h]
  simp only [rd, ← ws_add, ← ws_mul]
  refine ws_congr (fun _ _ => rfl) fun i hi => ?_
  have e : ∀ f, pf k (read (update x k T)) f = pf k (read x) f := pf_congr fun j hj => by
    simp [Bytes.read, show j < n by omega, update_of_ne (show (⟨j, by omega⟩ : Fin n) ≠ k by simp [Fin.ext_iff]; omega)]
  have e' : read (update x k T) k = T := by simp [Bytes.read]
  simp only [hF, ml_pt h _ hi, pf_succ, e, e', mul_sum, ← sum_add_distrib, cut]
  refine sum_congr rfl fun g _ => ?_
  simp only [if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  generalize pf k _ (A g) (2 * i) = a0, pf k _ (A g) (2 * i + 1) = a1, pf k _ (B g) (2 * i) = b0, pf k _ (B g) (2 * i + 1) = b1
  linear_combination (-T * a1 * b1) * two_zero
theorem round_coeff : let q := poly 2 (round (fun j : Fin n => a j) (later n (k + 1)) F x k)
    q.coeff 0 = rd a G A B (read x) k m 0 ∧
    q.coeff 1 = rd a G A B (read x) k m 0 + rd a G A B (read x) k m 1 + rd a G A B (read x) k m 2 ∧
    q.coeff 2 = rd a G A B (read x) k m 2 := by
  have := round_eq a hF x k h
  generalize rd a G A B (read x) k m 0 + rd a G A B (read x) k m 1 + rd a G A B (read x) k m 2 = c1 at *
  generalize rd a G A B (read x) k m 0 = c0, rd a G A B (read x) k m 2 = c2 at *
  rw [poly_unique (p := Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0)
    (by rw [Vrf.Math.Gf.card]; norm_num) Polynomial.natDegree_quadratic_le fun t => by rw [this]; simp; ring]
  simp [Polynomial.coeff_X, Polynomial.coeff_C]
theorem part_eq : part (fun j : Fin n => a j) (later n k) F x =
    a k false * rd a G A B (read x) k m 0 + a k true * rd a G A B (read x) k m 1 := by
  rw [later_succ, part_insert _ _ _ (not_mem_later _), round_eq a hF x k h, round_eq a hF x k h]
  linear_combination (a k true * (rd a G A B (read x) k m 0 + rd a G A B (read x) k m 2)) * two_zero
end
end VrfRefine.Rotatable
