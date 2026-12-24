import MaskedHiding.LeafRoundDefs
import MaskedHiding.TopMultilinear
open Finset Classical
noncomputable section
namespace MaskedHiding.LeafRounds
open Top (two0)
variable {K : Type} [Field K] {n : ℕ} {D : Fin n → Type} [∀ t, Fintype (D t)]
  (w : ∀ t, K × K → D t → K) (x : Fin n → K × K) (T : (∀ t, D t) → K) (i : ∀ t, D t)

theorem prod_delta (i i' : ∀ t, D t) : (∏ t, if i' t = i t then (1:K) else 0) = if i' = i then 1 else 0 := by
  rw [prod_ite_zero]; simp [funext_iff]
theorem fold_zero : fold w x 0 T i = T i := by simp [fold, prod_delta]
theorem fold_full : fold w x n T i = ∑ i', (∏ t, w t (x t) (i' t)) * T i' := by simp [fold]
theorem fold_congr {x' : Fin n → K × K} {j : ℕ} (h : ∀ t : Fin n, t.val < j → x t = x' t) :
    fold w x j = fold w x' j := by
  funext T i; unfold fold
  refine sum_congr rfl fun i' _ => congrArg (· * _) (prod_congr rfl fun t _ => ?_)
  split_ifs with k
  · rw [h t k]
  all_goals rfl
theorem fold_succ (t : Fin n) : fold w x (t + 1) T i
    = ∑ d, w t (x t) d * fold w x t T (Function.update i t d) := by
  simp only [fold, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun i' _ => ?_
  simp only [← mul_assoc, ← sum_mul]; congr 1
  simp only [← mul_prod_erase univ _ (mem_univ t), lt_irrefl, if_false, Function.update_self,
    Nat.lt_succ_self, if_true, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ]
  congr 1
  refine prod_congr rfl fun u hu => ?_
  have k := (mem_erase.mp hu).1
  have : (u.val < t + 1) ↔ u.val < t := by have := Fin.val_ne_of_ne k; omega
  simp only [this, Function.update_of_ne k]
theorem fold_upd (t : Fin n) (y) : fold w (Function.update x t y) (t + 1) T i
    = ∑ d, w t y d * fold w x t T (Function.update i t d) := by
  rw [fold_succ, Function.update_self, fold_congr w (x' := x) _ fun u k =>
    Function.update_of_ne (by rintro rfl; omega) _ _]
theorem fold_pt (t : Fin n) [DecidableEq (D t)] (y d κ) (h : ∀ d', w t y d' = if d' = d then κ else 0) :
    fold w (Function.update x t y) (t + 1) T i = κ * fold w x t T (Function.update i t d) := by
  simp [fold_upd, h]

variable (z : ∀ t, D t) (o : ∀ t, D t → K)
theorem rest_zero : rest z o 0 T = ∑ i : ∀ t, D t, (∏ t, o t (i t)) * T i := by simp [rest]
theorem rest_full : rest z o n T = T z := by simp [rest, prod_delta]
theorem rest_succ (t : Fin n) : rest z o t T
    = ∑ d, rest z o (t + 1) fun i => o t d * T (Function.update i t d) := by
  have iv : Function.Involutive fun p : D t × (∀ t, D t) => (p.2 t, Function.update p.2 t p.1) :=
    fun p => by simp
  unfold rest
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp iv.toPerm, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.Involutive.coe_toPerm, Function.update_idem, Function.update_eq_self,
    ← mul_prod_erase univ _ (mem_univ t), lt_irrefl, if_false, Function.update_self,
    Nat.lt_succ_self, if_true, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ]
  rw [mul_comm (o t _), mul_assoc]
  congr 1
  refine prod_congr rfl fun u hu => ?_
  have k := (mem_erase.mp hu).1
  have : (u.val < t + 1) ↔ u.val < t := by have := Fin.val_ne_of_ne k; omega
  simp only [this, Function.update_of_ne k]

def Dg (d : ℕ × ℕ) (f : K × K → K) : Prop := f ∈ Submodule.span K (Set.range (mono (K := K) (d := d)))
theorem Dg.mono' (d : ℕ × ℕ) {a b : ℕ} (ha : a ≤ d.1) (hb : b ≤ d.2) :
    Dg d fun y : K × K => y.1 ^ a * y.2 ^ b :=
  Submodule.subset_span ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), rfl⟩
theorem Dg.add {d} {f g : K × K → K} (a : Dg d f) (b : Dg d g) : Dg d fun y => f y + g y := add_mem a b
theorem Dg.cmul {d} {f : K × K → K} (k : K) (a : Dg d f) : Dg d fun y => k * f y := Submodule.smul_mem _ k a
theorem Dg.mulc {d} {f : K × K → K} (k : K) (a : Dg d f) : Dg d fun y => f y * k := by
  simpa only [mul_comm] using a.cmul k
theorem Dg.sum {d} {ι : Type} (s : Finset ι) {f : ι → K × K → K} (a : ∀ i ∈ s, Dg d (f i)) :
    Dg d fun y => ∑ i ∈ s, f i y := by
  have := Submodule.sum_mem _ a
  rwa [show ∑ i ∈ s, f i = fun y => ∑ i ∈ s, f i y from funext fun y => by simp] at this
theorem Dg.mul {d d' e} {f g : K × K → K} (a : Dg d f) (b : Dg d' g) (h1 : d.1 + d'.1 ≤ e.1)
    (h2 : d.2 + d'.2 ≤ e.2) : Dg e fun y => f y * g y := by
  obtain ⟨p, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp a
  obtain ⟨q, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul_sum]
  refine .sum _ fun i _ => .sum _ fun j _ => ?_
  have := (Dg.mono' (K := K) e (a := i.1 + j.1) (b := i.2 + j.2) (by omega) (by omega)).cmul (p i * q j)
  convert this using 2; simp only [mono]; ring
theorem Dg.le {d e} {f : K × K → K} (a : Dg d f) (h1 : d.1 ≤ e.1) (h2 : d.2 ≤ e.2) : Dg e f := by
  simpa using a.mul (Dg.mono' (0, 0) le_rfl le_rfl) h1 h2
theorem Dg.poly (p : Polynomial K) {a : ℕ} (h : p.natDegree ≤ a) : Dg (a, 0) fun y : K × K => p.eval y.1 := by
  simp only [Polynomial.eval_eq_sum_range]
  exact .sum _ fun i m => by
    simpa using (Dg.mono' (K := K) (a, 0) (a := i) (b := 0) (by simp at m ⊢; omega) le_rfl).cmul (p.coeff i)
theorem fold_dg {d} (t : Fin n) (h : ∀ k, Dg d fun y => w t y k) :
    Dg d fun y => fold w (Function.update x t y) (t + 1) T i := by
  simp only [fold_upd]; exact .sum _ fun k _ => (h k).mulc _

variable [Algebra (ZMod 2) K] (P : Phase K D) (val : ℕ → (Fin n → K × K) → (∀ t, D t) → K)
theorem round_id {d} {f : K × K → K} (h : Dg d f) (t : Fin n) (h1 : ∑ k, P.aw t k = 1) :
    ∑ e : {e : Mo d // e ≠ 0}, P.fac x t e.1 * cof d f e.1 = f (x t) + ∑ k, P.aw t k * f (P.pt t k) := by
  have ex := (Submodule.mem_span_range_iff_exists_fun K).mp h
  have e : ∀ y, f y = ∑ e, cof d f e * mono e y := fun y => by
    rw [cof, dif_pos ex]; simpa using (congrFun ex.choose_spec y).symm
  have z : P.fac x t (0 : Mo d) = 0 := by
    simp only [Phase.fac, mono, Prod.fst_zero, Prod.snd_zero, Fin.val_zero, pow_zero, mul_one, h1]
    linear_combination two0 (K := K)
  have := Fintype.sum_eq_add_sum_subtype_ne (fun e => P.fac x t e * cof d f e) (0 : Mo d)
  rw [z, zero_mul, zero_add] at this
  rw [← this]
  generalize cof d f = cf at e
  simp only [e, Phase.fac, add_mul, sum_add_distrib, sum_mul, mul_sum]
  rw [sum_comm]
  congr 1
  · exact sum_congr rfl fun _ _ => mul_comm _ _
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem tele (C : ℕ → K) (m : ℕ) : ∑ t ∈ range m, (C (t + 1) + C t) = C m + C 0 := by
  induction m with
  | zero => simp; linear_combination -C 0 * two0 (K := K)
  | succ m ih => rw [sum_range_succ, ih]; linear_combination C m * two0 (K := K)

theorem phase_sum (dg : Fin n → ℕ × ℕ) (h1 : ∀ t, ∑ k, P.aw t k = 1)
    (hd : ∀ t i, Dg (dg t) fun y => val (t + 1) (Function.update x t y) i)
    (hp : ∀ t k i, P.aw t k * val (t + 1) (Function.update x t (P.pt t k)) i
      = P.o t k * val t x (Function.update i t k)) :
    ∑ t, ∑ e : {e : Mo (dg t) // e ≠ 0}, P.fac x t e.1 * cof (dg t) (P.h val x t) e.1
      = val n x P.z + ∑ i : ∀ t, D t, (∏ t, P.o t (i t)) * val 0 x i := by
  rw [← rest_full (val n x) P.z P.o, ← rest_zero (val 0 x) P.z P.o,
    ← tele (fun j => rest P.z P.o j (val j x)) n, ← Fin.sum_univ_eq_sum_range
      (fun t => rest P.z P.o (t + 1) (val (t + 1) x) + rest P.z P.o t (val t x))]
  refine sum_congr rfl fun t _ => ?_
  rw [round_id x P (f := P.h val x t) (Dg.sum _ fun i _ => (hd t i).cmul _) t (h1 t), rest_succ (val t x) P.z P.o t]
  simp only [Phase.h, Function.update_eq_self, rest, mul_sum, ← hp]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end MaskedHiding.LeafRounds
