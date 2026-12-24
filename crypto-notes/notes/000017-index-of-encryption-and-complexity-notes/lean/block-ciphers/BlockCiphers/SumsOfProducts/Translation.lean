import Mathlib
import BlockCiphers.Statements.SumsOfProducts
import BlockCiphers.SumsOfProducts.NumberOnTheForehead.ForeheadFormOfFormulas

/-! The formulas, sums and products of the statement, in the terms of the library. -/

open scoped Classical

namespace BlockCiphers.SumsOfProducts
open Statements (Formula)

def bin {ι : Type} {d : Nat} (θ : Fin 4) (l r : Notions.Threshold ι 2 d) : Notions.Threshold ι 2 (d + 1) :=
  .gate θ fun j => if j = 0 then l else r

theorem card_two (u : Fin 2 → Fin 2) :
    (Finset.univ.filter fun j : Fin 2 => @Eq (ZMod 2) (u j) 1).card = (u 0).val + (u 1).val := by
  rw [Finset.card_filter, Fin.sum_univ_two]
  have : ∀ v : Fin 2, (if @Eq (ZMod 2) v 1 then 1 else 0) = v.val := fun v => by
    match v with
    | 0 => exact ite_eq_right (by decide : ¬ @Eq (Fin 2) 0 1)
    | 1 => exact ite_eq_left rfl
  exact congrArg₂ (· + ·) (by convert this (u 0)) (by convert this (u 1))

theorem gate_val {ι : Type} {d : Nat} (θ : Fin 4) (g : Fin 2 → Notions.Threshold ι 2 d) (x : ι → Fin 2) :
    @Eq (Fin 2) ((Notions.Threshold.gate θ g).val x)
      (if θ.val ≤ Fin.val (n := 2) ((g 0).val x) + Fin.val (n := 2) ((g 1).val x) then 1 else 0) := by
  rw [← card_two fun j => (g j).val x]
  exact if_congr (by congr!) rfl rfl

/-- A formula of depth d, followed by any map u on bits, is a complete threshold formula of depth 2d. -/
theorem full {n : Nat} (φ : Formula n) : ∀ d, φ.depth ≤ d → ∀ u : Fin 2 → Fin 2,
    ∃ T : Notions.Threshold (Fin n) 2 (2 * d), ∀ x : Fin n → Fin 2, @Eq (Fin 2) (T.val x) (u (φ.val x)) := by
  have up {k : Nat} {f : (Fin n → Fin 2) → Fin 2} (h : ∃ T : Notions.Threshold (Fin n) 2 0, ∀ x : Fin n → Fin 2, @Eq (Fin 2) (T.val x) (f x)) :
      ∃ T : Notions.Threshold (Fin n) 2 k, ∀ x : Fin n → Fin 2, @Eq (Fin 2) (T.val x) (f x) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      obtain ⟨T, h⟩ := ih
      refine ⟨.gate (1 : Fin 4) fun _ => T, fun x => (gate_val _ _ x).trans ?_⟩
      rw [h]; generalize f x = v; revert v; decide
  induction φ with
  | var i =>
    intro d _ u
    refine up ⟨.leaf (if u 0 = u 1 then none else some i) (u 0), fun x => ?_⟩
    have : ∀ a b v : Fin 2, (if a = b then 0 else v) + a = if v = 0 then a else b := by decide
    have hv : ∀ v : Fin 2, u v = if v = 0 then u 0 else u 1 := fun v => by match v with | 0 => rfl | 1 => rfl
    show _ = u (x i)
    rw [hv (x i), ← this]
    by_cases e : u 0 = u 1
    · rw [ite_eq_left e, ite_eq_left e]; rfl
    · rw [ite_eq_right e, ite_eq_right e]; rfl
  | const c => intro d _ u; exact up ⟨.leaf none (u c), fun x => zero_add (u c : ZMod 2)⟩
  | gate f a b iha ihb =>
    intro d hd u
    obtain _ | d := d
    · exact absurd hd (by simp [Statements.Formula.depth])
    have ha : a.depth ≤ d := by simp only [Statements.Formula.depth] at hd; omega
    have hb : b.depth ≤ d := by simp only [Statements.Formula.depth] at hd; omega
    obtain ⟨a0, h0⟩ := iha d ha (· + 1); obtain ⟨a1, h1⟩ := iha d ha id
    obtain ⟨b0, k0⟩ := ihb d hb fun v => u (f 0 v); obtain ⟨b1, k1⟩ := ihb d hb fun v => u (f 1 v)
    refine ⟨bin 1 (bin 2 a0 b0) (bin 2 a1 b1), fun x => ?_⟩
    have v {d : Nat} (θ : Fin 4) (l r : Notions.Threshold (Fin n) 2 d) : @Eq (Fin 2) ((bin θ l r).val x)
      (if θ.val ≤ Fin.val (n := 2) (l.val x) + Fin.val (n := 2) (r.val x) then 1 else 0) := gate_val θ _ x
    refine (v _ _ _).trans ?_
    rw [v, v, h0, h1, k0, k1]
    show _ = u (f (a.val x) (b.val x))
    generalize b.val x = w
    have : ∀ v : Fin 2, u (f v w) = if v = 0 then u (f 0 w) else u (f 1 w) := fun v => by match v with | 0 => rfl | 1 => rfl
    rw [this (a.val x)]
    generalize a.val x = v; generalize u (f 0 w) = p; generalize u (f 1 w) = q
    revert v p q; decide

theorem size_le (d : Nat) {n : Nat} (pos : n ≠ 0) : (2 + 2) ^ (2 * (d * n.log2)) ≤ n ^ (4 * d) := by
  have e : (2 + 2) ^ (2 * (d * n.log2)) = (2 ^ n.log2) ^ (4 * d) := by
    rw [show 2 + 2 = 2 ^ 2 from rfl, ← Nat.pow_mul, ← Nat.pow_mul]
    congr 1; rw [Nat.mul_comm n.log2, Nat.mul_assoc]; omega
  rw [e]
  exact Nat.pow_le_pow_left (Nat.log2_self_le pos) _

noncomputable section
open Filter Pke

theorem sum_eq : ∀ (N : Nat) (g : Fin N → F2), @Eq F2 (Statements.sum N g) (∑ j, g j)
  | 0, g => by rw [Fin.sum_univ_zero]; exact Fin.foldl_zero ..
  | N + 1, g => by rw [Fin.sum_univ_castSucc, ← sum_eq N]; exact Fin.foldl_succ_last ..

theorem prod_eq : ∀ (N : Nat) (g : Fin N → F2), @Eq F2 (Statements.prod N g) (∏ j, g j)
  | 0, g => by rw [Fin.prod_univ_zero]; exact Fin.foldl_zero ..
  | N + 1, g => by rw [Fin.prod_univ_castSucc, ← prod_eq N]; exact Fin.foldl_succ_last ..

/-- A sum of products of tables, with its summands numbered by q, evaluated at x. -/
theorem sum_prod_apply {I Ω : Type} [Fintype I] {N T : Nat} (q : Fin N ≃ I) (g : I → Fin T → Ω → F2) (x : Ω) :
    @Eq F2 (Statements.sum N fun j => Statements.prod T fun v => g (q j) v x) ((∑ i, ∏ v, g i v) x) := by
  have value : (∑ i, ∏ v, g i v) x = ∑ i, ∏ v, g i v x := by simp only [Finset.sum_apply, Finset.prod_apply]
  exact (sum_eq _ _).trans ((Finset.sum_congr rfl fun j _ => prod_eq _ _).trans
    ((Equiv.sum_comp q fun i => ∏ v, g i v x).trans value.symm))

/-- The greatest u with u^(k + 1) ≤ n^k. -/
def root (k n : Nat) : Nat := Nat.nthRoot (k + 1) (n ^ k)

theorem root_le (k n : Nat) : root k n ^ (k + 1) ≤ n ^ k := (Nat.le_nthRoot_iff k.succ_ne_zero).1 (Nat.le_refl _)

theorem low_root (k : Nat) : LowExp (root k) ((k : ℝ) * 1 / (k + 1 : ℕ)) := (LowExp.id.pow k).nthRoot k.succ_pos

theorem le_root {k : Nat} (pos : 0 < k) : ∀ᶠ n : ℕ in atTop, n ^ (k - 1) ≤ root k n ^ k := by
  refine (UpExp.id.pow (k - 1)).eventually_le ((low_root k).pow k) ?_
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← mul_div_assoc, lt_div_iff₀ (Nat.cast_pos.2 (Nat.succ_pos _))]
  push_cast
  nlinarith

end
end BlockCiphers.SumsOfProducts
