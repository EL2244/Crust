import QuotientStep
import Folding
open Finset Polynomial TileQuotient TableFolding
namespace TileMembership
variable {K P : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype P] [DecidableEq P]

open Classical in
/-- Soundness of the quotient step and the folds, interactive coins (S, gamma, rho), one committed vector (W, z, q), true table:
error <= C(l(n+1)-1,t)/C(|P|,t) + (1 + sum (|S_l| - 1))/|K|. Binary folds: |S_l| = 2. -/
theorem qc_sound (pt : P → K) (hpt : Function.Injective pt) (l n t : ℕ) (hl : 0 < l) (z : K)
    (f : List K → K[X]) (e : List K) (lv : List (Finset K × K)) (E W q : K[X])
    (hE : E.degree < l) (hW : W.degree < l) (hq : q.degree < (l * n : ℕ))
    (hd : (f (lv.map Prod.snd ++ e)).degree < (l * (n + 1) : ℕ))
    (hf : X ^ l - C z ∣ f (lv.map Prod.snd ++ e) - E) (h : W ≠ E)
    (st : Finset P × (P → K) → List K → K[X]) :
    (((powersetCard t (univ : Finset P) ×ˢ (univ : Finset (P → K))) ×ˢ (univ : Finset (Fin lv.length → K))).filter
      fun u => Acc e lv (fun b => ∑ p ∈ u.1.1, u.1.2 p * (f b).eval (pt p))
        (∑ p ∈ u.1.1, u.1.2 p * (W + (X ^ l - C z) * q).eval (pt p)) (st u.1) u.2).card * Fintype.card K
      ≤ ((l * (n + 1) - 1).choose t * Fintype.card K
          + (Fintype.card P).choose t * (1 + (lv.map fun p => p.1.card - 1).sum))
        * Fintype.card (P → K) * Fintype.card K ^ lv.length := by
  have h1 := qc_sample_sound pt hpt l n t hl z _ E W q hE hW hq hd hf h
  set B := (lv.map fun p => p.1.card - 1).sum with hB
  set k := Fintype.card K with hk
  rw [card_filter, sum_product, sum_mul]
  calc _ ≤ ∑ a ∈ powersetCard t (univ : Finset P) ×ˢ (univ : Finset (P → K)),
        ((if ∑ p ∈ a.1, a.2 p * (W + (X ^ l - C z) * q).eval (pt p)
            = ∑ p ∈ a.1, a.2 p * (f (lv.map Prod.snd ++ e)).eval (pt p) then k ^ lv.length * k else 0)
          + B * k ^ lv.length) := by
        apply sum_le_sum
        intro a _
        rw [← card_filter]
        split_ifs with c
        · refine le_trans (Nat.mul_le_mul_right _ ((card_le_univ _).trans ?_)) (Nat.le_add_right _ _)
          simp [hk]
        · rw [zero_add]
          convert fold_chain e lv (fun b => ∑ p ∈ a.1, a.2 p * (f b).eval (pt p)) _ (st a) c
    _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, card_product,
          card_powersetCard, card_univ, card_univ, mul_comm (k ^ lv.length) k, ← mul_assoc]
        refine (Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) _).trans (le_of_eq ?_)
        ring
end TileMembership
#print axioms TileMembership.qc_sound
