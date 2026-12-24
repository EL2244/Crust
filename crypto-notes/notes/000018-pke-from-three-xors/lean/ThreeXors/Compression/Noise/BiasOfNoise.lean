import ThreeXors.Compression.Noise.ThinnessOfNoise
import Foundations.Prob.Products
import Foundations.Prob.XorLemma

/-! # The bias of the noise

A form of Lemma 13.11(b) for a fixed argument (`ex_sign_block`). The proof adds uniform constants to the masks and to
the tables of the frames. This does not change their distribution, and it shows that at each point the factors of all
products are independent uniform bits. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise.Chart

open Pke.Keys

variable {X G : Type} {A B : Chart X G} {g₀ : G}

/-- The family in which the two masks of each noise product are the constants `t`, and all other tables are 0. -/
private def constantMasks (one : ∀ l, 1 ∈ A.B l) (t : A.Plane → F2 × F2) : Coins A B
  | .inr (.inl l) => (bif l.2 then (t l.1).2 else (t l.1).1) • ⟨1, one l⟩
  | _ => 0

/-- The family in which the tables of the frames are the constants `u`, and all other tables are 0. -/
private def constantFrames (one : 1 ∈ B.S) (u : G → F2) : Coins A B
  | .inl g => u g • ⟨1, Submodule.mem_sup_left one⟩
  | _ => 0

/-- If uniform constants are added to all factors, then each product halves the bias. -/
theorem ex_sign_pairs {P : Type} [Fintype P] (z : P × Bool → Table X) (x : X → F2) :
    ((unif (P → F2 × F2)).ex fun t => F2.sign (∑ π, (z (π, false) x + (t π).1) * (z (π, true) x + (t π).2))) =
      1 / 2 ^ Fintype.card P := by
  simp only [ex_sign_sum fun π (y : F2 × F2) => (z (π, false) x + y.1) * (z (π, true) x + y.2), ex_sign_add_mul_add,
    Finset.prod_const, Finset.card_univ, one_div_pow]

variable [Fintype X] [Fintype G]

/-- The bias of ∑ m_g f_g. The product of the frame `g₀` is uniform where the argument is 1 and vanishes elsewhere, and
each other frame halves the bias. -/
private theorem ex_sign_frames (hA : 1 ∈ A.S) (hB : 1 ∈ B.S) (m₀ : Table X) (x : X → F2) :
    ((unif (Coins A B × Coins B A)).ex fun ω => F2.sign (∑ g, (ω.1.val.withFrame g₀ m₀).m g x * ω.2.val.m g x)) =
      if m₀ x = 1 then 0 else 1 / 2 ^ (Fintype.card G - 1) := by
  classical
  rw [ex_unif_add fun u : G → F2 × F2 => (constantFrames hB fun g => (u g).1, constantFrames hA fun g => (u g).2),
    ← (unif (Coins A B × Coins B A)).ex_const (ite _ _ _)]
  refine congrArg _ (funext fun ω => ?_)
  have := ex_sign_sum fun (g : G) (y : F2 × F2) =>
    (if g = g₀ then m₀ x else ω.1.val.m g x + y.1) * (ω.2.val.m g x + y.2)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ g₀), Finset.prod_eq_pow_card (b := 1 / 2) fun g hg => by
    simp only [Finset.ne_of_mem_erase hg, ite_false, ex_sign_add_mul_add]] at this
  simp only [ite_true, ex_unif_pair, ex_sign_mul_add, Law.ex_const] at this
  refine (congrArg _ (funext fun u => congrArg _ (Finset.sum_congr rfl fun g _ => ?_))).trans (this.trans ?_)
  · by_cases hg : g = g₀ <;> simp [Tables.withFrame_m, hg, Coins.val, constantFrames]
  · simp [Finset.card_erase_of_mem]

/-- The noise is unbiased at a point where its argument is 1. At other points, each noise product and each frame but
`g₀` halves the bias. -/
theorem ex_sign_block (hA : A.Pointed g₀) (hB : B.Pointed g₀) (m₀ : Table X) (x : X → F2) :
    ((unif (Coins A B × Coins B A)).ex fun ω => F2.sign (block A B g₀ m₀ ω x)) =
      if m₀ x = 1 then 0 else 1 / 2 ^ (Fintype.card G - 1 + Fintype.card A.Plane + Fintype.card B.Plane) := by
  -- Add uniform constants to the masks.
  rw [ex_unif_add fun t : (A.Plane → F2 × F2) × (B.Plane → F2 × F2) =>
    (constantMasks hA.one_B t.1, constantMasks hB.one_B t.2)]
  -- Averaging over them gives a factor 1/2 for each noise product, and leaves the sum over the frames.
  calc _ = (unif (Coins A B × Coins B A)).ex fun ω => 1 / 2 ^ Fintype.card A.Plane * (1 / 2 ^ Fintype.card B.Plane) *
        F2.sign (∑ g, (ω.1.val.withFrame g₀ m₀).m g x * ω.2.val.m g x) := by
        refine congrArg _ (funext fun ω => ?_)
        rw [← ex_sign_pairs ((ω.1.val.withFrame g₀ m₀).lane ω.2.val.w) x, ← ex_sign_pairs (ω.2.val.lane ω.1.val.w) x,
          ← Law.ex_prod_mul, mul_comm, ← Law.ex_const_mul, unif_prod]
        refine congrArg _ (funext fun t => ?_)
        rw [← F2.sign_add, ← F2.sign_add, ← add_assoc]
        simp only [block, E_eq, pairs, Tables.lane, Tables.offset, Tables.withFrame_m, Tables.withFrame_inr, Coins.val,
          constantMasks, Prod.fst_add, Prod.snd_add, Finset.sum_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply,
          Pi.one_apply, Submodule.coe_add, Submodule.coe_smul, add_zero, smul_eq_mul, mul_one, Bool.cond_true,
          Bool.cond_false]
        exact congrArg _ (congrArg₂ _ (congrArg _ (Finset.sum_congr rfl fun π _ => by ring))
          (Finset.sum_congr rfl fun π _ => by ring))
    _ = _ := by
        rw [Law.ex_const_mul, ex_sign_frames hA.one_S hB.one_S]
        split_ifs
        exacts [mul_zero _, by simp only [pow_add, one_div, mul_inv]; ring]

end Pke.BiasedNoise.Chart
