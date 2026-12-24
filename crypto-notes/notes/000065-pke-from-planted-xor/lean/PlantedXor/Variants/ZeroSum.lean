import PlantedXor.Variants.Basic
import Shared.Cryptography.Noise.FixedWeight
import Shared.Probability.RandomLinear

/-!
# Strings that sum to zero (Lemma 9.3(b))

Add a uniform string `y` to the strings in a set `r`. If `r` contains an odd number of the secret strings, these now sum to
`y`, and we have a planted instance. If the number is even, nothing has changed.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Matrix

variable {L M t S : ℕ} {ε : ℝ}

namespace Variants

/-- A uniform table in which the strings that `z` selects sum to zero. -/
def killing (L : ℕ) (z : Str M) : Law (Matrix (Fin L) (Fin M) F2) := (unif _).cond fun H => H *ᵥ z = 0

/-- Adds a uniform string `y` to the strings that `r` selects, and appends `y`. -/
def disguise (r : Str M) (H : Matrix (Fin L) (Fin M) F2) : Law (Instance L M) :=
  law fun y : Str L => (H + vecMulVec y r, y)

theorem unif_bind_disguise (r : Str M) : (unif (Matrix (Fin L) (Fin M) F2)).bind (disguise r) = unif _ := by
  refine Law.ext' fun φ => ?_
  simp only [disguise, Law.ex_bind, ex_law]
  rw [ex_unif_pair, Law.ex_comm, Law.ex_comm (unif (Matrix (Fin L) (Fin M) F2))]
  exact Law.ex_congr _ fun y => ex_unif_comp (law_add_right (vecMulVec y r)) fun H => φ (H, y)

/-- After a translation by `Δ`, the table is uniform subject to `H z = Δ z`. -/
theorem ex_killing_add {z : Str M} (nonzero : z ≠ 0) (Δ : Matrix (Fin L) (Fin M) F2) (φ : Matrix (Fin L) (Fin M) F2 → ℝ) :
    ((killing L z).ex fun H => φ (H + Δ)) =
      Fintype.card (Str L) * (unif _).ex fun H => if H *ᵥ z = Δ *ᵥ z then φ H else 0 := by
  have chance : ((unif (Matrix (Fin L) (Fin M) F2)).pr fun H => H *ᵥ z = 0) = 1 / Fintype.card (Str L) :=
    pr_eq_of_unif (law_mulVec nonzero) 0
  rw [killing, Law.ex_cond (by rw [chance]; positivity), chance, div_div_eq_mul_div, div_one, mul_comm,
    ← ex_unif_comp (law_add_right Δ) fun H => if H *ᵥ z = Δ *ᵥ z then φ H else 0]
  simp only [add_mulVec, add_eq_right]

/-- With an even number of secret strings in `r`, the choice of `r` makes no difference. -/
theorem killing_bind_of_even {z r : Str M} (nonzero : z ≠ 0) (even : r ⬝ᵥ z = 0) :
    (killing L z).bind (disguise r) = (killing L z).bind (disguise 0) := by
  refine Law.ext' fun φ => ?_
  simp only [disguise, Law.ex_bind, ex_law, Law.ex_comm (killing L z)]
  refine Law.ex_congr _ fun y => ?_
  rw [ex_killing_add nonzero _ fun H => φ (H, y), ex_killing_add nonzero _ fun H => φ (H, y)]
  simp only [vecMulVec_mulVec, even, zero_dotProduct]

/-- With an odd number, the result is a planted instance. -/
theorem killing_bind_of_odd {z r : Str M} (odd : r ⬝ᵥ z = 1) :
    (killing L z).bind (disguise r) = law fun H : Matrix (Fin L) (Fin M) F2 => (H, H *ᵥ z) := by
  have nonzero : z ≠ 0 := by rintro rfl; simp at odd
  refine Law.ext' fun φ => ?_
  simp only [disguise, Law.ex_bind, ex_law, Law.ex_comm (killing L z)]
  rw [Law.ex_congr _ fun y => ex_killing_add nonzero (vecMulVec y r) fun H => φ (H, y), Law.ex_const_mul,
    ← sum_eq_card_mul_ex_unif, ← Law.ex_sum]
  simp [vecMulVec_mulVec, odd]

/-- For a uniform `r` the two cases are equally likely. -/
theorem ex_disguise (pos : 0 < t) (le : t ≤ M) (φ : Instance L M → ℝ) :
    2 * ((unif (Str M)).ex fun r => ((zeroSum L M t).bind (disguise r)).ex φ) =
      ((zeroSum L M t).bind (disguise 0)).ex φ + (planted L M t).ex φ := by
  have split (r : Str M) : ((zeroSum L M t).bind (disguise r)).ex φ =
    (fixedWeight M t).ex fun z => ((killing L z).bind (disguise r)).ex φ := rfl
  simp only [split]
  rw [Law.ex_comm, planted_eq, Law.ex_bind (fixedWeight M t), ← Law.ex_add, ← Law.ex_const_mul]
  refine Law.ex_congr_support _ fun z mem => ?_
  have nonzero : z ≠ 0 := hammingNorm_pos_iff.1 (by rwa [(mem_support_fixedWeight le).1 mem])
  let value (c : F2) := if c = 0 then ((killing L z).bind (disguise 0)).ex φ
    else (law fun H : Matrix (Fin L) (Fin M) F2 => (H, H *ᵥ z)).ex φ
  have by_parity (r : Str M) : ((killing L z).bind (disguise r)).ex φ = value (r ⬝ᵥ z) := by
    obtain h | h := F2.eq_zero_or_one (r ⬝ᵥ z)
    · rw [killing_bind_of_even nonzero h]
      exact (ite_eq_left h).symm
    · rw [killing_bind_of_odd h, h]
      exact (ite_eq_right one_ne_zero).symm
  rw [Law.ex_congr _ by_parity, ex_unif_comp (law_dotProduct_left nonzero) value, ex_unif_F2]
  simp only [value, ite_true, one_ne_zero, ite_false]
  ring

/-- Hence a test of planted instances yields two tests of tables, and one of them has a third of its advantage. -/
theorem advantage_le_of_zeroSum (pos : 0 < t) (le : t ≤ M) (φ : Instance L M → ℝ) :
    let gap (r : Str M) := ((zeroSum L M t).bind (disguise r)).ex φ - ((unif _).bind (disguise r)).ex φ
    |(planted L M t).ex φ - (unif _).ex φ| ≤ 2 * |(unif (Str M)).ex gap| + |gap 0| := by
  intro gap
  have eq : (planted L M t).ex φ - (unif _).ex φ = 2 * (unif (Str M)).ex gap - gap 0 := by
    simp only [gap, unif_bind_disguise, Law.ex_sub, Law.ex_const]
    linarith [ex_disguise pos le φ]
  rw [eq]
  exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_two])

theorem indist_disguise (h : Pseudorandom (zeroSum L M t) S ε) (r : Str M) :
    (zeroSum L M t).bind (disguise r) ≈[S, ε] (unif _).bind (disguise r) :=
  indist_of_shifts h (unif (Str L)) (f := fun H y => (H + vecMulVec y r, y)) (by fun_prop)

/-- Inserts the sum into the table, and shuffles the strings. -/
def insertSum (σ : Equiv.Perm (Fin (M + 1))) : Instance L M ≃ Matrix (Fin L) (Fin (M + 1)) F2 where
  toFun x := of fun i j => (Fin.cons (x.2 i) (x.1 i) : Str (M + 1)) (σ j)
  invFun H := (of fun i j => H i (σ.symm j.succ), fun i => H i (σ.symm 0))
  left_inv x := by ext <;> simp
  right_inv H := Matrix.ext fun i j =>
    (congrFun (Fin.cons_self_tail fun k => H i (σ.symm k)) (σ j)).trans (congrArg (H i) (σ.symm_apply_apply j))

theorem law_insertSum (σ : Equiv.Perm (Fin (M + 1))) (z : Str M) :
    (law fun H : Matrix (Fin L) (Fin M) F2 => insertSum σ (H, H *ᵥ z)) = killing L ((Fin.cons 1 z : Str (M + 1)) ∘ σ) := by
  have sum (x : Instance L M) : insertSum σ x *ᵥ ((Fin.cons 1 z : Str (M + 1)) ∘ σ) = x.2 + x.1 *ᵥ z := funext fun i =>
    (Equiv.sum_comp σ fun j => (Fin.cons (x.2 i) (x.1 i) : Str (M + 1)) j * (Fin.cons 1 z : Str (M + 1)) j).trans
      (by simp [Fin.sum_univ_succ, mulVec, dotProduct])
  rw [killing, unif_cond _ ⟨0, by simp⟩]
  refine law_eq_unifOn_of_injective (fun _ _ eq => congrArg Prod.fst ((insertSum σ).injective eq)) _ fun G => ?_
  obtain ⟨⟨H, y⟩, rfl⟩ := (insertSum σ).surjective G
  simp [sum, add_eq_zero_iff_eq_neg', ZModModule.neg_eq_self]

end Variants

open Variants

/-- **Lemma 9.3(b).** If it is hard to detect `t` strings that sum to zero, then planted XOR is hard. -/
theorem decisionHard_of_zeroSum (h : Pseudorandom (zeroSum L M t) S ε) (pos : 0 < t) (le : t ≤ M) :
    DecisionHard L M t S (3 * ε) := fun D small => by
  have each (r : Str M) := indist_disguise h r D small
  calc _ ≤ _ := advantage_le_of_zeroSum pos le _
    _ ≤ 2 * ε + ε := by gcongr; exacts [Law.abs_ex_le_const _ each, each 0]
    _ = 3 * ε := by ring

/-- For odd `t` nothing is lost, since `y` can be added to all the strings. -/
theorem decisionHard_of_zeroSum_odd (h : Pseudorandom (zeroSum L M t) S ε) (odd : Odd t) (le : t ≤ M) :
    DecisionHard L M t S ε := by
  have all : (zeroSum L M t).bind (disguise fun _ => 1) = planted L M t := by
    rw [planted_eq, zeroSum, Law.bind_bind]
    refine Law.bind_congr_support _ fun z mem => killing_bind_of_odd ?_
    have parity : (fun _ => 1) ⬝ᵥ z = (hammingNorm z : F2) := by
      rw [hammingNorm_eq_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ => by obtain h | h := F2.eq_zero_or_one (z j) <;> simp [h]
    rw [parity, (mem_support_fixedWeight le).1 mem, odd.natCast_zmod_two]
  have disguised := indist_disguise h fun _ => 1
  rwa [all, unif_bind_disguise] at disguised

/-- The converse holds with one more string and one more summand. -/
theorem DecisionHard.zeroSum (h : DecisionHard L M t S ε) (le : t ≤ M) : Pseudorandom (zeroSum L (M + 1) (t + 1)) S ε := by
  have inserted := indist_of_shifts h (unif (Equiv.Perm (Fin (M + 1)))) (f := fun x σ => insertSum σ x) fun σ =>
    IsProj.isShift (by simp only [insertSum, Equiv.coe_fn_mk]; fun_prop)
  have ideal : ((unif (Instance L M)).bind fun x => (unif _).map fun σ => insertSum σ x) = unif _ :=
    (law_prod' fun p : Equiv.Perm (Fin (M + 1)) × Instance L M => insertSum p.1 p.2).symm.trans
      (law_prod_const fun σ => law_bijective (insertSum σ).bijective)
  have real : ((planted L M t).bind fun x => (unif _).map fun σ => insertSum σ x) =
      PlantedXor.zeroSum L (M + 1) (t + 1) := by
    rw [planted_eq, Law.bind_bind]
    refine (Law.bind_congr_support _ fun z mem => ?_).trans (Law.bind_const _ _)
    have weight : hammingNorm (Fin.cons 1 z : Str (M + 1)) = t + 1 := by
      simp [← (mem_support_fixedWeight le).1 mem, hammingNorm_eq_sum, Fin.sum_univ_succ, add_comm]
    rw [PlantedXor.zeroSum, ← weight, ← law_perm_eq_fixedWeight, law_bind, law_bind]
    exact (Law.bind_comm _ _ fun H σ => .pure (insertSum σ (H, H *ᵥ z))).trans (Law.bind_congr _ fun σ => law_insertSum σ z)
  rwa [real, ideal] at inserted

end PlantedXor
