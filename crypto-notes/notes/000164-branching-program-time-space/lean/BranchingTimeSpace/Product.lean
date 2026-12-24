import BranchingTimeSpace.Statements
import Shared.Probability.Basic
import Shared.Probability.Fourier.Cube

/-!
# The fourth derivative of the product is nearly unbiased (Lemma 3.1)

The sixteen values add up to the first bit of `d₁ d₂ d₃ d₄ x₅`. This is a fair coin unless some direction `dⱼ` is zero, and
for that its `2m` flips must cancel in pairs.
-/

noncomputable section

namespace BranchingTimeSpace

open Finset

variable {N m : ℕ}

/-! ## Random flips rarely cancel -/

theorem flips_apply_eq_zero {j : Fin 4} {u : Fin m → Fin N} {q : Position N} (h : ∀ t, q ≠ (j.castSucc, u t)) :
    flips j u q = 0 := by
  rw [flips, Finset.sum_apply]
  exact sum_eq_zero fun t _ => Pi.single_eq_of_ne (h t) _

/-- If the flips cancel, then the first is repeated, and the flips other than this pair cancel. -/
theorem exists_pair_of_flips_eq_zero {j : Fin 4} {a : Fin N} {u : Fin (m + 1) → Fin N} (h : flips j (Fin.cons a u) = 0) :
    ∃ t, a = u t ∧ flips j (fun s => u (t.succAbove s)) = 0 := by
  replace h : Pi.single (j.castSucc, a) 1 + flips j u = 0 := by rwa [flips, Fin.sum_univ_succ] at h
  obtain ⟨t, rfl⟩ : ∃ t, a = u t := by
    by_contra none
    have := congrFun h (j.castSucc, a)
    rw [Pi.add_apply, flips_apply_eq_zero fun t e => none ⟨t, congrArg Prod.snd e⟩] at this
    simp at this
  rw [flips, Fin.sum_univ_succAbove _ t, ← add_assoc, ZModModule.add_self, zero_add] at h
  exact ⟨t, rfl, h⟩

theorem pr_flips_eq_zero_step [NeZero N] (j : Fin 4) (m : ℕ) :
    (unif (Fin (m + 2) → Fin N)).pr (flips j · = 0) ≤ (m + 1) / N * (unif (Fin m → Fin N)).pr (flips j · = 0) := by
  let ν := (unif (Fin N)).prod ((unif (Fin N)).iid (Fin (m + 1)))
  have pair (t : Fin (m + 1)) : (ν.pr fun w => w.1 = w.2 t ∧ flips j (fun s => w.2 (t.succAbove s)) = 0) =
      (unif (Fin m → Fin N)).pr (flips j · = 0) / N := by
    rw [unif_fun, Law.iid, ← Law.pi_map_comp (fun _ => unif (Fin N)) (Fin.succAbove_right_injective (p := t)), Law.pr_map,
      Law.pr_prod', Law.pr_eq, ← Law.ex_div_const]
    refine Law.ex_congr _ fun u => ?_
    split_ifs with h <;> simp [h, pr_unif_eq]
  calc (unif (Fin (m + 2) → Fin N)).pr (flips j · = 0)
      = ν.pr fun w => flips j (Fin.cons w.1 w.2) = 0 := by rw [unif_fun, Law.iid, Law.pi_finCons]; rfl
    _ ≤ _ := (ν.pr_mono fun w => exists_pair_of_flips_eq_zero).trans (ν.pr_exists_le_card_mul_const fun t => (pair t).le)
    _ = _ := by rw [Fintype.card_fin]; push_cast; ring

/-- The many bits in a location: `2m` flips among `N` positions cancel with probability at most `(m/N)ᵐ`. -/
theorem pr_flips_eq_zero_le [NeZero N] (j : Fin 4) (m : ℕ) :
    (unif (Fin (2 * m) → Fin N)).pr (flips j · = 0) ≤ (m / N : ℝ) ^ m := by
  induction m with
  | zero => exact (Law.pr_le_one ..).trans_eq (pow_zero _).symm
  | succ m ih =>
    have bernoulli : (m + m + 1) * m ^ m ≤ (m + 1) ^ (m + 1) :=
      le_of_eq_of_le (by simp only [Nat.cast_id, Nat.add_sub_cancel]; ring)
        (pow_add_mul_le_add_pow (b := 1) m.zero_le (Nat.zero_le _) (m + 1))
    calc _ ≤ ((2 * m : ℕ) + 1) / N * (m / N : ℝ) ^ m := (pr_flips_eq_zero_step j (2 * m)).trans (by gcongr)
      _ = ((m + m + 1) * m ^ m : ℕ) / (N : ℝ) ^ (m + 1) := by push_cast; rw [div_pow]; ring
      _ ≤ _ := by rw [div_pow, ← Nat.cast_pow (m + 1)]; gcongr

/-! ## The derivative of the product -/

variable (β : FieldBasis N)

/-- A factor, as a linear function of the input. -/
def factorMap (j : Fin 5) : Input N →ₗ[Bit] GaloisField 2 N := Fintype.linearCombination Bit β ∘ₗ .funLeft Bit Bit (j, ·)

theorem factorMap_apply (j : Fin 5) (x : Input N) : factorMap β j x = factor β x j := rfl

theorem repr_factor (x : Input N) (j : Fin 5) (i : Fin N) : β.repr (factor β x j) i = x (j, i) := by
  rw [factor, β.repr_sum_self]

theorem factor_flips_of_ne {j : Fin 4} {j' : Fin 5} (h : j' ≠ j.castSucc) (u : Fin m → Fin N) : factor β (flips j u) j' = 0 :=
  sum_eq_zero fun i _ => by rw [flips_apply_eq_zero fun t e => h (congrArg Prod.fst e), zero_smul]

theorem factor_flips_ne_zero {j : Fin 4} {u : Fin m → Fin N} (h : flips j u ≠ 0) : factor β (flips j u) j.castSucc ≠ 0 := by
  refine fun zero => h (funext fun (j', i) => ?_)
  rw [← repr_factor β (flips j u)]
  obtain rfl | ne := eq_or_ne j' j.castSucc
  · simp [zero]
  · simp [factor_flips_of_ne β ne]

variable [NeZero N]

/-- The product is linear in each factor, so its sixteen values add up to the first bit of `d₁ d₂ d₃ d₄ x₅`. -/
theorem sum_prodBit (x : Input N) (u : Fin 4 → Fin m → Fin N) :
    ∑ ω : Fin 4 → Bit, prodBit β (x + ∑ j, ω j • flips j (u j)) =
      β.coord 0 ((∏ j, factor β (flips j (u j)) j.castSucc) * factor β x (Fin.last 4)) := by
  have linear (ω : Fin 4 → Bit) (j') :
      factor β (x + ∑ j, ω j • flips j (u j)) j' = factor β x j' + ∑ j, ω j • factor β (flips j (u j)) j' := by
    simp only [← factorMap_apply, map_add, map_sum, map_smul]
  have product (ω : Fin 4 → Bit) : ∏ j', factor β (x + ∑ j, ω j • flips j (u j)) j' =
      (∏ j : Fin 4, (factor β x j.castSucc + ω j • factor β (flips j (u j)) j.castSucc)) * factor β x (Fin.last 4) := by
    rw [Fin.prod_univ_castSucc]
    refine congrArg₂ _ (prod_congr rfl fun j _ => ?_) ?_
    · rw [linear, Fintype.sum_eq_single j fun j' ne => by rw [factor_flips_of_ne β (by simpa using ne.symm), smul_zero]]
    · rw [linear, sum_eq_zero fun j _ => by rw [factor_flips_of_ne β j.castSucc_lt_last.ne', smul_zero], add_zero]
  have derivative (a d : GaloisField 2 N) : ∑ b : Bit, (a + b • d) = d := by
    simp [show (univ : Finset Bit) = {0, 1} from rfl, CharTwo.add_cancel_left]
  change ∑ ω : Fin 4 → Bit, β.coord 0 _ = _
  simp only [product]
  rw [← map_sum, ← sum_mul,
    ← Fintype.prod_sum fun (j : Fin 4) (b : Bit) => factor β x j.castSucc + b • factor β (flips j (u j)) j.castSucc]
  simp only [derivative]

/-- The role of the fifth factor: the first bit of `d x₅` is a fair coin if `d ≠ 0`. -/
theorem ex_bitSign_mul_factor {d : GaloisField 2 N} (hd : d ≠ 0) (j : Fin 5) :
    ((unif (Input N)).ex fun x => bitSign (β.coord 0 (d * factor β x j))) = 0 := by
  let g : Input N →+ Bit := .mk' (fun x => β.coord 0 (d * factorMap β j x)) fun x y => by simp only [map_add, mul_add]
  have onto : Function.Surjective g := fun b => ⟨fun q => β.repr (d⁻¹ * b • β 0) q.2, by
    change β.coord 0 (d * ∑ i, β.repr _ i • β i) = b
    rw [β.sum_repr, mul_inv_cancel_left₀ hd]
    simp⟩
  exact (ex_unif_comp (law_of_surjective g onto) bitSign).trans ex_unif_bitSign

theorem productBias : ProductBias := fun N _ β m =>
  calc Δ m (prodBit β) ≤ 0 + (unif (Fin 4 → Fin (2 * m) → Fin N)).pr fun u => ∃ j, flips j (u j) = 0 := by
        simp only [Δ, ← bitSign_sum, sum_prodBit β]
        refine Law.ex_le_add_pr _ le_rfl (fun u => Law.ex_le_const _ fun x => (le_abs_self _).trans_eq (abs_bitSign _))
          fun u h => ?_
        exact (ex_bitSign_mul_factor β (prod_ne_zero_iff.2 fun j _ => factor_flips_ne_zero β fun e => h ⟨j, e⟩) _).le
    _ ≤ Fintype.card (Fin 4) * (m / N : ℝ) ^ m := by
        rw [zero_add, unif_fun]
        exact Law.pr_exists_le_card_mul_const _ fun j =>
          (Law.pr_pi_apply (fun _ => unif (Fin (2 * m) → Fin N)) j (flips j · = 0)).trans_le (pr_flips_eq_zero_le j m)
    _ = _ := by simp

end BranchingTimeSpace
