import CipherToDecoding.RandomMatrices
import CipherToDecoding.Search.Differential
import CipherToDecoding.Search.Hashing
import CipherToDecoding.Search.View
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Subspaces

/-!
# Few pairs determine the key

Lemma 9.1. Fix two keys and let the last matrix be random. A new plaintext almost always enters the last matrix outside
the span of the earlier ones. The block `u` is then uniform, and the block under the other key is either independent of
it or differs from it by a fixed amount. In both cases the ciphertexts agree with a probability that is exponentially
small in the distance between the two final keys.
-/

namespace CipherToDecoding.Search
open Complexity Finset Function Matrix

variable {E : Cipher} {G G' : Block E.n → Block E.n} {c c' κ : Block E.n}

/-- Under two keys whose final keys differ by `κ`, the inputs `g` and `g'` of the last matrix give the same
ciphertext. -/
def Collide (c c' κ : Block E.n) (L : Matrix (ZMod E.n) (ZMod E.n) F2) (g g' : Block E.n) : Prop :=
  chi (L *ᵥ g + c) + chi (L *ᵥ g' + c') = κ

/-- Redraw the values of the last matrix wherever the form `a` is 1. If this includes `g`, a collision is unlikely. -/
theorem pr_collide_le (L : Matrix (ZMod E.n) (ZMod E.n) F2) {a g : Block E.n} (fresh : a ⬝ᵥ g = 1) (g' : Block E.n) :
    ((unif _).pr fun w => Collide c c' κ (L + vecMulVec w a) g g') ≤ (4 / 5) ^ hammingNorm κ := by
  rw [← pr_unif_comp (law_add_left (L *ᵥ g + c))]
  have first (u : Block E.n) : L *ᵥ g + (L *ᵥ g + c + u) + c = u := by rw [add_right_comm, add_add_cancel_left]
  simp only [Collide, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul, fresh, one_smul, first]
  rcases F2.eq_zero_or_one (a ⬝ᵥ g') with h | h <;> simp only [h, zero_smul, one_smul, add_zero]
  · simp only [← eq_sub_iff_add_eq]
    rw [pr_eq_of_unif (law_bijective E.chi_bijective)]
    calc _ = (1 / 2 : ℝ) ^ E.n := by simp
      _ ≤ (4 / 5) ^ E.n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (hammingNorm_le_card_fintype.trans (ZMod.card _).le)
  · refine le_trans (Law.pr_mono _ fun u hu => ?_)
      (pr_differential_le (by have := E.three_le; omega) (L *ᵥ g' + (L *ᵥ g + c) + c') κ)
    rw [← hu]
    congr 2
    abel

/-- An input outside the span of the earlier ones is unlikely to collide, even if all of them did. -/
theorem pr_fresh_collide_le {q : ℕ} (g g' : Fin q → Block E.n) {x : Block E.n}
    (fresh : x ∉ Submodule.span F2 (Set.range (Sum.elim g g'))) (x' : Block E.n) :
    ((unif _).pr fun L => Collide c c' κ L x x' ∧ ∀ i, Collide c c' κ L (g i) (g' i)) ≤
      ((unif _).pr fun L => ∀ i, Collide c c' κ L (g i) (g' i)) * (4 / 5) ^ hammingNorm κ := by
  classical
  rw [← (Submodule.span F2 _).perp_perp, Submodule.mem_perp] at fresh
  simp only [not_forall, Submodule.mem_perp'] at fresh
  obtain ⟨a, zero, one⟩ := fresh
  let past (L) := ∀ i, Collide c c' κ L (g i) (g' i)
  have kept (L w) : past (L + vecMulVec w a) ↔ past L := forall_congr' fun i => by
    simp only [Collide, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul, zero_smul, add_zero,
      zero (g i) (Submodule.subset_span ⟨.inl i, rfl⟩), zero (g' i) (Submodule.subset_span ⟨.inr i, rfl⟩)]
  change ((unif _).pr fun L => Collide c c' κ L x x' ∧ past L) ≤ (unif _).pr past * _
  rw [Law.pr_eq, ex_add_outer a, Law.pr_eq, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun L => ?_
  by_cases h : past L
  · simpa only [kept, h, and_true, ite_true, one_mul, ← Law.pr_eq] using pr_collide_le L (F2.eq_one_of_ne_zero one) x'
  · simp only [kept, h, and_false, ite_false, Law.ex_const, zero_mul, le_refl]

/-- Each new pair multiplies the probability that two keys agree by a small factor. -/
theorem pr_forall_collide_le (hG : Bijective G) {Q : ℕ} (q : ℕ) (hq : q ≤ Q) :
    ((unif (Fin q → Block E.n)).ex fun P => (unif _).pr fun L => ∀ i, Collide c c' κ L (G (P i)) (G' (P i))) ≤
      ((4 / 5) ^ hammingNorm κ + 4 ^ Q / 2 ^ E.n) ^ q := by
  classical
  induction q with
  | zero => exact Law.ex_le_const _ fun _ => (Law.pr_le_one _ _).trans (pow_zero _).ge
  | succ q ih => ?_
  rw [pow_succ, unif_fun (Fin (q + 1)), Law.iid, Law.pi_finCons, Law.ex_bind]
  simp only [Law.ex_map, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity))
  rw [Law.ex_comm, ← Law.ex_mul_const, unif_fun (Fin q)]
  refine Law.ex_mono _ fun P => ?_
  let past (L) := ∀ i, Collide c c' κ L (G (P i)) (G' (P i))
  let V := Submodule.span F2 (Set.range (Sum.elim (G ∘ P) (G' ∘ P)))
  have stale : ((unif _).pr fun x => G x ∈ V) ≤ 4 ^ Q / 2 ^ E.n := by
    simp only [V, Submodule.mem_span_range_iff_exists_fun, eq_comm]
    refine (Law.pr_exists_le_card_mul_const _ fun _ => (pr_eq_of_unif (law_bijective hG) _).le).trans ?_
    simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, ZMod.card, mul_one_div, ← two_mul, pow_mul]
    push_cast
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have step (x) : ((unif _).pr fun L => Collide c c' κ L (G x) (G' x) ∧ past L) ≤
      (unif _).pr past * ((4 / 5) ^ hammingNorm κ + if G x ∈ V then 1 else 0) := by
    split_ifs with old
    · exact (Law.pr_mono _ fun _ => And.right).trans
        (le_mul_of_one_le_right (Law.pr_nonneg _ _) (le_add_of_nonneg_left (by positivity)))
    · rw [add_zero]
      exact pr_fresh_collide_le (fun i => G (P i)) (fun i => G' (P i)) old (G' x)
  refine (Law.ex_mono _ step).trans ?_
  rw [Law.ex_const_mul, Law.ex_add, Law.ex_const, ← Law.pr_eq]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl stale) (Law.pr_nonneg _ _)

/-- With `n / 4` pairs, this factor is exponentially small in the distance `w` between the final keys. -/
theorem collision_factor_le {n w : ℕ} (large : 20 ≤ n) (pos : 1 ≤ w) (le : w ≤ n) :
    (4 / 5) ^ w + 4 ^ (n / 4) / 2 ^ n ≤ (9 / 10 : ℝ) ^ w := by
  have split (m : ℕ) : (4 / 5 : ℝ) ^ m = (8 / 9) ^ m * (9 / 10) ^ m := by rw [← mul_pow]; norm_num
  have stale : (4 ^ (n / 4) / 2 ^ n : ℝ) ≤ (4 / 5) ^ n := by
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le n 4))
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have bound {m k : ℕ} (hk : k ≤ m) (hw : w ≤ m) : (4 / 5 : ℝ) ^ m ≤ (8 / 9) ^ k * (9 / 10) ^ w := (split m).trans_le <|
    mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hw) (by positivity) (by positivity)
  refine (add_le_add (bound pos le_rfl) (stale.trans (bound large le))).trans ?_
  rw [← add_mul]
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

/-- Two keys whose final keys differ in `w` positions agree on `n / 4` pairs with probability `2 ^ (-Ω(n w))`. -/
theorem pr_keys_agree_le (c c' : Block E.n) (hG : Bijective G) (G' : Block E.n → Block E.n) (large : 20 ≤ E.n)
    (nonzero : κ ≠ 0) :
    (((unif (GL (ZMod E.n) F2)).prod (unif (Fin (E.n / 4) → Block E.n))).pr fun p =>
      ∀ i, Collide c c' κ p.1.val (G (p.2 i)) (G' (p.2 i))) ≤ 4 * ((9 / 10) ^ (E.n / 4)) ^ hammingNorm κ := by
  have invertible := (unif (Fin (E.n / 4) → Block E.n)).ex_mono fun P =>
    pr_invertible_le fun M => ∀ i, Collide c c' κ M (G (P i)) (G' (P i))
  have all := (pr_forall_collide_le (c := c) (c' := c') (κ := κ) (G' := G') hG (E.n / 4) le_rfl).trans <|
    pow_le_pow_left₀ (by positivity) (collision_factor_le large (hammingNorm_pos_iff.2 nonzero)
      (hammingNorm_le_card_fintype.trans (ZMod.card E.n).le)) _
  rw [Law.ex_const_mul] at invertible
  rw [Law.pr_prod', ← pow_mul, mul_comm (E.n / 4), pow_mul]
  exact invertible.trans (mul_le_mul_of_nonneg_left all (by norm_num))

theorem sum_pow_hammingNorm (x : ℝ) : ∑ κ : Block E.n, x ^ hammingNorm κ = (1 + x) ^ E.n := by
  simp only [hammingNorm_eq_sum, ← prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum fun (_ : ZMod E.n) (b : F2) => x ^ if b = 0 then 0 else 1, F2.sum_univ]
  simp

/-- Another key is consistent with the pairs on the plaintexts `P`. -/
def Ambiguous {q : ℕ} (ω : E.Instance) (P : Fin q → Block E.n) : Prop :=
  ∃ K ≠ ω.1, ∀ i, E.encrypt (K, ω.2) (P i) = E.encrypt ω (P i)

/-- We name the other key by the difference `κ` of the final keys. -/
theorem Ambiguous.collide {q : ℕ} {K : Block E.n} {L : E.Matrices} {A : GL (ZMod E.n) F2}
    {P : Fin q → Block E.n} (h : Ambiguous (K, update L E.last A) P) : ∃ κ ∈ univ.erase (0 : Block E.n), ∀ i,
      Collide (E.roundKey E.last.succ K) (E.roundKey E.last.succ (E.finalKey.symm (E.finalKey K + κ))) κ A.val
        (E.beforeLast (K, L) (P i)) (E.beforeLast (E.finalKey.symm (E.finalKey K + κ), L) (P i)) := by
  obtain ⟨K', ne, same⟩ := h
  refine ⟨E.finalKey K + E.finalKey K', mem_erase.2 ⟨fun zero => ne (E.finalKey.injective ?_), mem_univ _⟩, fun i => ?_⟩
  · rw [← add_add_cancel_left (E.finalKey K) (E.finalKey K'), zero, add_zero]
  · have := same i
    simp only [E.encrypt_update_last] at this
    simp only [Collide, add_add_cancel_left, Equiv.symm_apply_apply]
    have swap (a b c d : Block E.n) (h : a + b = c + d) : c + a = d + b :=
      funext fun x => (by decide : ∀ a b c d : F2, a + b = c + d → c + a = d + b) _ _ _ _ (congrFun h x)
    exact swap _ _ _ _ this

/-- The bound of Lemma 9.1, which is `2 ^ (-Ω(n))`. -/
noncomputable def ambiguity (n : ℕ) : ℝ := 8 * (n * (9 / 10) ^ (n / 4))

theorem eventually_ambiguity_lt {δ : ℝ} (pos : 0 < δ) : ∀ᶠ n in Filter.atTop, ambiguity n < δ := by
  unfold ambiguity
  growth

/-- **Lemma 9.1.** It is exponentially unlikely that a second key is consistent with `n / 4` known pairs. -/
theorem pr_ambiguous_le (𝓛 : E.Ensemble) :
    ((𝓛.instances.prod (unif (Fin (E.n / 4) → Block E.n))).pr fun p => Ambiguous p.1 p.2) ≤ ambiguity E.n := by
  rw [ambiguity]
  by_cases small : E.n * (9 / 10 : ℝ) ^ (E.n / 4) ≤ 1
  swap
  · exact (Law.pr_le_one _ _).trans (by linarith)
  have large : 20 ≤ E.n := by
    by_contra short
    have := mul_le_mul (Nat.cast_le.2 E.three_le) (pow_le_pow_of_le_one (a := (9 / 10 : ℝ)) (by norm_num) (by norm_num)
      (show E.n / 4 ≤ 4 by omega)) (by positivity) (by positivity)
    exact absurd (this.trans small) (by norm_num)
  -- fix the key and all matrices but the last, and sum over the second key
  rw [Law.pr_prod]
  refine 𝓛.ex_le_of_last_matrix fun K L => ?_
  rw [← Law.pr_prod _ _ fun p : _ × (Fin (E.n / 4) → _) => Ambiguous (K, update L E.last p.1) p.2]
  refine le_trans (Law.pr_mono _ fun _ h => Ambiguous.collide h) ?_
  refine le_trans (Law.pr_exists_mem_le _ _ _) ?_
  refine le_trans (sum_le_sum (g := fun κ : Block E.n => 4 * ((9 / 10 : ℝ) ^ (E.n / 4)) ^ hammingNorm κ)
    fun κ nonzero => ?_) ?_
  · exact pr_keys_agree_le _ _ (E.beforeLast_bijective (K, L)) (E.beforeLast _) large (ne_of_mem_erase nonzero)
  · rw [← mul_sum, sum_erase_eq_sub (mem_univ _), sum_pow_hammingNorm, hammingNorm_zero, pow_zero]
    linarith [Real.one_add_pow_le_one_add_two_mul (by positivity) small]

end CipherToDecoding.Search
