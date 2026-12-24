import Shared.Probability.LeftoverHash
import WhiteBox.Cipher.Basic
import WhiteBox.Definitions.Universal

/-! # Under any one key, the access pattern is a universal hash of the input -/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

variable {p : Params} {μ : Law (Rounds p)} {P Q : Rounds p}

/-- The input of a round permutation depends only on the earlier permutations. -/
theorem roundInput_congr_rounds (T : Tables p) (v : Block p) {ℓ : Fin (p.L + 1)} (same : ∀ i < ℓ, P i = Q i) :
    roundInput P T v ℓ = roundInput Q T v ℓ := by
  induction ℓ using Fin.induction with
  | zero => rfl
  | succ ℓ ih =>
    refine congrArg (lookup T ℓ) ?_
    rw [state_eq, state_eq, ih fun i hi => same i (hi.trans ℓ.castSucc_lt_succ), same _ ℓ.castSucc_lt_succ]

/-- So do the earlier addresses. -/
theorem accessPattern_congr_rounds (T : Tables p) (v : Block p) {ℓ : Fin (p.L + 1)} (same : ∀ i < ℓ, P i = Q i)
    {i : Fin p.L} (earlier : i.castSucc < ℓ) : accessPattern P T v i = accessPattern Q T v i := by
  rw [accessPattern, accessPattern, state_eq, state_eq, same _ earlier,
    roundInput_congr_rounds T v fun j hj => same j (hj.trans earlier)]

/-- The inputs `v` and `v'` lead to the same addresses in the first `m` tables. -/
def CollideUpTo (T : Tables p) (v v' : Block p) (m : ℕ) (P : Rounds p) : Prop :=
  ∀ i : Fin p.L, i.val < m → accessPattern P T v i = accessPattern P T v' i

/-- Two distinct inputs reach each permutation in distinct states, so each table is a new chance for them to part. -/
theorem IsUniversal.pr_collide_succ_le (h : IsUniversal μ) (T : Tables p) {v v' : Block p} (ne : v ≠ v') (ℓ : Fin p.L) :
    μ.pr (CollideUpTo T v v' (ℓ + 1)) ≤ μ.pr (CollideUpTo T v v' ℓ) * (1 / Nat.card (Str p.a)) := by
  classical
  have total (E : Rounds p → Prop) : μ.pr E = μ.ex fun Q => (μ.cond fun P => ∀ i < ℓ.castSucc, P i = Q i).pr E :=
    (congrArg (·.pr E) (μ.map_bind_cond fun P (i : {i // i < ℓ.castSucc}) => P i)).symm.trans <|
      μ.ex_congr fun Q => congrArg (fun F => (μ.cond F).pr E) (funext fun P => propext (funext_iff.trans Subtype.forall))
  rw [total, μ.pr_eq, ← Law.ex_mul_const]
  refine μ.ex_mono_support fun Q hQ => ?_
  have same {P} (hP : P ∈ (μ.cond fun P => ∀ i < ℓ.castSucc, P i = Q i).support) : ∀ i < ℓ.castSucc, P i = Q i :=
    ((Law.mem_support_cond (Law.pr_pos_iff.2 ⟨Q, hQ, fun _ _ => rfl⟩)).1 hP).2
  split_ifs with sofar
  · have distinct : roundInput Q T v ℓ.castSucc ≠ roundInput Q T v' ℓ.castSucc := fun e =>
      ne (state_injective (fun i => (h.bijective Q hQ i).1) T ℓ.castSucc (by simp only [state_eq, e]))
    rw [one_mul]
    refine le_trans ?_ (h.hash ℓ Q hQ _ _ distinct)
    rw [Law.pr_map]
    refine Law.pr_mono_support _ fun P hP collide => ?_
    have here := collide ℓ (Nat.lt_succ_self _)
    rwa [accessPattern, accessPattern, state_eq, state_eq, roundInput_congr_rounds T v (same hP),
      roundInput_congr_rounds T v' (same hP)] at here
  · rw [zero_mul]
    refine (Law.pr_eq_zero_iff.2 fun P hP collide => sofar fun i hi => ?_).le
    rw [← accessPattern_congr_rounds T v (same hP) hi, ← accessPattern_congr_rounds T v' (same hP) hi]
    exact collide i (Nat.lt_succ_of_lt hi)

/-- So two distinct inputs have the same access pattern with probability at most `2 ^ (-aL)`. -/
theorem IsUniversal.isUniversalHash (h : IsUniversal μ) (T : Tables p) :
    (μ.map fun P => accessPattern P T).IsUniversalHash := by
  intro v v' ne
  have upTo (m : ℕ) (hm : m ≤ p.L) : μ.pr (CollideUpTo T v v' m) ≤ (1 / Nat.card (Str p.a)) ^ m := by
    induction m with
    | zero => exact (μ.pr_le_one _).trans (pow_zero _).ge
    | succ m ih =>
      rw [pow_succ]
      exact (h.pr_collide_succ_le T ne ⟨m, hm⟩).trans (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity))
  rw [Law.pr_map]
  refine ((μ.pr_mono fun P e i _ => congrFun e i).trans (upTo p.L le_rfl)).trans_eq ?_
  simp

/-! ## A universal hash of a uniform input is nearly uniform -/

/-- The squared Euclidean distance from the uniform distribution. -/
def squaredBias {β : Type} [Fintype β] (ν : Law β) : ℝ := ∑ c, (ν.mass c - 1 / Fintype.card β) ^ 2

theorem squaredBias_eq {β : Type} [Fintype β] [Nonempty β] (ν : Law β) :
    squaredBias ν = ν.collision - 1 / Fintype.card β := by
  simp only [squaredBias, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Law.sum_mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Law.collision_eq_sum]
  field_simp
  ring

/-- The core of the leftover hash lemma. -/
theorem ex_squaredBias_le {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {H : Law (α → β)}
    (universal : H.IsUniversalHash) : (H.ex fun h => squaredBias (law h)) ≤ 1 / Fintype.card α := by
  simp only [squaredBias_eq, Law.ex_sub, Law.ex_const, sub_le_iff_le_add']
  change (H.ex fun h => (unif α).ex fun v => (unif α).pr fun v' => h v' = h v) ≤ _
  rw [Law.ex_comm]
  refine Law.ex_le_const _ fun v => ?_
  rw [← pr_unif_eq v, ← Nat.card_eq_fintype_card]
  exact (Law.ex_comm ..).trans_le
    ((unif α).ex_le_add_pr (by positivity) (fun v' => H.pr_le_one fun h => h v' = h v) fun v' => universal v' v)

end WhiteBox
