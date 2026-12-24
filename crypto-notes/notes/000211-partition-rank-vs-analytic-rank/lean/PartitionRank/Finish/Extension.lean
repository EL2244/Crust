import PartitionRank.Multilinear.Tensors
import Shared.LinearAlgebra.Logb
import Shared.Probability.Concentration.Jensen

/-!
# Moving to an extension field (Lemma 7.2)

Going up to an extension of degree `c` multiplies the analytic rank by at most `c^(d-1)`, and coming back down
multiplies the partition rank by at most `c`.
-/

namespace PartitionRank

open Function Finset Module Pointwise

/-- The box inequality. Take `c` independent values for each of `d` arguments. By Jensen's inequality in each argument,
an event holds at all `c^d` combinations at least as often as if these were independent. -/
theorem pr_pow_le_pr_box {X : Type} (μ : Law X) (c : ℕ) {d : ℕ} (E : (Fin d → X) → Prop) :
    (μ.iid (Fin d)).pr E ^ c ^ d ≤
      ((μ.iid (Fin c)).iid (Fin d)).pr fun x => ∀ l : Fin d → Fin c, E fun i => x i (l i) := by
  induction d with
  | zero =>
    rw [Law.iid, Law.iid, Law.pi_of_isEmpty _ Fin.elim0, Law.pi_of_isEmpty _ Fin.elim0]
    classical simp [Law.pr_pure, Subsingleton.elim (α := Fin 0 → X) _ Fin.elim0]
  | succ d ih =>
    let E' (v : Fin c → X) (y : Fin d → X) := ∀ l, E (Fin.cons (v l) y)
    have first : (μ.iid (Fin (d + 1))).pr E ^ c ≤ (μ.iid (Fin c)).ex fun v => (μ.iid (Fin d)).pr (E' v) :=
      calc _ = ((μ.iid (Fin d)).ex fun y => μ.pr fun v => E (Fin.cons v y)) ^ c := by
            rw [Law.iid, Law.pi_finCons]; exact congrArg (· ^ c) (Law.ex_comm ..)
        _ ≤ (μ.iid (Fin d)).ex fun y => (μ.pr fun v => E (Fin.cons v y)) ^ c :=
            Law.jensen_pow _ (fun _ _ => Law.pr_nonneg ..) c
        _ = (μ.iid (Fin d)).ex fun y => (μ.iid (Fin c)).pr fun v => E' v y :=
            Law.ex_congr _ fun y => by rw [μ.pr_iid_forall fun v => E (Fin.cons v y), Fintype.card_fin]
        _ = _ := Law.ex_comm ..
    rw [pow_succ', pow_mul, Law.iid.eq_1 (μ.iid (Fin c)), Law.pi_finCons]
    refine (pow_le_pow_left₀ (pow_nonneg (Law.pr_nonneg ..) c) first _).trans <|
      (Law.jensen_pow _ (fun _ _ => Law.pr_nonneg ..) _).trans <| Law.ex_mono _ fun v => (ih (E' v)).trans ?_
    refine Law.pr_mono _ fun x h l => ?_
    convert h (Fin.tail l) (l 0) using 1
    exact funext fun i => i.cases rfl fun _ => rfl

/-- A finite field has an extension of every degree. -/
theorem exists_extension (K : Type) [Field K] [Fintype K] (c : ℕ) [NeZero c] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Fintype L), finrank K L = c :=
  have : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  ⟨_, _, _, .ofFinite _, FiniteField.finrank_extension K (ringChar K) c⟩

variable {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ} {σ : Type}

/-- The extension of degree `2k²` has `4^(k²)` elements or more. -/
theorem large_of_finrank_eq [Fintype K] [Fintype L] {k : ℕ} (degree : finrank K L = 2 * k ^ 2) :
    4 ^ k ^ 2 ≤ Fintype.card L := by
  rw [card_eq_pow_finrank (K := K), degree, show 4 = 2 ^ 2 from rfl, ← pow_mul]
  exact Nat.pow_le_pow_left Fintype.one_lt_card _

/-- On arguments from the small field, each coordinate of a multilinear form over the large field is multilinear. -/
theorem IsMultilinearIn.descend {S : Finset (Fin d)} {f : (Fin d → σ → L) → L} (hf : IsMultilinearIn L S f)
    (l : L →ₗ[K] K) : IsMultilinearIn K S fun x : Fin d → σ → K => l (f fun i a => algebraMap K L (x i a)) :=
  have : IsMultilinearIn K S f := hf.elim fun a ha => ⟨a.restrictScalars K, ha⟩
  (this.comp fun _ => (Algebra.linearMap K L).compLeft σ).map l

namespace Tensor

variable [Fintype σ] [DecidableEq σ] (F : Tensor K d σ)

theorem eval_sum_smul {c : ℕ} (x : Fin d → Fin c → σ → K) (β : Fin c → L) (w : σ) :
    F.eval (fun i a => ∑ l, x i l a • β l) w = ∑ l : Fin d → Fin c, F (fun i => x i (l i)) w • ∏ i, β (l i) := by
  simp only [← eval_eq_apply]
  simp only [eval, Fintype.prod_sum, Algebra.smul_def, prod_mul_distrib, map_sum, map_mul, map_prod, mul_sum, sum_mul,
    mul_assoc]
  exact sum_comm

variable (L) [Fintype L] [NeZero d]

/-- **Lemma 7.2, going up.** -/
theorem arank_baseChange_le [Fintype K] : Map.arank (F.baseChange L) ≤ finrank K L ^ (d - 1) * Map.arank F := by
  let β := finBasis K L
  let combine : (Fin d → Fin (finrank K L) → σ → K) ≃ (Fin d → σ → L) :=
    .piCongrRight fun _ => (Equiv.piComm _).trans (.piCongrRight fun _ => β.equivFun.symm.toEquiv)
  have often : (unif _).pr (F · = 0) ^ finrank K L ^ d ≤ (unif _).pr (F.baseChange L · = 0) := by
    rw [← pr_unif_equiv combine, unif_fun (Fin d), unif_fun (Fin d), unif_fun (Fin _)]
    refine (pr_pow_le_pr_box ..).trans (Law.pr_mono _ fun x box => funext fun w => ?_)
    have : combine x = fun i a => ∑ l, x i l a • β l := funext₂ fun i a => β.equivFun_symm_apply _
    simp [this, baseChange_apply, eval_sum_smul, box]
  have c_pos : (0 : ℝ) < finrank K L := mod_cast finrank_pos
  refine (neg_le_neg (Real.logb_le_logb_of_le (one_lt_card L) (pow_pos (Map.pr_zero_pos F) _) often)).trans_eq ?_
  rw [card_eq_pow_finrank (K := K) (V := L), Nat.cast_pow, Real.logb_pow_base, Real.logb_pow, Nat.cast_pow,
    ← pow_sub_one_mul (NeZero.ne d), Map.arank]
  field_simp

/-- **Lemma 7.2, coming back down.** -/
theorem prank_le_baseChange : Map.prank F ≤ finrank K L * Map.prank (F.baseChange L) := by
  let β := finBasis K L
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap K L).injective)
  let down (P : (Fin d → σ → L) → σ → L) (x : Fin d → σ → K) (w : σ) := π (P (fun i a => algebraMap K L (x i a)) w)
  have recover : down (F.baseChange L) = F := funext₂ fun x w => by
    simp only [down, baseChange_apply, ← F.eval_eq_apply]
    exact (congrArg π (F.map_eval (Algebra.ofId K L) x w).symm).trans (LinearMap.congr_fun hπ _)
  apply Map.prank_le
  rw [← recover, mul_nsmul]
  refine map_mem_nsmul (Map.mem_prank_nsmul _) down (fun _ _ => funext₂ fun _ _ => π.map_add ..) ?_
  rintro P ⟨S, a, b, hS, ha, hb, hP⟩
  refine Set.mem_nsmul_iff_sum.2 ⟨fun l x => β.coord l (a fun i c => algebraMap K L (x i c)) • down (β l • b) x,
    fun l => ?_, funext₂ fun x w => ?_⟩
  · exact ⟨S, _, _, hS, ha.descend (β.coord l),
      .pi fun w => (hb.map (β l • .proj w : (σ → L) →ₗ[L] L)).descend π, fun _ => rfl⟩
  · simp only [down, hP, Finset.sum_apply, Pi.smul_apply, ← π.map_smul, ← map_sum, ← smul_assoc, ← sum_smul,
      β.coord_apply, β.sum_repr]

end Tensor

end PartitionRank
