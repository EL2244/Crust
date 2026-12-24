import OptimalRounds.LowMC.OneRound
import OptimalRounds.LowMC.Rounds.Keys
import Shared.Algebra.Groups.Alternating

/-!
# Many rounds of two copies

Two copies of the cipher, with the same random matrices and independent keys, act as `(P S P) ^ r`. By Proposition 10.7
this has norm `τ ^ r`. Looking at the first copy alone gives the norm of the cipher with secret matrices. Looking at the
event that the two copies agree gives its collision probability with public matrices.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Equiv Finset Function AESIndependence
open Subgroup (normalizer)
open scoped RealInnerProductSpace

theorem ex_unif_zip {ι α β : Type} [Finite ι] [Finite α] [Nonempty α] [Finite β] [Nonempty β] (φ : (ι → α × β) → ℝ) :
    (unif _).ex φ = (unif (ι → α)).ex fun x => (unif (ι → β)).ex fun y => φ fun i => (x i, y i) :=
  (ex_unif_equiv (arrowProdEquivProdArrow ι (fun _ => α) fun _ => β).symm φ).symm.trans (ex_unif_pair _)

variable (L : LowMC) {t : ℕ}

/-- One affine layer of the two copies: a matrix and two keys. -/
abbrev Layer := GL L.Bit (ZMod 2) × L.Block × L.Block

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep (Pair L.Bit) E)

/-- The operator `(P S P) ^ r`. -/
def twoCopies : ℕ → E → E
  | 0, f => ρ.avg (affinePairs L.Bit) f
  | r + 1, f => ρ.avg (affinePairs L.Bit) (ρ (L.sboxPerm, L.sboxPerm) (twoCopies r f))

theorem fixed_twoCopies (r : ℕ) (f : E) : ρ.Fixed (affinePairs L.Bit) (L.twoCopies ρ r f) := by
  cases r <;> rw [twoCopies] <;> exact ρ.fixed_avg _ _

theorem norm_twoCopies_le (hn : 24 ≤ L.n) {f : E} (bias : ρ.avg (evenPairs L.Bit) f = 0) (r : ℕ) :
    ‖L.twoCopies ρ r f‖ ≤ L.τ ^ r * ‖ρ.avg (affinePairs L.Bit) f‖ := by
  have normal (η : Pair L.Bit) : η ∈ normalizer (evenPairs L.Bit) :=
    Subgroup.le_normalizer_of_normal (Subgroup.mem_top η)
  have stays (r) : ρ.avg (evenPairs L.Bit) (L.twoCopies ρ r f) = 0 := by
    induction r with
    | zero => rw [twoCopies, ρ.avg_comm fun η _ => normal η, bias, map_zero]
    | succ r ih => rw [twoCopies, ρ.avg_comm fun η _ => normal η, ρ.avg_map_comm (normal _), ih, map_zero, map_zero]
  induction r with
  | zero => rw [twoCopies, pow_zero, one_mul]
  | succ r ih =>
    rw [twoCopies, pow_succ', mul_assoc]
    exact (L.norm_one_round hn ρ (L.fixed_twoCopies ρ r f) (stays r)).trans (mul_le_mul_of_nonneg_left ih L.τ_pos.le)

theorem inner_avg_affinePairs (g f : E) : ⟪g, ρ.avg (affinePairs L.Bit) f⟫ =
    (unif L.Layer).ex fun A => ⟪g, ρ (affineMap A.1 A.2.1, affineMap A.1 A.2.2) f⟫ := by
  rw [ρ.avg_eq_mean (X := affinePairs L.Bit) (fun A : L.Layer => (affineMap A.1 A.2.1, affineMap A.1 A.2.2))
    fun _ => ⟨_, _, _, rfl⟩, real_inner_smul_right, inner_sum, ex_unif, div_eq_inv_mul]
  rintro _ ⟨M, u, u', rfl⟩
  rw [map_sum]
  refine Fintype.sum_equiv ((Equiv.mulLeft M).prodCongr ((affineMap M u).prodCongr (affineMap M u'))) _ _ fun A => ?_
  rw [← OrthRep.mul_apply, Prod.mk_mul_mk, affineMap_mul, affineMap_mul]
  rfl

theorem inner_twoCopies (r : ℕ) (g f : E) : ⟪g, L.twoCopies ρ r f⟫ = (unif (L.Matrices r)).ex fun M =>
    (unif _).ex fun u => (unif _).ex fun u' => ⟪g, ρ (L.cipher r M u, L.cipher r M u') f⟫ := by
  suffices layers : ⟪g, L.twoCopies ρ r f⟫ = (unif (Fin (r + 1) → L.Layer)).ex fun A =>
      ⟪g, ρ (L.cipher r (fun j => (A j).1) fun j => (A j).2.1, L.cipher r (fun j => (A j).1) fun j => (A j).2.2) f⟫ by
    simpa only [ex_unif_zip] using layers
  rw [unif_fun]
  induction r generalizing g with
  | zero =>
    rw [twoCopies, inner_avg_affinePairs, ← Law.ex_pi_apply (fun _ : Fin 1 => unif L.Layer) 0]
    rfl
  | succ r ih =>
    rw [twoCopies, inner_avg_affinePairs, Law.iid, Law.pi_finSnoc, Law.ex_bind]
    refine Eq.trans (Law.ex_congr _ fun last => ?_) (Law.ex_comm _ _ _)
    rw [← OrthRep.mul_apply, OrthRep.inner_map_right, ih]
    refine Law.ex_congr _ fun init => ?_
    rw [← OrthRep.inner_map_right, ← OrthRep.mul_apply]
    simp only [Law.ex_pure, cipher, Fin.init_def, Fin.snoc_last, Fin.snoc_castSucc, Prod.mk_mul_mk]

end

/-- **Secret matrices.** -/
theorem shrinksBias_secret (hn : 24 ≤ L.n) (ht : t + 2 ≤ 2 ^ L.n) (r : ℕ) :
    ShrinksBias (L.withSecretMatrices r) t (L.τ ^ r) := fun f hf => by
  let ρ : OrthRep (Pair L.Bit) (TupleSpace L.Block t) := (tuples L.Block t).comp (MonoidHom.fst _ _)
  rw [← card_block] at ht
  have bias : ρ.avg (evenPairs L.Bit) (.toLp 2 f) = 0 := ρ.avg_eq_zero_iff.2 fun v fixed => by
    obtain ⟨x₀, hx₀⟩ := exists_injective (V := L.Block) (t := t) (by omega)
    rw [inner_eq_sum, ← zero_mul (v x₀), ← hf.2, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : Injective x
    · obtain ⟨π, even, maps⟩ := alternatingGroup.exists_extending_pair (by rwa [Fintype.card_fin]) hx hx₀
      rw [← funext maps]
      exact congrArg (fun w : TupleSpace L.Block t => f x * w x) (fixed (π⁻¹, 1)
        ⟨Subgroup.inv_mem _ even, Subgroup.one_mem _⟩).symm
    · simp [hf.1 x hx]
  have acts (y) : transition (L.withSecretMatrices r) f y = L.twoCopies ρ r (.toLp 2 f) y := by
    rw [← inner_pointMass y, inner_twoCopies]
    simp only [transition, sends, withSecretMatrices, Law.pr_eq, ex_law, ← Law.ex_const_mul]
    rw [← Law.ex_sum, ex_unif_pair]
    refine Law.ex_congr _ fun M => Law.ex_congr _ fun u => ?_
    have unique (x : Fin t → L.Block) :
        (∀ i, L.encrypt r M u (x i) = y i) ↔ x = fun i => (L.cipher r M u)⁻¹ (y i) := by
      rw [funext_iff (f := x), encrypt_eq]
      exact forall_congr' fun _ => (Equiv.eq_symm_apply _).symm
    simp [unique, inner_pointMass, ρ, tuples_apply]
  have length (v : TupleSpace L.Block t) : √(∑ x, v x ^ 2) = ‖v‖ := by
    rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg v)]
  simp only [acts, length]
  exact (L.norm_twoCopies_le ρ hn bias r).trans (mul_le_mul_of_nonneg_left
    ((ρ.isProjection _).norm_le _) (pow_pos L.τ_pos r).le)

/-- **Public matrices.** On average over the matrices, `Σ ≤ 2 ^ (n (t - 1)) τ ^ r`. -/
theorem ex_squaredError_le (hn : 24 ≤ L.n) (pos : 0 < t) (ht : t + 2 ≤ 2 ^ L.n) (r : ℕ) :
    ((unif (L.Matrices r)).ex fun M => squaredError (L.cipher r M) t) ≤ 2 ^ (L.n * (t - 1) : ℝ) * L.τ ^ r := by
  rw [← card_block] at ht
  have few : t ≤ Fintype.card L.Block := by omega
  let _ : MulAction (Pair L.Bit) ((Fin t ↪ L.Block) × (Fin t ↪ L.Block)) :=
    { smul η x := (η.1 • x.1, η.2 • x.2), one_smul _ := rfl, mul_smul _ _ _ := rfl }
  let ρ := OrthRep.onFunctions (Pair L.Bit) ((Fin t ↪ L.Block) × (Fin t ↪ L.Block))
  -- The event that the two copies hold the same tuple, less its mean.
  let same : EuclideanSpace ℝ ((Fin t ↪ L.Block) × (Fin t ↪ L.Block)) :=
    .toLp 2 fun x => (if x.1 = x.2 then 1 else 0) - p₀ L.Block t
  have inner_same (v) : ⟪same, v⟫ = ∑ x, v (x, x) - p₀ L.Block t * ∑ x, v x := by
    simp [inner_eq_sum, same, sub_mul, sum_sub_distrib, ← mul_sum, Fintype.sum_prod_type]
  have mean : ∑ x, same x = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [same, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
      nsmul_eq_mul, card_tuples_mul_p₀ few, sub_self, mul_zero]
  have bias : ρ.avg (evenPairs L.Bit) same = 0 := ρ.avg_eq_zero_iff.2 fun v fixed => by
    obtain ⟨x₀, hx₀⟩ := exists_injective few
    have := alternatingGroup.isPretransitive_embedding (α := L.Block) (ι := Fin t) (by rwa [Fintype.card_fin])
    rw [inner_eq_sum, ← zero_mul (v (⟨x₀, hx₀⟩, ⟨x₀, hx₀⟩)), ← mean, sum_mul]
    refine sum_congr rfl fun x _ => congrArg _ ?_
    obtain ⟨π, maps⟩ := MulAction.exists_smul_eq (alternatingGroup L.Block) x.1 ⟨x₀, hx₀⟩
    obtain ⟨π', maps'⟩ := MulAction.exists_smul_eq (alternatingGroup L.Block) x.2 ⟨x₀, hx₀⟩
    exact (congrArg (fun w : EuclideanSpace ℝ _ => w x) (fixed (π⁻¹.val, π'⁻¹.val) ⟨π⁻¹.2, π'⁻¹.2⟩).symm).trans
      (congrArg (fun x => v x) (Prod.ext maps maps'))
  have collisions (r) : ((unif (L.Matrices r)).ex fun M => squaredError (L.cipher r M) t) =
      ⟪same, L.twoCopies ρ r same⟫ := by
    have agree (π π' : Perm L.Block) : ⟪same, ρ (π, π') same⟫ = agreements t π' π - 1 := by
      rw [OrthRep.inner_map_right, real_inner_comm, inner_same,
        show ∑ x, ρ (π, π')⁻¹ same x = 0 from (Equiv.sum_comp (MulAction.toPerm (π, π')) fun x => same x).trans mean]
      show ∑ x : Fin t ↪ L.Block, ((if π • x = π' • x then 1 else 0) - p₀ L.Block t) - _ = _
      simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card_tuples_mul_p₀ few, mul_zero, sub_zero]
      exact congrArg (· - 1) (sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl)
    simp only [inner_twoCopies, agree, squaredError_eq few, Law.ex_sub, Law.ex_const]
  -- With no rounds, the two copies agree only if their first keys do.
  have start : ‖ρ.avg (affinePairs L.Bit) same‖ ^ 2 ≤ 2 ^ (L.n * (t - 1) : ℝ) := by
    rw [← (ρ.isProjection _).inner_self, ← twoCopies, ← collisions]
    refine Law.ex_le_const _ fun M => (squaredError_eq few).trans_le ((sub_le_self _ zero_le_one).trans ?_)
    refine Law.ex_le_const _ fun u => (Law.ex_mono _ (ψ := fun u' => if u' = u then 2 ^ (L.n * t : ℝ) else 0)
      fun u' => ?_).trans_eq ?_
    · split_ifs with equal
      · exact agreements_le L.card_block _ _
      · exact (sum_eq_zero fun x _ => ite_eq_right fun agree => equal (funext (Fin.forall_fin_one.2
          (add_left_cancel (a := (M 0).val.mulVec (x ⟨0, pos⟩)) (DFunLike.congr_fun agree ⟨0, pos⟩))))).le
    · rw [ex_unif, Fintype.card_fun, card_block, mul_sub, Real.rpow_sub two_pos]
      simp
  calc ((unif (L.Matrices r)).ex fun M => squaredError (L.cipher r M) t)
    _ = ⟪ρ.avg (affinePairs L.Bit) same, L.twoCopies ρ r same⟫ := by
      rw [collisions, (L.fixed_twoCopies ρ r same).inner_avg]
    _ ≤ ‖ρ.avg (affinePairs L.Bit) same‖ * (L.τ ^ r * ‖ρ.avg (affinePairs L.Bit) same‖) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (L.norm_twoCopies_le ρ hn bias r) (norm_nonneg _))
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right start (pow_pos L.τ_pos r).le]

/-- **A key schedule.** Two master keys are equal with probability `2 ^ (-K)`. Otherwise their round keys are
independent. -/
theorem ex_squaredError_schedule_le (hn : 24 ≤ L.n) (pos : 0 < t) (ht : t + 2 ≤ 2 ^ L.n) (r K : ℕ) :
    ((unif (L.Matrices r × L.Schedule r K)).ex fun p => squaredError (fun z => L.cipher r p.1 (L.roundKeys p.2 z)) t) ≤
      2 ^ (L.n * t - K : ℝ) + 2 ^ (L.n * (t - 1) : ℝ) * L.τ ^ r := by
  have few : t ≤ Fintype.card L.Block := by rw [card_block]; omega
  refine le_trans ?_ (add_le_add le_rfl (L.ex_squaredError_le hn pos ht r))
  rw [ex_unif_pair, ← Law.ex_const (unif (L.Matrices r)) (2 ^ _), ← Law.ex_add]
  refine Law.ex_mono _ fun M => ?_
  simp only [squaredError_eq few, Law.ex_sub, Law.ex_const]
  rw [← add_sub_assoc, sub_le_sub_iff_right, Law.ex_comm]
  refine Law.ex_le_const _ fun z => ?_
  rw [Law.ex_comm]
  refine (Law.ex_mono _ (ψ := fun z' => (if z' = z then 2 ^ (L.n * t : ℝ) else 0) +
    (unif _).ex fun u => (unif _).ex fun u' => agreements t (L.cipher r M u') (L.cipher r M u))
    fun z' => ?_).trans_eq ?_
  · split_ifs with equal
    · exact le_add_of_le_of_nonneg (Law.ex_le_const _ fun _ => agreements_le L.card_block _ _)
        (Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    · rw [zero_add]
      exact ((ex_unif_comp (L.law_roundKeys equal) fun u => agreements t (L.cipher r M u.2) (L.cipher r M u.1)).trans
        (ex_unif_pair _)).le
  · rw [Law.ex_add, Law.ex_const, ex_unif (Word K), Real.rpow_sub two_pos]
    simp

end OptimalRounds.LowMC
