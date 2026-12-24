import EKEX.Geometry.DualContainment
import Shared.Probability.RandomLinear
import EKEX.Cost.Echelon
import EKEX.Definitions.Commitments

/-! # An observer hears whether a vector is orthogonal to the opening

Reflect a commitment in a random vector. If the vector is orthogonal to the short opening `e`, then `e` is still an opening.
Otherwise the syndrome has become all but uniform. So the observer's advantage is, up to a factor, the Fourier coefficient at `e`
of her bias as a function of the vector. -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset LinearCode Matrix
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {k : ℕ} {C : Code p I} {e y z : I → ZMod p} {φ : Commitment p I → ℝ}

theorem same_commitment : commit C y = commit C z ↔ y - z ∈ C.dual := by
  rw [← echelon_mulVec_eq_iff]; simp [commit]

/-- The commitment after an isometry. -/
def turned (g : Isom p I) (B : Commitment p I) : Commitment p I := commit (g • B.code) (g • B.syndrome)

theorem turned_commit (g : Isom p I) (C : Code p I) (z : I → ZMod p) : turned g (commit C z) = commit (g • C) (g • z) :=
  same_commitment.2 <| by
    rw [← smul_sub, ← smul_dual, Geometry.smul_mem_smul, ← echelon_mulVec_eq_iff]
    exact (mulVec_mulVec z _ _).trans (congrArg (· *ᵥ z) (echelon_mul_self C))

/-- The weights that compare the vectors orthogonal to `e` with the others. -/
def contrast (e v : I → ZMod p) : ℝ := if v ⬝ᵥ e = 0 then 1 else -1 / (p - 1 : ℝ)

/-- The Fourier coefficient at `e` of the bias on the reflections of `B`. -/
def amplitude (φ : Commitment p I → ℝ) (B : Commitment p I) (e : I → ZMod p) : ℝ :=
  (unif (I → ZMod p)).ex fun v => φ (turned (.reflection v) B) * contrast e v

theorem pr_vector (E : (I → ZMod p) → Prop) : (unif (I → ZMod p)).pr E = num E / p ^ Fintype.card I := by
  rw [pr_unif', Nat.card_eq_fintype_card (α := I → ZMod p), Fintype.card_fun, ZMod.card, Nat.cast_pow]; rfl

theorem pow_dim_dual (C : Code p I) : (p : ℝ) ^ C.dual.dim = p ^ Fintype.card I / p ^ C.dim := by
  rw [← dim_add_dim_dual C, pow_add, mul_div_cancel_left₀ _ (pow_pos p_pos _).ne']

theorem pr_coset (C : Code p I) (z : I → ZMod p) : ((unif (I → ZMod p)).pr fun y => y - z ∈ C.dual) = 1 / p ^ C.dim := by
  have := p_pos (p := p)
  rw [pr_vector, num_coset, pow_dim_dual]; field_simp

theorem pr_orthogonal (n : e ≠ 0) : ((unif (I → ZMod p)).pr fun v => v ⬝ᵥ e = 0) = 1 / p := by
  rw [pr_eq_of_unif (law_dotProduct_left n) 0, ZMod.card]

theorem ex_mul_contrast (n : e ≠ 0) (ψ : (I → ZMod p) → ℝ) (c : ℝ) :
    ((unif _).ex fun v => ψ v * contrast e v) = (unif _).ex fun v => (ψ v - c) * contrast e v := by
  have q := p_pos (p := p); have q1 : (p : ℝ) - 1 ≠ 0 := by linarith [p_large (p := p)]
  have : ((unif _).ex fun v => contrast e v) = 0 := by
    simp only [contrast]; rw [Law.ex_ite, pr_orthogonal n]; field_simp; ring
  simp only [sub_mul, Law.ex_sub, Law.ex_const_mul, this, mul_zero, sub_zero]

theorem abs_amplitude_le {ρ : ℝ} (range : ∀ x y, φ x - φ y ≤ 2 * ρ) (n : e ≠ 0) (B : Commitment p I) :
    |amplitude φ B e| ≤ 2 * ρ / p := by
  have q := p_pos (p := p); have q1 : 0 < (p : ℝ) - 1 := by linarith [p_large (p := p)]
  have neg : -1 / (p - 1 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) q1.le
  obtain ⟨u, -, least⟩ := exists_min_image univ (fun v : I → ZMod p => φ (turned (.reflection v) B)) univ_nonempty
  rw [amplitude, ex_mul_contrast n _ (φ (turned (.reflection u) B))]
  refine abs_le.2 ⟨le_of_eq_of_le ?_ (Law.ex_mono _ (φ := fun v => if v ⬝ᵥ e = 0 then 0 else 2 * ρ * (-1 / (p - 1 : ℝ))) fun v => ?_),
    (Law.ex_mono _ (ψ := fun v => if v ⬝ᵥ e = 0 then 2 * ρ else 0) fun v => ?_).trans_eq ?_⟩
  · rw [Law.ex_ite, pr_orthogonal n]; field_simp; ring
  · unfold contrast; split
    · simpa using least v (mem_univ v)
    · exact mul_le_mul_of_nonpos_right (range _ _) neg
  · unfold contrast; split
    · rw [mul_one]; exact range _ _
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (least v (mem_univ v))) neg
  · rw [Law.ex_ite, pr_orthogonal n]; ring

/-- The observer's mean bias on a random code, for the opening `z`. -/
def meanBias (k : ℕ) (φ : Commitment p I → ℝ) (z : I → ZMod p) : ℝ := (randomCode p I k).ex fun C => φ (commit C z)

/-- A syndrome that seldom collides is nearly uniform. -/
theorem sq_sub_le_collision (bound : ∀ B, |φ B| ≤ 1) (σ : Law (I → ZMod p)) (C : Code p I) :
    ((σ.ex fun z => φ (commit C z)) - (unif _).ex fun y => φ (commit C y)) ^ 2 ≤
      p ^ C.dim * (σ.ex fun z => σ.pr fun z' => z - z' ∈ C.dual) - 1 := by
  classical
  have q := p_pos (p := p)
  let D (y : I → ZMod p) : ℝ := p ^ C.dim * σ.pr fun z => y - z ∈ C.dual
  have density (f : (I → ZMod p) → ℝ) (same : ∀ y z, y - z ∈ C.dual → f y = f z) : ((unif _).ex fun y => D y * f y) = σ.ex f := by
    simp only [D, Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_mul_const]
    refine (Law.ex_comm ..).trans (σ.ex_congr fun z => ?_)
    rw [Law.ex_congr _ (ψ := fun y => if y - z ∈ C.dual then p ^ C.dim * f z else 0) fun y => by
      split <;> rename_i m; exacts [by rw [same y z m, mul_one], by simp], Law.ex_ite, pr_coset]
    field_simp; ring
  have one := density (fun _ => 1) fun _ _ _ => rfl
  have two := density D fun y z m => congrArg ((p : ℝ) ^ C.dim * ·) (σ.pr_congr fun x => by
    rw [← sub_add_sub_cancel y z x]; exact C.dual.add_mem_iff_right m)
  rw [← density _ fun y z m => congrArg φ (same_commitment.2 m), ← Law.ex_sub, ← Law.ex_const_mul]
  simp only [← sub_one_mul]
  refine ((Law.ex_mul_sq_le ..).trans (mul_le_of_le_one_right (Law.ex_nonneg _ _ fun _ => sq_nonneg _)
    (Law.ex_le_const _ fun _ => (sq_le_one_iff_abs_le_one _).2 (bound _)))).trans_eq ?_
  rw [Law.ex_congr _ (ψ := fun y => D y * D y - 2 * (D y * 1) + 1) fun y => by ring, Law.ex_add, Law.ex_sub, Law.ex_const_mul, one, two,
    Law.ex_const, Law.ex_const]
  show σ.ex D - _ + _ = σ.ex D - 1; ring

/-- The leftover hash lemma for syndromes. -/
theorem sq_meanBias_sub_le (long : 2 * k + 132 ≤ Fintype.card I) (bound : ∀ B, |φ B| ≤ 1) {σ : Law (I → ZMod p)}
    (spread : ∀ z, σ.mass z ≤ negligible / p ^ k) : (σ.ex (meanBias k φ) - (unif _).ex (meanBias k φ)) ^ 2 ≤ 2 * negligible := by
  classical
  have q := p_pos (p := p); have n0 := negligible_pos
  have collide (z : I → ZMod p) : ((randomCode p I k).ex fun C => σ.pr fun z' => z - z' ∈ C.dual) ≤ (1 + 2 * negligible) / p ^ k := by
    simp only [Law.pr_eq]; rw [Law.ex_comm]; simp only [← Law.pr_eq]
    refine (σ.ex_le_add_pr (bad := (· = z)) (c := (1 + negligible) / p ^ k) (by positivity) (fun _ => Law.pr_le_one ..)
      fun z' ne => ?_).trans ((add_le_add le_rfl (spread z)).trans_eq (by ring))
    have d := dim_line (sub_ne_zero.2 (Ne.symm ne))
    have := (abs_le.1 (abs_pr_le_dual (h := k) (line (z - z')) (by omega) (by omega))).2
    simp only [line_le, d, mul_one] at this
    rw [le_div_iff₀ (by positivity)]; linarith
  unfold meanBias
  rw [σ.ex_comm, (unif _).ex_comm, ← Law.ex_sub]
  refine ((Law.ex_sq_le ..).trans (Law.ex_mono_support _ (ψ := fun C : Code p I =>
    p ^ k * (σ.ex fun z => σ.pr fun z' => z - z' ∈ C.dual) - 1) fun C m => ?_)).trans ?_
  · rw [← ((mem_support_randomCode (by omega)).1 m).2]; exact sq_sub_le_collision bound σ C
  rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_comm]
  linarith [(le_div_iff₀' (pow_pos q k)).1 (σ.ex_le_const collide)]

/-- The reflection in `v` moves `e`. -/
def Moves (e v : I → ZMod p) : Prop := v ⬝ᵥ e ≠ 0 ∧ v ⬝ᵥ v ≠ 0

theorem abs_pr_moves (long : 132 ≤ Fintype.card I) (n : e ≠ 0) : |(unif _).pr (Moves e) - (1 - 1 / p : ℝ) ^ 2| ≤ 4 * tiny := by
  have q := p_large (p := p); have t0 := tiny_pos
  have isotropic (W : Code p I) (d : W.dim ≤ 1) :
      |((unif _).pr fun v => v ∈ W.dual ∧ v ⬝ᵥ v = 0 ∧ v ≠ 0) - 1 / p ^ (W.dim + 1)| ≤ 2 * tiny := by
    have := abs_num_norm_outside_le (bot_le : ⊥ ≤ W) (by omega) 0 0
    simp only [sub_zero, Submodule.mem_bot, pow_dim_dual, div_div, ← pow_succ] at this
    replace := this.trans (mul_le_mul_of_nonneg_left (div_le_self (by positivity) (one_le_pow₀ (by linarith))) (by positivity))
    have N : (0 : ℝ) < p ^ Fintype.card I := by positivity
    rw [← div_le_iff₀ N, ← abs_of_pos N, ← abs_div, abs_of_pos N, sub_div, div_right_comm, div_self N.ne'] at this
    rwa [pr_vector]
  have all := abs_le.1 (isotropic ⊥ (by rw [dim_bot]; omega))
  have some := abs_le.1 (isotropic (line e) (dim_line n).le)
  have split : (unif _).pr (Moves e) + ((unif _).pr fun v => v ⬝ᵥ e = 0) +
      ((unif _).pr fun v => v ∈ (⊥ : Code p I).dual ∧ v ⬝ᵥ v = 0 ∧ v ≠ 0) -
      ((unif _).pr fun v => v ∈ (line e).dual ∧ v ⬝ᵥ v = 0 ∧ v ≠ 0) = 1 := by
    simp only [Law.pr, ← Law.ex_add, ← Law.ex_sub]
    refine (Law.ex_congr _ fun v => ?_).trans (Law.ex_const _ 1)
    by_cases a : v ⬝ᵥ e = 0
    · simp [Moves, mem_dual_line, dot_flip a, a]
    · have : v ≠ 0 := fun k => a (by simp [k])
      by_cases b : v ⬝ᵥ v = 0 <;> simp [Moves, mem_dual_line, mt dot_flip a, a, b, this]
  rw [dim_bot, ← _root_.one_div_pow] at all; rw [dim_line n, ← _root_.one_div_pow] at some; rw [pr_orthogonal n] at split
  simp only [Nat.reduceAdd] at all some
  exact abs_le.2 ⟨by linarith [all.2, some.1], by linarith [all.1, some.2]⟩

theorem reflection_of_not_moves {v : I → ZMod p} (n : ¬Moves e v) : Isom.reflection v • e = e := by
  rw [Isom.reflection_smul, dotProduct_comm e]
  rcases not_and_or.1 n with k | k <;> simp [not_not.1 k]

/-- **The mean amplitude** is the advantage, times `(p - 1) / p²`. -/
theorem abs_ex_amplitude_sub_le (long : 2 * k + 132 ≤ Fintype.card I) (bound : ∀ B, |φ B| ≤ 1) (n : e ≠ 0) :
    |((randomCode p I k).ex fun C => amplitude φ (commit C e) e) -
      (p - 1) / p ^ 2 * (meanBias k φ e - (unif _).ex (meanBias k φ))| ≤ 1 / 2 ^ 120 := by
  classical
  have q := p_large (p := p); have q1 : 0 < (p : ℝ) - 1 := by linarith
  have often := abs_pr_moves (by omega) n
  have half : 1 / 2 ≤ (unif _).pr (Moves e) := by
    have : (1 : ℝ) / p ≤ 1 / 37 := one_div_le_one_div_of_le (by norm_num) q
    linarith [(abs_le.1 often).1, tiny_le, sq_nonneg (1 / p : ℝ)]
  let σ := ((unif _).cond (Moves e)).map fun v => Isom.reflection v • e
  have hashed := sq_meanBias_sub_le (σ := σ) long bound fun z => by
    have few : (num fun v => Moves e v ∧ Isom.reflection v • e = z) ≤ p ^ 1 := by
      refine (num_mono (Q := (· ∈ (⊥ ⊔ line (e - z) : Code p I))) fun v ⟨m, k⟩ => Submodule.mem_sup_right ?_).trans
        ((num_mem _).trans_le (p_pow_le ((dim_sup_line_le ..).trans (by rw [dim_bot]))))
      rw [← k, Isom.reflection_smul, sub_sub_cancel]
      exact (Submodule.smul_mem_iff _ (mul_ne_zero (div_ne_zero two_ne_zero m.2) (mt dot_flip m.1))).1 (self_mem_line _)
    rw [Law.mass_map, Law.pr_cond (by linarith), pr_vector fun v => Moves e v ∧ _]
    refine (div_le_div₀ (by positivity) (div_le_div_of_nonneg_right few (by positivity)) (by norm_num) half).trans ?_
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add]
    refine (p_pow_le_tiny (b := Fintype.card I) (by omega)).trans ?_
    unfold tiny; linarith [mul_pos negligible_pos (pow_pos (p_pos (p := p)) (Fintype.card I))]
  have near := abs_le_of_sq_le_sq (b := 1 / 2 ^ 124) (hashed.trans (by unfold negligible; norm_num)) (by positivity)
  have value : ((randomCode p I k).ex fun C => amplitude φ (commit C e) e) =
      (unif _).pr (Moves e) * ((σ.ex (meanBias k φ) - meanBias k φ e) * (-1 / (p - 1))) :=
    calc _ = (unif _).ex fun v => meanBias k φ (Isom.reflection v • e) * contrast e v :=
          (Law.ex_comm ..).trans (Law.ex_congr _ fun v => by
            simp only [turned_commit, Law.ex_mul_const]; rw [meanBias, ← ex_randomCode_smul (.reflection v) fun C => φ (commit C _)])
      _ = (unif _).ex fun v => if Moves e v then (meanBias k φ (Isom.reflection v • e) - meanBias k φ e) * (-1 / (p - 1)) else 0 :=
          (ex_mul_contrast n _ (meanBias k φ e)).trans (Law.ex_congr _ fun v => by
            split <;> rename_i m
            exacts [by rw [contrast, ite_eq_right m.1], by rw [reflection_of_not_moves m, sub_self, zero_mul]])
      _ = _ := by rw [← Law.pr_mul_ex_cond, Law.ex_mul_const, Law.ex_sub, Law.ex_const]; rfl
  have unit (z) : |meanBias k φ z| ≤ 1 := Law.abs_ex_le_const _ fun _ => bound _
  have gap : |meanBias k φ e - (unif _).ex (meanBias k φ)| ≤ 1 + 1 := (abs_sub _ _).trans (add_le_add (unit e) (Law.abs_ex_le_const _ unit))
  have a := mul_le_mul often gap (abs_nonneg _) (by linarith [tiny_pos])
  have b := mul_le_mul ((abs_of_nonneg (by linarith)).trans_le ((unif _).pr_le_one (Moves e))) near (abs_nonneg _) zero_le_one
  rw [← abs_mul] at a b
  refine le_trans (le_of_eq ?_) ((div_le_self (abs_nonneg _) (show (1 : ℝ) ≤ |(p : ℝ) - 1| by rw [abs_of_pos q1]; linarith)).trans
    (((abs_sub _ _).trans (add_le_add a b)).trans (by unfold tiny negligible; norm_num)))
  rw [← abs_div, value]; congr 1; field_simp; ring

end EKEX.Ends
