import PolyMultipliers.SeedLemmaRado
/-! Values of δ and η for several generators. -/
open Polynomial Finset Module Matrix
open scoped Classical
namespace PolyMultLevels
variable {K I : Type} [Field K] [Fintype I] {Y Al : Finset K} {γ : Gen K I} {δ : ℝ}

lemma Ex_le {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ} {E : α → Prop} {p q : ℝ}
    (h1 : ∀ a, E a → f a ≤ p + q) (h2 : ∀ a, ¬ E a → f a ≤ q) : Ex f ≤ Pr E * p + q := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [Ex, div_le_iff₀ hc, Pr_eq_sum E]
  calc _ ≤ ∑ a, ((if E a then (1 : ℝ) else 0) * p + q) := by
        refine sum_le_sum fun a _ => ?_
        split_ifs with hb
        · linarith [h1 a hb]
        · linarith [h2 a hb]
    _ = _ := by
        rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]; field_simp

lemma Pr_def {α : Type} [Fintype α] (E : α → Prop) [DecidablePred E] :
    Pr E = #{a | E a} / Fintype.card α := by unfold Pr; congr

lemma inv_card_le_one (hY : Y.Nonempty) : (1 / #Y : ℝ) ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast hY.card_pos) (by positivity)

lemma Gen.Delta.nonneg [Nonempty I] (h : γ.Delta δ) : 0 ≤ δ :=
  (Pr_nonneg _).trans (h 1 one_ne_zero)

lemma eta_zero (hY : Y.Nonempty) (d : ℕ) : γ.Eta Y d 1 := fun _ _ => by
  simpa using Ex_le (E := fun _ => False) (p := 0) (q := 1) (fun _ h => h.elim)
    fun _ _ => pow_le_one₀ (by positivity) (inv_card_le_one hY)

theorem eta_uniform (d : ℕ) : (Gen.uniform K I).Eta Y d ((1 / #Y) ^ d) := fun π h => by
  simp [Gen.uniform, Ex, h]

theorem eta_one (hY : Y.Nonempty) (h : γ.Delta δ) : γ.Eta Y 1 (δ + (1 - δ) / #Y) := fun π hπ => by
  have h1 := inv_card_le_one hY
  have h0 : π 0 ≠ 0 := fun e => by
    rw [show π = 0 from Matrix.ext fun i j => by rw [Subsingleton.elim i 0, e]; rfl] at hπ
    simp at hπ
  refine (Ex_le (E := fun σ => π 0 ᵥ* γ.G σ = 0) (p := 1 - 1 / #Y) (q := 1 / #Y)
    (fun σ _ => ?_) fun σ hσ => ?_).trans ?_
  · rw [sub_add_cancel]; exact pow_le_one₀ (by positivity) h1
  · refine pow_le_of_le_one (by positivity) h1 fun e => hσ ?_
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at e
    funext t
    have := congrFun (LinearMap.congr_fun e (Pi.single t 1)) 0
    simp only [mulVecLin_apply, mulVec_single_one] at this
    exact this
  · have := mul_le_mul_of_nonneg_right (h _ h0) (sub_nonneg.2 h1)
    rw [sub_div]
    simp only [div_eq_mul_inv] at *
    linarith

lemma ker_rank {d : ℕ} {L : Type} [Fintype L] (A : Matrix (Fin d) L K) :
    A.rank + finrank K (LinearMap.ker A.vecMulLinear) = d := by
  rw [← rank_transpose, Matrix.rank, mulVecLin_transpose, LinearMap.finrank_range_add_finrank_ker]
  simp

theorem eta_univ [Fintype K] (h : γ.Delta δ) (h0 : 0 ≤ δ) (d : ℕ) :
    γ.Eta univ d ((1 / Fintype.card K) ^ d + δ) := fun π hπ => by
  have hQ : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have key : ∀ {L : Type} [Fintype L] (A : Matrix (Fin d) L K),
      Pr (fun φ : Fin d → K => φ ᵥ* A = 0) = (1 / Fintype.card K) ^ A.rank := fun A => by
    have h1 := Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker A.vecMulLinear)
    rw [Fintype.card_subtype] at h1
    simp only [LinearMap.mem_ker, vecMulLinear_apply] at h1
    rw [Pr_def, show #{φ : Fin d → K | φ ᵥ* A = 0} = _ from by convert h1, Fintype.card_fun,
      Fintype.card_fin]
    push_cast
    rw [← congrArg ((Fintype.card K : ℝ) ^ ·) (ker_rank A), pow_add, one_div, inv_pow]; field_simp
  have inj : ∀ φ : Fin d → K, φ ≠ 0 → φ ᵥ* π ≠ 0 := fun φ hφ e => by
    have h1 := ker_rank π
    rw [hπ, add_eq_left, Submodule.finrank_eq_zero] at h1
    exact hφ ((Submodule.eq_bot_iff _).1 h1 φ e)
  simp only [card_univ, ← key, Ex]
  rw [← Pr_prod fun q : γ.Seed × (Fin d → K) => q.2 ᵥ* (π * γ.G q.1) = 0,
    ← Pr_equiv (Equiv.prodComm _ _)]
  refine (Pr_prod_le (Bad := fun φ => φ = 0) zero_le_one h0 (fun _ _ => Pr_le_one _)
    fun φ hφ => ?_).trans (le_of_eq ?_)
  · simpa only [Equiv.prodComm_apply, Prod.swap, ← vecMul_vecMul] using h _ (inj φ hφ)
  · simpa using key (1 : Matrix (Fin d) (Fin d) K)

theorem delta_uniform : (Gen.uniform K I).Delta 0 := fun φ hφ => by
  rw [Pr_false fun σ => by simpa [Gen.uniform] using hφ]

variable [Nonempty Al]
lemma Pr_roots {p : K[X]} (hp : p ≠ 0) {n : ℕ} (hn : p.natDegree ≤ n) :
    Pr (fun a : Al => p.eval (a : K) = 0) ≤ n / #Al := by
  rw [← Fintype.card_coe]
  refine Pr_le_of_card (le_trans ?_ ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans hn)))
  exact card_le_card_of_injOn Subtype.val (fun a ha => by simpa [hp] using ha)
    Subtype.val_injective.injOn

theorem delta_powers (w : ℕ) : (Gen.powers w Al).Delta ((w - 1 : ℕ) / #Al) := fun φ hφ => by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hφ
  have hp : (∑ i : Fin w, C (φ i) * X ^ (i : ℕ)) ≠ 0 := fun e => hi (by
    simpa [coeff_X_pow, Fin.val_inj] using congrArg (coeff · i) e)
  refine (Pr_mono fun a ha => ?_).trans (Pr_roots hp
    (Nat.le_sub_one_of_lt ((natDegree_lt_iff_degree_lt hp).2 (degree_sum_fin_lt _))))
  simpa [Gen.powers, vecMul, dotProduct, eval_finsetSum] using congrFun ha ()

theorem delta_tensor (I₁ I₂ : Type) [Fintype I₁] [Fintype I₂] :
    (Gen.tensor I₁ I₂ Al).Delta (1 / #Al) := fun φ hφ => by
  obtain ⟨⟨i, t⟩, hi⟩ := Function.ne_iff.1 hφ
  have := slice (Z := Unit) (Finset.nonempty_coe_sort.1 ‹_›) (⊥ : Submodule K K)
    (fun i => φ (i, t)) 0 (t₀ := i) hi
  rw [← Pr_equiv (Equiv.prodUnique _ Unit)]
  refine (Pr_mono fun u hu => ?_).trans (this.trans
    (mul_le_of_le_one_right (by positivity) (Pr_le_one _)))
  rw [Submodule.mem_bot]
  simpa [vecMul, dotProduct, Fintype.sum_prod_type, mul_comm] using congrFun hu t

theorem vec_tensor {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂] (κ : (Gen.tensor I₁ I₂ Al).Coins Y)
    (i : I₁ × I₂) : (Gen.tensor I₁ I₂ Al).vec κ i = κ.1 i.1 * κ.2 i.2 := by
  simp [Gen.tensor, Gen.vec, mulVec, dotProduct]

lemma ml_aux (l : ℕ) : ∀ φ : (Fin l → Bool) → K, φ ≠ 0 →
    Pr (fun a : Fin l → Al => ∑ b, φ b * ∏ i, (if b i then (a i : K) else 1) = 0) ≤ l / #Al := by
  induction l with
  | zero =>
    intro φ hφ
    rw [Pr_false fun a h => hφ (funext fun b => by
      rw [Fintype.sum_subsingleton _ b] at h; simpa using h)]
    simp
  | succ l ih =>
    intro φ hφ
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hφ
    let p : K[X] := C (φ (Fin.cons true (Fin.tail b))) * X + C (φ (Fin.cons false (Fin.tail b)))
    have hp : p ≠ 0 := fun e => hb (by
      have h0 := congrArg (coeff · 0) e
      have h1 := congrArg (coeff · 1) e
      simp [p] at h0 h1
      rw [← Fin.cons_self_tail b]
      cases b 0 <;> assumption)
    rw [← Pr_equiv (Fin.consEquiv fun _ => Al)]
    refine (Pr_prod_le (Bad := fun a : Al => p.eval (a : K) = 0) zero_le_one (by positivity)
      (fun _ _ => Pr_le_one _) fun a ha => (Pr_mono fun a' h => ?_).trans
        (ih (fun b => φ (Fin.cons true b) * a + φ (Fin.cons false b)) fun e => ha ?_)).trans ?_
    · rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type_right] at h
      simpa [Fin.consEquiv, Fin.prod_univ_succ, add_mul, mul_assoc] using h
    · simpa [p] using congrFun e (Fin.tail b)
    · have := Pr_roots (Al := Al) hp natDegree_linear_le
      push_cast at this ⊢
      rw [add_div]; linarith

theorem delta_multilinear (l : ℕ) : (Gen.multilinear l Al).Delta (l / #Al) := fun φ hφ =>
  (Pr_mono fun _ ha => congrFun ha ()).trans (ml_aux l φ hφ)

omit [Nonempty Al]
section
variable {L D D' : Type} [Field L] [Algebra K L] [Fintype D] [Fintype D'] {γ : Gen L I}
  (b : Basis D' K L) {pr : L →ₗ[K] D → K}

theorem delta_restrict (hs : Function.Surjective pr) (h : γ.Delta δ) :
    (γ.restrict b pr).Delta δ := by
  intro φ hφ
  have := Module.Finite.of_basis b
  obtain ⟨⟨x₀, i₀⟩, h0⟩ := Function.ne_iff.1 hφ
  obtain ⟨y₀, hy⟩ := hs (Pi.single x₀ 1)
  let f : I → Dual K L := fun i => ∑ x, φ (x, i) • LinearMap.proj x ∘ₗ pr
  have hf : f i₀ y₀ ≠ 0 := by simpa [f, hy, Pi.single_apply] using h0
  let Φ : L →ₗ[K] Dual K L := (LinearMap.mul K L).compr₂ (f i₀)
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun a ha => by
    by_contra hne
    apply hf
    simpa [Φ, hne] using LinearMap.congr_fun ha (a⁻¹ * y₀)
  choose ψ hψ using fun i => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 inj (f i)
  refine (Pr_mono fun σ hσ => funext fun t => inj (b.ext fun x => ?_)).trans
    (h ψ fun e => hf (by rw [← hψ, e]; simp))
  have h1 : ∀ i y, f i₀ (ψ i * y) = f i y := fun i y => LinearMap.congr_fun (hψ i) y
  have h2 := congrFun hσ (x, t)
  simp only [vecMul, dotProduct, Fintype.sum_prod_type_right] at h2
  simp only [Φ, vecMul, dotProduct, LinearMap.compr₂_apply, LinearMap.mul_apply',
    mul_assoc, map_sum, LinearMap.sum_apply, h1]
  simpa [f] using h2

theorem vec_restrict (κ : (γ.restrict b pr).Coins Y) (x : D) (i : I) :
    (γ.restrict b pr).vec κ (x, i) =
      pr (γ.shift κ.1 i + ∑ t, γ.G κ.1 i t * ∑ x', (κ.2 (x', t) : K) • b x') x := by
  simp [Gen.vec, mulVec, dotProduct, Fintype.sum_prod_type_right, mul_sum, mul_comm]
end

theorem delta_shared (A : Type) [Fintype A] (h : γ.Delta δ) : (γ.shared A).Delta δ := fun φ hφ => by
  obtain ⟨⟨a, i⟩, h0⟩ := Function.ne_iff.1 hφ
  refine (Pr_mono fun σ hσ => funext fun t => ?_).trans
    (h (fun i => φ (a, i)) (Function.ne_iff.2 ⟨i, h0⟩))
  simpa [vecMul, dotProduct, Fintype.sum_prod_type_right] using congrFun hσ (a, t)

theorem hit_of_bias [Fintype K] {Z : Type} [Fintype Z] [Nonempty Z] {c : Z → I → K} (h : Bias c δ)
    (h0 : 0 ≤ δ) (d : ℕ) : Hit c d ((1 / Fintype.card K) ^ d + δ) := fun π hπ v => by
  have hZ : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hQ : (0 : ℝ) < (Fintype.card K : ℝ) ^ d := pow_pos (by exact_mod_cast Fintype.card_pos) _
  have hs : Function.Surjective π.mulVecLin := LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (hπ.trans (finrank_fin_fun K).symm))
  have h1 : ((#{z | π *ᵥ c z = v} * Fintype.card K ^ d : ℕ) : ℂ) =
      ∑ ψ : AddChar (Fin d → K) ℂ, (∑ z, ψ (π *ᵥ c z)) * ψ (-v) := by
    simp only [sum_mul, ← AddChar.map_add_eq_mul]
    rw [sum_comm]
    simp only [AddChar.sum_apply_eq_ite, ← sub_eq_add_neg, sub_eq_zero]
    rw [← sum_filter]; simp
  have h2 := (congrArg norm h1).trans_le ((norm_sum_le _ _).trans (sum_le_sum
    (g := fun ψ => (if ψ = 0 then (Fintype.card Z : ℝ) else 0) + δ * Fintype.card Z) fun ψ _ => by
      rw [norm_mul, AddChar.norm_apply, mul_one]
      split_ifs with hψ
      · simp [hψ]; positivity
      · rw [zero_add, ← div_le_iff₀ hZ]
        refine h (ψ.compAddMonoidHom π.mulVecLin.toAddMonoidHom) fun e => hψ (AddChar.ext _ _ fun y => ?_)
        obtain ⟨x, rfl⟩ := hs y
        exact DFunLike.congr_fun e x))
  rw [Complex.norm_natCast, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), sum_const, card_univ,
    AddChar.card_eq, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  rw [Pr_def, div_le_iff₀ hZ, one_div, inv_pow]
  refine le_of_mul_le_mul_right (h2.trans_eq ?_) hQ
  field_simp

/-- unscaled powers `(a, a², …, a^w)` -/
theorem hit_unscaled [Nonempty Al] (w : ℕ) :
    Hit (fun (a : Al) (i : Fin w) => (a : K) ^ ((i : ℕ) + 1)) 1 (w / #Al) := fun π hπ v => by
  obtain ⟨i, hi⟩ : ∃ i, π 0 i ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [show π = 0 from Matrix.ext fun x i => by rw [Subsingleton.elim x 0, hc]; rfl] at hπ
    simp at hπ
  have hp : (∑ i : Fin w, C (π 0 i) * X ^ ((i : ℕ) + 1) - C (v 0)) ≠ 0 := fun e => hi (by
    simpa [coeff_X_pow, Fin.val_inj, coeff_C] using congrArg (coeff · (i + 1)) e)
  refine (Pr_mono fun a ha => ?_).trans (Pr_roots hp ((natDegree_sub_C).trans_le
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2)))
  simpa [mulVec, dotProduct, eval_finsetSum, sub_eq_zero] using congrFun ha 0
end PolyMultLevels
