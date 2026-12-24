import PolyMultipliers.PinnedFoldChain
/-! Pinned folds for rows of polynomials and multilinear pins. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B F : Type} [Field B] [Field F] [Fintype F] [Algebra B F] {Dom : Finset B} {k l R : ℕ}

/-- `tableExt` as a linear map -/
noncomputable def mleL (cells : degreeLT F k →ₗ[F] (Fin l → Bool) → F) (ξ : Fin R → F) (ζ : Fin l → F) :
    ((Fin R → Bool) → degreeLT F k) →ₗ[F] F where
  toFun := tableExt cells ξ ζ
  map_add' f g := by simp [tableExt, mul_add, sum_add_distrib]
  map_smul' c f := by simp [tableExt, mul_sum, mul_left_comm]

/-- coordinate `n` of a point, or 0 -/
def coord (ξ : Fin R → F) (n : ℕ) : F := if h : n < R then ξ ⟨n, h⟩ else 0

lemma mle_zero {cells : degreeLT F k →ₗ[F] (Fin l → Bool) → F} (hc : Function.Injective cells) {R' : ℕ}
    (h : R' ≤ R) {f : (Fin R' → Bool) → degreeLT F k} (hf : f ≠ 0) :
    Pr (fun p : (Fin R → F) × (Fin l → F) =>
      tableExt cells (fun i : Fin R' => coord p.1 (R - R' + i)) p.2 f = 0) ≤ (R + l : ℕ) / Fintype.card F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hf
  have h1 := Pr_eqw l (cells (f b)) fun e => hb (hc (e.trans (map_zero _).symm))
  rw [Pr_swap]
  refine (Pr_prod_le (Bad := fun ζ : Fin l → F => ∑ u, eqw ζ u • cells (f b) u = 0)
    (q := R' / Fintype.card F) zero_le_one (by positivity) (fun _ _ => Pr_le_one _)
    fun ζ hζ => ?_).trans ?_
  · have h2 := Pr_eqw R' (fun b => ∑ u, eqw ζ u * cells (f b) u) fun e => hζ (congrFun e b)
    rw [← Pr_snd_eq (α := Fin d → F)] at h2
    rw [← Pr_equiv (Fin.appendEquiv d R')]
    refine le_trans (le_of_eq (Pr_congr fun c => ?_)) h2
    have e : (fun i : Fin R' => coord (Fin.appendEquiv d R' c) (d + R' - R' + i)) = c.2 := by
      funext i
      rw [Nat.add_sub_cancel, coord, dite_eq_left (Nat.add_lt_add_left i.2 d)]
      exact Fin.append_right c.1 c.2 i
    simp only [Prod.fst_swap, Prod.snd_swap, e, tableExt, smul_eq_mul]
  · have : (0 : ℝ) ≤ d / Fintype.card F := by positivity
    push_cast
    rw [add_div, add_div]
    linarith

theorem pinned_hyps {cells : degreeLT F k →ₗ[F] (Fin l → Bool) → F} (hc : Function.Injective cells)
    {A₁ : ℕ} (hk : k ≤ A₁) (R : ℕ) :
    ∃ (col : Dom → degreeLT F k →ₗ[F] F)
      (val : ∀ R' : ℕ, (Fin R → F) × (Fin l → F) → ((Fin R' → Bool) → degreeLT F k) →ₗ[F] F),
      (∀ x f, col x f = ev f.1 x) ∧ (∀ p f, val R p f = tableExt cells p.1 p.2 f) ∧
      (∀ p f, val 0 p f = tableExt cells ![] p.2 f) ∧
      (∀ R' < R, ∀ p f, val (R' + 1) p f = val R' p (fun b => f (Fin.cons false b)) +
        (if h : R' < R then p.1 (Fin.rev ⟨R', h⟩) else 0) *
          val R' p fun b => f (Fin.cons true b) - f (Fin.cons false b)) ∧
      (∀ R' ≤ R, ∀ f ≠ 0, Pr (fun p => val R' p f = 0) ≤ (R + l : ℕ) / Fintype.card F) ∧
      ∀ (R' : ℕ) (W : Dom → (Fin R' → Bool) → F),
        {f | A₁ ≤ #{x | (col x).compLeft _ f = W x}}.encard ≤ pack Dom A₁ k := by
  refine ⟨fun x => leval (algebraMap B F x) ∘ₗ Submodule.subtype _,
    fun R' p => mleL cells (fun i : Fin R' => coord p.1 (R - R' + i)) p.2, fun _ _ => rfl,
    fun p f => congrArg (fun ξ => tableExt cells ξ p.2 f) (_root_.funext fun i => ?_),
    fun p f => congrArg (fun ξ => tableExt cells ξ p.2 f) (Subsingleton.elim _ _),
    (fun R' h p f => by
      have e : (fun i : Fin (R' + 1) => coord p.1 (R - (R' + 1) + i)) =
          Fin.cons (p.1 (Fin.rev ⟨R', h⟩)) fun i : Fin R' => coord p.1 (R - R' + i) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact dite_eq_left (Fin.rev ⟨R', h⟩).2
        · rw [Fin.cons_succ, Fin.val_succ]
          exact congrArg _ (by omega)
      have := sum_eqw_cons (V := F) (p.1 (Fin.rev ⟨R', h⟩)) (fun i : Fin R' => coord p.1 (R - R' + i))
        fun b => ∑ u, eqw p.2 u * cells (f b) u
      simp only [smul_eq_mul] at this
      show tableExt cells _ _ _ = tableExt cells _ _ _ + _ * tableExt cells _ _ _
      simp only [tableExt, e, this, dite_eq_left h, map_sub, Pi.sub_apply, mul_sub, sum_sub_distrib]
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring),
    fun R' h f hf => mle_zero hc h hf, fun R' W => encard_le_pack (fun f => fitSet f W) hk
      (fun f hf => le_trans hf (card_le_card fun x hx => mem_filter.2 ⟨mem_univ _,
        congrFun (mem_filter.1 hx).2⟩))
      fun f _ f' _ h => _root_.funext fun b => Subtype.ext (sub_eq_zero.1 (eq_zero_of_ev
        (S := fitSet f W ∩ fitSet f' W) (deg_lt_mono (deg_sub_lt (mem_degreeLT.1 (f b).2)
          (mem_degreeLT.1 (f' b).2)) h) fun x hx => by
        rw [ev_sub, (mem_filter.1 (mem_inter.1 hx).1).2 b, (mem_filter.1 (mem_inter.1 hx).2).2 b,
          sub_self]))⟩
  rw [Nat.sub_self, zero_add, coord, dite_eq_left i.2]

theorem pinned_rs {cells : degreeLT F k →ₗ[F] (Fin l → Bool) → F} (hc : Function.Injective cells)
    {A₁ ℒ j₂ j₃ τ : ℕ} (hk : k ≤ A₁) (hℒ : pack Dom A₁ k ≤ ℒ) (h₀ : 0 < ℒ) (hR : 0 < R) (h₂ : 0 < j₂)
    (h₃ : 0 < j₃) (h₃' : j₃ ≤ Fintype.card F) {η₁ η₂ : ℝ}
    (hη₁ : η₁ = (Fintype.card F * ℒ / j₃) ^ 3 * ((R + l : ℕ) / Fintype.card F) ^ τ)
    (hη₂ : η₂ = ∑ i ∈ range R, η₁ ^ ((i + 1 : ℕ) : ℝ)⁻¹) {ε₁ ε : ℝ≥0} (hε₁ : η₁ + η₂ ≤ ε₁)
    (hε : (#Dom / j₂ + j₃) / Fintype.card F + η₂ ≤ ε) (W : Dom → (Fin R → Bool) → F) :
    (Proto.coin ε₁ (Fin τ → (Fin R → F) × (Fin l → F)) fun χ => .send (Fin τ → F) fun v =>
      (moved (degreeLT F k) (fun i t => if h : i < R then (χ t).1 (Fin.rev ⟨i, h⟩) else 0)
        ε R W v).bind fun o => .done
        (Set.InjOn (fun f t => tableExt cells (χ t).1 (χ t).2 f) {f | A₁ ≤ #(fitSet f W)} ∧
        ∀ g, (∀ t, tableExt cells ![] (χ t).2 g = o.2.2 t) → A₁ + R * j₂ ≤ #(fitSet g o.2.1) →
          ∃ f, (∀ t, tableExt cells (χ t).1 (χ t).2 f = v t) ∧ g = o.1 f ∧
            #(fitSet g o.2.1 \ fitSet f W) ≤ R * j₂)).RBR id := by
  let col : Dom → degreeLT F k →ₗ[F] F := fun x => leval (algebraMap B F x) ∘ₗ Submodule.subtype _
  have mem : ∀ {R' : ℕ} (f : (Fin R' → Bool) → degreeLT F k) (W : Dom → (Fin R' → Bool) → F) x,
      x ∈ fitSet f W ↔ (col x).compLeft _ f = W x := fun f W x => by
    rw [fitSet, mem_filter, funext_iff]
    exact and_iff_right (mem_univ _)
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < η₁ := by rw [hη₁]; positivity
  have hC : (ℒ.choose 2 : ℝ) * ((R + l : ℕ) / Fintype.card F) ^ τ ≤ η₁ := by
    rw [hη₁]
    refine mul_le_mul_of_nonneg_right (le_trans (b := (ℒ : ℝ) ^ 3) ?_
      (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 3)) (by positivity)
    · exact_mod_cast (Nat.choose_le_pow ℒ 2).trans (Nat.pow_le_pow_right h₀ (by norm_num))
    · rw [le_div_iff₀ (by exact_mod_cast h₃), mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₃') (Nat.cast_nonneg _)
  obtain ⟨bad, b1, b2⟩ := pinned_chain (Pt := (Fin R → F) × (Fin l → F)) col
    (fun R' p => mleL cells (fun i : Fin R' => coord p.1 (R - R' + i)) p.2)
    (fun i p => if h : i < R then p.1 (Fin.rev ⟨i, h⟩) else 0) (A₁ := A₁) (ℒ := ℒ) (j₂ := j₂) (j₃ := j₃)
    (τ := τ) (R := R) (fun R' h p f => by
      have e : (fun i : Fin (R' + 1) => coord p.1 (R - (R' + 1) + i)) =
          Fin.cons (p.1 (Fin.rev ⟨R', h⟩)) fun i : Fin R' => coord p.1 (R - R' + i) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact dite_eq_left (Fin.rev ⟨R', h⟩).2
        · rw [Fin.cons_succ, Fin.val_succ]
          exact congrArg _ (by omega)
      have := sum_eqw_cons (V := F) (p.1 (Fin.rev ⟨R', h⟩)) (fun i : Fin R' => coord p.1 (R - R' + i))
        fun b => ∑ u, eqw p.2 u * cells (f b) u
      simp only [smul_eq_mul] at this
      show tableExt cells _ _ _ = tableExt cells _ _ _ + _ * tableExt cells _ _ _
      simp only [tableExt, e, this, dite_eq_left h, map_sub, Pi.sub_apply, mul_sub, sum_sub_distrib]
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring)
    (η₀ := (R + l : ℕ) / Fintype.card F) (by positivity) (fun R' h f hf => mle_zero hc h hf) h₂ h₃
    (fun R' _ W => le_trans (encard_le_pack (fun f => fitSet f W) hk
      (fun f hf => le_trans hf (card_le_card fun x hx => (mem f W x).2 (by simpa using hx)))
      fun f _ f' _ h => _root_.funext fun b => Subtype.ext (sub_eq_zero.1 (eq_zero_of_ev
        (S := fitSet f W ∩ fitSet f' W) (deg_lt_mono (deg_sub_lt (mem_degreeLT.1 (f b).2)
          (mem_degreeLT.1 (f' b).2)) h) fun x hx => by
        rw [ev_sub, (mem_filter.1 (mem_inter.1 hx).1).2 b, (mem_filter.1 (mem_inter.1 hx).2).2 b,
          sub_self]))) (Nat.cast_le.2 hℒ))
    (θ := fun i => η₁ ^ ((i + 1 : ℕ) : ℝ)⁻¹) (fun i => Real.rpow_pos_of_pos hpos _)
    (fun i _ => (hη₁.symm.trans (Real.rpow_inv_natCast_pow hpos.le i.succ_ne_zero).symm).le)
    (ε₁ := ε₁) (ε := ε) ((add_le_add hC hη₂.ge).trans hε₁) (by rwa [Fintype.card_coe, ← hη₂]) W
  refine ⟨bad, b1, fun χ hχ v => (Proto.rbr_bind _ _).2
    (((Proto.rbr_bind _ _).1 (b2 χ hχ v)).mono fun o ho => ?_)⟩
  have top : ∀ ξ : Fin R → F, (fun i : Fin R => coord ξ (R - R + i)) = ξ := fun ξ => by
    funext i
    rw [Nat.sub_self, zero_add, coord, dite_eq_left i.2]
  have big : ∀ {R' a : ℕ} {f : (Fin R' → Bool) → degreeLT F k} {W : Dom → (Fin R' → Bool) → F},
      a ≤ #(fitSet f W) → a ≤ #{x | (col x).compLeft _ f = W x} := fun h =>
    h.trans (card_le_card fun x hx => by simpa using (mem _ _ x).1 hx)
  obtain ⟨h1, h2⟩ := ho
  simp only [top] at h1 h2
  refine ⟨h1.mono fun f hf => big hf, fun g hg hA => ?_⟩
  obtain ⟨f, a, b, c⟩ := h2 g (fun t => Eq.trans
    (congrArg (fun ξ => tableExt cells ξ (χ t).2 g) (Subsingleton.elim _ _)) (hg t)) (big hA)
  refine ⟨f, a, b, le_trans (card_le_card fun x hx => ?_) c⟩
  simpa only [mem_sdiff, mem, mem_filter, mem_univ, true_and] using hx

/-- rows of degree below `k ≤ 2^l` have such cells -/
theorem cells_exist (h : k ≤ 2 ^ l) :
    ∃ cells : degreeLT F k →ₗ[F] (Fin l → Bool) → F, Function.Injective cells :=
  finrank_le_iff_exists_linearMap.1 (by
    simpa [finrank_eq_card_basis (degreeLT.basis F k)] using h)
end PolyMultLevels
