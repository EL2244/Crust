import KRW.Statements
import KRW.Chains.Parameters
import KRW.Towers.Deep
import KRW.Logarithmic.Implications

/-!
# The tight forms are false (Theorem 1.1 and Corollary 1.2)

If the encryption is secure, then every outer function is almost free on top of a chain. If no function at all has that
property, then stacking the outer functions that add most gives deep towers, and these make the encryption secure.
-/

noncomputable section

namespace KRW

open Filter Measure

variable {M : Measure}

/-- Unused variables change nothing. -/
theorem exists_padded {κ : Type} [Fintype κ] {n : ℕ} (hn : Fintype.card κ ≤ n) {g : BoolFn κ} (hg : g.NonConstant) :
    ∃ g' : BoolFn (Fin n), g'.NonConstant ∧ M.of g' = M.of g ∧ ∀ (m : ℕ) (f : BoolFn (Fin m)), M.of (f ⋄ g') = M.of (f ⋄ g) := by
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
  obtain ⟨x, y, ne⟩ := hg
  exact ⟨fun z => g fun j => z (e j),
    ⟨Function.extend e x default, Function.extend e y default, by simpa only [e.injective.extend_apply] using ne⟩,
    of_rename g e.injective, fun _ f => of_rename (f ⋄ g) (Function.injective_id.prodMap e.injective)⟩

/-- **Theorem 1.1.** -/
theorem every_outer_function_is_almost_free : EveryOuterFunctionIsAlmostFree := by
  intro M ε hε
  by_contra none
  -- Otherwise, for every large `m`, some `f` adds more than `εm` to any given `g` on at most `2ᵐ` bits.
  have gains : ∀ᶠ m : ℕ in atTop, ∀ (κ : Type) [Fintype κ] (g : BoolFn κ), Fintype.card κ ≤ 2 ^ m → g.NonConstant →
      ∃ f : BoolFn (Fin m), M.of g + ε * m < M.of (f ⋄ g) := by
    refine (not_frequently.1 none).mono fun m none κ _ g short hg => ?_
    obtain ⟨g', hg', same, same'⟩ := exists_padded (M := M) short hg
    simpa only [same, same', not_forall, not_le] using not_and.1 (not_exists.1 none g') hg'
  -- Then towers are deep, so inversion is deep, and the encryption is secure.
  have everyInner : EveryInner M .total := by
    refine ⟨min ε 1, lt_min hε one_pos, gains.mono fun m gains n g short allowed => ?_⟩
    obtain ⟨g, hg, rfl⟩ := allowed.total
    have short : lg n ≤ m := short.trans (mul_le_of_le_one_left m.cast_nonneg (min_le_right _ _))
    refine (gains _ g (by simpa using lg_le_natCast_iff.1 short) hg).imp fun f gain => ?_
    simp only [toPartial_comp, ofPartial_toPartial]
    linarith [mul_le_mul_of_nonneg_right (min_le_left ε 1) m.cast_nonneg]
  have secure : Secure .depth (3 / 4) := everyInner.secure.depth
  -- But then no `f` adds that much to a chain.
  obtain ⟨m, gains, short, nonConstant, free⟩ := (gains.and (chain_almost_free secure M ε hε)).exists
  obtain ⟨f, gain⟩ := gains _ _ short nonConstant
  exact gain.not_ge (free f)

/-- **Proposition 10.9.** -/
theorem explicit_under_weak_conjecture : ExplicitUnderWeakConjecture := fun weak => chain_almost_free weak.secure

theorem ForRandom.mono {m : ℕ} {P Q : BoolFn (Fin m) → Prop} (h : ForRandom m P) (imp : ∀ f, P f → Q f) : ForRandom m Q :=
  le_trans h (Law.pr_mono _ imp)

theorem random_function_is_deep : RandomFunctionIsDeep := fun M ε hε => by
  filter_upwards [forRandom_le_of M hε, eventually_lg_le hε 3, eventually_le_lg 1] with m deep small one
  exact deep.mono fun f lower => abs_le.2 ⟨by linarith, by linarith [M.of_le_truthTable f]⟩

/-- **Corollary 1.2.** -/
theorem random_outer_function_falls_short : RandomOuterFunctionFallsShort := by
  intro M α c c' hc hα
  have α0 : 0 < α := hc.trans_lt hα
  obtain ⟨ε, hε, gap⟩ : ∃ ε > (0 : ℝ), (α + 3) * ε = α - c :=
    ⟨(α - c) / (α + 3), div_pos (sub_pos.2 hα) (by positivity), by field_simp⟩
  refine (every_outer_function_is_almost_free M ε hε).mp ?_
  filter_upwards [forRandom_le_of M hε, exists_le_of M hε, eventually_lg_le hε c', eventually_const_le hε 1]
    with m random ⟨f₀, deep⟩ small large ⟨g, hg, free⟩
  have short (f : BoolFn (Fin m)) (deep : (1 - ε) * m ≤ M.of f) :
      M.of (f ⋄ g) < α * M.of f + M.of g - c * lg (2 ^ m) - c' * lg m := by
    rw [lg_two_pow]
    linarith [free f, mul_le_mul_of_nonneg_left deep α0.le, congrArg (· * (m : ℝ)) gap]
  exact ⟨g, hg, random.mono short, fun f hardest => short f (deep.trans (hardest f₀))⟩

theorem tight_forms_are_false : TightFormsAreFalse := by
  intro M c C hc conjecture
  obtain ⟨m, ⟨g, hg, -, short⟩, ⟨f₀, deep⟩, large, hm⟩ :=
    ((random_outer_function_falls_short M 1 (max c 0) 2 (le_max_right _ _) (max_lt hc one_pos)).and_eventually
      ((exists_le_of M one_half_pos).and ((eventually_le_lg C).and (eventually_gt_atTop 0)))).exists
  obtain ⟨f, hardest⟩ := Finite.exists_max (M.of (ι := Fin m))
  have hf : f.NonConstant := nonConstant_of_pos (M := M) (by linarith [hardest f₀, Nat.cast_pos (α := ℝ).2 hm])
  have predicted := conjecture _ _ f _ hf (hg.allowed _)
  simp only [toPartial_comp, ofPartial_toPartial, lg_mul hm.ne' (Nat.two_pow_pos m).ne'] at predicted
  have actual : M.of (f ⋄ g) < _ := short f hardest
  linarith [mul_le_mul_of_nonneg_right (le_max_left c 0) (lg_nonneg (2 ^ m)), mul_le_mul_of_nonneg_right hc.le (lg_nonneg m)]

end KRW
