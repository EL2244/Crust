import KRW.Logarithmic.Implications
import KRW.Encryption.Evaluation
import KRW.Encryption.Validity
import KRW.Inversion.Step
import KRW.Towers.Secure
import KRW.Certificates.Attacker

/-!
# The hypothesis that every inner function gains (Theorems 11.1 and 11.2, Proposition 14.2)

Choose puzzles whose keys arrive just as the evaluation of `f` ends. Then no `f` adds much to the cost of inversion, so by the
hypothesis any function that reduces to opening a puzzle is markedly cheaper than inversion (Proposition 11.10). For the partial
function that opens puzzles, this contradicts their security. For a total function that checks a proof first, it gives the
cheap attacker that serves as a certificate.
-/

noncomputable section

namespace KRW

open Complexity Filter Measure

variable {M : Measure} {θ e ε : ℝ}

/-- In the secure case there are short puzzles on top of which every function on `m` bits costs little more than inversion. -/
theorem Secure.exists_puzzles (secure : Secure M θ) (θ0 : 0 < θ) (θe : θ < e) (e1 : e ≤ 1) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ u t, 2 ≤ t ∧ 2 ^ u ≤ t ∧ lg t ≤ ε * (m : ℝ) ^ e ∧ 2 * m ≤ Δ M u ∧ Δ M u ≤ 3 * m ∧
      ∀ f : BoolFn (Fin m), M.Evaluates (2 ^ u) t (Δ M u + ε * m) f := by
  obtain ⟨C, near⟩ := exists_Δ_near
  obtain ⟨C', evaluates⟩ := evaluates_any
  have θ1 := θe.trans_le e1
  filter_upwards [secure 2, eventually_negligible θ0 θ1 one_pos C, eventually_negligible θ0 θ1 hε (2 * C'),
    eventually_rpow_le θe hε 4, eventually_lg_le_rpow θ0 one_pos 1]
    with m inversion ⟨hm, lgm, steps⟩ ⟨_, _, negligible⟩ short large
  have ceil := Nat.ceil_lt_add_one (Real.rpow_nonneg m.cast_nonneg θ)
  generalize ⌈(m : ℝ) ^ θ⌉₊ = u₀ at *
  have one := one_le_lg hm
  obtain ⟨u, hu, lower, upper⟩ := near M u₀ (2 * m) (by exact_mod_cast one.trans lgm) (by positivity) inversion
  have lgt : lg (m * 2 ^ u) ≤ 2 * u₀ := by linarith [lg_mul_le m (2 ^ u), lg_two_pow u, Nat.cast_le (α := ℝ).2 hu]
  refine ⟨u, m * 2 ^ u, hm.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos u)), Nat.le_mul_of_pos_left _ (by omega),
    by linarith, lower, by linarith [mul_le_mul_of_nonneg_right one (show (0 : ℝ) ≤ C * u₀ by positivity)], fun f => ?_⟩
  exact (evaluates M m u _ f hm le_rfl).mono
    (by linarith [max_eq_left lower, mul_le_mul_of_nonneg_left lgt (show (0 : ℝ) ≤ C' * lg m by positivity)])

theorem exists_small_multiple (hε : 0 < ε) (C : ℕ) : ∃ δ > (0 : ℝ), (C + 1) * δ ≤ ε ∧ (C + 1) * δ ≤ 1 := by
  have cancel : (C + 1) * (min ε 1 / (C + 1)) = min ε 1 := by field_simp
  exact ⟨min ε 1 / (C + 1), div_pos (lt_min hε one_pos) (by positivity), cancel.trans_le (min_le_left _ _),
    cancel.trans_le (min_le_right _ _)⟩

/-- The function that opens puzzles refutes the hypothesis for partial functions. -/
theorem Secure.not_everyShortInner (secure : Secure M θ) (θ0 : 0 < θ) (θe : θ < e) (e1 : e ≤ 1) :
    ¬ EveryShortInner M e .mayBePartial := by
  rintro ⟨ε, hε, gains⟩
  obtain ⟨C, hard⟩ := puzzles_hardOnAverage
  obtain ⟨δ, hδ, δε, δ1⟩ := exists_small_multiple hε (C + 3)
  obtain ⟨m, gains, hm, u, t, ht, hu, short, lower, -, evaluates⟩ :=
    (gains.and ((eventually_gt_atTop 0).and (secure.exists_puzzles θ0 θe e1 hδ))).exists
  push_cast at δε δ1
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have δm := mul_pos hδ m0
  have me := Real.rpow_le_self_of_one_le (Nat.one_le_cast.2 hm) e1
  have costly := ((hard M u t ht hu).mono (d' := Δ M u - C * (δ * m))
    (by gcongr; exact short.trans (mul_le_mul_of_nonneg_left me hδ.le)) le_rfl).lt_ofPartial (by norm_num)
  have four : 4 * δ ≤ ε := by linarith [mul_nonneg C.cast_nonneg hδ.le]
  -- This is `recover`, with its bits numbered.
  set g := asPartial (Puzzle.Valid (l := 2 ^ u) (t := t)) (Puzzle.Holds · true)
  obtain ⟨f, gain⟩ := gains _ g
    (by linarith only [short, lg_len_puzzle ht hu, mul_le_mul_of_nonneg_right four (Real.rpow_nonneg m0.le e)])
    (allows_of_pos (M := M) (by linarith only [costly, lower, δm, m0, mul_le_mul_of_nonneg_right δ1 m0.le]))
  have cheap := (evaluates f).ofPartial_comp_le (g := g) (Ψ := fun y => read y) .proj fun y b hb => by
    obtain ⟨⟨c, h⟩, value⟩ := mem_asPartial.1 hb
    rwa [Bool.eq_iff_iff.2 (value.symm.trans (h.true_iff (by omega)))]
  linarith only [cheap, gain, costly, δm, mul_le_mul_of_nonneg_right δε m0.le]

/-- **Proposition 11.10(b).** Suppose that on top of puzzles every outer function costs at most `D`, but that some outer function
adds `γ` to the total function that checks a proof and opens its puzzle. Then that function costs about `D - γ`. -/
theorem decides_checked_of_gains {α : Type} [Bits α] [Readable α] {m l t : ℕ} {accepts : Puzzle l t × α → Prop} {D c d γ : ℝ}
    (ht : 0 < t) (check : M.Decides c accepts) (sound : ∀ x, accepts x → x.1.Valid)
    (evaluates : ∀ f : BoolFn (Fin m), M.Evaluates l t D f)
    (gains : ∀ g : BoolFn (Fin (len (Puzzle l t × α))), g.NonConstant → ∃ f : BoolFn (Fin m), M.of g + γ ≤ M.of (f ⋄ g))
    (d0 : 0 ≤ d) (room : D + c + 2 ≤ d + γ) : M.Decides d fun x => accepts x ∧ x.1.Holds true := by
  have cheap (f : BoolFn (Fin m)) :=
    (evaluates f).of_comp_checked_le (value := (·.1.Holds true)) (χ := Prod.fst) check IsProj.id.fst
      fun x ok => Exists.imp (fun b (h : x.1.Holds b) => ⟨h, h.true_iff ht⟩) (sound x ok)
  rw [← of_asFn_le_iff]
  generalize (asFn fun x => accepts x ∧ x.1.Holds true) = g at cheap ⊢
  by_contra! costly
  obtain ⟨f, gain⟩ := gains g (nonConstant_of_pos (d0.trans_lt costly))
  linarith only [cheap f, gain, costly, room]

/-- If no outer function adds more than `γ` to a puzzle, but some outer function adds `2γ` to any short total function, then that
cheap formula is an attack, and serves as a certificate. -/
theorem complementable_of_gains : ∃ C : ℕ, ∀ (M : Measure) (m u t : ℕ) (ℓ γ : ℝ), 2 ≤ t → 2 ^ u ≤ t → 12 * lg t ≤ ℓ →
    C * ℓ ≤ Δ M u → C * ℓ ≤ γ → (∀ f : BoolFn (Fin m), M.Evaluates (2 ^ u) t (Δ M u + γ) f) →
    (∀ (n : ℕ) (g : BoolFn (Fin n)), lg n ≤ C * ℓ → g.NonConstant → ∃ f : BoolFn (Fin m), M.of g + 2 * γ ≤ M.of (f ⋄ g)) →
    Complementable ℓ (C * Δ M u) := by
  obtain ⟨C, certificate⟩ := complementable_of_shallow
  obtain ⟨C', hard⟩ := puzzles_hardOnAverage
  refine ⟨2 * C + C' + 2, fun M m u t ℓ γ ht hu short deep large evaluates gains => ?_⟩
  push_cast at deep large gains ⊢
  have lgt : lg t ≤ ℓ := by linarith only [short, lg_nonneg t]
  have one := (one_le_lg ht).trans lgt
  have Cℓ : 0 ≤ C * ℓ := mul_nonneg C.cast_nonneg (zero_le_one.trans one)
  have C'ℓ : 0 ≤ C' * ℓ := mul_nonneg C'.cast_nonneg (zero_le_one.trans one)
  obtain ⟨d, hd⟩ : ∃ d, d = Δ M u - (C + C') * ℓ := ⟨_, rfl⟩
  have secure := (hard M u t ht hu).mono (d' := d + C * ℓ) (η' := 1 / 2)
    (by linarith only [hd, mul_le_mul_of_nonneg_left lgt C'.cast_nonneg]) (by norm_num)
  have depth : C * (d + ℓ) ≤ (2 * C + C' + 2) * Δ M u := by
    have twice : d + ℓ ≤ 2 * Δ M u := by linarith only [hd, deep, Cℓ, C'ℓ, one]
    linarith only [mul_le_mul_of_nonneg_left twice C.cast_nonneg, mul_nonneg C'.cast_nonneg (Δ_nonneg M u), Δ_nonneg M u]
  refine (certificate M _ _ _ u ℓ d one ((lg_two_pow u ▸ lg_mono hu).trans lgt)
    (by linarith only [lg_len_puzzle ht hu, short, lg_nonneg t]) ((certifiable_valid ht hu).mono short)
    (by linarith only [hd, C'ℓ]) secure fun n accepts size check sound => ?_).mono le_rfl depth
  exact decides_checked_of_gains (two_pos.trans_le ht) check sound evaluates
    (fun g => gains _ g (size.trans (by linarith only [Cℓ, C'ℓ, one])))
    (by linarith only [hd, deep, Cℓ, one]) (by linarith only [hd, large, one])

/-- For total functions, the hypothesis gives certificates of depth `O(m)` against statements of depth `Ω(m^e)`. -/
theorem EveryShortInner.complementable (hyp : EveryShortInner M e .total) (secure : Secure M θ) (θ0 : 0 < θ) (θe : θ < e)
    (e1 : e ≤ 1) : ∃ δ > (0 : ℝ), ∃ K : ℕ, ∀ᶠ m : ℕ in atTop, Complementable (δ * (m : ℝ) ^ e) (K * m) := by
  obtain ⟨ε, hε, gains⟩ := hyp
  obtain ⟨C, certificate⟩ := complementable_of_gains
  obtain ⟨δ, hδ, δε, δ1⟩ := exists_small_multiple (half_pos hε) C
  refine ⟨δ, hδ, C * 3, ?_⟩
  filter_upwards [gains, eventually_gt_atTop 0, secure.exists_puzzles θ0 θe e1 (show 0 < δ / 12 by positivity)]
    with m gains hm ⟨u, t, ht, hu, short, lower, upper, evaluates⟩
  have m0 := m.cast_nonneg (α := ℝ)
  have me0 := Real.rpow_nonneg m0 e
  have me := Real.rpow_le_self_of_one_le (Nat.one_le_cast.2 hm) e1
  have small {η : ℝ} (h : (C + 1) * δ ≤ η) : C * (δ * (m : ℝ) ^ e) ≤ η * m :=
    (mul_assoc _ _ _).ge.trans (mul_le_mul (by linarith) me me0 (le_trans (by positivity) h))
  refine (certificate M m u t _ (ε / 2 * m) ht hu (by linarith) ((small δ1).trans (by linarith)) (small δε)
    (fun f => (evaluates f).mono (by gcongr _ + ?_ * _; linarith [mul_nonneg C.cast_nonneg hδ.le])) fun n g size hg => ?_).mono
    le_rfl (by push_cast; rw [mul_assoc]; gcongr)
  refine (gains n _ (size.trans (by rw [← mul_assoc]; gcongr; linarith)) (hg.allowed _)).imp fun f gain => ?_
  simp only [toPartial_comp, ofPartial_toPartial] at gain
  linarith

/-- The same bound, as a function of the depth of the statement. -/
theorem complementable_rpow {a δ : ℝ} {K : ℕ} (ha : 0 < a) (hδ : 0 < δ)
    (h : ∀ᶠ m : ℕ in atTop, Complementable (δ * (m : ℝ) ^ a⁻¹) (K * m)) :
    ∀ᶠ k : ℕ in atTop, Complementable k (K * (δ⁻¹ ^ a + 1) * (k : ℝ) ^ a) := by
  have grows : Tendsto (fun k : ℕ => ⌈(δ⁻¹ * k) ^ a⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop ha).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (inv_pos.2 hδ)))
  filter_upwards [grows.eventually h, eventually_ge_atTop 1] with k h hk
  refine h.mono ?_ ?_
  · calc (k : ℝ) = δ * ((δ⁻¹ * k) ^ a) ^ a⁻¹ := by rw [Real.rpow_rpow_inv (by positivity) ha.ne', mul_inv_cancel_left₀ hδ.ne']
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  · rw [mul_assoc]
    gcongr
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (δ⁻¹ * k) ^ a by positivity), Real.one_le_rpow (Nat.one_le_cast.2 hk) ha.le,
      Real.mul_rpow (z := a) (inv_pos.2 hδ).le k.cast_nonneg]

end KRW
