import WhiteBox.Leakage.EquivalentKeys
import WhiteBox.Leakage.Samplers
import WhiteBox.Leakage.Unbounded

/-!
# What the leakage does (Sections 3.1 and 6)

An eavesdropper who finds any input that passes through Alice's addresses can take her place (`impostor_errs`). This breaks
ciphers with few tables or with affine rounds, and in unlimited time it breaks every cipher with uniform addresses. So with
the leakage a compiler cannot hide its key merely among equivalent keys, although without the leakage it can
(`equivalentKey`).
-/

set_option synthInstance.maxSize 1000

namespace WhiteBox
open Complexity Cryptography Filter Generator

/-! ## Taking Alice's place -/

/-- **Section 6.1,** by trial and error. -/
theorem few_tables_are_insecure : FewTablesAreInsecure := by
  rintro s p G efficient ⟨c, few⟩
  have hG := efficient.hostile
  refine not_isSecure_of_sampler efficient fun d => ⟨fun t => (G t).trialAndError ((t ^ c + c) * t ^ d),
    by simp only [trialAndError, sent]; relative, fun t large => ?_⟩
  have pos : 0 < t ^ c + c := (Nat.two_pow_pos _).trans_le (few t)
  refine ((G t).trialAndError_succeeds (Nat.mul_pos pos (Nat.pow_pos large))).trans ?_
  rw [Nat.cast_mul, ← div_div, Nat.cast_pow]
  gcongr
  exact div_le_one_of_le₀ (Nat.cast_le.2 (by simpa [pow_mul] using few t)) (Nat.cast_nonneg _)

/-- **Section 6.1,** by linear algebra. -/
theorem affine_rounds_are_insecure : AffineRoundsAreInsecure := by
  intro s p G efficient xor affine
  have hG := efficient.hostile
  have solves (t : ℕ) := (G t).solveForInput_eq (xor t) fun ρ ℓ =>
    let ⟨A, u, same⟩ := affine t ρ ℓ
    ⟨A.mulVecLin.toAffineMap + AffineMap.const F2 (Block (p t)) u, funext same⟩
  refine not_isSecure_of_sampler efficient fun d => ⟨fun t => (G t).solveForInput,
    by unfold solveForInput nearestSolution linearPart sent; simp only [Pi.sub_def]; relative,
    fun t _ => (unif _).ex_le_const fun u => ?_⟩
  simp only [Law.ex_pure, solves, statDist_self]
  positivity

/-- **Proposition 6.2.** -/
theorem leakage_determines_the_key : LeakageDeterminesTheKey := by
  intro p G params compiler correct uniform
  choose A few fails using fun t => (compiler t).exists_attack
  exact ⟨A, few, (negligible_slack (Params.isEfficient_iff.1 params) correct uniform).of_le
    (.of_forall fun t => (abs_of_nonneg (Law.pr_nonneg ..)).trans_le (fails t))⟩

/-! ## Unbreakability without leakage -/

/-- **Theorem 6.3(a).** -/
theorem leakage_can_be_guessed : LeakageCanBeGuessed := by
  intro s p G efficient unbreakable A hA
  have hG := efficient.hostile
  replace hA := Sample.of_adversary hA
  refine (unbreakable (fun t W => (unif (Addresses (p t) × Entries (p t))).bind fun z => A t (W, z))
    (Sample.adversary (by relative))).mono fun t bounded => ?_
  have := ((G t).guess_leakage (A t)).trans ((Law.ex_comm _ (G t).withoutLeakage _).trans_le bounded)
  dsimp only at this ⊢
  rw [pow_succ', ← div_div, div_le_div_iff_of_pos_right (by positivity)] at this
  linarith

/-- **Theorem 6.3(b).** -/
theorem hiding_among_equivalent_keys : HidingAmongEquivalentKeys := by
  intro p params shape
  have hp := Params.isEfficient_iff.1 params
  obtain ⟨B⟩ := Spelling.nonempty fun t => Fin ((p t).L + 1) → Fin (p t).a → Fin ((p t).n - (p t).a) → F2
  obtain ⟨D⟩ := Spelling.nonempty fun t => Entries (p t)
  obtain ⟨K⟩ := Spelling.nonempty fun t => Key (p t)
  have perfect (t : ℕ) := equivalentKey_error B D K (shape t).1 (shape t).2.1
  have uniform := equivalentKey_hasUniformAccess B D K fun t => (shape t).2.2
  have efficient := equivalentKey_isEfficient B D K hp
  refine ⟨equivalentKey B D K, fun t => ⟨equivalentKey_isCompiler B D K t, perfect t⟩, uniform,
    equivalentKey_unbreakable B D K, fun s => ⟨efficient s, fun d unbreakable => ?_⟩⟩
  -- Otherwise it would be secure, although its rounds are linear.
  refine affine_rounds_are_insecure s p _ (efficient s) (fun t => (shape t).1) (fun t ρ ℓ => ?_)
    ⟨by simpa only [IsCorrect, perfect] using Negligible.zero, Setting.indistinguishable_of_statDist uniform, d, unbreakable⟩
  exact (exists_matrix_shear _).imp fun A same => ⟨0, fun x => ((add_zero _).trans (same x)).symm⟩

/-- **Theorem 6.3(c).** -/
theorem precomputation_finds_the_key : PrecomputationFindsTheKey := by
  intro p G efficient correct uniform fixed
  have hG := efficient.hostile
  -- The advice is the best choice of addresses and of a guess at their entries, with the consistent inputs for these.
  have advice (t : ℕ) : ∃ v s, (1 - (G t).slack) / 2 ^ ((p t).b * (p t).L) ≤
      success (fun W => .pure ((G t).imitateWith v s W)) (G t).withoutLeakage := by
    obtain ⟨P, same⟩ := fixed t
    obtain ⟨inputs, good⟩ := (G t).exists_inputs
    let A (x : Str (G t).length × Addresses (p t) × Entries (p t)) :=
      Law.pure ((G t).imitateWith (inputs P x.2.1 x.2.2) x.2.2 x.1)
    obtain ⟨z, best⟩ := (unif _).exists_ex_le fun z => success (fun W => A (W, z)) (G t).withoutLeakage
    refine ⟨inputs P z.1 z.2, z.2,
      le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (((G t).guess_leakage A).trans best)⟩
    simp only [leakage, Law.pr_map, same, Law.pr_not] at good
    exact sub_le_comm.1 good
  choose v s wins using advice
  exact ⟨_, _, Sample.adversary (.pure (time_imitateWith hG v s)), negligible_slack hG.params correct uniform, wins⟩

/-- **Section 4.2.** -/
theorem pseudorandom_whitening_suffices : PseudorandomWhiteningSuffices := by
  intro s p G efficient whitened pseudorandom A hA
  have hG := efficient.hostile
  replace hA := Sample.of_adversary hA
  -- The test compares the whitening key that it is given with the one that the adversary finds.
  have fooled := (Setting.Indistinguishable.looksLike pseudorandom)
    (fun t z => (A t z.1).map fun k => if z.2 = k.2 then 1 else 0) (by relative)
  filter_upwards [fooled.abs_le_inv_pow 1, eventually_ge_atTop 6] with t near large
  simp only [advantage, abs_abs, Law.pr_bind, Law.pr_map, Law.ex_prod, Law.ex_map, ite_eq_left_iff, zero_ne_one,
    imp_false, not_not, pow_one] at near
  have real : success (A t) (G t).leakage ≤ (G t).leakage.ex fun z => (A t z.1).pr (z.2.2 = ·.2) :=
    Law.ex_mono _ fun z => Law.pr_mono _ fun k same => same ▸ rfl
  have ideal : ((G t).leakage.ex fun z => (unif (Str (p t).n')).ex fun K => (A t z.1).pr (K = ·.2)) ≤ 1 / (2 : ℕ) :=
    Law.ex_le_const _ fun z => (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun k =>
      (pr_unif_eq k.2).trans_le (one_div_natCast_le two_pos (by simpa using Nat.le_self_pow (whitened t).ne' 2)))
  have sixth := one_div_natCast_le (by norm_num) large
  push_cast at ideal sixth
  linarith [(abs_le.1 near).2]

end WhiteBox
