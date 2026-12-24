import AESIndependence.Angles.Families
import AESIndependence.Blocks.Generation
import OptimalRounds.LowMC.Cosines
import Shared.Algebra.Groups.AlternatingSimple

/-!
# Sets on which every quadratic sums to zero are rare (Step 1 of Proposition 10.7)

Split the bits into `x`, `y'` and a single bit `z`. Three groups form a cycle: one adds quadratic functions of `y'` to
`x`, one adds multiples of `z` to `y'`, and one adds linear functions of `x` to `z`. Together they generate all pairs of
even permutations, and the first has a tiny cosine with each of the others. So a bias that the two linear groups fix is
almost destroyed by the quadratic one.

The paper has four bits in place of `z`, and a BCH code in place of all quadratics. One bit needs no finite field, and
its bound is as good.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Equiv Finset AESIndependence

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T J Y : Finset ι} {Ψ : Space (Point ι)} {U : Subgroup (Pair ι)}

/-! ## The three groups generate -/

/-- The permutations that `U` can apply in both copies at once. -/
def diagonal (U : Subgroup (Pair ι)) : Subgroup (Perm (ι → ZMod 2)) := U.comap ((MonoidHom.id _).prod (MonoidHom.id _))

/-- If `U` can apply any even permutation to both copies, and can move one copy alone, then it can move the copies
independently. This is because the alternating group is simple. -/
theorem evenPairs_le (large : 5 ≤ Fintype.card (ι → ZMod 2)) (both : alternatingGroup (ι → ZMod 2) ≤ diagonal U)
    {σ : Perm (ι → ZMod 2)} (alone : (1, σ) ∈ U) (moves : σ ≠ 1) : evenPairs ι ≤ U := by
  have second : alternatingGroup (ι → ZMod 2) ≤ U.comap (MonoidHom.inr _ _) := by
    refine Perm.alternatingGroup_le_of_conj_mem (fun σ (hσ : (1, σ) ∈ U) τ hτ => ?_) large
      fun trivial => moves (Subgroup.mem_bot.1 (trivial ▸ alone))
    have same : (τ, τ) ∈ U := both hτ
    simpa using mul_mem (mul_mem same hσ) (inv_mem same)
  rintro ⟨σ, τ⟩ ⟨hσ, hτ⟩
  have same : (σ, σ) ∈ U := both hσ
  have rest : (1, σ⁻¹ * τ) ∈ U := second (mul_mem (inv_mem hσ) hτ)
  simpa using mul_mem same rest

/-- Set the bits outside `T` to zero. -/
def keep (T : Finset ι) : (ι → ZMod 2) →+ ι → ZMod 2 :=
  .mk' (fun v i => if i ∈ T then v i else 0) fun v w => funext fun i => by by_cases hi : i ∈ T <;> simp [hi]

omit [Fintype ι] in
theorem keep_apply (v : ι → ZMod 2) (i : ι) : keep T v i = if i ∈ T then v i else 0 := rfl

omit [Fintype ι] in
theorem exists_mem_diagonal (le : gates T Ψ ≤ U) (source : Ψ ≤ functionsOf J) (apart : Disjoint T J)
    (f : (ι → ZMod 2) → ι → ZMod 2) (mem : ∀ i, (fun p => f p.2 i) ∈ Ψ) :
    ∃ σ ∈ diagonal U, ∀ v, σ v = v + keep T (f v) := by
  have formula (ς : ZMod 2) (v : ι → ZMod 2) : copy (addTo T fun i p => f p.2 i) ς v = v + keep T (f v) := by
    rw [copy_addTo_of_source (fun i => source (mem i)) apart]
    funext i
    by_cases hi : i ∈ T <;> simp [keep_apply, hi]
  exact ⟨_, le ⟨_, mem, pair_ext fun ς v i => by simp [formula]⟩, formula 0⟩

theorem feeds_of_gates (le : gates T (linear J) ≤ U) (apart : Disjoint T J) : Feeds (diagonal U) (keep T) (keep J) := by
  refine fun A => exists_mem_diagonal le linear_le_functionsOf apart (fun v => A (keep J v)) fun i => ?_
  have expand : (fun p : Point ι => A (keep J p.2) i) = ∑ j ∈ J, A (Pi.single j 1) i • bit j := by
    funext p
    rw [show keep J p.2 = ∑ j ∈ J, Pi.single j (p.2 j) by funext k; simp [keep_apply, Pi.single_apply], map_sum,
      Finset.sum_apply, Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rcases zero_or_one (p.2 j) with h | h <;> simp [bit, h]
  exact expand ▸ Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (linear_le_iff.1 le_rfl j hj)

/-- The three groups generate all pairs of even permutations. -/
theorem evenPairs_le_of_cycle {z : ι} (hz : z ∈ Y) (large : 4 ≤ #Y) (other : Yᶜ.Nonempty)
    (first : gates Yᶜ (square (affine (Y.erase z))) ≤ U) (second : gates (Y.erase z) (linear {z}) ≤ U)
    (third : gates {z} (linear Yᶜ) ≤ U) : evenPairs ι ≤ U := by
  obtain ⟨x, hx⟩ := other
  obtain ⟨j, hj, k, hk, distinct⟩ := one_lt_card.1 (show 1 < #(Y.erase z) by rw [card_erase_of_mem hz]; omega)
  have apart : Disjoint Yᶜ (Y.erase z) := disjoint_compl_left.mono_right (erase_subset z Y)
  have source : square (affine (Y.erase z)) ≤ _ := square_le_functionsOf affine_le_functionsOf
  have nonzero : keep Yᶜ 1 ≠ 0 := fun zero => by simpa [keep_apply, mem_compl.1 hx] using congrFun zero x
  have points : 16 ≤ Fintype.card (ι → ZMod 2) := by
    rw [Fintype.card_fun, ZMod.card]
    exact Nat.pow_le_pow_right two_pos (large.trans (card_le_univ Y))
  -- The cycle gives all linear maps,
  have linearMaps : linearGroup (ι → ZMod 2) ≤ diagonal U := by
    let e : Fin 3 → (ι → ZMod 2) →+ ι → ZMod 2 := ![keep Yᶜ, keep (Y.erase z), keep {z}]
    have arc : ∀ k, Feeds (diagonal U) (e k) (e (k + 1))
      | 0 => feeds_of_gates ((gates_mono (linear_le_affine.trans (le_square one_mem_affine))).trans first) apart
      | 1 => feeds_of_gates second (by simp)
      | 2 => feeds_of_gates third (by simpa using hz)
    refine linearGroup_le (e := e) ⟨fun v => funext fun i => ?_, fun a b ne v => funext fun i => ?_, fun a => ⟨1, ?_⟩⟩
      fun a b => ?_
    · simp [Fin.sum_univ_three, e, keep_apply]; grind
    · fin_cases a <;> fin_cases b <;> simp [e, keep_apply] at ne ⊢ <;> grind
    · rw [Function.ne_iff]
      fin_cases a
      exacts [⟨x, by simpa [e, keep_apply] using hx⟩, ⟨j, by simpa [e, keep_apply] using hj⟩,
        ⟨z, by simp [e, keep_apply]⟩]
    · obtain rfl | rfl | rfl : b = a + 1 ∨ b = a + 1 + 1 ∨ b = a + 1 + 1 + 1 := by omega
      exacts [.single (arc _), .tail (.single (arc _)) (arc _), .tail (.tail (.single (arc _)) (arc _)) (arc _)]
  -- the constant function gives a translation,
  obtain ⟨σ, hσ, translates⟩ :=
    exists_mem_diagonal first source apart (fun _ => 1) fun _ => le_square one_mem_affine one_mem_affine
  have affineMaps := affineGroup_le linearMaps nonzero ((Equiv.ext translates : σ = addKey _) ▸ hσ)
  -- a product of two bits gives all even permutations,
  obtain ⟨τ, hτ, toffoli⟩ := exists_mem_diagonal first source apart (fun v _ => v j * v k) fun _ =>
    Submodule.mul_mem_mul (bit_mem_affine hj) (bit_mem_affine hk)
  have even := alternatingGroup_le_of_not_affine points affineMaps nonzero (f := fun v => v j * v k)
    ⟨τ, hτ, fun v => by rw [toffoli]; funext i; simp [keep_apply]⟩
    ⟨Pi.single j 1, Pi.single k 1, by simp [distinct, distinct.symm]⟩
  -- and the function `ς` moves one copy alone.
  have mem : (fun p : Point ι => p.1) ∈ square (affine (Y.erase z)) := le_square one_mem_affine (copy_mem_affine id)
  refine evenPairs_le (by omega) even (σ := addInCopy Yᶜ (fun _ p => p.1) 1)
    (first ⟨fun _ p => p.1, fun _ => mem, Prod.ext (by ext; simp [addTo, addInCopy]) rfl⟩) fun still => ?_
  simpa [addInCopy, mem_compl.1 hx] using congrArg (· 0 x) still

/-! ## The bound -/

/-- **Step 1.** The gates that add quadratic functions of `Y` to the other bits fix only a tiny share of a bias that `Γ`
fixes. -/
theorem quadratic_gates_destroy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep (Pair ι) E)
    (large : 4 ≤ #Y) (other : Yᶜ.Nonempty) {f : E} (fixed : ρ.Fixed (affinePairs ι) f)
    (bias : ρ.avg (evenPairs ι) f = 0) :
    ‖ρ.avg (gates Yᶜ (square (affine Y))) f‖ ^ 2 ≤ (16 * (1 / 2) ^ #Y + 4 * (1 / 2) ^ #Yᶜ) * ‖f‖ ^ 2 := by
  obtain ⟨z, hz⟩ := card_pos.1 (show 0 < #Y by omega)
  have cos₁ := cosLE_quadratic (T := Yᶜ) (J := Y.erase z) (z := z) (by simp [disjoint_left]; grind) (by simp)
  have cos₂ := (cosLE_linear (T := {z}) (J := Yᶜ) (Z := Y.erase z) (square_le_functionsOf affine_le_functionsOf)
    (by simpa using hz) (disjoint_compl_left.mono_right (erase_subset z Y))).swap
  have cos₁₂ := cosLE_linear (T := Y.erase z) (J := {z}) (Z := Yᶜ) linear_le_functionsOf
    (by simp +contextual [disjoint_left]) (by simpa using hz)
  have three := (cos₁.sup cos₂ (cos₁₂.mono (c' := 3 / 4) (Real.sqrt_le_iff.2 (by norm_num))) (by norm_num)).symm
  have generate := evenPairs_le_of_cycle hz large other three.right_le (le_sup_left.trans three.left_le)
    (le_sup_right.trans three.left_le)
  have affineGates {T J : Finset ι} (apart : Disjoint T J) : gates T (linear J) ≤ affinePairs ι :=
    (gates_mono linear_le_affine).trans (gates_le_affinePairs apart)
  have cosine (e₁ e₂ : ℝ) :
      √((e₁ ^ 2 + e₂ ^ 2 + 2 * e₁ * e₂ * (3 / 4)) / (1 - (3 / 4) ^ 2)) ≤ √(4 * (e₁ ^ 2 + e₂ ^ 2)) :=
    Real.sqrt_le_sqrt ((div_le_iff₀ (by norm_num)).2 (by linarith [sq_nonneg (e₁ - e₂)]))
  have bound := (three.mono (cosine _ _)).norm_avg_le ρ
    (fixed.mono (sup_le (affineGates (by simp)) (affineGates (by simpa using hz))))
    (by rw [← ρ.avg_avg_of_ge generate, bias, map_zero])
  have fewer := affine_mono (erase_subset z Y)
  refine (ρ.sq_norm_avg_anti (gates_mono (mul_le_mul' fewer fewer)) f).trans
    ((pow_le_pow_left₀ (norm_nonneg _) bound 2).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    ← card_erase_add_one hz]
  ring

end OptimalRounds.LowMC
