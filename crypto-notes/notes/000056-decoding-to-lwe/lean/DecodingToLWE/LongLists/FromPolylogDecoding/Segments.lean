import DecodingToLWE.LongLists.Pseudodensity
import DecodingToLWE.Tools.FixedWeight
import Shared.Probability.Concentration.WithoutReplacement

/-! # Cutting a sparse secret into short segments (Lemma 9.2, Step 2)

Divide the positions of a sparse secret into `g` blocks, and let each segment list the ones in its block. By Chernoff's bound the
ones are most likely spread evenly over the blocks, and then the segments are short. -/

noncomputable section
namespace DecodingToLWE.ErrorPositions
open Classical
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2
variable {M Z : Type} [Fintype M] [Fintype Z] {g t h : ℕ}

/-- A block rarely gets six times its share of the ones. -/
theorem pr_heavy_block [Nonempty M] (block : Z ↪ M) (ht : t ≤ #M) (share : 6 * (#Z * t) ≤ h * #M) :
    ((exactWeight 𝔽 M t).pr fun e => h ≤ hammingNorm fun z => e (block z)) ≤ 2⁻¹ ^ h := by
  obtain ⟨e, -, (rfl : hammingNorm e = t)⟩ := exists_of_pr_ne (pr_weight_pos (R := 𝔽) ht).ne'
  have count {X : Type} [Fintype X] (v : X → 𝔽) : ∑ i, (if v i = 0 then (0 : ℝ) else 1) = hammingNorm v := by
    push_cast [hammingNorm_eq_sum]; rfl
  have tail := (subPoisson_perm_sum (S := Finset.univ.map block) (w := fun i => if e i = 0 then 0 else 1)
    fun i => by split <;> norm_num).six_times (t := h) ?mean h.cast_nonneg
  case mean =>
    rw [ex_unif, count, Finset.card_map, Finset.card_univ, ← mul_div_assoc, ← mul_div_assoc,
      div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    exact_mod_cast share
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow] at tail
  rw [← shuffle_bits, pr_map]
  refine (pr_mono fun σ heavy => ?_).trans tail
  rw [Finset.sum_map, count fun z => e (σ (block z))]
  exact Nat.cast_le.2 heavy

/-- The vector with ones in at most `h` listed positions. -/
def ofPositions (h : ℕ) (position : Fin h → Option Z) : Z → 𝔽 := fun z => if ∃ i, position i = some z then 1 else 0

theorem mem_ofPositions {x : Z → 𝔽} (light : hammingNorm x ≤ h) : x ∈ Set.range (ofPositions (Z := Z) h) := by
  obtain ⟨number⟩ : Nonempty ({z // x z ≠ 0} ↪ Fin h) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_subtype, Fintype.card_fin])
  refine ⟨fun i => (Function.partialInv number i).map Subtype.val, funext fun z => ?_⟩
  simp only [ofPositions, Option.map_eq_some_iff, number.injective.isPartialInv _ _]
  simpa using (by decide : ∀ y : 𝔽, (if y = 0 then 0 else 1) = y) (x z)

/-- **The key.** The secret is the first half of a vector of weight `t`. With probability 1/2, each of its blocks is the code of a
segment that lists at most `h` positions. -/
theorem exists_segments [NeZero g] [Nonempty Z] (ht : t ≤ g * #Z) (share : 3 * t ≤ h * g) (few : g * 2 ≤ 2 ^ h) :
    ∃ (Seg : Type) (_ : Fintype Seg) (code : Seg → Z → 𝔽) (key : Law (Fin g → Seg)),
      Function.Injective code ∧ #Seg ≤ (#Z + 1) ^ h ∧
      DenseIn (1 / 2) ((fun x (c : Fin g × Z) => code (x c.1) c.2) <$> key)
        ((· ∘ Sum.inl) <$> exactWeight 𝔽 (Fin g × Z ⊕ Fin g × Z) t) := by
  let Light (e : Fin g × Z ⊕ Fin g × Z → 𝔽) := ¬ ∃ j, h ≤ hammingNorm fun z => e (.inl (j, z))
  have likely : 1 / 2 ≤ (exactWeight 𝔽 (Fin g × Z ⊕ Fin g × Z) t).pr Light := by
    have card : #(Fin g × Z ⊕ Fin g × Z) = g * #Z + g * #Z := by simp
    have each (j : Fin g) := pr_heavy_block (M := Fin g × Z ⊕ Fin g × Z) (t := t) (h := h)
      ((Function.Embedding.sectR j Z).trans .inl) (by omega) (by rw [card]; linarith only [Nat.mul_le_mul_left #Z share])
    have heavy := (Law.pr_exists_le_card_mul_const _ each).trans (mul_half_pow_le two_pos (by rwa [Fintype.card_fin]))
    rw [pr_not, le_sub_comm]
    exact heavy.trans (by norm_num)
  generalize exactWeight 𝔽 (Fin g × Z ⊕ Fin g × Z) t = μ at likely ⊢
  have dense : DenseIn (1 / 2) (μ.cond Light) μ := DenseIn.mono (fun y => by
    rw [← pr_eq, ← pr_eq]; exact pr_mul_ex_cond_le μ Light fun _ => by split <;> norm_num) likely
  let Seg := Set.range (ofPositions (Z := Z) h)
  let segment : (Z → 𝔽) → Seg := Function.invFun Subtype.val
  refine ⟨Seg, Fintype.ofFinite _, Subtype.val, (fun e j => segment fun z => e (.inl (j, z))) <$> μ.cond Light,
    Subtype.val_injective, ?few, ?dense⟩
  case few =>
    refine (@Fintype.card_range_le _ _ _ _ (Fintype.ofFinite _)).trans ?_
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
  refine (dense.bind fun e => pure (e ∘ Sum.inl)).congr (ext_ex fun F => ?_) rfl
  simp only [ex_bind, ex_map, ex_pure]
  refine ex_congr_supp fun e possible => congrArg F (funext fun c => ?_)
  have light : (fun z => e (.inl (c.1, z))) ∈ Seg :=
    mem_ofPositions (le_of_not_ge fun heavy => of_mass_cond (lt_of_lt_of_le (by norm_num) likely) possible ⟨c.1, heavy⟩)
  exact congrFun (Function.invFun_eq (f := (Subtype.val : Seg → _)) ⟨⟨_, light⟩, rfl⟩).symm c.2

end DecodingToLWE.ErrorPositions
