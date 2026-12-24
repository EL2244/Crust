import ArbitraryGates.Level.Guesser
import ArbitraryGates.Function.StableSort
import ArbitraryGates.Moves.Tools

/-! # From keys to labels (Lemma 11.1)

A lucky guesser sorts, and we want to permute. So we fix a sorted list of keys, and give each word the key of its
destination. The paper first discards the words whose keys are not unique. Here we count instead: there are hardly more
pairs of a sorted list and a permutation than there are lists of keys.

The permutations that we can check are rare. But after the positions are renamed suitably, the guesser is just as lucky
on them. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {Block ι κ ω T A : Type} [Fintype Block] [DecidableEq Block] [Strings ω] {W k s μ : ℕ}

/-! ## Fixing the keys -/

/-- The chance that `G` restores random words that were shuffled by `π` together with the keys `sorted`. -/
def blockLuck (G : (Block → Fin W → κ) × (Block → Fin W → ω) → (Block → Fin W → ω) → ℝ) (sorted : Block → Fin W → κ)
    (π : Block → Equiv.Perm (Fin W)) : ℝ :=
  (unif (Block → Fin W → ω)).ex fun Y => G (fun t i => sorted t (π t i), fun t i => Y t (π t i)) Y

/-- A sorted list of keys and a shuffle take at most one more bit for each key than a list of keys does. -/
theorem card_sorted_mul_card_perm (short : W ≤ 2 ^ k) (S : Finset (Block → Fin W → Word k))
    (sorted : ∀ s ∈ S, ∀ t, Monotone fun p => num (s t p)) :
    S.card * Fintype.card (Block → Equiv.Perm (Fin W)) ≤
      2 ^ (Fintype.card Block * W) * Fintype.card (Block → Fin W → Word k) := by
  -- Add to each key its place in the sorted list. Then the keys are distinct, so they give away the shuffle.
  let code (x : (Block → Fin W → Word k) × (Block → Equiv.Perm (Fin W))) (t : Block) (i : Fin W) : Word (k + 1) :=
    bin (k + 1) (num (x.1 t (x.2 t i)) + x.2 t i)
  have value (x t p) : num (code x t ((x.2 t).symm p)) = num (x.1 t p) + p := by
    simp only [code, Equiv.apply_symm_apply]
    exact num_bin (by have := num_lt (x.1 t p); have := p.2; omega)
  have recover (x) (hx : x ∈ S ×ˢ univ) (t) : Tuple.sort (num ∘ code x t) = (x.2 t).symm := by
    refine sort_eq_of_strictMono fun p q lt => ?_
    simp only [comp_apply, value]
    exact Nat.add_lt_add_of_le_of_lt (sorted _ (mem_product.1 hx).1 t lt.le) lt
  rw [← card_univ, ← card_product]
  refine (card_le_card_of_injOn (t := univ) code (fun _ _ => mem_univ _) fun x hx y hy same => ?_).trans_eq ?_
  · have shuffles : x.2 = y.2 := funext fun t => Equiv.symm_bijective.1 (by rw [← recover x hx, ← recover y hy, same])
    refine Prod.ext (funext fun t => funext fun p => num_injective (Nat.add_right_cancel (m := p) ?_)) shuffles
    rw [← value, ← value, same, shuffles]
  · rw [card_univ, card_strings, card_strings (Block → _), ← pow_add]
    lengths
    ring

/-- Some fixed keys are almost as lucky, in a random order, as random keys. -/
theorem exists_fixed_keys (short : W ≤ 2 ^ k)
    (G : (Block → Fin W → Word k) × (Block → Fin W → ω) → (Block → Fin W → ω) → ℝ) (nonneg : ∀ x Y, 0 ≤ G x Y) :
    ∃ sorted, (unif _).ex (fun x => G x (sortEach Block W k ω x)) ≤
      2 ^ (Fintype.card Block * W) * (unif _).ex (blockLuck G sorted) := by
  obtain ⟨best, -, isBest⟩ := exists_max_image univ (fun sorted => (unif _).ex (blockLuck G sorted)) univ_nonempty
  obtain ⟨S, hS⟩ : ∃ S : Finset (Block → Fin W → Word k), ∀ s, s ∈ S ↔ ∀ t, Monotone fun p => num (s t p) := by
    classical exact ⟨univ.filter fun s => ∀ t, Monotone fun p => num (s t p), by simp⟩
  let order (key : Fin W → Word k) := Tuple.sort (num ∘ key)
  have luck_nonneg (s π) : 0 ≤ blockLuck G s π := Law.ex_nonneg _ _ fun _ => nonneg _ _
  -- A list of keys is a sorted list and a shuffle, and the guesser has the same luck with this pair.
  let split : (Block → Fin W → Word k) ↪ (Block → Fin W → Word k) × (Block → Equiv.Perm (Fin W)) :=
    ⟨fun s => (fun t p => s t (order (s t) p), fun t => (order (s t)).symm),
      LeftInverse.injective (g := fun x t i => x.1 t (x.2 t i)) fun s => by simp⟩
  have same (s) :
      (unif _).ex (fun X => G (s, X) (sortEach Block W k ω (s, X))) = blockLuck G (split s).1 (split s).2 := by
    let sorting := Equiv.piCongrRight fun t => (order (s t)).symm.arrowCongr (.refl ω)
    refine .trans ?_ (ex_unif_equiv sorting _)
    exact Law.ex_congr _ fun X => congrArg₂ G (by simp [sorting, split]) rfl
  have inside : univ.map split ⊆ S ×ˢ univ := by
    intro _ hx
    obtain ⟨s, -, rfl⟩ := mem_map.1 hx
    exact mem_product.2 ⟨(hS _).2 fun t => Tuple.monotone_sort (num ∘ s t), mem_univ _⟩
  -- There are few such pairs, and no sorted list is luckier than the best one.
  have count : (S.card * Fintype.card (Block → Equiv.Perm (Fin W)) : ℝ) ≤
      2 ^ (Fintype.card Block * W) * Fintype.card (Block → Fin W → Word k) :=
    mod_cast card_sorted_mul_card_perm short S fun s => (hS s).1
  refine ⟨best, ?_⟩
  rw [ex_unif_pair, Law.ex_congr _ same, ex_unif, div_le_iff₀ (mod_cast Fintype.card_pos), mul_right_comm]
  calc _ = ∑ x ∈ univ.map split, blockLuck G x.1 x.2 := by rw [sum_map]
    _ ≤ ∑ x ∈ S ×ˢ univ, blockLuck G x.1 x.2 := sum_le_sum_of_subset_of_nonneg inside fun _ _ _ => luck_nonneg _ _
    _ ≤ ∑ _s ∈ S, Fintype.card (Block → Equiv.Perm (Fin W)) * (unif _).ex (blockLuck G best) := by
        rw [sum_product]
        exact sum_le_sum fun s _ => (sum_eq_card_mul_ex_unif _).trans_le (by gcongr _ * ?_; exact isBest s (mem_univ s))
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right count (Law.ex_nonneg _ _ (luck_nonneg best))

/-! ## From blocks to arrays -/

/-- A permutation that keeps every position in its block consists of a permutation of each block. -/
theorem exists_blockwise {Block : Type} (e : Block × Fin W ≃ ι) {π : ι → ι} (injective : Injective π)
    (inside : ∀ i, (e.symm (π i)).1 = (e.symm i).1) :
    ∃ σ : Block → Equiv.Perm (Fin W), ∀ t p, π (e (t, p)) = e (t, σ t p) := by
  let σ (t p) := (e.symm (π (e (t, p)))).2
  have value (t p) : π (e (t, p)) = e (t, σ t p) := e.symm_apply_eq.1 (Prod.ext (by simp [inside]) rfl)
  have permutes (t) : Injective (σ t) := fun p q same => by
    simpa using e.injective (injective (by rw [value, value, same] : π (e (t, p)) = π (e (t, q))))
  exact ⟨fun t => .ofBijective (σ t) (permutes t).bijective_of_finite, value⟩

/-- Each block can be made of two arrays. -/
theorem exists_halving {Block : Type} [Fintype Block] [Fintype T] [Fintype A]
    (arrays : Fintype.card Block * 2 = Fintype.card T) (length : W = 2 * Fintype.card A) :
    ∃ e : Block × Fin W ≃ T × A, ∀ t a a', (e.symm (t, a)).1 = (e.symm (t, a')).1 := by
  have pair : Block × Bool ≃ T := Fintype.equivOfCardEq (by simpa using arrays)
  have split : Fin W ≃ Bool × A := Fintype.equivOfCardEq (by simpa using length)
  exact ⟨((Equiv.refl _).prodCongr split).trans ((Equiv.prodAssoc _ _ _).symm.trans (pair.prodCongr (.refl _))),
    fun _ _ _ => rfl⟩

/-- The chance that `G` moves random words along `π`, if each word comes with the key of its destination. -/
def luck [Finite ι] (G : (ι → κ) × (ι → ω) → (ι → ω) → ℝ) (keys : ι → κ) (π : ι → ι) : ℝ :=
  (unif (ι → ω)).ex fun Y => G (keys ∘ π, Y ∘ π) Y

theorem IsGuesser.abs_luck_le [Finite ι] [Strings κ] {G : (ι → κ) × (ι → ω) → (ι → ω) → ℝ} (h : IsGuesser G s)
    (keys : ι → κ) (π : ι → ι) : |luck G keys π| ≤ 1 :=
  Law.abs_ex_le_const _ fun _ => h.norm.abs_le _ _

/-- **Lemma 11.1.** Let the arrays `T` be the halves of the blocks, and let `Routable` be any set of permutations of
them. With suitable fixed keys the guesser is lucky on this set, at the loss of one bit of luck for each word. -/
theorem HasLuckyGuesser.labels [Fintype T] [Fintype A] [Nonempty A] (h : HasLuckyGuesser (sortEach Block W k ω) s μ)
    (short : W ≤ 2 ^ k) (arrays : Fintype.card Block * 2 = Fintype.card T) (length : W = 2 * Fintype.card A)
    {Routable : (T × A → A) → Prop} (permutes : ∀ a, Routable a → Bijective (goal a)) :
    ∃ (keys : T × A → Word k) (G : (T × A → Word k) × (T × A → ω) → (T × A → ω) → ℝ), IsGuesser G s ∧
      (unif _).pr Routable * (1 / 2 ^ (μ + Fintype.card Block * W)) ≤
        (unif _).ex fun a => 𝟙[Routable a] * luck G keys (goal a) := by
  obtain ⟨G, guesser, lucky⟩ := h
  obtain ⟨e, inside⟩ := exists_halving arrays length
  obtain ⟨sorted, fixed⟩ := exists_fixed_keys short G guesser.nonneg
  replace lucky : 1 / 2 ^ (μ + Fintype.card Block * W) ≤ (unif _).ex (blockLuck G sorted) :=
    le_of_mul_le_mul_left ((two_pow_mul_half_pow _ μ).trans_le (lucky.trans fixed)) (by positivity)
  choose! σ blockwise using fun a routable => exists_blockwise e (permutes a routable).1 fun i => inside i.1 (a i) i.2
  -- After a random renaming `ρ` of the positions, every permutation looks random.
  obtain ⟨ρ, renamed⟩ := (unif _).exists_ex_le fun ρ =>
    (unif _).ex fun a => 𝟙[Routable a] * blockLuck G sorted (ρ * σ a)
  rw [Law.ex_comm] at renamed
  simp only [Law.ex_const_mul, ex_unif_comp (law_mul_right _) (blockLuck G sorted), Law.ex_mul_const] at renamed
  -- The best renaming is built into the keys and into the wiring of the output.
  let inBlocks (γ : Type) : (T × A → γ) ≃ (Block → Fin W → γ) :=
    { toFun Y t p := Y (e (t, (ρ t).symm p))
      invFun Y i := Y (e.symm i).1 (ρ (e.symm i).1 (e.symm i).2)
      left_inv _ := by simp
      right_inv _ := by simp }
  have rewired := guesser.rewire (α' := (T × A → Word k) × (T × A → ω))
    (fun x => (fun t p => x.1 (e (t, p)), fun t p => x.2 (e (t, p))))
    (fun (Y : T × A → ω) t p => Y (e (t, (ρ t).symm p))) (inBlocks ω).injective
  refine ⟨(inBlocks _).symm sorted, _, rewired, ?_⟩
  refine ((mul_le_mul_of_nonneg_left lucky (Law.ex_nonneg _ _ fun _ => ind_nonneg _)).trans renamed).trans_eq ?_
  refine Law.ex_congr _ fun a => ind_mul_congr fun routable => ?_
  rw [blockLuck, ← ex_unif_equiv (inBlocks ω)]
  exact Law.ex_congr _ fun Y => by simp [inBlocks, blockwise a routable]

end ArbitraryGates
