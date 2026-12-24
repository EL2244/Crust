import OneKey.Counting.Quota

/-!
# A family of chains, and the crowded case

Suppose that more than `M` keys are rich. Give up the keys that are rich on a prefix or a suffix, and choose equally many
chains for each of the others. If most of these chains crowded on a few entries next to one end of the word, we could drop
that end and find many rich keys for a shorter word.
-/

namespace OneKey.Counting
open Finset Function

variable {K C α : Type} [DecidableEq α]

/-- The number of chains of `H` through the entry of `f` at position `i`. -/
def degree (c : ChainSystem K C α) (H : Finset C) (i : ℕ) (f : C) : ℕ := #{g ∈ H | c.entry i g = c.entry i f}

/-- The paper's `d*`: in a family of `m` chains, an entry of higher degree is crowded. -/
noncomputable def crowd (W : ℝ) (a : ℕ → ℝ) (s t m : ℕ) : ℝ := m ^ 2 / ((W / 8) ^ (t - s) * (a s * a t))

variable {W M : ℝ} {a : ℕ → ℝ} {s t s' t' j o B : ℕ} {q : ℕ → ℕ}

/-- Dropping the end `o`, and shrinking the set at `j` by this factor, divides the quota by four. -/
theorem quota_update (hM : 0 < M) (drop : Icc s t = insert o (Icc s' t')) (ho : o ∉ Icc s' t') (hj : j ∈ Icc s' t')
    (length : t - s = t' - s' + 1) :
    quota W (M / 8) (update a j (a j * (2 * (W / 8) ^ (t - s) * a o / M))) s' t' = quota W M a s t / 4 := by
  rw [quota, quota, prod_update_of_mem hj, drop, prod_insert ho, ← mul_prod_erase _ a hj, sdiff_singleton_eq_erase, length,
    choose_two_add (t' - s' + 1) 1, show Nat.choose 1 2 = 0 from rfl, div_pow, div_pow]
  field_simp
  ring

variable [DecidableEq K] [Fintype C]

/-- More than `M / 2` keys with `B` chains each, where `B` exceeds the quota. These keys are not rich on either side of any
cut. -/
structure Family (c : ChainSystem K C α) (keys : Finset K) (W M : ℝ) (U : ℕ → Finset α) (a : ℕ → ℝ) (s t B : ℕ)
    (H : Finset C) : Prop where
  key_mem : ∀ f ∈ H, c.key f ∈ keys
  entry_mem : ∀ f ∈ H, ∀ i ∈ Icc s t, c.entry i f ∈ U i
  even : ∀ f ∈ H, #{g ∈ H | c.key g = c.key f} = B
  above : quota W M a s t < B
  large : M * B < 2 * #H
  halves : ∀ f ∈ H, ∀ j ∈ Ico s t, c.count (Icc s j) U (c.key f) ≤ quota W (M / W) a s j ∧
    c.count (Icc (j + 1) t) U (c.key f) ≤ quota W (M / W) a (j + 1) t

variable {c : ChainSystem K C α} {keys : Finset K} {U : ℕ → Finset α} {H : Finset C} {I : Finset ℕ}

theorem exists_even_choice (S : Finset K) (enough : ∀ k ∈ S, B ≤ c.count I U k) :
    ∃ H : Finset C, #H = #S * B ∧
      ∀ f ∈ H, c.key f ∈ S ∧ (∀ i ∈ I, c.entry i f ∈ U i) ∧ #{g ∈ H | c.key g = c.key f} = B := by
  classical
  choose! G sub size using fun k hk => exists_subset_card_eq (enough k hk)
  have own {k : K} (hk : k ∈ S) {f : C} (hf : f ∈ G k) := (mem_filter.1 (sub k hk hf)).2
  have fibre (k : K) (hk : k ∈ S) : #{g ∈ S.biUnion G | c.key g = k} = B := by
    refine (congrArg card (Finset.ext fun g => ?_)).trans (size k hk)
    rw [mem_filter, mem_biUnion]
    exact ⟨fun ⟨⟨k', hk', hg⟩, eq⟩ => (own hk' hg).1.symm.trans eq ▸ hg, fun hg => ⟨⟨k, hk, hg⟩, (own hk hg).1⟩⟩
  have mem (f : C) (hf : f ∈ S.biUnion G) : c.key f ∈ S ∧ ∀ i ∈ I, c.entry i f ∈ U i := by
    obtain ⟨k, hk, hf⟩ := mem_biUnion.1 hf
    exact ⟨(own hk hf).1 ▸ hk, (own hk hf).2⟩
  refine ⟨S.biUnion G, ?_, fun f hf => ⟨(mem f hf).1, (mem f hf).2, fibre _ (mem f hf).1⟩⟩
  rw [card_eq_sum_card_fiberwise (f := c.key) (t := S) fun f hf => (mem f hf).1, sum_congr rfl fibre, sum_const, smul_eq_mul]

/-- If the claim holds for prefixes and suffixes and fails for the word, then there is a family. -/
theorem exists_family (hW : 0 < W) (hM : 0 < M) (ha : ∀ i, 0 < a i) (cuts : 4 * (t - s : ℕ) ≤ W)
    (shorter : ∀ j ∈ Ico s t, #(rich c keys W (M / W) U a s j) ≤ M / W ∧ #(rich c keys W (M / W) U a (j + 1) t) ≤ M / W)
    (many : M < #(rich c keys W M U a s t)) : ∃ B H, Family c keys W M U a s t B H := by
  let lost := (Ico s t).biUnion fun j => rich c keys W (M / W) U a s j ∪ rich c keys W (M / W) U a (j + 1) t
  have few : #lost ≤ M / 2 :=
    calc (#lost : ℝ) ≤ ∑ j ∈ Ico s t, (#(rich c keys W (M / W) U a s j) + #(rich c keys W (M / W) U a (j + 1) t) : ℝ) := by
          exact_mod_cast card_biUnion_le.trans (sum_le_sum fun j _ => card_union_le _ _)
      _ ≤ ∑ _j ∈ Ico s t, (M / W + M / W) := sum_le_sum fun j hj => add_le_add (shorter j hj).1 (shorter j hj).2
      _ ≤ W / 4 * (M / W + M / W) := by rw [sum_const, nsmul_eq_mul, Nat.card_Ico]; gcongr; linarith
      _ = M / 2 := by field_simp; norm_num
  obtain ⟨H, size, hH⟩ := exists_even_choice (B := ⌊quota W M a s t⌋₊ + 1) (rich c keys W M U a s t \ lost) fun k hk =>
    (Nat.floor_lt (quota_pos hW hM ha).le).2 (mem_filter.1 (mem_sdiff.1 hk).1).2
  have key_mem (f : C) (hf : f ∈ H) : c.key f ∈ keys := (mem_filter.1 (mem_sdiff.1 (hH f hf).1).1).1
  refine ⟨_, H, key_mem, fun f hf => (hH f hf).2.1, fun f hf => (hH f hf).2.2, Nat.lt_succ_floor _, ?_, fun f hf j hj => ?_⟩
  · have : (#(rich c keys W M U a s t) : ℝ) ≤ #(rich c keys W M U a s t \ lost) + #lost := by
      exact_mod_cast card_le_card_sdiff_add_card
    rw [size, Nat.cast_mul, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  · have kept := mt (fun h => mem_biUnion.2 ⟨j, hj, h⟩) (mem_sdiff.1 (hH f hf).1).2
    simpa only [mem_union, rich, mem_filter, key_mem f hf, true_and, not_or, not_lt] using kept

/-- If few keys have many chains through the set `V`, then at most half of the family passes through it. -/
theorem Family.few_through (fam : Family c keys W M U a s t B H) (V : Finset α) (sub : I ⊆ Icc s t)
    (few : #{k ∈ keys | quota W M a s t / 4 < c.count I (update U j V) k} ≤ M / 8) :
    2 * #{f ∈ H | c.entry j f ∈ V} ≤ #H := by
  have each (f : C) (hf : f ∈ H) : (#{g ∈ {f ∈ H | c.entry j f ∈ V} | c.key g = c.key f} : ℝ) ≤
      B / 4 + (if quota W M a s t / 4 < c.count I (update U j V) (c.key f) then 1 else 0) * B := by
    split_ifs with many
    · exact le_trans (Nat.cast_le.2 ((card_le_card (filter_subset_filter _ (filter_subset _ H))).trans (fam.even f hf).le))
        (by linarith [B.cast_nonneg (α := ℝ)])
    · refine le_trans (b := (c.count I (update U j V) (c.key f) : ℝ)) (Nat.cast_le.2 (card_le_card fun g hg => ?_))
        (by linarith [fam.above])
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      refine ⟨hg.2, fun i hi => ?_⟩
      obtain rfl | ne := eq_or_ne i j
      exacts [by simpa using hg.1.2, by simpa [ne] using fam.entry_mem g hg.1.1 i (sub hi)]
  have total := sum_le_sum (s := H.image c.key) (f := fun k => (#{g ∈ {f ∈ H | c.entry j f ∈ V} | c.key g = k} : ℝ))
    (g := fun k => B / 4 + (if quota W M a s t / 4 < c.count I (update U j V) k then 1 else 0) * B) (forall_mem_image.2 each)
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun f hf => mem_image_of_mem c.key (mem_filter.1 hf).1, sum_add_distrib,
    ← sum_mul, sum_boole, sum_const, nsmul_eq_mul] at total
  have all : #(H.image c.key) * (B : ℝ) ≤ #H :=
    card_mul_le_of_fibres (g := c.key) (forall_mem_image.2 fun f hf => by rw [fam.even f hf])
  have some : #{k ∈ H.image c.key | quota W M a s t / 4 < c.count I (update U j V) k} ≤ M / 8 :=
    le_trans (Nat.cast_le.2 (card_le_card (filter_subset_filter _ (image_subset_iff.2 fam.key_mem)))) few
  have := mul_le_mul_of_nonneg_right some B.cast_nonneg
  exact_mod_cast (by linarith [fam.large] : (2 * #{f ∈ H | c.entry j f ∈ V} : ℝ) ≤ #H)

/-- **The crowded case.** Drop an end `o` of the word, and let `j` be the position next to it. If the claim holds for what
is left, then at least half of the family is not crowded at `j`. -/
theorem Family.half_uncrowded (fam : Family c keys W M U a s t B H) (sets : Sets c q s t U a) (hW : 0 < W) (hM : 0 < M)
    (le : s' ≤ t') (drop : s' = s ∧ t' + 1 = t ∧ j = t' ∧ o = t ∨ s' = s + 1 ∧ t' = t ∧ j = s' ∧ o = s)
    (shorter : ∀ U a, Sets c q s' t' U a → #(rich c keys W (M / 8) U a s' t') ≤ M / 8)
    (ends : a s * a t ≤ a j * a o) (room : W ^ (t - s) * a o ≤ M) :
    #H ≤ 2 * #{f ∈ H | degree c H j f ≤ crowd W a s t #H} := by
  obtain ⟨hs, ht, hj, ho⟩ : 0 < a s ∧ 0 < a t ∧ 0 < a j ∧ 0 < a o := ⟨sets.pos s, sets.pos t, sets.pos j, sets.pos o⟩
  have m0 : (0 : ℝ) < #H := by linarith [fam.large, show 0 ≤ M * B by positivity]
  let V := {e ∈ U j | crowd W a s t #H < #{g ∈ H | c.entry j g = e}}
  have small : #V ≤ a j * (2 * (W / 8) ^ (t - s) * a o / M) := by
    have B1 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 (Nat.cast_pos.1 ((quota_pos hW hM sets.pos).trans fam.above))
    have large : M / 2 ≤ #H := by nlinarith [fam.large]
    calc (#V : ℝ) ≤ #H / crowd W a s t #H :=
          (le_div_iff₀ (by unfold crowd; positivity)).2 (card_mul_le_of_fibres fun e he => (mem_filter.1 he).2.le)
      _ = (W / 8) ^ (t - s) * (a s * a t) / #H := by unfold crowd; field_simp
      _ ≤ (W / 8) ^ (t - s) * (a j * a o) / (M / 2) := by gcongr (W / 8) ^ (t - s) * ?_ / ?_
      _ = _ := by field_simp
  have shrinks : 2 * (W / 8) ^ (t - s) * a o / M ≤ 1 := by
    refine (div_le_one hM).2 (le_trans (mul_le_mul_of_nonneg_right ?_ ho.le) room)
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) (le_self_pow₀ (by norm_num) (by omega))) (by positivity)
  have few := shorter (update U j V) (update a j (a j * (2 * (W / 8) ^ (t - s) * a o / M)))
    { subset := (forall_update_iff U fun i S => S ⊆ c.known i).2
        ⟨(filter_subset _ _).trans (sets.subset j), fun i _ => sets.subset i⟩
      pos := (forall_update_iff a fun _ x => 0 < x).2 ⟨by positivity, fun i _ => sets.pos i⟩
      card_le := fun i => by
        obtain rfl | ne := eq_or_ne i j
        exacts [by simpa only [update_self] using small, by simpa only [update_of_ne ne] using sets.card_le i]
      le_budget := (forall_update_iff a fun i x => x ≤ q i).2
        ⟨(mul_le_of_le_one_right hj.le shrinks).trans (sets.le_budget j), fun i _ => sets.le_budget i⟩
      inner := fun i _ _ => by simpa only [update_of_ne (by omega : i ≠ j)] using sets.inner i (by omega) (by omega) }
  rw [rich, quota_update hM (by ext; simp only [mem_insert, mem_Icc]; omega) (by rw [mem_Icc]; omega)
    (by rw [mem_Icc]; omega) (by omega)] at few
  have crowded := fam.few_through V (Icc_subset_Icc (by omega) (by omega)) few
  have split := card_filter_add_card_filter_not (s := H) fun f => degree c H j f ≤ crowd W a s t #H
  rw [filter_congr (p := fun f => ¬degree c H j f ≤ crowd W a s t #H) (q := fun f => c.entry j f ∈ V) fun f hf => by
    simp only [V, mem_filter, fam.entry_mem f hf j (mem_Icc.2 (by omega)), true_and, not_le, degree]] at split
  omega

end OneKey.Counting
