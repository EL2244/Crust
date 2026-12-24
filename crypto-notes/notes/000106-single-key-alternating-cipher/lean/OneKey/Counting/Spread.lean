import OneKey.Counting.Family
import OneKey.Counting.Rates

/-!
# The spread case

Suppose that half of the family is not crowded at some inner position. Cut each of these chains at its inner entry of least
degree. Many of them agree on the position, roughly on the degree, and on the direction in which the entry was queried. Those
chains are fit for sampling, and so they would compress the answers at that position.
-/

namespace OneKey.Counting
open Finset

variable {K C α : Type} [DecidableEq α] {c : ChainSystem K C α} {H : Finset C} {r n qmax s t h i j B : ℕ} {f : C}

/-- Every chain in the part `F` of `H` has degree about `d` at the position `h`, and no less at the positions `I`. -/
structure Regular (c : ChainSystem K C α) (H F : Finset C) (I : Finset ℕ) (h d : ℕ) : Prop where
  subset : F ⊆ H
  nonempty : F.Nonempty
  pos : 0 < d
  upper : ∀ f ∈ F, degree c H h f ≤ 2 * d
  lower : ∀ f ∈ F, ∀ i ∈ I, d ≤ degree c H i f

/-- Dyadic pigeonholing. -/
theorem exists_regular {L : Finset C} {I : Finset ℕ} (sub : L ⊆ H) (hL : L.Nonempty) (hI : I.Nonempty)
    (small : ∀ f, ∀ i ∈ I, degree c H i f < 2 ^ n) :
    ∃ h ∈ I, ∃ d, ∃ F ⊆ L, Regular c H F I h d ∧ #L ≤ #F * (#I * (n * 2)) ∧
      ((∀ f ∈ F, c.entry h f ∈ c.forward h) ∨ ∀ f ∈ F, c.entry h f ∉ c.forward h) := by
  choose cut mem least using fun f => I.exists_min_image (degree c H · f) hI
  have pos (f : C) (hf : f ∈ L) (i : ℕ) : degree c H i f ≠ 0 := by
    rw [degree]
    exact (card_pos.2 ⟨f, by simpa using sub hf⟩).ne'
  let data (f : C) := (cut f, Nat.log 2 (degree c H (cut f) f), decide (c.entry (cut f) f ∈ c.forward (cut f)))
  obtain ⟨f₀, h₀, large⟩ := exists_large_fibre hL data (T := I ×ˢ range n ×ˢ univ) fun f hf =>
    mem_product.2 ⟨mem f, mem_product.2 ⟨mem_range.2 (Nat.log_lt_of_lt_pow (pos f hf _) (small f _ (mem f))), mem_univ _⟩⟩
  refine ⟨cut f₀, mem f₀, 2 ^ Nat.log 2 (degree c H (cut f₀) f₀), {f ∈ L | data f = data f₀},
    filter_subset _ _, ⟨(filter_subset _ _).trans sub, ⟨f₀, mem_filter.2 ⟨h₀, rfl⟩⟩, by positivity, ?_, ?_⟩,
    by simpa only [card_product, card_range, card_univ, Fintype.card_bool] using large, ?_⟩ <;>
    simp only [mem_filter, data, Prod.mk.injEq, decide_eq_decide]
  · rintro f ⟨-, same, scale, -⟩
    rw [← scale, ← same, ← pow_succ']
    exact (Nat.lt_pow_succ_log_self one_lt_two _).le
  · rintro f ⟨hf, -, scale, -⟩ i hi
    rw [← scale]
    exact (Nat.pow_log_le_self 2 (pos f hf _)).trans (least f i hi)
  · exact (em (c.entry (cut f₀) f₀ ∈ c.forward (cut f₀))).imp (fun yes f hf => hf.2.1 ▸ hf.2.2.2.2 yes)
      fun no f hf => hf.2.1 ▸ mt hf.2.2.2.1 no

variable [DecidableEq K] [Fintype C] {keys : Finset K} {W M : ℝ} {U V : ℕ → Finset α} {a : ℕ → ℝ} {q : ℕ → ℕ}

theorem count_mono (sub : ∀ i, V i ⊆ U i) (I : Finset ℕ) (k : K) : (c.count I V k : ℝ) ≤ c.count I U k :=
  Nat.cast_le.2 (card_le_card fun _ hf =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 hf).2.1, fun i hi => sub i ((mem_filter.1 hf).2.2 i hi)⟩)

theorem Family.codegree (fam : Family c keys W M U a s t B H) (sets : Sets c q s t U a) {b : ℕ} (co : c.Codegree keys i j b)
    (hi : s ≤ i) (hj : j ≤ t) (e e' : α) : #{g ∈ H | c.entry i g = e ∧ c.entry j g = e'} ≤ b := by
  refine (card_le_card fun g hg => ?_).trans (co e e')
  obtain ⟨mem, eq, eq'⟩ := mem_filter.1 hg
  exact mem_filter.2 ⟨mem_univ _, fam.key_mem g mem, eq, eq', fun l hl =>
    sets.subset l (fam.entry_mem g mem l (Icc_subset_Icc hi hj hl))⟩

variable [Fintype K]

theorem Family.degree_le (fam : Family c keys W M U a s t B H) (sets : Sets c q s t U a) (typical : c.Typical keys r n q s t)
    (hq : ∀ i, q i ≤ qmax) (hi : i ∈ Ioo s t) : degree c H i f ≤ n * qmax := by
  rw [mem_Ioo] at hi
  refine (card_le_mul_card_image_of_maps_to (f := c.entry (i + 1)) (t := c.known (i + 1))
    (fun g hg => sets.subset _ (fam.entry_mem g (mem_filter.1 hg).1 _ (mem_Icc.2 (by omega)))) n fun e _ => ?_).trans
    (Nat.mul_le_mul_left n ((typical.card_known _).trans (hq _)))
  rw [filter_filter]
  exact fam.codegree sets (typical.neighbours i hi.1.le hi.2) hi.1.le hi.2 _ e

/-- The chains through one entry barely overlap elsewhere. -/
theorem Family.overlap_le (fam : Family c keys W M U a s t B H) (sets : Sets c q s t U a)
    (typical : c.Typical keys r n q s t) (short : t ≤ s + r) (hh : h ∈ Icc s t) :
    #{g ∈ H | c.entry h g = c.entry h f ∧ ∃ i ∈ (Icc s t).erase h, c.entry i g = c.entry i f} ≤ (r * n) ^ 2 := by
  classical
  calc _ ≤ #(((Icc s t).erase h).biUnion fun i => {g ∈ H | c.entry h g = c.entry h f ∧ c.entry i g = c.entry i f}) :=
        card_le_card fun g hg => by
          obtain ⟨mem, eq, i, hi, eq'⟩ := mem_filter.1 hg
          exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨mem, eq, eq'⟩⟩
    _ ≤ #((Icc s t).erase h) * (r * n ^ 2) := card_biUnion_le_card_mul _ _ _ fun i hi => by
        simp only [mem_erase, mem_Icc] at hi hh
        rcases lt_or_gt_of_ne hi.1 with lt | lt
        · simpa only [and_comm] using
            fam.codegree sets (typical.codegree i h hi.2.1 lt hh.2) hi.2.1 hh.2 (c.entry i f) (c.entry h f)
        · exact fam.codegree sets (typical.codegree h i hh.1 lt hi.2.2) hh.1 hi.2.2 _ _
    _ ≤ r * (r * n ^ 2) := Nat.mul_le_mul_right _ (by rw [card_erase_of_mem hh, Nat.card_Icc]; omega)
    _ = _ := by ring

/-- A large regular part `F` of the family that is not crowded is fit for sampling, and so it bounds the whole family. -/
theorem Family.le_of_regular (fam : Family c keys (loss r n) M U a s t B H) (sets : Sets c q s t U a)
    (typical : c.Typical keys r n q s t) (hn : 1 ≤ n) (long : s + 3 ≤ t) (short : t ≤ s + r) (hq : ∀ i, q i ≤ qmax)
    (many : loss r n ^ (t - s) * qmax ≤ 2 * #H) (room : loss r n ^ (t - s) * qmax ≤ 2 ^ n) (hh : h ∈ Ioo s t)
    {F : Finset C} {d : ℕ} (reg : Regular c H F (Ioo s t) h d) (share : #H ≤ 4 * (r * n) * #F)
    (uncrowded : d ≤ crowd (loss r n) a s t #H) ⦃E : Finset α⦄ ⦃L R : Finset ℕ⦄ ⦃x z : ℕ⦄ ⦃βL βR : ℝ⦄
    (un : c.Unpredicted n h E L R) (into : ∀ f ∈ F, c.entry h f ∈ E) (union : L ∪ R = (Icc s t).erase h)
    (apart : Disjoint L R) (hx : x ∈ L) (hz : z ∈ R) (ends : x = s ∧ z = t ∨ x = t ∧ z = s)
    (halves : ∀ f ∈ H, c.count (insert h L) U (c.key f) ≤ βL ∧ c.count R U (c.key f) ≤ βR) :
    #H ≤ 2 ^ 11 * (r * n) * (βL * βR) := by
  obtain ⟨f₀, h₀⟩ := reg.nonempty
  have inside : h ∈ Icc s t := Ioo_subset_Icc_self hh
  have length : #(L ∪ R) = t - s := by rw [union, card_erase_of_mem inside, Nat.card_Icc]; omega
  have through (f : C) (hf : f ∈ F) : #{g ∈ F | c.entry h g = c.entry h f} ≤ 2 * d :=
    (card_le_card (filter_subset_filter _ reg.subset)).trans (reg.upper f hf)
  have size : #F ≤ 2 * d * qmax := by
    refine (card_le_mul_card_image (f := c.entry h) F _ (forall_mem_image.2 through)).trans (Nat.mul_le_mul_left _ ?_)
    exact (card_le_card (image_subset_iff.2 fun f hf => sets.subset h (fam.entry_mem f (reg.subset hf) h inside))).trans
      ((typical.card_known h).trans (hq h))
  -- Away from `h`, only the entries that `F` uses are sampled.
  let V (i : ℕ) := {e ∈ U i | i = h ∨ ∃ f ∈ F, c.entry i f = e}
  have VU (i : ℕ) : V i ⊆ U i := filter_subset _ _
  have Va (i : ℕ) : #(V i) ≤ a i := le_trans (Nat.cast_le.2 (card_le_card (VU i))) (sets.card_le i)
  have spread : d * ((loss r n / 8) ^ (t - s) * (#(V s) * #(V t))) ≤ (#H : ℝ) ^ 2 := by
    have := sets.pos s
    have := sets.pos t
    have := one_le_loss (r := r) (by omega) hn
    refine le_trans ?_ ((le_div_iff₀ (by positivity)).1 uncrowded)
    gcongr <;> exact Va _
  have fit (f : C) (hf : f ∈ F) : Fit c h L R V F βL βR (2 * d) ((r * n) ^ 2) f :=
    { mem := fun i hi =>
        mem_filter.2 ⟨fam.entry_mem f (reg.subset hf) i (mem_of_mem_erase (union ▸ hi)), .inr ⟨f, hf, rfl⟩⟩
      left := (count_mono VU _ _).trans (halves f (reg.subset hf)).1
      right := (count_mono VU _ _).trans (halves f (reg.subset hf)).2
      degree := by exact_mod_cast through f hf
      overlap := by
        rw [union]
        exact_mod_cast (card_le_card (filter_subset_filter _ reg.subset)).trans (fam.overlap_le sets typical short inside) }
  refine fit_family_le (Q := qmax) hn un ⟨union ▸ notMem_erase h _, apart, hx, hz⟩ (by omega) (by omega)
    (fun i => (VU i).trans (sets.subset i))
    ((filter_true_of_mem fun _ _ => .inl rfl).trans (sets.inner h (mem_Ioo.1 hh).1 (mem_Ioo.1 hh).2).1)
    into fit ((Nat.cast_nonneg _).trans (fit f₀ h₀).left) ((Nat.cast_nonneg _).trans (fit f₀ h₀).right)
    (by exact_mod_cast And.intro reg.pos ((reg.lower f₀ h₀ h hh).trans (fam.degree_le sets typical hq hh)))
    (by exact_mod_cast And.intro share size) (fun i => (Va i).trans ((sets.le_budget i).trans (Nat.cast_le.2 (hq i))))
    (fun i hi _ _ => card_mul_le_of_fibres (g := c.entry i) fun e he => ?_) (length ▸ many) (length ▸ room) ?_
  · rw [union, mem_erase, mem_Icc] at hi
    obtain ⟨f, hf, rfl⟩ := (mem_filter.1 he).2.resolve_left hi.1
    exact Nat.cast_le.2 (reg.lower f hf i (mem_Ioo.2 (by omega)))
  · rcases ends with ends | ends <;> rw [length, ends.1, ends.2] <;> linarith

/-- **The spread case.** If half of the family is not crowded at an inner position, then for some cut the family is not much
larger than the number of predictions that one key makes across it. -/
theorem Family.le_predictions (fam : Family c keys (loss r n) M U a s t B H) (sets : Sets c q s t U a)
    (typical : c.Typical keys r n q s t) (hn : 1 ≤ n) (long : s + 3 ≤ t) (short : t ≤ s + r) (hq : ∀ i, q i ≤ qmax)
    (hM : 0 < M) (large : loss r n ^ (t - s) * qmax ≤ M) (small : M ≤ 2 ^ n) (hj : j ∈ Ioo s t)
    (half : #H ≤ 2 * #{f ∈ H | degree c H j f ≤ crowd (loss r n) a s t #H}) :
    ∃ j ∈ Ico s t,
      #H ≤ 2 ^ 11 * (r * n) * (quota (loss r n) (M / loss r n) a s j * quota (loss r n) (M / loss r n) a (j + 1) t) := by
  have hr : 1 ≤ r := by omega
  have W1 := one_le_loss hr hn
  have B1 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 (Nat.cast_pos.1 ((quota_pos (by linarith) hM sets.pos).trans fam.above))
  have many : M ≤ 2 * #H := (le_mul_of_one_le_right hM.le B1).trans fam.large.le
  have m0 : 0 < #H := Nat.cast_pos.1 (by linarith : (0 : ℝ) < #H)
  have below : n * qmax < 2 ^ n := by
    have : (n : ℝ) ≤ r * n := by exact_mod_cast Nat.le_mul_of_pos_left n hr
    have : 2 * n ≤ loss r n ^ (t - s) :=
      le_trans (by linarith [mul_le_loss hr hn, n.cast_nonneg (α := ℝ)]) (le_self_pow₀ W1 (by omega))
    exact_mod_cast (by linarith [mul_le_mul_of_nonneg_right this qmax.cast_nonneg] : (n * qmax : ℝ) < 2 ^ n)
  obtain ⟨h, hh, d, F, sub, reg, share, direction⟩ := exists_regular
    (filter_subset (fun f => degree c H j f ≤ crowd (loss r n) a s t #H) H) (card_pos.1 (by omega)) ⟨j, hj⟩
    fun f i hi => (fam.degree_le sets typical hq hi).trans_lt below
  replace share : #H ≤ 4 * (r * n) * #F :=
    calc #H ≤ 2 * (#F * (#(Ioo s t) * (n * 2))) := half.trans (Nat.mul_le_mul_left 2 share)
      _ ≤ 2 * (#F * (r * (n * 2))) := by gcongr; rw [Nat.card_Ioo]; omega
      _ = _ := by ring
  obtain ⟨f₀, h₀⟩ := reg.nonempty
  have sample := fam.le_of_regular sets typical hn long short hq (large.trans many) (large.trans small) hh reg share
    (le_trans (Nat.cast_le.2 (reg.lower f₀ h₀ j hj)) (mem_filter.1 (sub h₀)).2)
  rw [mem_Ioo] at hh
  -- The chains are cut on the side of the answer: after `h` for a forward query, and before `h` for an inverse query.
  have union : Ico s h ∪ Ioc h t = (Icc s t).erase h := by
    ext; simp only [mem_union, mem_Ico, mem_Ioc, mem_erase, mem_Icc]; omega
  have apart : Disjoint (Ico s h) (Ioc h t) := disjoint_left.2 fun i => by simp only [mem_Ico, mem_Ioc]; omega
  have first : s ∈ Ico s h := mem_Ico.2 ⟨le_rfl, hh.1⟩
  have last : t ∈ Ioc h t := mem_Ioc.2 ⟨hh.2, le_rfl⟩
  obtain ⟨forward, inverse⟩ := typical.prediction s h t le_rfl hh.1 hh.2 le_rfl
  rcases direction with yes | no
  · have cut : h ∈ Ico s t := mem_Ico.2 (by omega)
    refine ⟨h, cut, sample forward yes union apart first last (.inl ⟨rfl, rfl⟩) fun f hf => ?_⟩
    rw [Ico_insert_right hh.1.le, ← Icc_add_one_left_eq_Ioc]
    exact fam.halves f hf h cut
  · have cut : h - 1 ∈ Ico s t := mem_Ico.2 (by omega)
    have known (f : C) (hf : f ∈ F) := sets.subset h (fam.entry_mem f (reg.subset hf) h (mem_Icc.2 (by omega)))
    refine ⟨h - 1, cut, ?_⟩
    rw [mul_comm (quota ..)]
    refine sample inverse (fun f hf => mem_sdiff.2 ⟨known f hf, no f hf⟩) (union_comm .. |>.trans union) apart.symm
      last first (.inr ⟨rfl, rfl⟩) fun f hf => ?_
    have pred : h - 1 + 1 = h := by omega
    simpa only [Ioc_insert_left hh.2.le, ← Ico_add_one_right_eq_Icc s, pred] using (fam.halves f hf _ cut).symm

end OneKey.Counting
