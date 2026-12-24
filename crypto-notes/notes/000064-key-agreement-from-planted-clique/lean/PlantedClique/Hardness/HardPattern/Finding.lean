import PlantedClique.Hardness.HardPattern.Classifying

/-!
# From detecting the clique to finding it (Step 3 of Theorem 10.9)

Each vertex of the extra part is misclassified with at most a small constant probability. So the vertices that pass,
like the paper's `V₀`, usually include half of the clique vertices of that part and only a small fraction of the others.
They form a *rich* set: the number of its clique vertices is at least `√T` times the square root of its size, for a
large `T`.

From a rich set, note 000188's `findable_of_lists` finds the whole clique, by counting neighbors in rounds, much as the
paper does with `V₁, V₂, …`. It needs half of the graph for this, so we have `2 (v + 2) m` vertices, twice as many as
the paper.
-/

noncomputable section

namespace PlantedClique.Pattern

open CliqueToHypergraph Complexity Filter Finset

variable {v m N : ℕ} {c δ T : ℝ}

/-! ## Verdicts that are mostly right -/

/-- The number of vertices of `S` about which the verdicts `V` are wrong, if the clique is `Y`. -/
private def mistakes (Y S : Finset (Fin m)) (V : Fin m → Bool) : ℕ := #{x ∈ S | ¬(V x ↔ x ∈ Y)}

/-- If the verdicts are right about half of the clique, and make at most `L` mistakes in all, then the set that they
mark has at most `|Y| + L` vertices, and at least `|Y| / 2` of them are in the clique. -/
private theorem rich_of_few_mistakes {Y : Finset (Fin m)} {V : Fin m → Bool} {L : ℝ} (hT : 0 ≤ T)
    (nonempty : Y.Nonempty) (inside : mistakes Y Y V ≤ (#Y / 2 : ℝ)) (all : mistakes Y univ V ≤ L)
    (dense : T * (#Y + L) ≤ (#Y / 2) ^ 2) : Rich T Y (marked V) := by
  have hits : (#Y : ℝ) ≤ #(marked V ∩ Y) + mistakes Y Y V := by
    unfold mistakes
    exact_mod_cast (card_le_card (by grind [mem_marked])).trans (card_union_le _ _)
  have size : (#(marked V) : ℝ) ≤ #Y + mistakes Y univ V := by
    unfold mistakes
    exact_mod_cast (card_le_card (by grind [mem_marked])).trans (card_union_le _ _)
  have pos : (0 : ℝ) < #Y / 2 := by positivity
  have half : (#Y / 2 : ℝ) ≤ #(marked V ∩ Y) := by linarith
  refine ⟨(card_pos.1 (Nat.cast_pos.1 (pos.trans_le half))).mono inter_subset_left, ?_⟩
  grw [size, all, dense, half]

/-- If each vertex is rarely misclassified, then by Markov's inequality the vertices that pass are a rich set. -/
private theorem le_pr_rich {ν : Law (Fin m → Bool)} {Y : Finset (Fin m)} (pos : 0 < δ) (small : δ ≤ 0.005) (hT : 0 ≤ T)
    (nonempty : Y.Nonempty) (errors : ∀ x, (ν.pr fun V => ¬(V x ↔ x ∈ Y)) ≤ δ)
    (dense : T * (#Y + 100 * (m * δ)) ≤ (#Y / 2) ^ 2) : 0.98 ≤ ν.pr fun V => Rich T Y (marked V) := by
  let many (S : Finset (Fin m)) (V : Fin m → Bool) : Prop := 100 * (#S * δ) < mistakes Y S V
  have markov {S : Finset (Fin m)} (nonempty : S.Nonempty) : ν.pr (many S) ≤ 0.01 := by
    have mean : (ν.ex fun V => mistakes Y S V) ≤ #S * δ := by
      unfold mistakes
      grw [Law.ex_card_filter, errors, sum_const, nsmul_eq_mul]
    have bound : 0 < 100 * (#S * δ) := by positivity
    exact (ν.pr_gt_le (fun _ => Nat.cast_nonneg _) bound).trans ((div_le_iff₀ bound).2 (by linarith))
  have poor : (ν.pr fun V => ¬Rich T Y (marked V)) ≤ ν.pr (many Y) + ν.pr (many univ) := ν.pr_le_add fun V poor => by
    by_contra few
    rw [not_or, not_lt, not_lt, card_fin] at few
    have half : 100 * (#Y * δ) ≤ #Y / 2 := by linarith [mul_le_mul_of_nonneg_left small (#Y).cast_nonneg]
    exact poor (rich_of_few_mistakes hT nonempty (few.1.trans half) few.2 dense)
  rw [Law.pr_not] at poor
  linarith [markov nonempty, markov (nonempty.mono (subset_univ Y))]

/-! ## The detector gives a rich set -/

/-- The probability, for the clique `X`, that the vertices that pass are a `T`-rich set. -/
private def chanceRich (vertex : Parts v m ↪ Fin N) (detect : ((complete v).Cell m → Bool) → Law Bool) (T : ℝ)
    (X : Finset (Fin N)) : ℝ :=
  (verdicts vertex detect X).pr fun V => Rich T (hiddenIn vertex X none) (marked V)

/-- Let the error of the detector be well below `c² / T`. If every part has its share of the clique, then the vertices
that pass are nearly always a rich set. -/
private theorem le_chanceRich (v : ℕ) (hc : 0 < c) (pos : 0 < δ) (small : δ ≤ 0.0025) (hT : 0 ≤ T)
    (accurate : 100 * T * δ ≤ c ^ 2) : ∀ᶠ m : ℕ in atTop, ∀ (N Z : ℕ) (vertex : Parts v m ↪ Fin N) detect,
      Detects Z c δ detect → ∀ X, #X ≤ √m → Spread vertex (4 * (c * √m)) X → 0.98 ≤ chanceRich vertex detect T X := by
  have estimates : ∀ᶠ m : ℕ in atTop, 0 < m ∧ (v + 1) * Real.exp (-(c * √m / 4)) ≤ δ ∧ T * √m ≤ 2 * c ^ 2 * m := by
    growth
  filter_upwards [estimates] with m ⟨hm, rare, minor⟩ N Z vertex detect detects X size spread
  set Y := hiddenIn vertex X none
  have large : 4 * (c * √m) ≤ #Y := spread none
  have sparse : #Y ≤ √m := (Nat.cast_le.2 (card_hiddenIn_le vertex X none)).trans size
  have nonempty : Y.Nonempty := card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) large))
  have errors (x) : ((verdicts vertex detect X).pr fun V => ¬(V x ↔ x ∈ Y)) ≤ 2 * δ :=
    (pr_verdict_wrong vertex detects hc.le size spread x).trans (by linarith only [rare])
  refine le_pr_rich (by linarith only [pos]) (by linarith only [small]) hT nonempty errors ?_
  calc T * (#Y + 100 * (m * (2 * δ))) ≤ T * (√m + 100 * (m * (2 * δ))) := by gcongr
    _ = T * √m + 2 * (100 * T * δ) * m := by ring
    _ ≤ 2 * c ^ 2 * m + 2 * c ^ 2 * m := by grw [minor, accurate]
    _ = (4 * (c * √m) / 2) ^ 2 := by rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt m.cast_nonneg]; ring
    _ ≤ (#Y / 2) ^ 2 := by gcongr

/-- Every part does nearly always get its share of a uniform clique. -/
private theorem le_ex_chanceRich (v : ℕ) (hc : 0 < c) (pos : 0 < δ) (small : δ ≤ 0.0025) (hT : 0 ≤ T)
    (accurate : 100 * T * δ ≤ c ^ 2) : ∀ᶠ m : ℕ in atTop,
      ∀ (Z κ : ℕ) (vertex : Parts v m ↪ Fin (2 * (v + 2) * m)) detect, Detects Z c δ detect →
      16 * (v + 2) * c * √m ≤ κ → κ ≤ √m → 0.97 ≤ (uniformSubset _ κ).ex (chanceRich vertex detect T) := by
  have estimates : ∀ᶠ m : ℕ in atTop,
    Fintype.card (Option (Fin (v + 1))) * Real.exp (-(4 * (c * √m) / (2 * (v + 2) : ℕ))) ≤ 0.01 := by growth
  filter_upwards [le_chanceRich v hc pos small hT accurate, estimates] with m rich fair
  intro Z κ vertex detect detects low high
  have fits : κ ≤ 2 * (v + 2) * m := (le_of_le_sqrt high).trans (Nat.le_mul_of_pos_left m (by omega))
  have rare : (uniformSubset _ κ).pr (¬Spread vertex (4 * (c * √m)) ·) ≤ 0.01 :=
    (pr_not_spread_le vertex (by omega) fits (by push_cast; linarith only [low])).trans fair
  have usual : ((uniformSubset _ κ).ex fun _ => 0.98) ≤ (uniformSubset _ κ).ex (chanceRich vertex detect T)
      + 1 * (uniformSubset _ κ).pr (¬Spread vertex (4 * (c * √m)) ·) :=
    ex_le_add_mul_pr (fun X mem => rich _ Z vertex detect detects X (by rwa [card_of_mem_uniformSubset fits mem]))
      fun X _ => (sub_le_self _ (Law.pr_nonneg _ _)).trans (by norm_num)
  rw [Law.ex_const] at usual
  linarith only [usual, rare]

/-! ## A rich set gives the clique -/

/-- The companion's recovery needs `N ≤ T κ²`, for a clique of size `κ` among `N` vertices. -/
private theorem vertices_le {κ : ℕ} (hc : 0 < c) (hT : 0 ≤ T) (enough : 1 ≤ T * c ^ 2)
    (low : 16 * (v + 2) * c * √m ≤ κ) : ((2 * (v + 2) * m : ℕ) : ℝ) ≤ T * κ ^ 2 := by
  have parts : 2 * (v + 2) ≤ (16 * (v + 2)) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero _)
  calc _ ≤ ((16 * (v + 2)) ^ 2 * m : ℝ) := by exact_mod_cast Nat.mul_le_mul_right m parts
    _ ≤ T * c ^ 2 * ((16 * (v + 2)) ^ 2 * m) := le_mul_of_one_le_left (by positivity) enough
    _ = T * (16 * (v + 2) * c * √m) ^ 2 := by rw [mul_pow _ (√m), Real.sq_sqrt m.cast_nonneg]; ring
    _ ≤ T * κ ^ 2 := by gcongr

/-- If `T` is at least an absolute constant and at least `1 / c²`, then a `T`-rich set is enough to find the clique. -/
private theorem findable_of_chanceRich (C : ℕ) : ∃ T₀ C' : ℕ, ∀ (v : ℕ) (c T : ℝ), 0 < c → T₀ ≤ T → 1 ≤ T * c ^ 2 →
    ∀ᶠ m : ℕ in atTop, ∀ (κ : ℕ) (vertex : Parts v m ↪ Fin (2 * (v + 2) * m)) detect, RandomCirc (m ^ C) detect →
      16 * (v + 2) * c * √m ≤ κ → κ ≤ √m → 0.97 ≤ (uniformSubset _ κ).ex (chanceRich vertex detect T) →
        Findable (withClique (2 * (v + 2) * m)) κ (m ^ C') 0.9 := by
  obtain ⟨T₀, recover⟩ := findable_of_lists
  obtain ⟨d, classifier⟩ := randomCirc_classifyAll
  obtain ⟨e, larger, two⟩ : ∃ e, (C + 1) * d < e ∧ 2 ≤ e := ⟨(C + 1) * d + 2, by omega⟩
  refine ⟨T₀, e * T₀, fun v c T hc large enough => ?_⟩
  have estimates : ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ T₀ ≤ 2 * (v + 2) * m ∧ 2 * (v + 2) * m ≤ m ^ e ∧
      T₀ * T * Real.log (2 * (v + 2) * m : ℕ) ^ 2 ≤ 16 * (v + 2) * c * √m := by
    clear * - hc two
    growth
  filter_upwards [estimates] with m ⟨hm, many, few, logs⟩ κ vertex detect small low high rich
  have fits : κ ≤ 2 * (v + 2) * m := (le_of_le_sqrt high).trans (Nat.le_mul_of_pos_left m (by omega))
  -- The companion asks for a small circuit that lists some sets, one of which is rich. Ours lists just one.
  have lists : Lists (m ^ e) T fun read Y => (classifyAll detect read).pr fun V => Rich T Y (marked V) := by
    have circuit := classifier v m (m ^ (C + 1)) detect (hm.trans (Nat.le_self_pow C.succ_ne_zero m))
      (small.mono (Nat.pow_le_pow_right (by omega) C.le_succ))
    exact (circuit.lists T).mono (by rw [← pow_mul]; exact Nat.pow_lt_pow_right hm larger)
  -- It reads only the parts, which take up half of the graph.
  have half : 2 * #(univ.map vertex) ≤ 2 * (v + 2) * m := by simp [mul_assoc]
  have reads (p : Fin m × Reading v m) : (edgeOf vertex p.1 p.2).1 ⊆ univ.map vertex := map_subset_map.2 (subset_univ _)
  have extra : Function.Injective fun x => vertex (none, x) := vertex.injective.comp (Prod.mk_right_injective none)
  have found := recover _ κ (m ^ e) T many few fits large (vertices_le hc (T₀.cast_nonneg.trans large) enough low)
    (logs.trans low) _ half _ _ reads m _ extra (fun _ => mem_map_of_mem _ (mem_univ _)) _ 0.97 lists
    (by rwa [same_graphs])
  rw [← findable_iff fits, ← same_graphs]
  exact found.mono (pow_mul _ _ _).ge (by norm_num)

/-- **Step 3.** A detector whose error is small compared with `c⁴` finds cliques among `2 (v + 2) m` vertices, with a
circuit whose size has an exponent that depends only on the detector's. -/
theorem findable_of_detects (C : ℕ) : ∃ C' : ℕ, ∃ δ > 0, ∀ (v : ℕ) (c : ℝ), 0 < c → c ≤ 1 → ∀ᶠ m : ℕ in atTop,
    ∀ detect : ((complete v).Cell m → Bool) → Law Bool, Detects (m ^ C) c (δ * c ^ 4) detect →
    ∀ κ : ℕ, 16 * (v + 2) * c * √m ≤ κ → κ ≤ √m → Findable (withClique (2 * (v + 2) * m)) κ (m ^ C') 0.9 := by
  obtain ⟨T₀, C', recover⟩ := findable_of_chanceRich C
  have nonneg : (0 : ℝ) ≤ T₀ := T₀.cast_nonneg
  refine ⟨C', 0.0025 / (T₀ + 1), by positivity, fun v c pos le_one => ?_⟩
  -- The recovery needs a richness `T` of about `1 / c²`, and that needs an error of about `c² / T`.
  let T : ℝ := (T₀ + 1) / c ^ 2
  have large : T₀ ≤ T := by unfold T; grw [le_one]; simp
  have enough : 1 ≤ T * c ^ 2 := by rw [div_mul_cancel₀ _ (by positivity)]; linarith
  have small : 0.0025 / (T₀ + 1) * c ^ 4 ≤ 0.0025 := by grw [le_one, ← nonneg]; simp
  have accurate : 100 * T * (0.0025 / (T₀ + 1) * c ^ 4) ≤ c ^ 2 :=
    calc _ = c ^ 2 / 4 := by simp only [T]; field_simp; norm_num
      _ ≤ c ^ 2 := by linarith [sq_nonneg c]
  filter_upwards [le_ex_chanceRich v pos (by positivity) small (nonneg.trans large) accurate,
    recover v c T pos large enough] with m rich recover detect detects κ low high
  obtain ⟨vertex⟩ : Nonempty (Parts v m ↪ Fin (2 * (v + 2) * m)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.mul_le_mul_right m (by omega))
  exact recover κ vertex detect detects.small low high (rich _ κ vertex detect detects low high)

end PlantedClique.Pattern
