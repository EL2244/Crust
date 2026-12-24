import FoldTower.ListsFormatsDecoders
import PolyMultipliers.PinnedFolds
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

lemma markov' {α β : Type} [Fintype α] [Fintype β] (E : α × β → Prop) {θ e : ℝ} (hθ : 0 ≤ θ) (he : 0 ≤ e)
    (h : Pr E ≤ e * θ) : Pr (fun a => θ < Pr fun b => E (a, b)) ≤ e := by
  rcases hθ.eq_or_lt with rfl | hθ
  · refine (Pr_false fun a ha => ?_).trans_le he
    rw [Pr_prod, mul_zero] at h
    have h1 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
    exact absurd h (not_le.2 (div_pos (ha.trans_le (single_le_sum
      (f := fun a => Pr fun b => E (a, b)) (fun _ _ => Pr_nonneg _) (mem_univ a))) h1))
  · exact (Pr_mono fun _ => le_of_lt).trans (markov_step E hθ h)

namespace Code
variable (c : Code B F) {h τ a D : ℕ} {Ξ : Type} [Fintype Ξ] {κ : ℝ≥0}

lemma Kills.rest {z : Ξ → c.Pts τ (h + 2)} (hκ : c.Kills z κ) : c.Kills (fun ξ => c.rest (z ξ)) κ := by
  intro T hT
  refine le_trans (le_of_eq (Pr_congr fun ξ => ?_)) (hκ (line c.lag T 0) fun e => hT ?_)
  · simp only [foldAll, fold_line, smul_zero, add_zero, Code.rest]
  · have := congrArg lo e
    rwa [lo_line] at this

lemma Kills.table {z : Ξ → c.Pts τ (h + 1)} (hκ : c.Kills z κ) {d : Tab h c.Row} (hd : d ≠ 0) :
    Pr (fun ξ => ∀ p, c.valL (c.rest (z ξ) p) d = 0) ≤ κ := by
  refine le_trans (le_of_eq (Pr_congr fun ξ => ?_)) (hκ (fun b => c.cells (d b)) fun e => hd ?_)
  · simp only [foldAll_map]; rfl
  · exact funext fun b => c.inj ((congrFun e b).trans (map_zero _).symm)

/-- One fold, the earlier coins fixed. -/
theorem one_fold {z : Ξ → c.Pts τ (h + 1)} (hκ : c.Kills z κ) (hJ : c.n * (c.k - 1) < a ^ 2)
    (hk : c.k ≤ a) (hD : 1 ≤ D) (U : c.Oracle (h + 1)) :
    Pr (fun ξ => ¬ c.Lined a 1 D U (z ξ)) ≤ ((Fintype.card F * JJ c.n c.k a : ℝ) / D) ^ 3 * κ := by
  let P : Finset (F × Tab h c.Row) := {x | a ≤ #(c.fit x.2 (c.foldO x.1 U))}
  have hP : #P ≤ Fintype.card F * JJ c.n c.k a := by
    refine le_trans (card_le_card (t := univ.biUnion fun y =>
      ({g | a ≤ #(c.fit g (c.foldO y U))} : Finset _).image fun g => (y, g)) fun x hx => ?_)
      (card_biUnion_le_card_mul _ _ _ fun y _ => card_image_le.trans
        (c.lists hJ hk _ _ fun f hf => (mem_filter.1 hf).2))
    exact mem_biUnion.2 ⟨x.1, mem_univ _, mem_image.2 ⟨x.2, by simpa [P] using hx, rfl⟩⟩
  let df : (F × Tab h c.Row) × (F × Tab h c.Row) × F × Tab h c.Row → Tab h c.Row := fun t =>
    (t.2.1.1 - t.2.2.1) • t.1.2 + (t.2.2.1 - t.1.1) • t.2.1.2 + (t.1.1 - t.2.1.1) • t.2.2.2
  refine (Pr_count (P ×ˢ P ×ˢ P) (fun t ξ => df t ≠ 0 ∧ ∀ p, c.valL (c.rest (z ξ) p) (df t) = 0)
    (c := D * (D * D)) (by positivity) ?_).trans ?_
  · intro ξ hn
    simp only [Lined, not_forall] at hn
    obtain ⟨v, s, hn⟩ := hn
    let Sv : Finset (F × Tab h c.Row) := {x | c.Survivor a U (z ξ) v s x.1 x.2}
    have mS : ∀ x, x ∈ Sv ↔ c.Survivor a U (z ξ) v s x.1 x.2 := fun x => by simp [Sv]
    have sub : Sv ⊆ P := fun x hx => mem_filter.2 ⟨mem_univ _, ((mS x).1 hx).1⟩
    have key : ∀ l, D < #(({x ∈ Sv | x.2 ≠ fold c.lag x.1 l} : Finset _).image Prod.fst) := fun l => by
      refine not_le.1 fun hh => hn ⟨{l}, _, by simp, hh, fun y hy g hg => ⟨l, by simp, ?_⟩⟩
      by_contra e
      exact hy (mem_image.2 ⟨(y, g), mem_filter.2 ⟨(mS _).2 hg, e⟩, rfl⟩)
    have k0 : D < #(Sv.image Prod.fst) :=
      (key 0).trans_le (card_le_card (image_subset_image (filter_subset _ _)))
    refine le_trans (Nat.mul_le_mul_right _ (k0.le.trans card_image_le))
      ((mul_le_card_prod (t := P ×ˢ P)
        (fun t => df t ≠ 0 ∧ ∀ p, c.valL (c.rest (z ξ) p) (df t) = 0) sub fun x hx => ?_).trans_eq (by congr))
    have k1 : D ≤ #{x' ∈ Sv | x.1 ≠ x'.1} := by
      refine le_trans ?_ (card_image_le (f := Prod.fst))
      refine le_trans ?_ (card_le_card (s := (Sv.image Prod.fst).erase x.1) fun y hy => ?_)
      · rw [card_erase_of_mem (mem_image_of_mem _ hx)]; omega
      · obtain ⟨h1, h2⟩ := mem_erase.1 hy
        obtain ⟨x', h3, rfl⟩ := mem_image.1 h2
        exact mem_image_of_mem _ (mem_filter.2 ⟨h3, h1.symm⟩)
    refine le_trans (Nat.mul_le_mul_right _ k1) ((mul_le_card_prod (t := P)
        (fun t => df (x, t) ≠ 0 ∧ ∀ p, c.valL (c.rest (z ξ) p) (df (x, t)) = 0)
        ((filter_subset _ _).trans sub) fun x' hx' => ?_).trans_eq (by congr))
    obtain ⟨hx', hne⟩ := mem_filter.1 hx'
    obtain ⟨l, l1, l2⟩ := line_exists (lag := c.lag) hne x.2 x'.2
    refine (key l).le.trans (card_image_le.trans (card_le_card fun y hy => ?_))
    obtain ⟨hy, e⟩ := mem_filter.1 hy
    simp only [mem_filter]
    refine ⟨sub hy, fun h0 => e (smul_right_injective _ (sub_ne_zero.2 hne) ?_), fun p => ?_⟩
    · simp only [df, ← l1, ← l2] at h0
      show (x.1 - x'.1) • y.2 = (x.1 - x'.1) • fold c.lag y.1 l
      unfold fold at h0 ⊢
      linear_combination (norm := module) h0
    · simp only [df, map_add, map_smul, valL_apply, ((mS x).1 hx).2 p, ((mS x').1 hx').2 p,
        ((mS y).1 hy).2 p, smul_eq_mul, move]
      ring
  · have h1 := sum_le_card_nsmul (P ×ˢ P ×ˢ P) (fun t => Pr fun ξ =>
      df t ≠ 0 ∧ ∀ p, c.valL (c.rest (z ξ) p) (df t) = 0) (κ : ℝ) fun t _ => by
      by_cases h : df t = 0
      · exact (Pr_false fun _ h' => h'.1 h).trans_le (by positivity)
      exact (Pr_mono fun _ h => h.2).trans (hκ.table c h)
    have h2 : (#P : ℝ) ≤ Fintype.card F * JJ c.n c.k a := by exact_mod_cast hP
    rw [card_product, card_product, nsmul_eq_mul] at h1
    rw [div_pow, div_mul_eq_mul_div, pow_three, pow_three]
    push_cast at h1 ⊢
    refine div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
      (by positivity)
    exact mul_le_mul h2 (mul_le_mul h2 h2 (by positivity) (by positivity)) (by positivity) (by positivity)

/-- After `i` more coins, each off a set of density `θ`, the fold is lined. -/
def Unl (a D : ℕ) (θ : ℝ) : ℕ → {h : ℕ} → c.Oracle h → c.Pts τ h → Prop
  | _, 0, _, _ => True
  | 0, _ + 1, U, z => c.Lined a 1 D U z
  | i + 1, _ + 1, U, z => Pr (fun y => ¬ Unl a D θ i (c.foldO y U) (c.rest z)) ≤ θ

lemma unl_pr (hJ : c.n * (c.k - 1) < a ^ 2) (hk : c.k ≤ a) (hD : 1 ≤ D) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ (i h : ℕ) (z : Ξ → c.Pts τ (h + 1)) (U : c.Oracle (h + 1)) (e : ℝ), c.Kills z κ → 0 ≤ e →
      ((Fintype.card F * JJ c.n c.k a : ℝ) / D) ^ 3 * κ ≤ e * θ ^ i →
      Pr (fun ξ => ¬ c.Unl a D θ i U (z ξ)) ≤ e
  | 0, h, z, U, e, hκ, _, he => by
    simp only [Unl]; exact (c.one_fold hκ hJ hk hD U).trans (by simpa using he)
  | i + 1, h, z, U, e, hκ, e0, he => by
    simp only [Unl, not_le]
    refine markov' (fun p : Ξ × F => ¬ c.Unl a D θ i (c.foldO p.2 U) (c.rest (z p.1))) hθ e0 ?_
    rw [Pr_swap]
    refine Pr_prod_le' (by positivity) fun y => ?_
    cases h with
    | zero => exact (Pr_false fun ξ hh => hh (by simp only [Unl])).trans_le (by positivity)
    | succ h =>
      exact unl_pr hJ hk hD hθ i h (fun ξ => c.rest (z ξ)) (c.foldO y U) _ (hκ.rest c) (by positivity)
        (by rwa [mul_assoc, ← pow_succ'])

lemma allLined_of_unl {η : ℝ≥0} : ∀ (h : ℕ) (θ : ℕ → ℝ≥0) (U : c.Oracle h) (z : c.Pts τ h),
    ∑ i ∈ range h, θ i ≤ η → (∀ i < h, c.Unl a D (θ i) i U z) →
      c.AllLined a (fun lam D' => lam = 1 ∧ D' = D) η U z
  | 0, _, _, _, _, _ => trivial
  | h + 1, θ, U, z, hs, hu => by
    have hs' : ∑ i ∈ range h, θ (i + 1) ≤ η := le_trans (by rw [sum_range_succ']; exact le_self_add) hs
    refine ⟨⟨1, D, ⟨rfl, rfl⟩, by simpa only [Unl] using hu 0 (by omega)⟩,
      fun y => ∃ i ∈ range h, ¬ c.Unl a D (θ (i + 1)) i (c.foldO y U) (c.rest z),
      (Pr_exists_le h _ (fun i => θ (i + 1)) fun i hi => by
        simpa only [Unl] using hu (i + 1) (by omega)).trans (by exact_mod_cast hs'), fun y hy => ?_⟩
    exact allLined_of_unl h (fun i => θ (i + 1)) _ _ hs' fun i hi =>
      by_contra fun hh => hy ⟨i, mem_range.2 hi, hh⟩

theorem samples_line_folds {r : ℕ} (z : Ξ → c.Pts τ (r + 1)) (hκ : c.Kills z κ) (hJ : c.n * (c.k - 1) < a ^ 2)
    (hk : c.k ≤ a) (hD : 1 ≤ D) (U : c.Oracle (r + 1)) :
    Pr (fun ξ => ¬ c.AllLined a (fun lam D' => lam = 1 ∧ D' = D)
      (eta (Fintype.card F) (JJ c.n c.k a) D (r + 1) κ) U (z ξ)) ≤
      eta (Fintype.card F) (JJ c.n c.k a) D (r + 1) κ := by
  let θ : ℕ → ℝ≥0 := fun i =>
    (((Fintype.card F * JJ c.n c.k a : ℝ≥0) / D) ^ 3 * κ) ^ ((i + 1 : ℕ) : ℝ)⁻¹
  refine (Pr_mono (F := fun ξ => ∃ i ∈ range (r + 1), ¬ c.Unl a D (θ i) i U (z ξ)) fun ξ hh =>
    by_contra fun h' => hh (c.allLined_of_unl _ θ _ _ le_rfl fun i hi =>
      by_contra fun h2 => h' ⟨i, mem_range.2 hi, h2⟩)).trans
    ((Pr_exists_le _ _ (fun i => θ i) fun i _ => c.unl_pr hJ hk hD (θ i).2 i r z U _ hκ (θ i).2 ?_).trans
      (le_of_eq (NNReal.coe_sum _ _).symm))
  have : θ i ^ (i + 1) = _ := NNReal.rpow_inv_natCast_pow _ (Nat.succ_ne_zero i)
  rw [pow_succ'] at this
  exact_mod_cast this.ge
end Code
end FoldTowerTests
