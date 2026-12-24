import OneKey.Counting.ChainSystem
import OneKey.Counting.Markov

/-!
# A small sample predicts as well as the whole

Take a family of chains, and keep each entry at a position `i ≠ h` with probability `p i`. A chain survives if all these
entries are kept, and then the sample predicts its entry at `h`. Four things could spoil this: the chain's key may keep too
many partial chains on one side of `h` or on the other, too many survivors may share the entry at `h`, or the sample may be
too long. Each happens to at most an eighth of the survivors.
-/

namespace OneKey.Counting
open Finset

variable {K C α : Type} [DecidableEq α] (c : ChainSystem K C α)

/-- The entries of a chain at the positions `I`, each marked with its position. -/
def cells (I : Finset ℕ) (f : C) : Finset (Σ _ : ℕ, α) := I.image fun i => ⟨i, c.entry i f⟩

/-- What the sample `ω` leaves of the sets `V i`, when the positions `J` are sampled. -/
def thinned (J : Finset ℕ) (V : ℕ → Finset α) (ω : Finset (Σ _ : ℕ, α)) (i : ℕ) : Finset α :=
  {e ∈ V i | i ∈ J → ⟨i, e⟩ ∈ ω}

variable {c} {I I' J A B : Finset ℕ} {f g : C} {V : ℕ → Finset α} {p : ℕ → ℝ} {μ : Law (Finset (Σ _ : ℕ, α))}

theorem cells_subset {ω : Finset (Σ _ : ℕ, α)} : cells c I f ⊆ ω ↔ ∀ i ∈ I, ⟨i, c.entry i f⟩ ∈ ω := image_subset_iff

theorem cells_subset_sigma (sub : I ⊆ J) (hf : ∀ i ∈ I, c.entry i f ∈ V i) : cells c I f ⊆ J.sigma V :=
  cells_subset.2 fun i hi => mem_sigma.2 ⟨sub hi, hf i hi⟩

theorem prod_cells : ∏ x ∈ cells c I f, p x.1 = ∏ i ∈ I, p i :=
  prod_image fun _ _ _ _ eq => congrArg Sigma.fst eq

theorem exists_common_entry (meet : ¬Disjoint (cells c J f) (cells c I g)) : ∃ i ∈ J, c.entry i g = c.entry i f := by
  obtain ⟨x, hf, hg⟩ := not_disjoint_iff.1 meet
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hf
  obtain ⟨j, -, eq⟩ := mem_image.1 hg
  obtain ⟨rfl, same⟩ := Sigma.mk.inj eq
  exact ⟨j, hi, eq_of_heq same⟩

/-- Few survivors share the entry of `f` at `h`, since few chains through that entry share another one with `f`. -/
theorem pr_many_survivors (hμ : IsSample μ (J.sigma V) fun x => p x.1) {F : Finset C}
    (hF : ∀ g ∈ F, ∀ i ∈ J, c.entry i g ∈ V i) (hf : f ∈ F) {h : ℕ} {a b : ℝ} (pos : 0 < a + b)
    (overlap : #{g ∈ F | c.entry h g = c.entry h f ∧ ∃ i ∈ J, c.entry i g = c.entry i f} ≤ a)
    (degree : #{g ∈ F | c.entry h g = c.entry h f} * ∏ i ∈ J, p i ≤ b) :
    (μ.pr fun ω => cells c J f ⊆ ω ∧ 8 * (a + b) < #{g ∈ F | c.entry h g = c.entry h f ∧ cells c J g ⊆ ω}) ≤
      μ.pr (cells c J f ⊆ ·) / 8 := by
  refine hμ.pr_many_le (cells_subset_sigma subset_rfl (hF f hf)) {g ∈ F | c.entry h g = c.entry h f} (cells c J) pos
    (fun g hg => cells_subset_sigma subset_rfl (hF g (mem_filter.1 hg).1)) (fun ω => by rw [filter_filter])
    (le_trans (Nat.cast_le.2 (card_le_card fun g hg => ?_)) overlap) ?_
  · simp only [mem_filter] at hg ⊢
    exact ⟨hg.1.1, hg.1.2, exists_common_entry hg.2⟩
  · simpa only [prod_cells, sum_const, nsmul_eq_mul] using degree

/-- The sample is short. -/
theorem pr_long_sample (hμ : IsSample μ (J.sigma V) fun x => p x.1) (hf : ∀ i ∈ J, c.entry i f ∈ V i) {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 ≤ τ) (few : #J ≤ r) (rate : ∀ i ∈ J, #(V i) * p i ≤ τ) :
    (μ.pr fun ω => cells c J f ⊆ ω ∧ 8 * (r + r * τ) < (∑ i ∈ J, #(thinned J V ω i) : ℕ)) ≤
      μ.pr (cells c J f ⊆ ·) / 8 := by
  refine hμ.pr_many_le (cells_subset_sigma subset_rfl hf) (J.sigma V) (fun x => {x}) (by positivity)
    (fun _ => singleton_subset_iff.2) (fun ω => ?_) (le_trans (Nat.cast_le.2 ?_) few) ?_
  · rw [← card_sigma]
    refine card_le_card fun x hx => ?_
    simp only [mem_sigma, thinned, mem_filter, singleton_subset_iff] at hx ⊢
    exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2 hx.1⟩
  · exact (card_le_card (t := cells c J f) fun x hx => by simpa using (mem_filter.1 hx).2).trans card_image_le
  · simp only [prod_singleton, sum_sigma, sum_const, nsmul_eq_mul]
    refine (sum_le_sum rate).trans ?_
    rw [sum_const, nsmul_eq_mul]
    gcongr

variable [DecidableEq K] [Fintype C]

/-- The key of `f` keeps few partial chains, since the others have no entry in common with `f`. -/
theorem pr_many_halves (hμ : IsSample μ (J.sigma V) fun x => p x.1) (hf : ∀ i ∈ J, c.entry i f ∈ V i) (hI : I' ⊆ I)
    (hJ : I' ⊆ J) {u : ℝ} (hu : 0 ≤ u) (mean : c.count I V (c.key f) * ∏ i ∈ I', p i ≤ u) :
    (μ.pr fun ω => cells c J f ⊆ ω ∧ 8 * (1 + u) < c.count I (thinned J V ω) (c.key f)) ≤
      μ.pr (cells c J f ⊆ ·) / 8 := by
  refine hμ.pr_many_le (cells_subset_sigma subset_rfl hf) {g | c.key g = c.key f ∧ ∀ i ∈ I, c.entry i g ∈ V i}
    (cells c I') (by positivity) (fun g hg => cells_subset_sigma hJ fun i hi => (mem_filter.1 hg).2.2 i (hI hi))
    (fun ω => card_le_card fun g hg => ?_) ?_ ?_
  · simp only [mem_filter, mem_univ, true_and, thinned, cells_subset] at hg ⊢
    exact ⟨⟨hg.1, fun i hi => (hg.2 i hi).1⟩, fun i hi => (hg.2 i (hI hi)).2 (hJ hi)⟩
  · refine le_trans (Nat.cast_le.2 (card_le_card (t := {f}) fun g hg => ?_)) (by simp)
    simp only [mem_filter, mem_univ, true_and] at hg
    obtain ⟨i, -, same⟩ := exists_common_entry hg.2
    exact mem_singleton.2 (c.eq_of_key_of_entry i g f hg.1.1 same)
  · simpa only [prod_cells, sum_const, nsmul_eq_mul, ChainSystem.count] using mean

variable (c)

/-- The chain `f` of the family `G` survives in the sample `S`, and nothing spoils its prediction. -/
structure Predicts (h : ℕ) (A B : Finset ℕ) (S : ℕ → Finset α) (G : Finset C) (θL θR θ size : ℝ) (f : C) : Prop where
  survives : ∀ i ∈ A ∪ B, c.entry i f ∈ S i
  left : c.count (insert h A) S (c.key f) ≤ θL
  right : c.count B S (c.key f) ≤ θR
  degree : #{g ∈ G | c.entry h g = c.entry h f} ≤ θ
  short : (∑ i ∈ A ∪ B, #(S i) : ℕ) ≤ size

/-- The chain `f` of the family `F` is fit for sampling. Its entries lie in the sets `V i`, and its key has at most `βL` and
`βR` partial chains there on the two sides. At most `d` chains share its entry at `h`, and at most `a` of them share
another. -/
structure Fit (h : ℕ) (A B : Finset ℕ) (V : ℕ → Finset α) (F : Finset C) (βL βR d a : ℝ) (f : C) : Prop where
  mem : ∀ i ∈ A ∪ B, c.entry i f ∈ V i
  left : c.count (insert h A) V (c.key f) ≤ βL
  right : c.count B V (c.key f) ≤ βR
  degree : #{g ∈ F | c.entry h g = c.entry h f} ≤ d
  overlap : #{g ∈ F | c.entry h g = c.entry h f ∧ ∃ i ∈ A ∪ B, c.entry i g = c.entry i f} ≤ a

variable {c}

/-- For some sample, the chains that predict are at least half as many as the expected survivors. -/
theorem exists_sample {F : Finset C} {h : ℕ} {βL βR d a uL uR r τ : ℝ} (fit : ∀ f ∈ F, Fit c h A B V F βL βR d a f)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hd : 0 ≤ d) (ha : 0 < a) (hL : 0 ≤ uL) (hR : 0 ≤ uR) (hr : 0 < r) (hτ : 0 ≤ τ)
    (few : #(A ∪ B) ≤ r) (rate : ∀ i ∈ A ∪ B, #(V i) * p i ≤ τ)
    (left : ∀ f ∈ F, c.count (insert h A) V (c.key f) * ∏ i ∈ A, p i ≤ uL)
    (right : ∀ f ∈ F, c.count B V (c.key f) * ∏ i ∈ B, p i ≤ uR) :
    ∃ ω, ∃ G ⊆ F, #F * (∏ i ∈ A ∪ B, p i) / 2 ≤ #G ∧ ∀ f ∈ G, Predicts c h A B (thinned (A ∪ B) V ω) G
      (8 * (1 + uL)) (8 * (1 + uR)) (8 * (a + d * ∏ i ∈ A ∪ B, p i)) (8 * (r + r * τ)) f := by
  classical
  obtain ⟨μ, hμ⟩ := exists_isSample ((A ∪ B).sigma V) fun x => hp x.1
  have hP : 0 ≤ ∏ i ∈ A ∪ B, p i := prod_nonneg fun i _ => (hp i).1
  let Good (f : C) (ω : Finset (Σ _ : ℕ, α)) : Prop :=
    cells c (A ∪ B) f ⊆ ω ∧ Predicts c h A B (thinned (A ∪ B) V ω) {g ∈ F | cells c (A ∪ B) g ⊆ ω}
      (8 * (1 + uL)) (8 * (1 + uR)) (8 * (a + d * ∏ i ∈ A ∪ B, p i)) (8 * (r + r * τ)) f
  have likely (f : C) (hf : f ∈ F) : (∏ i ∈ A ∪ B, p i) / 2 ≤ μ.pr (Good f) := by
    have mem := (fit f hf).mem
    have spoiled := add_le_add
      ((μ.pr_or_le _ _).trans (add_le_add (pr_many_halves hμ mem (subset_insert h A) subset_union_left hL (left f hf))
        (pr_many_halves hμ mem subset_rfl subset_union_right hR (right f hf))))
      ((μ.pr_or_le _ _).trans (add_le_add (pr_long_sample hμ mem hr hτ few rate)
        (pr_many_survivors hμ (fun g hg => (fit g hg).mem) hf (by positivity) (fit f hf).overlap
          (mul_le_mul_of_nonneg_right (fit f hf).degree hP))))
    have cover := (μ.pr_le_add (E := (cells c (A ∪ B) f ⊆ ·)) (F := Good f) ?_).trans
      (add_le_add le_rfl ((μ.pr_or_le _ _).trans spoiled))
    · rw [hμ _ (cells_subset_sigma subset_rfl mem), prod_cells] at cover
      linarith
    · refine fun ω kept => or_iff_not_imp_right.2 fun fine => ?_
      simp only [kept, true_and, not_or, not_lt] at fine
      exact ⟨kept, fun i hi => mem_filter.2 ⟨mem i hi, cells_subset.1 kept i⟩, fine.1.1, fine.1.2,
        by simpa only [filter_filter, and_comm] using fine.2.2, fine.2.1⟩
  obtain ⟨ω, best⟩ := μ.exists_ex_le fun ω => #{f ∈ F | Good f ω}
  refine ⟨ω, {f ∈ F | Good f ω}, filter_subset _ _, le_trans ?_ best, fun f hf => ?_⟩
  · rw [μ.ex_card_filter F Good]
    simpa only [sum_const, nsmul_eq_mul, mul_div_assoc] using sum_le_sum likely
  · have good := (mem_filter.1 hf).2.2
    exact { good with degree := le_trans (Nat.cast_le.2 (card_le_card (filter_subset_filter _ fun g hg =>
      mem_filter.2 ((mem_filter.1 hg).imp_right And.left)))) good.degree }

end OneKey.Counting
