import PRFDepth.Background.Rounds
/-!
# The score of a string

An *explanation* of a string is a seed and a run of the construction that ends in that string, where any of the oracle's
answers may be lies. A lie about the call `p` multiplies the weight by the penalty `π p`. In the paper `π p = 1 / θ k` at the
relevant lengths `k`, and at the other lengths we forbid lies by taking `π p = 0`.
-/
noncomputable section
namespace PRFDepth
open Finset Function

variable {Q α Seed : Type} [DecidableEq Q] [DecidableEq α] [Fintype Seed] {R : Q → Type} [∀ q, Fintype (R q)]

open Classical in
/-- The oracles that arise from `h` by inventing the answers on `J`. -/
def variants (h : ∀ q, R q) (J : Finset Q) : Finset (∀ q, R q) := univ.image (updateFinset h J)

/-- One round of lies. Choose the set `J` of calls to lie about, and add up the weight `rest` of the later rounds over all
that can be said. The sum is capped at 1 *before* the penalties are applied, so that lies make up only for later lies. -/
def withLies (π : Q → ℝ) (calls : Finset Q) (rest : (∀ q, R q) → ℝ) (h : ∀ q, R q) : ℝ :=
  ∑ J ∈ calls.powerset, (∏ p ∈ J, π p) * min 1 (∑ h' ∈ variants h J, rest h')

/-- The paper's `W`: the weight of the explanations of `target` that start at a node. -/
def weight (π : Q → ℝ) (target : α) : ParallelTree R α → (∀ q, R q) → ℝ
  | .leaf output => fun _ => if target = output then 1 else 0
  | .round calls next => withLies π calls fun h => weight π target (next fun q => h q) h

/-- The paper's `V`: the total weight over all seeds, capped at 1. -/
def score (π : Q → ℝ) (tree : Seed → ParallelTree R α) (target : α) (h : ∀ q, R q) : ℝ :=
  min 1 (∑ x, weight π target (tree x) h)

variable {π : Q → ℝ} {h h' : ∀ q, R q} {J calls : Finset Q} {rest : (∀ q, R q) → ℝ}

theorem mem_variants : h' ∈ variants h J ↔ ∀ q ∉ J, h' q = h q := by
  simp only [variants, mem_image, mem_univ, true_and]
  refine ⟨fun ⟨_, e⟩ q hq => e ▸ dite_eq_right hq, fun same => ⟨fun q => h' q, funext fun q => ?_⟩⟩
  rw [updateFinset]
  split_ifs with hq
  exacts [rfl, (same q hq).symm]

theorem card_variants_le : (variants h J).card ≤ ∏ p ∈ J, Fintype.card (R p) := by
  classical
  refine le_trans (by unfold variants; convert card_image_le) (le_of_eq ?_ : (univ : Finset (∀ q : J, R q)).card ≤ _)
  rw [card_univ, Fintype.card_pi]
  exact prod_coe_sort J fun p => Fintype.card (R p)

theorem term_nonneg (hπ : ∀ p, 0 ≤ π p) (pos : ∀ h, 0 ≤ rest h) (h : ∀ q, R q) (J : Finset Q) :
    0 ≤ (∏ p ∈ J, π p) * min 1 (∑ h' ∈ variants h J, rest h') :=
  mul_nonneg (prod_nonneg fun p _ => hπ p) (le_min zero_le_one (sum_nonneg fun h' _ => pos h'))

theorem withLies_nonneg (hπ : ∀ p, 0 ≤ π p) (pos : ∀ h, 0 ≤ rest h) (h : ∀ q, R q) : 0 ≤ withLies π calls rest h :=
  sum_nonneg fun J _ => term_nonneg hπ pos h J

theorem weight_nonneg (hπ : ∀ p, 0 ≤ π p) (target : α) (t : ParallelTree R α) : ∀ h, 0 ≤ weight π target t h := by
  induction t with
  | leaf a => intro h; simp only [weight]; split_ifs <;> norm_num
  | round calls next ih => exact withLies_nonneg hπ fun h => ih _ h

theorem score_nonneg (hπ : ∀ p, 0 ≤ π p) (tree : Seed → ParallelTree R α) (target : α) (h : ∀ q, R q) :
    0 ≤ score π tree target h :=
  le_min zero_le_one (sum_nonneg fun _ _ => weight_nonneg hπ ..)

/-- The truthful explanation has weight 1. -/
theorem one_le_weight_run (hπ : ∀ p, 0 ≤ π p) (t : ParallelTree R α) : 1 ≤ weight π (t.run h) t h := by
  induction t with
  | leaf a => simp [weight, ParallelTree.run]
  | round calls next ih =>
    refine le_trans ?_ (single_le_sum (fun J _ => term_nonneg hπ (fun h => weight_nonneg hπ _ _ h) h J)
      (empty_mem_powerset calls))
    rw [prod_empty, one_mul]
    exact le_min le_rfl ((ih _).trans (single_le_sum (f := fun h' => weight π _ (next fun q => h' q) h')
      (fun _ _ => weight_nonneg hπ ..) (mem_variants.2 fun _ _ => rfl)))

/-- **A true output has score 1.** -/
theorem score_run (hπ : ∀ p, 0 ≤ π p) (tree : Seed → ParallelTree R α) (x : Seed) :
    score π tree ((tree x).run h) h = 1 :=
  min_eq_left ((one_le_weight_run hπ (tree x)).trans
    (single_le_sum (f := fun x' => weight π _ (tree x') h) (fun _ _ => weight_nonneg hπ ..) (mem_univ x)))

end PRFDepth
