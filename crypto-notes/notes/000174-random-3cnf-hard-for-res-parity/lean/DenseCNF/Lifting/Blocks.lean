import DenseCNF.Criterion
import DenseCNF.Lifting.Pivots
import DenseCNF.Lifting.Drawing
/-!
# Formulas on blocks (Section 11.1)

To have an adversary for parities, it is enough to answer for whole blocks, with some entropy, and without control over
one bit of each. A block assignment is represented by its set `T` of blocks and any assignment `x` that extends it.
-/
noncomputable section
namespace DenseCNF.Blocks
open ProofSystems Finset Function
variable {Block Bit : Type} [DecidableEq Block] [DecidableEq Bit]

/-- Together with the blocks `T` of `x` and any values of the marked bits, the blocks `N` of `drawn` belong to `G`. -/
def Robust (G : Finset Block → (Block → Bit → Bool) → Prop) (marked : Block → Bit) (T : Finset Block)
    (x : Block → Bit → Bool) (N : Finset Block) (drawn : Block → Bit → Bool) : Prop :=
  ∀ y, (∀ i ∈ T, y i = x i) → (∀ i ∈ N, ∀ j ≠ marked i, y i j = drawn i j) → G (T ∪ N) y

/-- The hypotheses of Proposition 11.1 on a family `G` of block assignments. -/
structure Strategy (Φ : CNF (Block × Bit)) (L : ℕ) (κ : ℝ) (G : Finset Block → (Block → Bit → Bool) → Prop) : Prop where
  empty : ∀ x, G ∅ x
  restrict : ∀ T T' x, G T x → T' ⊆ T → G T' x
  safe : ∀ T x, G T (curry x) → ∀ C ∈ Φ, (∀ l ∈ C, l.1.1 ∈ T) → C.Holds x
  extend : ∀ T N x marked, G T x → Disjoint T N → #(T ∪ N) ≤ L → CanDraw κ marked (Robust G marked T x N) N x

/-- The paper's form of the last hypothesis gives `CanDraw`: one distribution `μ` for the blocks in a given order, with
(a) balance given the unmarked bits of the earlier blocks, and (b) only robust outcomes. -/
theorem canDraw_of_law {κ : ℝ} {G : Finset Block → (Block → Bit → Bool) → Prop} {marked : Block → Bit}
    {T : Finset Block} {x : Block → Bit → Bool} {order : List Block} (distinct : order.Nodup)
    (μ : Law (Block → Bit → Bool))
    (balanced : ∀ earlier i later, order = earlier ++ i :: later → ∀ z ∈ μ.support,
      Balanced κ (marked i) ((μ.cond fun y => ∀ k ∈ earlier, ∀ j ≠ marked k, y k j = z k j).map (· i)))
    (robust : ∀ z ∈ μ.support, Robust G marked T x order.toFinset z) :
    CanDraw κ marked (Robust G marked T x order.toFinset) order.toFinset x := by
  suffices ∀ later earlier y, order = earlier ++ later →
      (∃ z ∈ μ.support, ∀ k ∈ earlier, ∀ j ≠ marked k, y k j = z k j) →
      CanDraw κ marked (Robust G marked T x order.toFinset) later.toFinset y from
    this order [] x rfl (μ.support_nonempty.imp fun _ h => ⟨h, by simp⟩)
  intro later
  induction later with
  | nil =>
    rintro earlier y rfl ⟨z, hz, same⟩
    exact .done fun w old new => robust z hz w old fun i hi j hj =>
      (new i hi j hj).trans (same i (by simpa using hi) j hj)
  | cons i later ih =>
    rintro earlier y rfl ⟨z, hz, same⟩
    have new : i ∉ earlier ∧ i ∉ later := by grind
    rw [List.toFinset_cons]
    refine .draw _ (by simp [new.2]) (balanced earlier i later rfl z hz) fun s hs b =>
      ih (earlier ++ [i]) _ (by simp) ?_
    obtain ⟨z', hz', rfl⟩ := Law.mem_support_map.1 hs
    obtain ⟨hz', agrees⟩ := (Law.mem_support_cond (Law.pr_pos_iff.2 ⟨z, hz, fun _ _ _ _ => rfl⟩)).1 hz'
    refine ⟨z', hz', List.forall_mem_append.2 ⟨fun k hk j hj => ?_, by simp +contextual⟩⟩
    rw [update_of_ne (ne_of_mem_of_not_mem hk new.1), same k hk j hj, agrees k hk j hj]

variable [Fintype Block] [Fintype Bit] [Nonempty Bit] {Φ : CNF (Block × Bit)} {L : ℕ} {κ : ℝ}
  {G : Finset Block → (Block → Bit → Bool) → Prop}

/-- The random extension. Mark the pivots, draw the new full blocks by the strategy and all others uniformly, and then
correct the result so that it keeps the old answers. -/
theorem Strategy.random_extension (strategy : Strategy Φ L κ G) (hκ : 0 ≤ κ) (hκ2 : κ ≤ 1 / 2)
    {X : Space (Form (Block × Bit))} {T : Finset Block} {x : Point (Form (Block × Bit))}
    (good : G (fullBlocks X) (curry (values x))) (more : fullBlocks X ⊆ T) (room : #T ≤ L) :
    ∃ answers : Law (Point (Form (Block × Bit))), (∀ y ∈ answers.support, Agree (cl X) x y ∧ G T (curry (values y))) ∧
      ∀ Q guess, answers.pr (Agree Q guess) ≤ 2 ^ (-(κ / Fintype.card Bit) * dimOver Q (cl X)) := by
  obtain ⟨N, disjoint, rfl⟩ : ∃ N, Disjoint (fullBlocks X) N ∧ fullBlocks X ∪ N = T :=
    ⟨_, disjoint_sdiff, union_sdiff_of_subset more⟩
  obtain ⟨marked, free⟩ := exists_marks X
  obtain ⟨correct, keeps_old, keeps_free, guessing⟩ := exists_correction free x
  have draws : CanDraw κ marked (Robust G marked (fullBlocks X) (curry (values x)) N) (N ∪ Nᶜ) (curry (values x)) :=
    (strategy.extend _ N _ marked good disjoint room).andThen disjoint_compl_right fun drawn robust =>
      (canDraw_uniformly hκ2).mono fun _ same y old new => robust y old fun i hi => same i (by simpa) ▸ new i hi
  obtain ⟨μ, robust, hard⟩ := draws.exists_law hκ hκ2
  refine ⟨μ.map fun drawn => correct (point drawn), fun y hy => ?_, fun Q guess => ?_⟩
  · obtain ⟨drawn, hdrawn, rfl⟩ := Law.mem_support_map.1 hy
    refine ⟨keeps_old _, robust drawn hdrawn _ (fun i hi => funext fun j => ?_) fun i hi j hj => ?_⟩
    · simp only [curry, values,
        keeps_old (point drawn) (Submodule.mem_sup_right (single_mem_blockSpace (v := (i, j)) hi))]
    · rw [← values_point drawn (i, j), curry, values, values,
        keeps_free (point drawn) (single_mem_formsOn (by simpa using ⟨disjoint_right.1 disjoint hi, hj⟩))]
  · obtain ⟨Q', guess', same_dim, implies⟩ := guessing Q guess
    exact (μ.pr_mono fun _ => implies _).trans (by simpa [blockSpace, same_dim] using hard.pr_le Q' guess')

/-- **Proposition 11.1.** A strategy for `L` blocks of `b` bits gives an `(L, b, κ / b)`-adversary. Its answers are good
if those to the full blocks belong to the family. -/
def Strategy.adversary (strategy : Strategy Φ L κ G) (hκ : 0 ≤ κ) (hκ2 : κ ≤ 1 / 2) :
    Adversary ⊤ Φ.toLinear L (Fintype.card Bit) (κ / Fintype.card Bit) where
  cl := cl
  cl_mem _ _ := trivial
  le_cl _ _ := le_sup_left
  dim_cl_le X _ := dim_cl_le X
  cl_le_cl _ _ _ _ := cl_le_cl
  Good W x := G (fullBlocks W) (curry (values x))
  empty x := by simpa using strategy.empty _
  restriction X Y x _ _ le good := strategy.restrict _ _ _ good (by simpa using fullBlocks_mono le)
  consistency X x _ good := List.forall_mem_map.2 fun C hC answered => Clause.holds_toLinear.2 <|
    strategy.safe _ _ good C hC fun l hl => by simpa using mem_fullBlocks (span_toLinear_le_iff.1 answered l hl)
  extension X Y x _ hY le good := by
    obtain ⟨answers, extended, hard⟩ := strategy.random_extension hκ hκ2 (X := X) (by simpa using good)
      (fullBlocks_mono (le_sup_left.trans le)) (mod_cast (card_fullBlocks_le Y).trans hY.dim_le)
    exact ⟨answers, by simpa using extended, fun Q _ _ guess =>
      (hard Q guess).trans (le_mul_of_one_le_left (by positivity) (by norm_num))⟩

/-- **Proposition 11.1,** the bound on size. -/
theorem Strategy.needsSize (strategy : Strategy Φ L κ G) (hκ : 0 < κ) (hκ2 : κ ≤ 1 / 2) :
    NeedsSize Φ.toLinear (2 ^ ((L * κ / Fintype.card Bit ^ 2) ^ (1 / 10 : ℝ) / 5)) := by
  have b_pos : (0 : ℝ) < Fintype.card Bit := mod_cast Fintype.card_pos
  have one_le : (1 : ℝ) ≤ Fintype.card Bit := mod_cast Fintype.card_pos
  rw [sq, ← div_div, mul_div_assoc]
  exact (strategy.adversary hκ.le hκ2).needsSize L.cast_nonneg one_le (div_pos hκ b_pos)
    ((div_le_one b_pos).2 (by linarith))

end DenseCNF.Blocks
