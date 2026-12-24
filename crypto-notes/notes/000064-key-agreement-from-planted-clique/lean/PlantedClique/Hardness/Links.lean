import CliqueToHypergraph.Table.Guessing
import PlantedClique.Contiguity.ReverseHypercontractivity
import PlantedClique.Hardness.Vertices

/-!
# Testing a vertex by its link

The *link* of a vertex `y`, in a hypergraph of order `P + 1`, gives each set of `P` other vertices the sign that it has
together with `y`. The link of a hidden vertex is a planted instance of order `P`, and the link of any other is noise.
So a test that accepts planted instances much more often than noise reveals which vertices are hidden.

Two things are in the way. The test works only if each part has a given number of hidden vertices, so we guess initial
segments of the parts that contain these numbers. And it may accept only a few of the planted instances, so we add
noise, which by Lemma 13.9 leads from nearly every instance to these few with noticeable probability.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Cube Finset

variable {A J : Type} [Fintype J] {n N P : ℕ}

/-- **Definition 10.3,** with `θ` in place of `θ / 4`, and with signs on any list of sets of vertices. There is a part
of `n` vertices for each `a : A`, with a hidden set `S a`. The sign number `j` belongs to the set `edge j`, and has mean
`θ` if all its vertices are hidden and mean 0 otherwise. -/
def partitioned (edge : J → Finset (A × Fin n)) (θ : ℝ) (S : A → Finset (Fin n)) : Law (J → Bool) :=
  planted θ fun j => ∀ v ∈ edge j, v.2 ∈ S v.1

/-! ## Reading the link -/

variable (vertex : A × Fin n ↪ Fin N) {edge : J → Finset (A × Fin n)} (order : ∀ j, #(edge j) = P)

/-- Where the sign number `j` is read. If its vertices avoid `y` and lie in the initial segments `cut` of their parts,
we use the sign of these vertices together with `y`. Otherwise we use a fresh coin. -/
private def linkSource (y : Fin N) (cut : A → Fin (n + 1)) (j : J) : Subsets N (P + 1) ⊕ J :=
  if h : ∀ v ∈ edge j, vertex v ≠ y ∧ v.2.val < (cut v.1).val then
    .inl ⟨insert y ((edge j).map vertex), (card_insert_of_notMem (by grind)).trans (by rw [card_map, order])⟩
  else .inr j

omit [Fintype J] in
/-- No sign is read twice. -/
private theorem linkSource_injective (distinct : Function.Injective edge) (y : Fin N) (cut : A → Fin (n + 1)) :
    Function.Injective (linkSource vertex order y cut) := fun j j' same => by
  unfold linkSource at same
  split_ifs at same with h h'
  · have erased := congrArg (·.1.erase y) (Sum.inl.inj same)
    dsimp only at erased
    rw [erase_insert (by grind), erase_insert (by grind)] at erased
    exact distinct (map_injective vertex erased)
  · exact Sum.inr.inj same

variable [Fintype A] {f : (J → Bool) → ℝ} {θ : ℝ} {S : Finset (Fin N)} {y : Fin N}

/-- Draw an initial segment of uniform length in each part, and run `f` on the link of `y` inside these segments. -/
private def linkTest (f : (J → Bool) → ℝ) (y : Fin N) (G : Subsets N (P + 1) → Bool) : ℝ :=
  (unif (A → Fin (n + 1))).ex fun cut => (unif (J → Bool)).ex fun coins =>
    f fun j => Sum.elim G coins (linkSource vertex order y cut j)

/-- This only rewires `f`. -/
private theorem tossable_linkTest {Z : ℕ} (test : Tossable Z f) (y : Fin N) : Tossable Z (linkTest vertex order f y) :=
  .mix _ fun cut => .mix _ fun _ => test.rewire <| .pi fun j => by
    cases linkSource vertex order y cut j
    exacts [.apply _, .const _]

/-- The link of a hidden vertex is a partitioned instance, and the link of any other is noise. -/
private theorem ex_linkTest (distinct : Function.Injective edge) :
    (withDenseSubhypergraph (P + 1) N θ S).ex (linkTest vertex order f y)
      = (unif (A → Fin (n + 1))).ex fun cut => (partitioned edge (if y ∈ S then θ else 0) fun a =>
        {i ∈ hiddenIn vertex (S.erase y) a | i.val < (cut a).val}).ex f := by
  refine (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun cut => ?_)
  -- The hypergraph and the fresh coins together are independent signs, of which `f` reads distinct ones.
  let mean : Subsets N (P + 1) ⊕ J → ℝ := Sum.elim (fun e => if e.1 ⊆ S then θ else 0) fun _ => 0
  calc _ = ((signs mean).map fun x j => x (linkSource vertex order y cut j)).ex f := by
        rw [signs, Law.pi_sumElim, ← signs_zero, withDenseSubhypergraph_eq_signs]
        rfl
    _ = _ := by
        rw [signs_map_comp _ (linkSource_injective vertex order distinct y cut), partitioned, planted_eq]
        -- The sign number `j` is biased if its vertices lie in the segments and, together with `y`, in `S`.
        congr 2 with j
        simp only [linkSource, apply_dite mean]
        simp only [mean, Sum.elim_inl, Sum.elim_inr, subset_iff, forall_mem_insert, forall_mem_map, hiddenIn,
          mem_filter, mem_univ, mem_erase]
        grind

private theorem linkTest_nonneg (nonneg : ∀ z, 0 ≤ f z) (y : Fin N) (G : Subsets N (P + 1) → Bool) :
    0 ≤ linkTest vertex order f y G :=
  Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => nonneg _

/-! ## Hidden vertices pass, and the others do not -/

variable (distinct : Function.Injective edge) (nonneg : ∀ z, 0 ≤ f z) {size : A → ℕ} {Z : ℕ} {x ζ t : ℝ}

include distinct nonneg

/-- For a hidden vertex, one of the `(n + 1) ^ |A|` choices of segments has the sizes for which `f` works. -/
private theorem le_ex_linkTest (hx : 0 ≤ x) (accepts : ∀ S, (∀ a, #(S a) = size a) → x ≤ (partitioned edge θ S).ex f)
    (enough : ∀ a, size a < #(hiddenIn vertex S a)) (hidden : y ∈ S) :
    x / (n + 1) ^ Fintype.card A ≤ (withDenseSubhypergraph (P + 1) N θ S).ex (linkTest vertex order f y) := by
  classical
  have others (a : A) : size a ≤ #(hiddenIn vertex (S.erase y) a) := by
    rw [card_hiddenIn, erase_inter]
    exact (Nat.le_sub_one_of_lt (card_hiddenIn vertex S a ▸ enough a)).trans pred_card_le_card_erase
  choose cut right using fun a => exists_segment _ (others a)
  rw [ex_linkTest vertex order distinct, ite_eq_left hidden, ← one_div_mul_eq_div]
  refine le_trans ?_ (Law.mass_mul_le_ex _ (fun _ => Law.ex_nonneg _ _ nonneg) cut)
  exact mul_le_mul (by simp [_root_.mass_unif]) (accepts _ right) hx (Law.mass_nonneg _ _)

/-- So by Lemma 13.9 a hidden vertex passes on nearly every input, once noise has been added to it. -/
private theorem pr_hidden_fails (test : Tossable Z f) (hθ : |4 * θ| ≤ 1) (hx : 0 ≤ x) (hζ : 0 ≤ ζ)
    (accepts : ∀ S, (∀ a, #(S a) = size a) → x ≤ (partitioned edge θ S).ex f)
    (enough : ∀ a, size a < #(hiddenIn vertex S a)) (hidden : y ∈ S) :
    ((withDenseSubhypergraph (P + 1) N (4 * θ) S).pr fun G =>
      noiseOp (1 / 4) (linkTest vertex order f y) G < ζ * (x / (n + 1) ^ Fintype.card A) ^ 2) ≤ ζ := by
  have le_one (G) : linkTest vertex order f y G ≤ 1 := le_of_abs_le ((tossable_linkTest vertex order test y).bounded G)
  have mean := le_ex_linkTest vertex order distinct nonneg hx accepts enough hidden
  rw [withDenseSubhypergraph_eq_signs] at mean ⊢
  exact pr_noiseOp_lt_le (linkTest_nonneg vertex order nonneg y) le_one (fun e => by split_ifs; exacts [hθ, by simp])
    (by positivity) (by simpa [apply_ite (· / (4 : ℝ))] using mean) hζ

/-- Any other vertex rarely passes, by Markov's inequality. -/
private theorem pr_other_passes (hθ : |θ| ≤ 1) (pos : 0 < t) (other : y ∉ S) :
    ((withDenseSubhypergraph (P + 1) N θ S).pr fun G => t < noiseOp (1 / 4) (linkTest vertex order f y) G)
      ≤ (unif _).ex f / t := by
  have quarter : |(1 / 4 : ℝ)| ≤ 1 := abs_le.2 (by norm_num)
  have mean : (withDenseSubhypergraph (P + 1) N θ S).ex (noiseOp (1 / 4) (linkTest vertex order f y)) = (unif _).ex f :=
    calc _ = (withDenseSubhypergraph (P + 1) N (1 / 4 * θ) S).ex (linkTest vertex order f y) := by
          rw [withDenseSubhypergraph_eq_signs, ex_signs_noiseOp quarter fun e => by split_ifs; exacts [hθ, by simp]]
          simp only [mul_ite, mul_zero, withDenseSubhypergraph_eq_signs]
      _ = (unif _).ex f := by
          rw [ex_linkTest vertex order distinct]
          simp only [ite_eq_right other, partitioned, planted, ite_self, signs_zero, Law.ex_const]
  rw [← mean]
  refine Law.pr_gt_le _ (fun G => ?_) pos
  rw [noiseOp_eq_ex_signs quarter]
  exact Law.ex_nonneg _ _ (linkTest_nonneg vertex order nonneg y)

include order in
/-- **The two cases in the proof of Lemma 10.4.** Suppose that `f` has a mean of at least `x` on the partitioned
instances of given sizes, and that `t` is far above its mean on noise and far below `x²`. Then tests of about the
size of `f` reveal, at four times the bias, every hidden set that exceeds these sizes in all parts. -/
theorem exists_reveals (test : Tossable Z f) (hθ : |4 * θ| ≤ 1) (hx : 0 ≤ x) (hζ : 0 ≤ ζ) (pos : 0 < t)
    (accepts : ∀ S, (∀ a, #(S a) = size a) → x ≤ (partitioned edge θ S).ex f) (above : (unif _).ex f ≤ ζ * t)
    (below : 3 * t = ζ * (x / (n + 1) ^ Fintype.card A) ^ 2) :
    ∃ g : Fin N → (Subsets N (P + 1) → Bool) → ℝ, (∀ y, Tossable (4 * Z + 2) (g y)) ∧
      ∀ S, (∀ a, size a < #(hiddenIn vertex S a)) → Reveals g t ζ (withDenseSubhypergraph (P + 1) N (4 * θ) S) S := by
  refine ⟨fun y => noiseOp (1 / 4) (linkTest vertex order f y), fun y => ?_, fun S enough => ⟨?_, ?_⟩⟩
  · exact tossable_noiseOp (tossable_linkTest vertex order test y) (abs_le.2 (by norm_num))
  · rw [below]
    exact fun y => pr_hidden_fails vertex order distinct nonneg test hθ hx hζ accepts enough
  · exact fun y other => (pr_other_passes vertex order distinct nonneg hθ pos other).trans ((div_le_iff₀ pos).2 above)

end PlantedClique
