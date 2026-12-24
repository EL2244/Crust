import LovaszSchrijver.Induction.Sequences
import LovaszSchrijver.Induction.Products
import LovaszSchrijver.Safe.PseudoDensity

/-!
# Every node is locally true (Sections 2.3, 2.4 and 6.4)

This is the induction, inside one submatrix. Its rows and columns are divided into cells `Row s` and `Col τ`, on whose
product the hidden bits are `s ⊕ τ`. (So `Col τ` is the union of the paper's cells whose selected bits are `τ`.) The
structures `GoodRows` and `GoodColumns` say what is needed of the submatrix, and the rest of the development shows that a
random frame provides it.

The main thing needed is a fake average over solutions: a linear functional on functions of the column. The fake probability
of a set of columns is the fake average of its indicator. An excess is a function `(f - t)₊`, for a threshold `t`.

A node that is not locally true fails, in some row, on a set of columns of positive fake probability. That is impossible if
the earlier nodes are locally true. The case that matters is a conical node: on that set its slack is negative, but it is a
sum of terms whose fake averages are nonnegative.
-/

noncomputable section

namespace LSLowerBound
open Finset
open scoped Classical Pointwise

variable {V X Y E : Type} {violates : V → X → Y → Prop} {D k : ℕ} {N : ℝ}

/-- The rows `rows i s` of the cell `s` that survive the first `i` nodes. -/
structure GoodRows (Γ : Sequence violates) (k : ℕ) (Row : (E → Bool) → Set X) where
  rows : ℕ → (E → Bool) → Set X
  subset : ∀ i s, rows i s ⊆ Row s
  antitone : ∀ s, Antitone (rows · s)
  start : ∀ s, (rows Γ.length s).Nonempty
  /-- We can change all but `k` bits of a surviving row's cell, and find a row in which the node fails at least as often. -/
  subcube : ∀ i < Γ.length, ∀ s, ∀ x ∈ rows (i + 1) s, ∃ U : Finset E, #U ≤ k ∧
    ∀ s', (∀ e ∈ U, s' e = s e) → ∃ x' ∈ rows i s', (Γ.node i).a x ≤ (Γ.node i).a x'

variable [Fintype X] [Fintype E] [DecidableEq E]

/-- The columns `cols i τ` of the cell `τ` that survive the first `i` nodes, a short list `Θ` of thresholds, and fake
averages. The functional `average s i t` is taken, for a row in the cell `s`, over the surviving columns with `bᵢ ≤ t`. -/
structure GoodColumns (Γ : Sequence violates) (P : PseudoDensity E D N) (k : ℕ) (Col : (E → Bool) → Set Y) where
  cols : ℕ → (E → Bool) → Set Y
  Θ : Finset ℝ
  average : (E → Bool) → ℕ → ℝ → (Y → ℝ) →ₗ[ℝ] ℝ
  subset : ∀ i τ, cols i τ ⊆ Col τ
  antitone : ∀ τ, Antitone (cols · τ)
  start : ∃ τ, (cols Γ.length τ).Nonempty
  zero_mem : 0 ∈ Θ
  /-- The fake average looks only at columns with `bᵢ ≤ t`. -/
  congr : ∀ s i t {f g : Y → ℝ}, (∀ y, (Γ.node i).b y ≤ t → f y = g y) → average s i t f = average s i t g
  /-- It also respects the inequality `bᵢ ≤ t`. -/
  below : ∀ s, ∀ i < Γ.length, ∀ t ∈ Θ, average s i t (Γ.node i).b ≤ t * average s i t 1
  /-- Each surviving column `y` has a threshold `t ≤ bᵢ y` and a set of `k` edges. Whenever these edges are safe at `y`, the
  columns with `bᵢ ≤ t` have positive fake probability. -/
  witness : ∀ i < Γ.length, ∀ τ, ∀ y ∈ cols (i + 1) τ, ∃ t ∈ Θ, t ≤ (Γ.node i).b y ∧
    ∃ U : Finset E, #U ≤ k ∧ ∀ s, P.Safe U (fun e => s e ^^ τ e) → 0 < average s i t 1
  /-- On the whole span of the products of five prepared functions, the fake average ignores the columns that are unsafe on a
  given set of `2k` edges. -/
  level : ∀ s, ∀ i < Γ.length, ∀ t ∈ Θ, ∀ f ∈ Submodule.span ℝ (↑(Γ.data ∪ excesses Γ.data Θ) : Set (Y → ℝ)) ^ 5,
    ∀ U : Finset E, #U ≤ 2 * k →
      (∀ τ, P.Safe U (fun e => s e ^^ τ e) → ∀ y ∈ cols i τ, (Γ.node i).b y ≤ t → f y = 0) → average s i t f = 0
  /-- It is nonnegative on a product of three excesses over thresholds and a square. -/
  nonneg : ∀ s, ∀ i < Γ.length, ∀ t ∈ Θ, ∀ φ ∈ excesses Γ.data Θ ^ 3, ∀ ψ ∈ Γ.data, ∀ ξ ∈ Γ.centers,
    0 ≤ average s i t fun y => φ y * (ψ y - ξ) ^ 2

variable {Γ : Sequence violates} {P : PseudoDensity E D N} {Row : (E → Bool) → Set X} {Col : (E → Bool) → Set Y}
variable (R : GoodRows Γ k Row) (C : GoodColumns Γ P k Col)

/-- In the row `x`, the node `g` has `k` edges to watch, and holds at the surviving columns where these are safe. Its slack
there is even an excess over a threshold plus a nonnegative constant. -/
def LocallyTrue (i : ℕ) (s : E → Bool) (x : X) (g : Node X Y) : Prop :=
  ∃ U : Finset E, #U ≤ k ∧ ∃ u ∈ excesses Γ.data C.Θ, ∃ c ≥ 0,
    ∀ τ, P.Safe U (fun e => s e ^^ τ e) → ∀ y ∈ C.cols i τ, g.slack x y = u y + c

/-- In some surviving row, the node `i` fails on a set of columns of positive fake probability (Definition 6.4). -/
def HasWitness (i : ℕ) : Prop := ∃ s, ∃ x ∈ R.rows i s, ∃ t ∈ C.Θ, t < (Γ.node i).a x ∧ 0 < C.average s i t 1

variable {R C} {i p : ℕ} {s : E → Bool} {x : X} {t : ℝ}

theorem locallyTrue_one : LocallyTrue C i s x .one :=
  ⟨∅, Nat.zero_le _, 1, mem_excesses_of_nonneg Γ.one_mem_data C.zero_mem fun _ => zero_le_one, 0, le_rfl,
    by simp [Node.slack, Node.one]⟩

/-- **A node without a witness is locally true** (Lemma 6.6). This is why the sets of edges do not grow. -/
theorem locallyTrue_of_not_hasWitness (degree : 2 * k ≤ D) (hp : p < Γ.length) (none : ¬HasWitness R C p) (later : p < i)
    (hx : x ∈ R.rows i s) : LocallyTrue C i s x (Γ.node p) := by
  obtain ⟨U, hU, move⟩ := R.subcube p hp s x (R.antitone s later hx)
  have between (τ) (safe : P.Safe U fun e => s e ^^ τ e) (y) (hy : y ∈ C.cols i τ) :
      ∃ t ∈ C.Θ.filter ((Γ.node p).a x ≤ ·), t ≤ (Γ.node p).b y := by
    obtain ⟨t, ht, below, U', hU', pos⟩ := C.witness p hp τ y (C.antitone τ later hy)
    -- Move the row so that the edges `U'` are safe too.
    obtain ⟨z, same, safe'⟩ := P.exists_safe_extension (U' := U') safe (by omega)
    obtain ⟨x', hx', above⟩ := move (fun e => z e ^^ τ e) fun e he => by simp [same e he]
    exact ⟨t, mem_filter.2 ⟨ht, not_lt.1 fun lt => none ⟨_, x', hx', t, ht, lt.trans_le above, pos _ (by simpa using safe')⟩⟩,
      below⟩
  refine ⟨U, hU, ?_⟩
  rcases (C.Θ.filter ((Γ.node p).a x ≤ ·)).eq_empty_or_nonempty with empty | nonempty
  · exact ⟨_, mem_image₂_of_mem Γ.one_mem_data C.zero_mem, 0, le_rfl, fun τ safe y hy => by
      simpa [empty] using between τ safe y hy⟩
  obtain ⟨t, ht, least⟩ := exists_min_image _ id nonempty
  refine ⟨_, mem_image₂_of_mem (Γ.b_mem_data hp) (mem_filter.1 ht).1, t - (Γ.node p).a x, sub_nonneg.2 (mem_filter.1 ht).2,
    fun τ safe y hy => ?_⟩
  obtain ⟨t', ht', below⟩ := between τ safe y hy
  rw [max_eq_left (sub_nonneg.2 (le_trans (a := t) (least t' ht') below)), Node.slack, sub_add_sub_cancel]

/-- A summand whose premises are locally true has a nonnegative fake average, however large its coefficients. -/
theorem average_summand_nonneg (hi : i < Γ.length) (ht : t ∈ C.Θ) {j : Summand X Y} (hj : j ∈ Γ.summands i)
    (premises : ∀ g ∈ [j.left, j.right], g.b ∈ Γ.data ∧ LocallyTrue C i s x g) : 0 ≤ C.average s i t (j.value x) := by
  obtain ⟨hb, U, hU, u, hu, c, hc, slack⟩ := premises j.left (by simp)
  obtain ⟨hb', U', hU', u', hu', c', hc', slack'⟩ := premises j.right (by simp)
  -- The summand, without `α`, and with `f + a` and `f' + a'` in place of its slacks.
  let term (f f' : Y → ℝ) (a a' : ℝ) : Y → ℝ := fun y =>
    j.β y * (f y + a) * (f' y + a') * (j.squared.b y + -j.squared.a x) * (j.squared.b y + -j.squared.a x)
  have spanned {f f'} (hf : f ∈ Γ.data ∪ excesses Γ.data C.Θ) (hf' : f' ∈ Γ.data ∪ excesses Γ.data C.Θ) (a a') :
      term f f' a a' ∈ Submodule.span ℝ (↑(Γ.data ∪ excesses Γ.data C.Θ) : Set (Y → ℝ)) ^ 5 := by
    have one := mem_union_left (excesses Γ.data C.Θ) Γ.one_mem_data
    have root := add_const_mem_span one (mem_union_left _ (Γ.squared_mem_data hi hj)) (-j.squared.a x)
    simp only [pow_succ, pow_zero, one_mul]
    open Submodule in
    exact mul_mem_mul (mul_mem_mul (mul_mem_mul (mul_mem_mul (subset_span (mem_union_left _ (Γ.β_mem_data hi hj)))
      (add_const_mem_span one hf a)) (add_const_mem_span one hf' a')) root) root
  -- Only the safe columns count, and there we know the slacks.
  have same := C.level s i hi t ht _
    (sub_mem (spanned (mem_union_left _ hb) (mem_union_left _ hb') (-j.left.a x) (-j.right.a x))
      (spanned (mem_union_right _ hu) (mem_union_right _ hu') c c'))
    (U ∪ U') ((card_union_le ..).trans (by omega)) fun τ safe y hy _ => by
      simp only [Pi.sub_apply, term, ← slack τ (P.safe_mono subset_union_left safe) y hy,
        ← slack' τ (P.safe_mono subset_union_right safe) y hy, Node.slack]
      ring
  have nonneg {f f'} (hf : f ∈ excesses Γ.data C.Θ) (hf' : f' ∈ excesses Γ.data C.Θ) :
      0 ≤ C.average s i t (term f f' 0 0) := by
    have three : j.β * (f * f') ∈ excesses Γ.data C.Θ ^ 3 := by
      rw [pow_three]
      exact mul_mem_mul (mem_excesses_of_nonneg (Γ.β_mem_data hi hj) C.zero_mem j.β_nonneg) (mul_mem_mul hf hf')
    convert C.nonneg s i hi t ht _ three _ (Γ.squared_mem_data hi hj) _ (Γ.squared_mem_centers hi hj x) using 3 with y
    simp only [term, Pi.mul_apply]
    ring
  have one : 1 ∈ excesses Γ.data C.Θ := mem_excesses_of_nonneg Γ.one_mem_data C.zero_mem fun _ => zero_le_one
  have value : j.value x = j.α x • term j.left.b j.right.b (-j.left.a x) (-j.right.a x) := funext fun y => by
    simp only [Summand.value, Node.slack, term, Pi.smul_apply, smul_eq_mul]
    ring
  have expand : term u u' c c' = term u u' 0 0 + c' • term u 1 0 0 + c • term 1 u' 0 0 + (c * c') • term 1 1 0 0 :=
    funext fun y => by
      simp only [term, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      ring
  rw [map_sub, sub_eq_zero] at same
  simp only [value, map_smul, same, expand, map_add, smul_eq_mul]
  exact mul_nonneg (j.α_nonneg x) (add_nonneg (add_nonneg (add_nonneg (nonneg hu hu') (mul_nonneg hc' (nonneg hu one)))
    (mul_nonneg hc (nonneg one hu'))) (mul_nonneg (mul_nonneg hc hc') (nonneg one one)))

variable (degree : 2 * k ≤ D)
  (leaves : ∀ u, ∃ U : Finset E, #U ≤ k ∧
    ∀ s τ, P.Safe U (fun e => s e ^^ τ e) → ∀ x ∈ Row s, ∀ y ∈ Col τ, ¬violates u x y)
include degree leaves

/-- **No node has a witness.** -/
theorem not_hasWitness (hi : i < Γ.length) : ¬HasWitness R C i := by
  induction i using Nat.strong_induction_on with | _ i ih => ?_
  rintro ⟨s, x, hx, t, ht, above, pos⟩
  have earlier (p) (hp : p < i) : LocallyTrue C i s x (Γ.node p) :=
    locallyTrue_of_not_hasWitness degree (hp.trans hi) (ih p hp (hp.trans hi)) hp hx
  have one := mem_union_left (excesses Γ.data C.Θ) Γ.one_mem_data
  have fails_safely (U : Finset E) (hU : #U ≤ 2 * k) :
      ∃ τ, P.Safe U (fun e => s e ^^ τ e) ∧ ∃ y ∈ C.cols i τ, (Γ.node i).Fails x y := by
    by_contra none
    have spanned := Submodule.pow_mem_pow _ (Submodule.subset_span (R := ℝ) (mem_coe.2 one)) 5
    exact pos.ne' (C.level s i hi t ht 1 (by rwa [one_pow] at spanned) U hU fun τ safe y hy below =>
      (none ⟨τ, safe, y, hy, below.trans_lt above⟩).elim)
  obtain ⟨u, leaf⟩ | ⟨p, hp, q, hq, union⟩ | ⟨factors, conical⟩ := Γ.justified i hi
  · obtain ⟨U, hU, satisfied⟩ := leaves u
    obtain ⟨τ, safe, y, hy, fails⟩ := fails_safely U (by omega)
    exact satisfied s τ safe x (R.subset i s hx) y (C.subset i τ hy) (leaf x y fails)
  · obtain ⟨U, hU, u, hu, c, hc, slack⟩ := earlier p hp
    obtain ⟨U', hU', u', hu', c', hc', slack'⟩ := earlier q hq
    obtain ⟨τ, safe, y, hy, fails⟩ := fails_safely (U ∪ U') ((card_union_le ..).trans (by omega))
    rcases union x y fails with h | h
    · exact (sub_neg.2 h).not_ge ((add_nonneg (excesses_nonneg u hu y) hc).trans
        (slack τ (P.safe_mono subset_union_left safe) y hy).ge)
    · exact (sub_neg.2 h).not_ge ((add_nonneg (excesses_nonneg u' hu' y) hc').trans
        (slack' τ (P.safe_mono subset_union_right safe) y hy).ge)
  · have terms : 0 ≤ C.average s i t ((Γ.summands i).map (·.value x)).sum := by
      rw [map_list_sum, List.map_map]
      refine List.sum_nonneg (List.forall_mem_map.2 fun j hj => average_summand_nonneg hi ht hj fun g hg => ?_)
      obtain rfl | ⟨p, hp, rfl⟩ := factors j hj g hg
      exacts [⟨Γ.one_mem_data, locallyTrue_one⟩, ⟨Γ.b_mem_data (hp.trans hi), earlier p hp⟩]
    rw [C.congr s i t (g := (Γ.node i).b - (Γ.node i).a x • 1) fun y below => by
      simpa [Pi.list_sum_apply, Function.comp_def, Node.slack] using (conical x y (below.trans_lt above)).symm,
      map_sub, map_smul, smul_eq_mul] at terms
    linarith [C.below s i hi t ht, mul_lt_mul_of_pos_right above pos]

include R C in
/-- Every node holds somewhere in the submatrix. -/
theorem Sequence.holds_somewhere (hi : i < Γ.length) : ∃ x y, ¬(Γ.node i).Fails x y := by
  obtain ⟨τ, y, hy⟩ := C.start
  obtain ⟨t, ht, below, U, hU, pos⟩ := C.witness i hi τ y (C.antitone τ hi hy)
  obtain ⟨z, -, safe⟩ := P.exists_safe_extension (U' := U) (P.safe_empty τ) (by rw [card_empty]; omega)
  obtain ⟨x, hx⟩ := R.start fun e => z e ^^ τ e
  exact ⟨x, y, fun fails => not_hasWitness (R := R) degree leaves hi
    ⟨_, x, R.antitone _ hi.le hx, t, ht, below.trans_lt fails, pos _ (by simpa using safe)⟩⟩

end LSLowerBound
