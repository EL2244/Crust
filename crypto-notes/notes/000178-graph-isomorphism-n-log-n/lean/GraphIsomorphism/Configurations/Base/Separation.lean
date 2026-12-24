import GraphIsomorphism.Configurations.Base.Moments
import GraphIsomorphism.Configurations.Base.RandomDigraph

/-!
# Separating two points

Two points have different numbers of out-neighbors in a set `D` of suitable size, or in the set of all points, with
probability at least `10⁻⁶`. A suitable combination of the two differences has a second moment of order `v` and a fourth
moment of order `v²`, so it cannot vanish too often. These are Steps 3 and 4 in the proof of Theorem 8.1.
-/

namespace GraphIsomorphism

open Equiv Finset

variable {V Z : Type} [Fintype Z]

/-- The method of the fourth moment. If `Y²` is at most `E` outside of `good`, then `good` has to account for the
rest. -/
theorem sum_sq_le_of_small_outside {Y E : Z → ℚ} {good : Finset Z} {l : ℚ} (hl : 0 ≤ l) (hE : ∀ z, 0 ≤ E z)
    (small : ∀ z, z ∉ good → Y z ^ 2 ≤ E z) :
    4 * l * (∑ z, Y z ^ 2 - ∑ z, E z) ≤ #good * (4 * l ^ 2) + ∑ z, Y z ^ 4 := by
  classical
  rw [show #good * (4 * l ^ 2) = ∑ z, if z ∈ good then 4 * l ^ 2 else 0 by simp, ← sum_sub_distrib, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  split_ifs with h
  · linarith [sq_nonneg (Y z ^ 2 - 2 * l), mul_nonneg hl (hE z)]
  · linarith [sq_nonneg (Y z ^ 2), mul_le_mul_of_nonneg_left (small z h) hl]

/-- The same with the moments of Step 4. Here `μ` counts the `z` that have a given edge, `p` bounds the density of the
digraphs, and `P` is the sum of the squares of the weights. -/
theorem often_of_moments {Y E : Z → ℚ} {good : Finset Z} {μ p P : ℚ} (hμ : 0 ≤ μ) (hp : 0 < p) (hP : 1250 ≤ P)
    (v : 1 ≤ 32 * (p * P)) (second : μ * P ≤ 8 * ∑ z, Y z ^ 2) (fourth : ∑ z, Y z ^ 4 ≤ μ * (192 * p * P ^ 2 + 24 * P))
    (hE : ∀ z, 0 ≤ E z) (error : ∑ z, E z ≤ 72 * μ) (small : ∀ z, z ∉ good → Y z ^ 2 ≤ E z) :
    μ ≤ 245760 * p * #good := by
  have P₀ : 0 < P := by linarith only [hP]
  have key := sum_sq_le_of_small_outside (l := 7680 * (p * P)) (by positivity) hE small
  have gap : μ * P ≤ 16 * (∑ z, Y z ^ 2 - ∑ z, E z) := by
    linarith only [second, error, hμ, mul_le_mul_of_nonneg_left hP hμ]
  refine le_of_mul_le_mul_left (a := p * P * P) ?_ (by positivity)
  linarith only [key, fourth, mul_le_mul_of_nonneg_left gap (mul_pos hp P₀).le,
    mul_le_mul_of_nonneg_left v (mul_nonneg hμ P₀.le)]

/-- The variable `Z` of Step 3: the difference between the out-neighbors of `a` and of `a'` in `W`, counted with the
weights `c`. -/
def imbalance (X : Z → V → V → ℚ) (a a' : V) (W : Finset V) (c : V → ℚ) (z : Z) : ℚ :=
  ∑ b ∈ W, c b * (X z a b - X z a' b)

variable [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Subtracting its mean from the indicator of a set that is at most half of `W`. -/
theorem exists_centering {W D : Finset V} (half : 2 * #(W ∩ D) < #W) : ∃ θ : ℚ, 0 ≤ θ ∧ θ ≤ 1 ∧
    ∑ b ∈ W, ((if b ∈ D then 1 else 0) - θ) = 0 ∧ (#(W ∩ D) : ℚ) ≤ 2 * ∑ b ∈ W, ((if b ∈ D then 1 else 0) - θ) ^ 2 := by
  have half : (2 : ℚ) * #(W ∩ D) < #W := by exact_mod_cast half
  have nonneg : (0 : ℚ) ≤ #(W ∩ D) := by positivity
  obtain ⟨θ, mean⟩ : ∃ θ : ℚ, #W * θ = #(W ∩ D) := ⟨_, mul_div_cancel₀ _ (by linarith : (0 : ℚ) < #W).ne'⟩
  have range : 0 ≤ θ ∧ 2 * θ ≤ 1 := by constructor <;> nlinarith
  have square (b) : ((if b ∈ D then 1 else 0) - θ) ^ 2 = (if b ∈ D then 1 - 2 * θ else 0) + θ ^ 2 := by
    split_ifs <;> ring
  refine ⟨θ, range.1, by linarith, ?_, ?_⟩ <;>
    simp only [square, sum_sub_distrib, sum_add_distrib, sum_ite_mem, sum_const, nsmul_eq_mul] <;> nlinarith

namespace RandomDigraph

variable {X : Z → V → V → ℚ} {ρ : ℚ} {a a' b b' : V} (H : RandomDigraph X ρ)
include H

/-- The differences `f_z(b)` at four points involve six points in all. This is where the number six comes from. -/
theorem exchangeable : Exchangeable (fun z b => X z a b - X z a' b) {a, a'}ᶜ := by
  intro b hb o ho G x₁ x₂ x₃ x₄
  simp only [mem_compl, mem_insert, mem_singleton] at hb ho
  have fixed : swap b o a = a ∧ swap b o a' = a' := by simp only [swap_apply_def]; grind
  simpa only [fixed] using H.symmetric (swap b o) [a, a', x₁, x₂, x₃, x₄]
    (fun Y => G (Y a x₁ - Y a' x₁) (Y a x₂ - Y a' x₂) (Y a x₃ - Y a' x₃) (Y a x₄ - Y a' x₄)) le_rfl
    fun _ _ h => by simp only [h, List.mem_cons, true_or, or_true]

omit [DecidableEq V] in
theorem abs_sub_le (z : Z) : |X z a b - X z a' b| ≤ X z a b + X z a' b :=
  abs_le.2 ⟨by linarith [H.nonneg z a b], by linarith [H.nonneg z a' b]⟩

omit [DecidableEq V] in
theorem abs_sub_le_one (z : Z) : |X z a b - X z a' b| ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (H.nonneg ..) (H.le_one ..) (H.nonneg ..) (H.le_one ..)

theorem sum_abs_sub_le (ne : a ≠ a') : ∑ z, |X z a b - X z a' b| ≤ 2 * ∑ z, X z a a' :=
  (sum_le_sum fun z _ => H.abs_sub_le z).trans (by rw [sum_add_distrib]; linarith [H.edge_le ne a b, H.edge_le ne a' b])

/-- Two different points rarely both tell `a` from `a'`. -/
theorem together (ne : a ≠ a') (hb' : b' ∈ ({a, a'}ᶜ : Finset V)) :
    ∑ z, |X z a b - X z a' b| * |X z a b' - X z a' b'| ≤
      4 * (ρ / (Fintype.card V - 3) * ∑ z, X z a a') + if b = b' then 2 * ∑ z, X z a a' else 0 := by
  have hp : 0 ≤ ρ / (Fintype.card V - 3) := div_nonneg (by linarith [H.one_le]) (by linarith [H.one_le, H.sparse])
  split_ifs with same
  · refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (mul_nonneg hp (sum_nonneg fun _ _ => H.nonneg ..))) ?_
    exact (sum_le_sum fun z _ => mul_le_of_le_one_right (abs_nonneg _) (H.abs_sub_le_one z)).trans (H.sum_abs_sub_le ne)
  have both (x y) (hx : x ∈ [a, a', b]) (hy : y ∈ [a, a', b]) :
      ∑ z, X z x b * X z y b' ≤ ρ / (Fintype.card V - 3) * ∑ z, X z a a' :=
    (H.conditional [a, a', b] (fun Y => Y x b) y b' (fun _ => H.nonneg ..) (by simpa [Ne.symm same] using hb') hy le_rfl
      fun _ _ h => h x hx b (by simp)).trans (mul_le_mul_of_nonneg_left (H.edge_le ne x b) hp)
  refine (sum_le_sum fun z _ => mul_le_mul (H.abs_sub_le z) (H.abs_sub_le z) (abs_nonneg _)
    (add_nonneg (H.nonneg ..) (H.nonneg ..))).trans ?_
  simp only [mul_add, add_mul, sum_add_distrib]
  linarith [both a a (by simp) (by simp), both a a' (by simp) (by simp), both a' a (by simp) (by simp),
    both a' a' (by simp) (by simp)]

/-- Given the edge from `a` to `b`, with probability at least `1/4` there is none from `a'` to `b` or from `a` to
`b'`. -/
theorem varies (ne : a ≠ a') (hb : b ∈ ({a, a'}ᶜ : Finset V)) (hb' : b' ∈ ({a, a'}ᶜ : Finset V)) (other : b ≠ b') :
    (∑ z, X z a a') / 4 ≤ ∑ z, (X z a b - X z a' b - (X z a b' - X z a' b')) ^ 2 := by
  simp only [mem_compl, mem_insert, mem_singleton, not_or] at hb hb'
  have hp : ρ / (Fintype.card V - 3) ≤ 1 / 2 :=
    (div_le_iff₀ (by linarith [H.one_le, H.sparse])).2 (by linarith [H.sparse])
  have pos (z) : 0 ≤ X z a b - X z a b * X z a' b := sub_nonneg.2 (mul_le_of_le_one_right (H.nonneg ..) (H.le_one ..))
  have first := (H.transpose.conditional [a, b] (fun Y => Y b a) b a' (fun _ => H.nonneg ..) (by grind)).trans
    (mul_le_mul_of_nonneg_right hp (sum_nonneg fun _ _ => H.nonneg ..))
  have second := (H.conditional [a, a', b] (fun Y => Y a b - Y a b * Y a' b) a b' pos (by grind)).trans
    (mul_le_mul_of_nonneg_right hp (sum_nonneg fun z _ => pos z))
  refine le_trans ?_ (sum_le_sum
    (f := fun z => X z a b - X z a b * X z a' b - (X z a b - X z a b * X z a' b) * X z a b') fun z _ => ?_)
  · simp only [sum_sub_distrib] at first second ⊢
    linarith [H.edge_eq ne (Ne.symm hb.1)]
  · obtain h₁ | h₁ := H.zero_or_one z a b
    · simp only [h₁, zero_mul, sub_self, sq_nonneg]
    obtain h₂ | h₂ := (H.zero_or_one z a' b).symm
    · simp only [h₂, mul_one, zero_mul, sub_self, sq_nonneg]
    obtain h₃ | h₃ := (H.zero_or_one z a b').symm
    · simp only [h₃, mul_one, sub_self, sq_nonneg]
    simp only [h₁, h₂, h₃]
    linarith [H.nonneg z a' b', sq_nonneg (X z a' b')]

/-- **Step 4.** Six points are set aside: the two given ones, and four spare ones. On the others, the imbalance for any
weights with sum zero has a large second moment and a small fourth moment. -/
theorem exists_moments (ne : a ≠ a') : ∃ W : Finset V, #Wᶜ ≤ 6 ∧ ∀ c : V → ℚ, ∑ b ∈ W, c b = 0 → (∀ b, |c b| ≤ 1) →
    (∑ z, X z a a') * ∑ b ∈ W, c b ^ 2 ≤ 8 * ∑ z, imbalance X a a' W c z ^ 2 ∧
    ∑ z, imbalance X a a' W c z ^ 4 ≤
      (∑ z, X z a a') * (192 * (ρ / (Fintype.card V - 3)) * (∑ b ∈ W, c b ^ 2) ^ 2 + 24 * ∑ b ∈ W, c b ^ 2) := by
  have eight : (8 : ℚ) ≤ Fintype.card V := by linarith [H.one_le, H.sparse]
  obtain ⟨o, spare⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 4) (s := {a, a'}ᶜ) <| by
    have : 8 ≤ Fintype.card V := by exact_mod_cast eight
    rw [card_compl, card_pair ne, Fintype.card_fin]
    omega
  obtain ⟨W, sub, spare, six⟩ : ∃ W ⊆ ({a, a'}ᶜ : Finset V), (∀ i, o i ∈ {a, a'}ᶜ \ W) ∧ #Wᶜ ≤ 6 :=
    ⟨({a, a'} ∪ univ.map o)ᶜ, compl_subset_compl.2 subset_union_left,
      fun i => mem_sdiff.2 ⟨spare ⟨i, rfl⟩, fun h => mem_compl.1 h (mem_union_right _ (mem_map_of_mem _ (mem_univ i)))⟩,
      by rw [compl_compl]; exact (card_union_le ..).trans (by simp [card_pair ne])⟩
  refine ⟨W, six, fun c balanced bounded => ?_⟩
  have hμ : 0 ≤ ∑ z, X z a a' := sum_nonneg fun _ _ => H.nonneg ..
  have hp : 0 ≤ ρ / (Fintype.card V - 3) := div_nonneg (by linarith [H.one_le]) (by linarith)
  have second : _ ≤ 2 * ∑ z, imbalance X a a' W c z ^ 2 :=
    H.exchangeable.second_moment sub balanced (spare 0) (spare 1) (o.injective.ne (by decide))
      fun b hb b' hb' => H.varies ne hb hb'
  have fourth : ∑ z, imbalance X a a' W c z ^ 4 ≤ _ :=
    H.exchangeable.fourth_moment (o₁ := o 0) (o₂ := o 1) (o₃ := o 2) (o₄ := o 3) sub balanced
      ((List.forall_mem_map (f := o) (l := [0, 1, 2, 3])).2 fun i _ => spare i)
      (List.Nodup.map (l := [0, 1, 2, 3]) o.injective (by decide)) (fun z _ => H.abs_sub_le_one z) (by linarith)
      (by linarith [mul_nonneg hp hμ]) fun b _ b' hb' => H.together (b := b) ne hb'
  have powers : ∑ b ∈ W, c b ^ 4 ≤ ∑ b ∈ W, c b ^ 2 := sum_le_sum fun b _ => by
    have : c b ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (bounded b)
    linarith only [mul_le_of_le_one_right (sq_nonneg (c b)) this]
  generalize ∑ z, X z a a' = μ, ρ / (Fintype.card V - 3) = p, ∑ b ∈ W, c b ^ 2 = P at second fourth powers hμ ⊢
  exact ⟨by linarith only [second], by linarith only [fourth, mul_le_mul_of_nonneg_left powers hμ]⟩

/-- If the imbalance over all points is zero, then the imbalance over `W` comes from the six points outside. -/
theorem imbalance_sq_le {W : Finset V} {c : V → ℚ} {z : Z} (six : (#Wᶜ : ℚ) ≤ 6) (bounded : ∀ b, |c b| ≤ 1)
    (zero : imbalance X a a' univ c z = 0) : imbalance X a a' W c z ^ 2 ≤ 6 * ∑ b ∈ Wᶜ, |X z a b - X z a' b| := by
  rw [imbalance, ← sum_add_sum_compl W] at zero
  have le : |imbalance X a a' W c z| ≤ ∑ b ∈ Wᶜ, |X z a b - X z a' b| := by
    rw [imbalance, eq_neg_of_add_eq_zero_left zero, abs_neg]
    exact (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun b _ =>
      (abs_mul ..).trans_le (mul_le_of_le_one_left (abs_nonneg _) (bounded b))
  rw [← sq_abs, sq]
  exact mul_le_mul (le.trans ((sum_le_card_nsmul _ _ 1 fun b _ => H.abs_sub_le_one z).trans (by simpa using six))) le
    (abs_nonneg _) (by norm_num)

/-- On average, the six points contribute little. -/
theorem sum_outside_le {W : Finset V} (ne : a ≠ a') (six : (#Wᶜ : ℚ) ≤ 6) :
    ∑ z, 6 * ∑ b ∈ Wᶜ, |X z a b - X z a' b| ≤ 72 * ∑ z, X z a a' := by
  have := sum_le_card_nsmul Wᶜ _ _ fun b _ => H.sum_abs_sub_le (b := b) ne
  rw [nsmul_eq_mul, sum_comm] at this
  rw [← mul_sum]
  linarith [mul_le_mul_of_nonneg_right six (sum_nonneg (s := univ) fun z _ => H.nonneg z a a')]

/-- **Inequality (8.2).** With probability at least `10⁻⁶`, two points differ in their number of out-neighbors in `D`
or in their degree. -/
theorem separation {D : Finset V} (ne : a ≠ a') (many : 5000 ≤ #D) (few : 4 * #D ≤ Fintype.card V)
    (reach : Fintype.card V ≤ 8 * #D * ρ) :
    Fintype.card Z ≤ 10 ^ 6 * #{z | ¬(∑ b ∈ D, X z a b = ∑ b ∈ D, X z a' b ∧ ∑ b, X z a b = ∑ b, X z a' b)} := by
  generalize hgood :
    ({z | ¬(∑ b ∈ D, X z a b = ∑ b ∈ D, X z a' b ∧ ∑ b, X z a b = ∑ b, X z a' b)} : Finset Z) = good
  -- The weights `c` are the indicator of `D`, minus its mean on `W`.
  obtain ⟨W, six, moments⟩ := H.exists_moments ne
  have most : #D ≤ #(W ∩ D) + 6 :=
    (card_le_card fun b hb => by simp [hb, em]).trans ((card_union_le (W ∩ D) Wᶜ).trans (by omega))
  obtain ⟨θ, θ₀, θ₁, balanced, spread⟩ := exists_centering (W := W) (D := D) <| by
    have := card_add_card_compl W
    have := card_le_card (inter_subset_right (s₁ := W) (s₂ := D))
    omega
  obtain ⟨c, hc⟩ : ∃ c : V → ℚ, ∀ b, (if b ∈ D then 1 else 0) - θ = c b := ⟨_, fun _ => rfl⟩
  simp only [hc] at balanced spread
  have bounded (b) : |c b| ≤ 1 := by rw [← hc, abs_le]; split_ifs <;> constructor <;> linarith only [θ₀, θ₁]
  obtain ⟨second, fourth⟩ := moments c balanced bounded
  -- If the two points are not separated, their imbalance over all points is zero.
  have zero (z) (hz : z ∉ good) : imbalance X a a' univ c z = 0 := by
    simp only [← hgood, mem_filter, mem_univ, true_and, not_not] at hz
    simp only [imbalance, ← hc, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_mem, univ_inter,
      ← mul_sum, hz, sub_self, mul_zero]
  have six : (#Wᶜ : ℚ) ≤ 6 := by exact_mod_cast six
  have many : (5000 : ℚ) ≤ #D := by exact_mod_cast many
  have most : (#D : ℚ) ≤ #(W ∩ D) + 6 := by exact_mod_cast most
  have one := H.one_le
  have eight : (8 : ℚ) ≤ Fintype.card V := by linarith only [one, H.sparse]
  have hμ : 0 ≤ ∑ z, X z a a' := sum_nonneg fun _ _ => H.nonneg ..
  have hp : 0 < ρ / (Fintype.card V - 3) := div_pos (by linarith only [one]) (by linarith only [eight])
  have density : ρ / (Fintype.card V - 3) * (Fintype.card V - 3) = ρ :=
    div_mul_cancel₀ _ (ne_of_gt (by linarith only [eight]))
  have error := H.sum_outside_le ne six
  have likely := H.le_edge ne
  clear moments
  generalize ∑ b ∈ W, c b ^ 2 = P, ∑ z, X z a a' = μ, ρ / (Fintype.card V - 3) = p at *
  -- The paper's `v` is `p P`. It is at least a constant, because `D` receives many edges.
  have hP : (#D : ℚ) ≤ 4 * P := by linarith only [many, most, spread]
  have v : 1 ≤ 32 * (p * P) := le_of_mul_le_mul_left (a := ρ) (by
    linarith only [density, hp, mul_le_mul_of_nonneg_left reach hp.le,
      mul_le_mul_of_nonneg_left hP (mul_nonneg hp.le (zero_le_one.trans one))]) (by linarith only [one])
  have often := often_of_moments hμ hp (by linarith only [hP, many]) v second fourth
    (fun z => mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)) error
    fun z hz => H.imbalance_sq_le six bounded (zero z hz)
  have likely : p * Fintype.card Z ≤ 4 * μ := le_of_mul_le_mul_left (a := (Fintype.card V : ℚ) - 3) (by
    rw [← density] at likely
    linarith only [likely, hμ, mul_le_mul_of_nonneg_left eight hμ]) (by linarith only [eight])
  have : p * Fintype.card Z ≤ p * (983040 * #good) := by linarith only [likely, often]
  have : Fintype.card Z ≤ 983040 * #good := by exact_mod_cast le_of_mul_le_mul_left this hp
  omega

end RandomDigraph

end GraphIsomorphism
