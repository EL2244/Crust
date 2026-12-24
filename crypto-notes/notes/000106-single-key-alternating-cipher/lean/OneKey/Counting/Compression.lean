import OneKey.Counting.Quota
import OneKey.Counting.Sample

/-!
# Answers cannot be compressed

A family of chains that is fit for sampling gives a short sample that predicts many answers. The prediction property says
that no sample does that, so the family is small.
-/

namespace OneKey.Counting
open Finset

variable {K C α : Type} [DecidableEq K] [Fintype C] [DecidableEq α] {c : ChainSystem K C α}
  {A B I I' : Finset ℕ} {n h x z : ℕ} {E : Finset α} {V S : ℕ → Finset α} {p : ℕ → ℝ}

/-- The prediction property, as a bound on the number of chains that predict. -/
theorem card_le_of_predicts (un : c.Unpredicted n h E A B) (sub : ∀ i, S i ⊆ c.known i) (whole : S h = c.known h)
    {G : Finset C} {θL θR θ size : ℝ} (hL : 1 ≤ θL ∧ θL ≤ 2 ^ n) (hR : 1 ≤ θR ∧ θR ≤ 2 ^ n) (hθ : 1 ≤ θ ∧ θ ≤ 2 ^ n)
    (hsize : 0 ≤ size) (into : ∀ f ∈ G, c.entry h f ∈ E) (hG : ∀ f ∈ G, Predicts c h A B S G θL θR θ size f) :
    #G ≤ 2 * θL * θR + 3 * n * (size + 2) * θ := by
  have range {x : ℝ} (hx : 1 ≤ x ∧ x ≤ 2 ^ n) : ⌊x⌋₊ ∈ Icc 1 (2 ^ n) :=
    mem_Icc.2 ⟨Nat.le_floor (by simpa using hx.1), Nat.floor_le_of_le (by simpa using hx.2)⟩
  have L0 := zero_le_one.trans hL.1
  have R0 := zero_le_one.trans hR.1
  have θ0 := zero_le_one.trans hθ.1
  obtain rfl | ⟨f₀, h₀⟩ := G.eq_empty_or_nonempty
  · rw [card_empty, Nat.cast_zero]
    positivity
  have bound : #G ≤ 2 * ⌊θL⌋₊ * ⌊θR⌋₊ + 3 * n * (∑ i ∈ A ∪ B, #(S i) + 2) * ⌊θ⌋₊ := by
    refine (card_eq_sum_card_fiberwise (f := c.entry h) (t := E) into).trans_le
      ((sum_le_sum fun e _ => le_min ?_ (card_le_card fun f hf => ?_)).trans
        (un S sub whole _ (range hL) _ (range hR) _ (range hθ)))
    · obtain empty | ⟨f, hf⟩ := ({f ∈ G | c.entry h f = e}).eq_empty_or_nonempty
      · simp [empty]
      · obtain ⟨mem, rfl⟩ := mem_filter.1 hf
        exact Nat.le_floor (hG f mem).degree
    · obtain ⟨mem, eq⟩ := mem_filter.1 hf
      exact mem_filter.2 ⟨mem_univ _, eq, (hG f mem).survives, Nat.le_floor (hG f mem).left, Nat.le_floor (hG f mem).right⟩
  calc (#G : ℝ) ≤ 2 * ⌊θL⌋₊ * ⌊θR⌋₊ + 3 * n * ((∑ i ∈ A ∪ B, #(S i) : ℕ) + 2) * ⌊θ⌋₊ := by exact_mod_cast bound
    _ ≤ _ := by
      gcongr 2 * ?_ * ?_ + 3 * n * (?_ + 2) * ?_
      exacts [Nat.floor_le L0, Nat.floor_le R0, (hG f₀ h₀).short, Nat.floor_le θ0]

/-- A key expects to keep no more partial chains than the sample expects to keep entries at one position. -/
theorem count_mul_prod_le (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hx : x ∈ I') (sub : I' ⊆ I) {k : K} {β τ : ℝ}
    (hβ : c.count I V k ≤ β) (hτ : #(V x) * p x ≤ τ) : c.count I V k * ∏ i ∈ I', p i ≤ min τ (β * ∏ i ∈ I', p i) := by
  have nonneg : 0 ≤ ∏ i ∈ I', p i := prod_nonneg fun i _ => (hp i).1
  refine le_min (le_trans (mul_le_mul (Nat.cast_le.2 (count_le_card (sub hx) V k)) ?_ nonneg (Nat.cast_nonneg _)) hτ)
    (mul_le_mul_of_nonneg_right hβ nonneg)
  rw [← mul_prod_erase I' p hx]
  exact mul_le_of_le_one_right (hp x).1 (prod_le_one₀ (fun i _ => (hp i).1) fun i _ => (hp i).2)

/-- The positions other than `h` fall into the sides `A` and `B`, whose ends are `x` and `z`. -/
structure Sides (h : ℕ) (A B : Finset ℕ) (x z : ℕ) : Prop where
  notMem : h ∉ A ∪ B
  disjoint : Disjoint A B
  left : x ∈ A
  right : z ∈ B

/-- **Compression.** Sample about `τ` entries at each position, so that a chain survives with probability `P`. The survivors
of a fit family are accounted for by luck (the term with `βL βR`) and by the length of the sample (the terms with `τ`). -/
theorem survivors_le (un : c.Unpredicted n h E A B) (sides : Sides h A B x z) (sub : ∀ i, V i ⊆ c.known i)
    (whole : V h = c.known h) {F : Finset C} {βL βR d a r τ P : ℝ} (into : ∀ f ∈ F, c.entry h f ∈ E)
    (fit : ∀ f ∈ F, Fit c h A B V F βL βR (2 * d) a f) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hP : ∏ i ∈ A ∪ B, p i = P)
    (rate : ∀ i ∈ A ∪ B, #(V i) * p i ≤ τ) (few : #(A ∪ B) ≤ r) (hr : 1 ≤ r) (hL : 0 ≤ βL) (hR : 0 ≤ βR) (ha : 1 ≤ a)
    (hτ : 1 ≤ τ ∧ 16 * τ ≤ 2 ^ n) (hd : 0 ≤ d ∧ 17 * d ≤ 2 ^ n) (dense : 8 * a ≤ d * P) :
    #F * P / 2 ≤ 128 * (3 * τ + βL * βR * P) + 918 * (r * n) * τ * (d * P) := by
  have nonneg (I : Finset ℕ) : 0 ≤ ∏ i ∈ I, p i := prod_nonneg fun i _ => (hp i).1
  have τ0 : 0 ≤ τ := by linarith
  have dP : d * P ≤ d := mul_le_of_le_one_right hd.1 (hP ▸ prod_le_one₀ (fun i _ => (hp i).1) fun i _ => (hp i).2)
  set uL := min τ (βL * ∏ i ∈ A, p i)
  set uR := min τ (βR * ∏ i ∈ B, p i)
  have uL0 : 0 ≤ uL := le_min τ0 (mul_nonneg hL (nonneg A))
  have uR0 : 0 ≤ uR := le_min τ0 (mul_nonneg hR (nonneg B))
  have uLτ : uL ≤ τ := min_le_left _ _
  have uRτ : uR ≤ τ := min_le_left _ _
  have luck : uL * uR ≤ βL * βR * P :=
    (mul_le_mul (min_le_right _ _) (min_le_right _ _) uR0 (mul_nonneg hL (nonneg A))).trans_eq
      (by rw [← hP, prod_union sides.disjoint]; ring)
  obtain ⟨ω, G, hGF, many, predicts⟩ := exists_sample fit hp (by linarith) (by linarith) uL0 uR0 (by linarith) τ0 few rate
    (fun f hf => count_mul_prod_le hp sides.left (subset_insert h A) (fit f hf).left (rate x (mem_union_left _ sides.left)))
    fun f hf => count_mul_prod_le hp sides.right subset_rfl (fit f hf).right (rate z (mem_union_right _ sides.right))
  rw [hP] at many predicts
  have bound := card_le_of_predicts un (S := thinned (A ∪ B) V ω) (fun i => (filter_subset _ _).trans (sub i))
    ((filter_true_of_mem fun _ _ mem => (sides.notMem mem).elim).trans whole)
    (by constructor <;> linarith) (by constructor <;> linarith) (by constructor <;> linarith) (by positivity)
    (fun f hf => into f (hGF hf)) predicts
  have length : 3 * n * (8 * (r + r * τ) + 2) * (8 * (a + 2 * d * P)) ≤ 3 * n * (18 * (r * τ)) * (17 * (d * P)) := by
    have : r ≤ r * τ := le_mul_of_one_le_right (by linarith) hτ.1
    gcongr 3 * n * ?_ * ?_ <;> linarith
  linarith

end OneKey.Counting
