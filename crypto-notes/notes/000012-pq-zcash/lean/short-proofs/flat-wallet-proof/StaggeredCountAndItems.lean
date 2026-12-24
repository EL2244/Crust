import StaggeredDefinitions
import PairwiseAbstractBounds

/-! For staggered_bound: the count Λ_x, error formulas, the two abstract options, items. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)

/-- Λ_x on κ+m fitted points through k given points -/
def Lax (q n κ a k σ u m : ℕ) : ℚ :=
  (n.choose (κ + m - k) : ℚ) / (a - u - k).choose (κ + m - k) * (((q : ℚ) ^ (2 * σ + 2 - m) - 1) / (q - 1))
/-- partners of a near pair -/
def nearB (κ t0 : ℕ) (low : ℕ → ℕ → Bool) (Lx : ℕ → ℕ → ℕ → ℚ) (w : ℕ → ℕ → ℚ) (ω k σ u : ℕ) : ℚ :=
  ∑ c ∈ cls t0, Lx k c.1 c.2 *
    if low c.1 c.2 ∧ c.1 ≤ ω ∧ c.1 + c.2 ≤ σ + u ∧ k + ω ≤ κ + σ + c.1 then w c.1 c.2 else 0
/-- the sum P; j = 2ω+1-s, j+g = a+1-x-s-u -/
def sumP (n κ a t0 om : ℕ) (low : ℕ → ℕ → Bool) (xx : ℕ → ℕ → ℕ → ℕ) (La : ℕ → ℕ → ℚ) (Lx : ℕ → ℕ → ℕ → ℚ)
    (w : ℕ → ℕ → ℚ) (p : ℕ → ℚ) (mu : ℚ) : ℚ :=
  ∑ ω ∈ range om, p ω * ∑ c ∈ cls t0, if low c.1 c.2 ∧ c.1 ≤ ω then
    (if 0 < xx ω c.1 c.2 then La c.1 c.2 * w c.1 c.2 * n.choose (2 * ω + 1 - c.1) /
      (a + 1 - xx ω c.1 c.2 - c.1 - c.2).choose (2 * ω + 1 - c.1) / mu else 0) +
    2 / mu ^ 2 * n.choose (xx ω c.1 c.2) * Lx (xx ω c.1 c.2) c.1 c.2 * w c.1 c.2 *
      nearB κ t0 low Lx w ω (xx ω c.1 c.2) c.1 c.2 else 0
/-- n_ρ Q^-2ρ -/
def nI (q n κ a ρ : ℕ) : ℚ := (n.choose (κ + (ρ + 2)) : ℚ) * (1 / ((a - ρ - 2).choose κ : ℚ) / q ^ (ρ + ρ))
def rI (κ a t0 ρ1 : ℕ) : Finset ℕ := (range t0).filter fun ρ => ρ1 ≤ ρ ∧ κ + ρ + 2 ≤ a
def sumI (q n κ a t0 ρ1 : ℕ) (sB : ℕ → ℕ → ℚ) : ℚ :=
  2 * ∑ ρ ∈ rI κ a t0 ρ1, ∑ ρ' ∈ rI κ a t0 ρ1, if ρ ≤ ρ' then nI q n κ a ρ * nI q n κ a ρ' * sB ρ ρ' else 0
/-- ε1' -/
def epsG1 (q n κ a t0 ρ1 p D : ℕ) (mu ε β βH βB wX : ℚ) : ℚ :=
  p / (q : ℚ) ^ D + (2 * tailB n t0 ρ1 q + t0 * wX + (ε +
    ((n.choose (κ + t0) : ℚ) * (1 / ((a - t0).choose κ : ℚ) / q ^ (t0 + t0)) + β + β + βH + βB) / mu))
/-- ε2 -/
def epsG2 (q n t0 D' σ0 : ℕ) (mu wX : ℚ) : ℚ := mu + (2 * mu + (wX + wt n q t0 0 0 / q ^ min (σ0 + 1) D'))

variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K] [Fintype K] (x : ι → F) (v : ι → R → F) (κ a t0 : ℕ)
  {Ω : Type} [Fintype Ω] (ξ : Ω → J → K) (φ : Ω → J → R → K)

open Classical in
/-- high candidates: plain (Xc empty) or high_one_sample -/
def HighSpec (low : ℕ → ℕ → Bool) (εH βH wX : ℚ) : Prop :=
  ∃ bad : Ω → Prop, Pr bad ≤ εH ∧ ∀ ω, ¬ bad ω → ∀ y : J → K, ∃ Xc : PG F R → Prop,
    ∑ π ∈ (Cand x v κ a t0).filter (fun π => ¬ low (nrm κ π) (uu x v a π) ∧
        (∀ j, Fit (ξ ω j) (φ ω j) (y j) π) ∧ ¬ Xc π),
      wt (Fintype.card ι) (Fintype.card F ^ 2) t0 (nrm κ π) (uu x v a π) ≤ βH ∧
    (∀ π, Xc π → wt (Fintype.card ι) (Fintype.card F) t0 (nrm κ π) (uu x v a π) ≤ wX) ∧
    ∀ π π' ν, Xc π → Xc π' → Xc ν → π ≠ π' → ν ∈ satu (Submodule.span F[X] {π, π'})
open Classical in
/-- a-sets with N(E) = 0: full_one or full_counted -/
def FullSpec (ρ1 t' : ℕ) (εB βB : ℚ) : Prop :=
  ∃ bad : Ω → Prop, Pr bad ≤ εB ∧ ∀ ω, ¬ bad ω → ∀ y : J → K, ∃ π1 : PG F R,
    ∑ j ∈ (Ico (a - κ - t') t0 ×ˢ powersetCard a (univ : Finset ι)).filter (fun j => Tr x j.2 ∧ ∃ π, Red π ∧
        (∀ i, Fit (ξ ω i) (φ ω i) (y i) π) ∧ nrm κ π + (j.2 \ Ag x v π).card ≤ j.1 ∧ (π ≠ π1 ∨ j.1 < ρ1)),
      1 / (Fintype.card F : ℚ) ^ (j.1 + (a - κ)) ≤ βB

def ClassX (Lx : ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ σ u, σ + u < t0 → ∀ S : Finset ι, Tr x S → S.card ≤ κ + σ → ∀ P : Finset (PG F R),
    (∀ π ∈ P, Red π ∧ nrm κ π ≤ σ ∧ uu x v a π ≤ u ∧ S ⊆ Ag x v π) → (P.card : ℚ) ≤ Lx S.card σ u

variable {x v κ a t0}
lemma red_eval_ne {π : PG F R} (h : Red π) {s} (hs : s ∈ Ag x v π) : π.1.eval (x s) ≠ 0 := fun e => by
  obtain ⟨-, c, b, h⟩ := h
  have := congrArg (eval (x s)) h
  simp [eval_finsetSum, ← mem_Ag'.1 hs, e] at this
open Classical in
lemma tr_sub (S : Finset ι) : ∃ T ⊆ S, Tr x T ∧ ∀ a, a - (S.image x).card = a - T.card := by
  obtain ⟨T, h1, h2, h3⟩ := exists_subset_injOn_image_eq_of_surjOn (f := x) (S : Set ι)
    (S.image x) (by simpa using Set.surjOn_image _ _)
  refine ⟨T, by exact_mod_cast h1, h2, fun a => ?_⟩
  rw [← card_image_of_injOn h2, h3]

theorem classX_mm (mm : ℕ → ℕ → ℕ)
    (hm : ∀ σ u, σ + u < t0 → σ < mm σ u ∧ mm σ u ≤ 2 * σ + 1 ∧ κ + mm σ u + u ≤ a) :
    ClassX x v κ a t0 fun k σ u => Lax (Fintype.card F) (Fintype.card ι) κ a k σ u (mm σ u) := by
  classical
  intro σ u e S hS hc P h
  obtain ⟨h1, h2, ha⟩ := hm σ u e
  dsimp only
  generalize mm σ u = m at *
  choose T0 t1 t2 t3 using fun π : PG F R => tr_sub (x := x) (Ag x v π)
  let T := fun π => (T0 π).filter fun s => x s ∉ S.image x
  have q1 : (1 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have k := card_nsmul_le_card_nsmul (s := P) (t := powersetCard (κ + m - S.card) (univ : Finset ι))
    (fun π U => U ⊆ T π) (m := (((a - u - S.card).choose (κ + m - S.card) : ℕ) : ℚ))
    (n := ((Fintype.card F : ℚ) ^ (2 * σ + 2 - m) - 1) / (Fintype.card F - 1))
    (fun π hπ => by
      have : bipartiteAbove (fun π U => U ⊆ T π) (powersetCard (κ + m - S.card) univ) π =
          powersetCard (κ + m - S.card) (T π) := by
        ext S; simp [mem_bipartiteAbove, mem_powersetCard, and_comm]
      rw [this, card_powersetCard, Nat.cast_le]
      refine Nat.choose_le_choose _ ?_
      have a1 := (h π hπ).2.2.1
      rw [uu, t3] at a1
      have a2 := card_filter_add_card_filter_not (s := T0 π) fun s => x s ∈ S.image x
      have a3 := (card_le_card_of_injOn (s := (T0 π).filter fun s => x s ∈ S.image x) (t := S.image x) x
        (fun s h => (mem_filter.1 h).2) ((t2 π).mono (filter_subset _ _))).trans card_image_le
      show _ ≤ ((T0 π).filter fun s => x s ∉ S.image x).card
      omega)
    (fun U hU => by
      rw [le_div_iff₀ (by linarith), le_sub_iff_add_le, mul_comm]
      rcases (bipartiteBelow (fun π U => U ⊆ T π) P U).eq_empty_or_nonempty with e | ⟨π, e⟩
      · rw [e]; simpa using one_le_pow₀ q1.le
      have e := ((mem_bipartiteBelow _).1 e).2
      have o : ∀ s ∈ S, ∀ t ∈ U, x s ≠ x t := fun s a t b c => (mem_filter.1 (e b)).2 (c ▸ mem_image_of_mem _ a)
      have := fit_card (v := v) (T := S ∪ U) (κ := κ) (fun s a t b c => by
          rcases mem_union.1 a with a | a <;> rcases mem_union.1 b with b | b
          exacts [hS a b c, absurd c (o _ a _ b), absurd c.symm (o _ b _ a),
            t2 π (mem_filter.1 (e a)).1 (mem_filter.1 (e b)).1 c])
        (by rw [card_union_of_disjoint (disjoint_left.2 fun s a b => o s a s b rfl), (mem_powersetCard.1 hU).2]
            omega)
        h1 h2 (bipartiteBelow (fun π U => U ⊆ T π) P U) fun π' e' =>
          have e2 := (mem_bipartiteBelow _).1 e'
          ⟨(h _ e2.1).1, (h _ e2.1).2.1, union_subset (h _ e2.1).2.2.2
            (e2.2.trans ((filter_subset _ _).trans (t1 _)))⟩
      have c := (Nat.cast_le (α := ℚ)).2 this
      rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_pred Fintype.card_pos, Nat.cast_pow, Nat.cast_one] at c)
  rw [card_powersetCard, card_univ, nsmul_eq_mul, nsmul_eq_mul] at k
  unfold Lax
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))]
  exact k

open Classical in
lemma cand_sumX {Lx} (h : ClassX x v κ a t0 Lx) (h0 : ∀ k σ u, 0 ≤ Lx k σ u) (S : Finset ι) (f : ℕ → ℕ → ℚ)
    (hf : ∀ σ u, 0 ≤ f σ u) (hz : ∀ σ u, κ + σ < S.card → f σ u = 0) :
    ∑ π ∈ Cand x v κ a t0, (if Tr x S ∧ S ⊆ Ag x v π then f (nrm κ π) (uu x v a π) else 0) ≤
      ∑ c ∈ cls t0, Lx S.card c.1 c.2 * f c.1 c.2 := by
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (t := cls t0) (g := fun π => (nrm κ π, uu x v a π)) (fun π h => by
    have := ((mem_Cand x v κ a t0).1 (mem_filter.1 h).1).2
    simp only [cls, mem_filter, mem_product, mem_range]; omega)]
  refine sum_le_sum fun c hc => ?_
  rw [sum_congr rfl (g := fun _ => f c.1 c.2) fun π h => by rw [← (mem_filter.1 h).2], sum_const, nsmul_eq_mul]
  by_cases z : κ + c.1 < S.card
  · simp [hz _ _ z]
  by_cases t : Tr x S
  swap
  · simpa [t] using mul_nonneg (h0 _ _ _) (hf _ _)
  refine mul_le_mul_of_nonneg_right (h _ _ (mem_filter.1 hc).2 S t (by omega) _ fun π h => ?_) (hf _ _)
  obtain ⟨h1, rfl⟩ := mem_filter.1 h
  exact ⟨((mem_Cand x v κ a t0).1 (mem_filter.1 h1).1).1, le_rfl, le_rfl, (mem_filter.1 h1).2.2⟩

lemma satu_three {V : Submodule F (PG F R)} [FiniteDimensional F V] (hV : finrank F V ≤ 2) {b : Fin 2 → PG F R}
    (hb : LinearIndependent F[X] b) (h : ∀ k, b k ∈ satu (Submodule.span F[X] (V : Set _))) {c} (hc : c ∈ V) :
    c ∈ satu (Submodule.span F[X] (Set.range b)) := by
  choose f f0 hf using h
  let e := fun i => (finBasis F V i).1
  have le : Submodule.span F[X] (V : Set (PG F R)) ≤ Submodule.span F[X] (Set.range e) :=
    Submodule.span_le.2 fun u hu => by
      have := congrArg Subtype.val ((finBasis F V).sum_repr ⟨u, hu⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      rw [← this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite F[X] (Submodule.span F[X] (Set.range e)) := Module.Finite.span_of_finite _ (Set.finite_range e)
  have n : ¬ LinearIndependent F[X] (![⟨_, le (hf 0)⟩, ⟨_, le (hf 1)⟩, ⟨c, le (Submodule.subset_span hc)⟩] :
      Fin 3 → Submodule.span F[X] (Set.range e)) := fun li => by
    have := li.fintype_card_le_finrank.trans (finrank_range_le_card e)
    simp at this; omega
  obtain ⟨g, g1, i, g2⟩ := Fintype.not_linearIndependent_iff.1 n
  have g1 : (g 0 * f 0) • b 0 + (g 1 * f 1) • b 1 + g 2 • c = 0 := by
    simpa [Fin.sum_univ_three, smul_smul] using congrArg Subtype.val g1
  refine ⟨g 2, fun z => g2 ?_, ?_⟩
  · have := Fintype.linearIndependent_iff.1 hb ![g 0 * f 0, g 1 * f 1] (by simpa [z] using g1)
    have a0 := this 0; have a1 := this 1
    fin_cases i <;> simp_all
  · rw [eq_neg_of_add_eq_zero_right g1]
    exact neg_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

variable (x v κ a t0)
def Item (N0 : Submodule F[X] (PG F R)) (j : Σ _ : ℕ, Finset ι) : Prop :=
  Tr x j.2 ∧ Clean x v κ j.2 (j.1 + 2) ⊤ N0 ∧ lr x v κ j.2 N0 (j.1 + 1) = 2 ∧ dl x v κ j.2 N0 (j.1 + 2) = 2
def JI (ι : Type) [Fintype ι] (κ a t0 ρ1 : ℕ) := (rI κ a t0 ρ1).sigma fun ρ => powersetCard (κ + (ρ + 2)) (univ : Finset ι)

open Classical in
theorem items (ρ1 : ℕ) {sB : ℕ → ℕ → ℚ} (s0 : ∀ ρ ρ', 0 ≤ sB ρ ρ') {β : ℚ} (hβ : 0 < β)
    (hB : ∀ ρ ρ' (T T' : Finset ι), ρ < t0 → ρ' < t0 → Tr x T → Tr x T' → T.card = κ + (ρ + 2) →
      T'.card = κ + (ρ' + 2) → Pr (fun ω => EvB x v κ T (ρ + 1) T' (ρ' + 1) ρ ρ' (ξ ω) (φ ω)) ≤ sB ρ ρ') :
    ∃ bad : Ω → Prop, Pr bad ≤ sumI (Fintype.card F) (Fintype.card ι) κ a t0 ρ1 sB / β ^ 2 ∧
      ∀ ω, ¬ bad ω → ∀ y, ∀ N0 ≤ KK ⊤ (ξ ω) (φ ω) y, ∃ c : PG F R, c.1 ≠ 0 ∧
        ∑ j ∈ (JI ι κ a t0 ρ1).filter (fun j => Item x v κ N0 j ∧
          c ∉ satu (Submodule.span F[X] (Lv x v κ j.2 N0 (j.1 + 2) : Set _))),
        1 / ((a - j.1 - 2).choose κ : ℚ) / (Fintype.card F : ℚ) ^ (j.1 + j.1) ≤ β := by
  set JB := JI ι κ a t0 ρ1
  have mB : ∀ j ∈ JB, (j.1 < t0 ∧ ρ1 ≤ j.1 ∧ κ + j.1 + 2 ≤ a) ∧ j.2.card = κ + (j.1 + 2) := fun j h => by
    simpa [JB, JI, rI] using h
  let wB : (Σ _ : ℕ, Finset ι) → ℚ := fun j => 1 / ((a - j.1 - 2).choose κ : ℚ) / (Fintype.card F : ℚ) ^ (j.1 + j.1)
  have wB0 : ∀ j, 0 ≤ wB j := fun j => by positivity
  let EB : (Σ _ : ℕ, Finset ι) × (Σ _ : ℕ, Finset ι) → Ω → Prop := fun j ω =>
    (j.1.1 ≤ j.2.1 ∧ Tr x j.1.2 ∧ Tr x j.2.2) ∧ EvB x v κ j.1.2 (j.1.1 + 1) j.2.2 (j.2.1 + 1) j.1.1 j.2.1 (ξ ω) (φ ω)
  refine ⟨fun ω => β ^ 2 / 2 ≤ ∑ j ∈ JB ×ˢ JB, if EB j ω then wB j.1 * wB j.2 else 0, ?_, fun ω b y N0 nk => ?_⟩
  · refine (markov (JB ×ˢ JB) (fun j => wB j.1 * wB j.2) (fun _ _ => mul_nonneg (wB0 _) (wB0 _)) EB
      (c := β ^ 2 / 2) (by positivity) _ fun ω h => by convert h).trans ?_
    rw [div_div_eq_mul_div, mul_comm, sumI]
    gcongr
    refine (sum_le_sum (g := fun j => if j.1.1 ≤ j.2.1 then wB j.1 * wB j.2 * sB j.1.1 j.2.1 else 0)
      fun j hj => ?_).trans (le_of_eq ?_)
    · obtain ⟨hi, hj⟩ := mem_product.1 hj
      by_cases ht : j.1.1 ≤ j.2.1 ∧ Tr x j.1.2 ∧ Tr x j.2.2
      · rw [ite_eq_left ht.1]
        exact mul_le_mul_of_nonneg_left ((Pr_mono fun _ e => e.2).trans (hB _ _ _ _ (mB _ hi).1.1 (mB _ hj).1.1
          ht.2.1 ht.2.2 (mB _ hi).2 (mB _ hj).2)) (mul_nonneg (wB0 _) (wB0 _))
      · rw [Pr_false fun _ e => ht e.1, mul_zero]
        split_ifs; exacts [mul_nonneg (mul_nonneg (wB0 _) (wB0 _)) (s0 _ _), le_rfl]
    · simp only [sum_product, JB, JI, sum_sigma, wB, sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_sum,
        nI]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring
  let Out : (Σ _ : ℕ, Finset ι) → (Σ _ : ℕ, Finset ι) → Prop := fun i j => ∃ c ∈ Lv x v κ j.2 N0 (j.1 + 2),
    c ∉ satu (Submodule.span F[X] (Lv x v κ i.2 N0 (i.1 + 2) : Set _))
  have sym : ∀ i j, Item x v κ N0 i → Item x v κ N0 j → Out i j → Out j i := fun i j p r ⟨c, c1, c2⟩ => by
    by_contra n
    simp only [Out, not_exists, not_and, not_not] at n
    obtain ⟨e, e1, e2⟩ := rk_of_lr p.2.2.1.ge
    obtain ⟨f, f0, hf⟩ := satu_three r.2.2.2.le e2 (fun k => n _ (e1 k)) c1
    exact c2 ⟨f, f0, Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact e1 k) hf⟩
  have eb : ∀ i j, Item x v κ N0 i → Item x v κ N0 j → Out i j → i.1 ≤ j.1 → EB (i, j) ω :=
    fun i j p r ⟨c, c1, c2⟩ l => ⟨⟨l, p.1, r.1⟩, y, N0, nk, p.2.1, r.2.1, p.2.2.1,
      (show i.1 + 2 ≤ 2 + i.1 by omega).trans (add_le_add p.2.2.2.ge le_rfl),
      (show j.1 + 2 ≤ 2 + j.1 by omega).trans (add_le_add r.2.2.2.ge le_rfl), c,
      Lv_mono (show j.1 + 2 ≤ min (j.1 + 1) ((j.1 + 1 + 1 + j.1) / 2) + 1 by omega) le_rfl c1,
      fun f f0 hf => c2 ⟨f, f0, hf⟩⟩
  have sb : ∑ i ∈ JB.filter (Item x v κ N0), ∑ j ∈ JB.filter (Item x v κ N0),
      (if EB (i, j) ω then wB i * wB j else 0) ≤ β ^ 2 / 2 := by
    rw [← sum_product']
    exact (sum_le_sum_of_subset_of_nonneg (product_subset_product (filter_subset _ _) (filter_subset _ _))
      fun j _ _ => by split_ifs; exacts [mul_nonneg (wB0 _) (wB0 _), le_rfl]).trans (not_le.1 b).le
  rcases avg (JB.filter (Item x v κ N0)) wB wB0 Out hβ (by
    refine le_trans ?_ ((add_le_add sb (sum_comm.le.trans sb)).trans (le_of_eq (by ring)))
    simp only [← sum_add_distrib]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have p := (mem_filter.1 hi).2; have r := (mem_filter.1 hj).2
    have z := mul_nonneg (wB0 i) (wB0 j)
    rw [mul_comm (wB j)]
    by_cases o : Out i j
    · rw [ite_eq_left o]
      rcases le_total i.1 j.1 with l | l
      · rw [ite_eq_left (eb i j p r o l)]; split_ifs <;> linarith
      · rw [ite_eq_left (eb j i r p (sym i j p r o) l)]; split_ifs <;> linarith
    · rw [ite_eq_right o]; split_ifs <;> linarith) with h | ⟨j, hj, h⟩
  · exact ⟨(1, 0), one_ne_zero, (sum_le_sum_of_subset_of_nonneg (fun j e => mem_filter.2
      ⟨(mem_filter.1 e).1, (mem_filter.1 e).2.1⟩) fun _ _ _ => wB0 _).trans h⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hj
    obtain ⟨e, e1, e2⟩ := rk_of_lr h2.2.2.1.ge
    rw [← sum_filter] at h
    exact ⟨e 0, fun z => e2.ne_zero 0 (Vs_det h2.1 (mB j h1).2.ge (e1 0).1 z),
      (sum_le_sum_of_subset_of_nonneg (fun i k => mem_filter.2 ⟨mem_filter.2
        ⟨(mem_filter.1 k).1, (mem_filter.1 k).2.1⟩, _, e1 0, (mem_filter.1 k).2.2⟩) fun _ _ _ => wB0 _).trans h⟩
end SampledLists
#print axioms SampledLists.classX_mm
#print axioms SampledLists.items
