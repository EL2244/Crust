import LayoutProtocol.ParityChecks
/-! The base and high-cost steps, and the counting of the naming step, for any word w with values in a finite space. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
open DualParityCount (dual I Z P Tr)
variable {B A : Type} [Field B] [Fintype B] [AddCommGroup A] [Module B A] [Finite A]
  {d : ℕ} {w : B → A} {off : B → B} {S T : Finset B}

lemma tr (S : Finset B) : Tr id S := Set.injOn_id _

theorem deletion (Good : Finset B → Prop) {l : ℕ} (hS : Good S)
    (up : ∀ T T', T ⊆ T' → T' ⊆ S → Good T → Good T')
    (ex : ∀ E ⊆ S, Good E → ∀ S₀ ⊆ E, #S₀ = d → ∃ T ⊆ E, S₀ ⊆ T ∧ #T ≤ d + l ∧ Good T) (h : d + l ≤ #S) :
    (#S - l).choose d ≤ #{T ∈ powersetCard (d + l) S | Good T} := by
  have := DualParityCount.up_aux Good d l S up (fun E hE g _ C hC hc => ex E hE g C hC hc) _ ∅ S rfl Subset.rfl
    (empty_subset _) (by simp) h hS
  simp only [card_empty, Nat.sub_zero, empty_subset, true_and] at this
  convert this

lemma orth {l : B → B} (hl : l ∈ dual id d S) {z : B[X]} (hz : z.degree < d) : ∑ s, l s * z.eval s = 0 := by
  simp only [eval_eq_sum, Polynomial.sum, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun n hn => ?_
  have h := hl.2 n (by
    by_contra h'
    exact mem_support_iff.1 hn (coeff_eq_zero_of_degree_lt (hz.trans_le (by exact_mod_cast by omega))))
  simp only [id] at h
  simp only [mul_left_comm _ (z.coeff n), ← mul_sum, h, mul_zero]

noncomputable def rk (d : ℕ) (w : B → A) (S : Finset B) : ℕ := finrank B (I id d w S)
def Pass (d : ℕ) (w : B → A) (off : B → B) (π : A →ₗ[B] B) (S : Finset B) : Prop :=
  ∃ z : B[X], z.degree < d ∧ ∀ x ∈ S, z.eval x = off x + π (w x)
local notation "L" => Fintype.linearCombination B

lemma Pass.mono {π : A →ₗ[B] B} (h : Pass d w off π S) (hT : T ⊆ S) : Pass d w off π T :=
  let ⟨z, h1, h2⟩ := h; ⟨z, h1, fun x hx => h2 x (hT hx)⟩

lemma rk_mono (h : T ⊆ S) : rk d w T ≤ rk d w S :=
  have : Module.Finite B A := Module.Finite.of_finite
  Submodule.finrank_mono (DualParityCount.I_mono h)

lemma Pr_pass {ν : ℕ} (h : ν ≤ rk d w S) :
    Pr (fun π : A →ₗ[B] B => Pass d w off π S) ≤ 1 / (Fintype.card B : ℝ) ^ ν := by
  have hQ := Q_gt (B := B)
  by_cases h0 : ∃ π, Pass d w off π S
  swap
  · rw [Pr_false fun π hπ => h0 ⟨π, hπ⟩]; positivity
  obtain ⟨π₁, z₁, a1, a2⟩ := h0
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hQ.le h))
  rw [rk, ← Pr_kills, ← Pr_equiv (Equiv.subRight π₁) fun γ : A →ₗ[B] B => ∀ a ∈ I id d w S, γ a = 0]
  refine Pr_mono ?_
  rintro π ⟨z, b1, b2⟩ _ ⟨l, hl, rfl⟩
  rw [← orth hl (deg_sub_lt b1 a1), Fintype.linearCombination_apply, map_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S
  · simp [a2 x hx, b2 x hx]
  · simp [hl.1 x hx]

lemma base {S₀ : Finset B} (h : S₀ ⊆ S) (hd : #S₀ = d) {ν : ℕ} (hν : ν ≤ rk d w S) :
    ∃ T ⊆ S, S₀ ⊆ T ∧ #T = d + ν ∧ rk d w T = ν := by
  have : Module.Finite B A := Module.Finite.of_finite
  obtain ⟨T, h1, h2, h3, h4⟩ := DualParityCount.greedy (tr S) h hd ν hν
  exact ⟨T, h1, h2, h3, le_antisymm (DualParityCount.I_rank (tr T) h3.le) h4⟩

lemma rk_add (hd : d ≤ #S) :
    rk d w S + finrank B (dual id d S ⊓ LinearMap.ker (L w) : Submodule B (B → B)) = #S - d := by
  rw [rk, I, DualParityCount.rank_null]
  exact le_antisymm (DualParityCount.dual_rank (tr S) (by omega)) (DualParityCount.dual_ge (by omega))

/-- Markov over a family of sets of rank at least ν -/
lemma Pr_many (Ts : Finset (Finset B)) {ν c : ℕ} (hc : 0 < c) (h : ∀ T ∈ Ts, ν ≤ rk d w T)
    {Bad : (A →ₗ[B] B) → Prop} (hb : ∀ π, Bad π → c ≤ #{T ∈ Ts | Pass d w off π T}) :
    Pr Bad ≤ #Ts / (Fintype.card B : ℝ) ^ ν / c := by
  refine (Pr_count Ts (fun T π => Pass d w off π T) hc hb).trans ?_
  gcongr
  refine (sum_le_card_nsmul _ _ _ fun T hT => Pr_pass (h T hT)).trans ?_
  rw [nsmul_eq_mul, mul_one_div]

lemma high (Dom : Finset B) {As ρ : ℕ} (h : d + ρ ≤ As) :
    Pr (fun π : A →ₗ[B] B => ∃ S ⊆ Dom, #S = As ∧ ρ ≤ rk d w S ∧ Pass d w off π S) ≤
      bb #Dom d As ρ / (Fintype.card B : ℝ) ^ ρ := by
  have hQ := Q_gt (B := B)
  refine (Pr_many (off := off) {T ∈ powersetCard (d + ρ) Dom | ρ ≤ rk d w T}
    (Nat.choose_pos (by omega : d ≤ As - ρ)) (fun T hT => (mem_filter.1 hT).2) ?_).trans ?_
  · rintro π ⟨S, h1, rfl, h3, h4⟩
    refine (deletion (fun T => ρ ≤ rk d w T) h3 (fun T T' a _ b => b.trans (rk_mono a))
      (fun E _ g S₀ a b => ?_) h).trans (card_le_card fun T hT => ?_)
    · obtain ⟨T, t1, t2, t3, t4⟩ := base a b g
      exact ⟨T, t1, t2, t3.le, t4.ge⟩
    · simp only [mem_filter, mem_powersetCard] at hT ⊢
      exact ⟨⟨⟨hT.1.1.trans h1, hT.1.2⟩, hT.2⟩, h4.mono hT.1.1⟩
  · rw [bb, div_right_comm]
    gcongr
    exact (card_filter_le _ _).trans (card_powersetCard _ _).le

/-- T has a kernel vector off the space On -/
def OffK (d : ℕ) (w : B → A) (On : Submodule B (B → B)) (T : Finset B) : Prop :=
  ∃ l ∈ dual id d T, L w l = 0 ∧ l ∉ On

lemma off_small {On : Submodule B (B → B)} {E S₀ : Finset B} (h : OffK d w On E) (a : S₀ ⊆ E) (b : #S₀ = d) :
    ∃ T ⊆ E, S₀ ⊆ T ∧ #T ≤ d + (rk d w E + 1) ∧ rk d w E ≤ rk d w T ∧ OffK d w On T := by
  have : Module.Finite B A := Module.Finite.of_finite
  obtain ⟨T, t1, t2, t3, t4⟩ := base (w := w) a b le_rfl
  have e : I id d w T = I id d w E := Submodule.eq_of_le_of_finrank_le (DualParityCount.I_mono t1) t4.ge
  have ex : ∀ y ∈ E \ T, ∃ μ, (μ ∈ dual id d (insert y T) ∧ μ y = 1) ∧ L w μ = 0 := fun y hy => by
    obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
    obtain ⟨μ, m1, m2⟩ := DualParityCount.ex_dual (κ := d) (tr T) (by omega) hy2
    have : L w μ ∈ I id d w T := e ▸ DualParityCount.I_mono (insert_subset hy1 t1) ⟨μ, m1, rfl⟩
    obtain ⟨l, l1, l2⟩ := this
    exact ⟨μ - l, ⟨sub_mem m1 (DualParityCount.dual_mono (subset_insert _ _) l1), by simp [m2, l1.1 y hy2]⟩,
      by rw [map_sub, l2, sub_self]⟩
  choose! μ m1 m2 using ex
  obtain ⟨l, l1, l2, l3⟩ := h
  by_contra hno
  refine l3 ?_
  have z := DualParityCount.ker_zero (W := w) (tr T) t3.le t4.ge (DualParityCount.decomp μ m1 l1) (by
    rw [map_sub, l2, map_sum, sum_eq_zero fun y hy => by rw [map_smul, m2 y hy, smul_zero], sub_zero])
  rw [sub_eq_zero.1 z]
  refine Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (by_contra fun hn => hno ?_)
  exact ⟨insert y T, insert_subset (mem_sdiff.1 hy).1 t1, t2.trans (subset_insert _ _),
    (card_insert_le _ _).trans (by omega), t4.ge.trans (rk_mono (subset_insert _ _)), μ y, (m1 y hy).1,
    m2 y hy, hn⟩

lemma low (Dom : Finset B) (On : Submodule B (B → B)) {As mm : ℕ} (h : d + mm < As) :
    Pr (fun π : A →ₗ[B] B => ∃ S ⊆ Dom, #S = As ∧ rk d w S ≤ mm ∧ Pass d w off π S ∧ OffK d w On S) ≤
      ∑ ν ∈ range (mm + 1), #{T ∈ powersetCard (d + (ν + 1)) Dom | OffK d w On T} /
        (Fintype.card B : ℝ) ^ ν / (As - (ν + 1)).choose d := by
  have hQ := Q_gt (B := B)
  refine union_le _ (fun ν π => ∃ S ⊆ Dom, #S = As ∧ rk d w S = ν ∧ Pass d w off π S ∧ OffK d w On S)
    (fun ν hν => ?_) fun π ⟨S, a, b, c, e⟩ => ⟨_, mem_range.2 (by omega), S, a, b, rfl, e⟩
  have hν := mem_range.1 hν
  refine (Pr_many (off := off) {T ∈ powersetCard (d + (ν + 1)) Dom | ν ≤ rk d w T ∧ OffK d w On T}
    (Nat.choose_pos (by omega : d ≤ As - (ν + 1))) (fun T hT => (mem_filter.1 hT).2.1) ?_).trans ?_
  · rintro π ⟨S, h1, rfl, h3, h4, h5⟩
    refine (deletion (fun T => ν ≤ rk d w T ∧ OffK d w On T) ⟨h3.ge, h5⟩
      (fun T T' a _ ⟨b, l, l1, l2⟩ => ⟨b.trans (rk_mono a), l, DualParityCount.dual_mono a l1, l2⟩)
      (fun E hE g S₀ a b => ?_) (by omega)).trans (card_le_card fun T hT => ?_)
    · obtain ⟨T, t1, t2, t3, t4, t5⟩ := off_small g.2 a b
      have := rk_mono (d := d) (w := w) hE
      exact ⟨T, t1, t2, by omega, g.1.trans t4, t5⟩
    · simp only [mem_filter, mem_powersetCard] at hT ⊢
      exact ⟨⟨⟨hT.1.1.trans h1, hT.1.2⟩, hT.2⟩, h4.mono hT.1.1⟩
  · gcongr
    exact fun h => h.2
end ClaimLayer.LayerProofs
