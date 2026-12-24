import StaggeredCheckerHighTypes
import StaggeredMainStep
import StaggeredOptionInstances
import PairwiseSeedsHilbert

/-! Row certificates for staggered_bound: one sample of degree t, high candidates by high_one_sample, full sets by full_one or full_counted. -/
open Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr)

theorem PinST.mono' {F ι R J K Ω : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
    [Field K] [Algebra F K] [Finite K] [Fintype Ω] {ξ : Ω → J → K} {φ : Ω → J → R → K} {x : ι → F} {v : ι → R → F}
    {κ a D' σ0 t' : ℕ} {a1 a2 a3 b1 b2 b3 : ℚ} (h : PinST ξ φ x v κ a D' σ0 t' a1 a2 a3) (h1 : a1 ≤ b1)
    (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) : PinST ξ φ x v κ a D' σ0 t' b1 b2 b3 := by
  obtain ⟨b, p, h⟩ := h
  refine ⟨b, p.trans h1, fun ω e y => ?_⟩
  obtain ⟨b', p', h⟩ := h ω e y
  refine ⟨b', p'.trans h2, fun g e z => (h g e z).imp fun π k => ⟨k.1, k.2.1, ?_⟩⟩
  intro B _ _ _ θ ψ y c d
  exact (k.2.2 B θ ψ y c d).trans h3

/-- full_counted below ρB, full_one above -/
theorem FullSpec.cut {F ι R J K Ω : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
    [Field K] [Algebra F K] [Fintype K] [Fintype Ω] {ξ : Ω → J → K} {φ : Ω → J → R → K} {x : ι → F} {v : ι → R → F}
    {κ a ρB ρ1 t' : ℕ} (t0 : ℕ) {e b : ℚ} (h : FullSpec x v κ a ρB ξ φ ρ1 t' e b) : FullSpec x v κ a t0 ξ φ ρ1 t' e
      (b + (Fintype.card ι).choose a * ∑ ρ ∈ Ico ρB t0, 1 / (Fintype.card F : ℚ) ^ (ρ + (a - κ))) := by
  classical
  obtain ⟨bad, p, h⟩ := h
  refine ⟨bad, p, fun ω n y => (h ω n y).imp fun π k => ?_⟩
  rw [← sum_filter_add_sum_filter_not _ (·.1 < ρB)]
  refine add_le_add (le_trans (sum_le_sum_of_subset_of_nonneg (fun j c => ?_) fun _ _ _ => by positivity) k)
    ((sum_le_sum_of_subset_of_nonneg (t := Ico ρB t0 ×ˢ powersetCard a univ) (fun j c => ?_)
      fun _ _ _ => by positivity).trans (le_of_eq (by rw [sum_product, mul_sum]; simp))) <;>
    simp only [mem_filter, mem_product, mem_Ico] at c ⊢
  · exact ⟨⟨⟨c.1.1.1.1, c.2⟩, c.1.1.2⟩, c.1.2⟩
  · exact ⟨⟨not_lt.1 c.2, c.1.1.1.2⟩, c.1.1.2⟩

/-- ξ uniform in a set of ≥ |K|/2 elements of degree t, φ two-wise with c0 = 1/|K| (uniform φ is) -/
def CertST (n k a L t D' s0 t' : ℕ) (e0 e1 e2 : ℚ) : Prop :=
  ∀ (F ι R K C : Type) [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
    [Field K] [Algebra F K] [Fintype K] [Fintype C] (φ : C → R → K) (A : Finset K),
    Fintype.card F = 2 ^ L → finrank F K = t → Fintype.card ι = n → TwoWise φ (1 / Fintype.card K) →
    (∀ ξ ∈ A, t ≤ (minpoly F ξ).natDegree) → 2 ^ (L * t - 1) ≤ A.card → ∀ (x : ι → F) (v : ι → R → F),
    PinST (fun (ω : Unit → A × C) j => (ω j).1.1) (fun ω j => φ (ω j).2) x v (k - 1) a D' s0 t' e0 e1 e2

namespace SRow
variable (r : SRow) (t D' s0 t' ρ1 h1 h2 h3 k0 k1 kt ka kz a0 ρB A A2 : ℕ) (mu ε β e0 e1 e2 : ℚ)
def E (δ : ℕ) : ℚ := 2 * (δ + 1) / (r.q : ℚ) ^ t
def sF (i j : ℕ) (c : ℕ → ℚ) : ℚ := 2 ^ ka * ∑ ρ ∈ Ico i j, c ρ / (r.q : ℚ) ^ (ρ + (r.a - r.κ))
def fin : Prop :=
  let c0 : ℚ := 1 / r.q ^ t
  (2 ≤ t ∧ 2 ≤ D' ∧ r.n ≤ 64 * r.q ∧ 0 < r.G ∧ A < 2 ^ 200 ∧ r.ωs + 1 = t ∧ 2 * (r.κ + 2 * a0) ≤ r.q ∧
    r.LU < 2 ^ (32 * a0) ∧ (ρ1 ≤ r.a - r.κ - t' ∧ ρB ≤ r.t0 ∧ 0 < mu ∧ 0 < ε ∧ 0 < β) ∧ r.ln * r.a ≤ tb r.FT r.a + 4096 * ka ∧
    r.r2 (r.κ + r.t0) (r.a - r.t0) r.κ ≤ 4096 * kz ∧ 2 * r.t0 ≤ 2 ^ (r.L * t - 1)) ∧
  (r.t0 : ℚ) ^ 2 * (1 / 2 ^ h2) ≤ β / 2 ∧
  ρ1 * (2 ^ k0 * (r.n ^ 2 * r.E t ρ1)) / β + (2 * (r.t0 * (r.t0 * (2 ^ k1 *
      ((r.t0 + 1) / (1 / 2) ^ 3 * c0 * r.E t (r.κ + 2 * r.t0))))) / β ^ 2 +
    (2 * (c0 * r.E t (2 * r.κ + 3 * r.t0)) * (A2 * 2 ^ h1) ^ 3 / β ^ 3 +
    (r.E t (r.κ + 2 * r.t0) * r.sF ka (r.a - r.κ - t') ρB (cntB r.q (r.a - r.κ)) ^ 2 / β ^ 2 +
    3 * c0 * (A * 2 ^ r.tf / mu + 2 / mu ^ 2 * ((r.κ + 2 * a0 : ℕ) * (sumN (tb r.LU) r.t0 : ℚ) * 4 * 2 ^ r.tn)) / ε))) ≤ e0 ∧
  c0 + (2 * (r.t0 ^ 2 / 2 ^ kt) + r.t0 * (1 / 2 ^ h3) + (ε + (2 ^ kz / r.q ^ (r.t0 + r.t0) + β + β + β +
    (β + r.sF ka ρB r.t0 fun _ => 1)) / mu)) ≤ e1 ∧
  mu + (2 * mu + (1 / 2 ^ h3 + r.ee 1 / r.q ^ min (s0 + 1) D')) ≤ e2
instance : Decidable (r.fin t D' s0 t' ρ1 h1 h2 h3 k0 k1 kt ka kz a0 ρB A A2 mu ε β e0 e1 e2) := by
  unfold fin; infer_instance

variable {r t D' s0 t' ρ1 h1 h2 h3 k0 k1 kt ka kz a0 ρB A A2 mu ε β e0 e1 e2}
theorem cert (h : r.tabs = true) (hp : r.pmOK = true) (ho : r.one ρ1 k0 k1 kt = true)
    (hh : ∀ σ < r.t0, r.hi t h2 h3 σ = true) (hA2 : ∑ σ ∈ range r.t0, r.hs h1 σ ≤ A2)
    (hA : ∑ σ ∈ range r.t0, r.rowP σ ≤ A)
    (hf : r.fin t D' s0 t' ρ1 h1 h2 h3 k0 k1 kt ka kz a0 ρB A A2 mu ε β e0 e1 e2) :
    CertST r.n (r.κ + 1) r.a r.L t D' s0 t' e0 e1 e2 := by
  intro F ι R K C _ _ _ _ _ _ _ _ _ φ S hF hK hι W hS hN x v
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, ⟨c9, cb, m0, m1, m2⟩, c10, c11, c12⟩, f0, f1, f2, f3⟩ := hf
  obtain ⟨-, -, -, -, -, L1, -, -, -, ka'⟩ := side h
  have : Module.Finite F K := Module.Finite.of_finite
  have hq : Fintype.card F = r.q := hF
  have q1 := q1 h
  have q2 : (2 : ℚ) ≤ r.q := by exact_mod_cast (by exact_mod_cast q1 : 1 < r.q)
  have cK : (Fintype.card K : ℚ) = r.q ^ t := by rw [Module.card_eq_pow_finrank (K := F), hK, hq]; simp
  rw [cK] at W
  have N0 : 0 < S.card := lt_of_lt_of_le (by positivity) hN
  have N1 : (r.q : ℚ) ^ t ≤ 2 * S.card := by
    rw [qp, show r.L * t = r.L * t - 1 + 1 by have := Nat.mul_le_mul L1 c1; omega, pow_succ']
    exact_mod_cast Nat.mul_le_mul_left 2 hN
  have E1 : ∀ δ δ' : ℕ, δ ≤ δ' → (δ : ℚ) / S.card + 1 / r.q ^ t ≤ r.E t δ' := fun δ δ' e => by
    rw [E, mul_add, add_div, ← mul_div_mul_left _ _ two_ne_zero]
    gcongr; norm_num
  have E2 : ∀ δ δ' : ℕ, δ ≤ δ' → Ecal (fun _ : Unit => S.card) δ (1 / r.q ^ t) ≤ r.E t δ' := fun δ δ' e =>
    le_of_eq_of_le (by simp [Ecal]; field_simp) (E1 δ δ' e)
  have dj : Pairwise fun j j' : Unit => Disjoint S S := fun _ _ e => absurd rfl e
  have G := gen_wise W (by positivity) (by simp) (fun _ : Unit => S) dj (fun _ => N0) (fun ξ e =>
    sep_of (fun j => hS _ (e j)) (Function.injective_of_subsingleton _)) (r.κ + 2 * r.t0)
  have hm : ∀ σ u, σ + u < r.t0 → σ < r.mm σ u ∧ r.mm σ u ≤ 2 * σ + 1 ∧ r.κ + r.mm σ u ≤ r.a - u :=
    fun σ u e => by unfold mm; omega
  have La : ClassBound x v r.κ r.a r.t0 (r.Lx 0) := by
    have := classBound_mm (κ := r.κ) (a := r.a) (t0 := r.t0) x v r.mm fun σ u e => by have := hm σ u e; omega
    rwa [hq, hι] at this
  have LX : ClassX x v r.κ r.a r.t0 r.Lx := by
    have := classX_mm (x := x) (v := v) (κ := r.κ) (a := r.a) (t0 := r.t0) r.mm fun σ u e => by have := hm σ u e; omega
    rwa [hq, hι] at this
  have eb : ∀ η, 1 ≤ η → ExpB (r.n / (r.q : ℚ) ^ η) (r.ee η) := fun η e => expB_64 (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (le_self_pow₀ q1.le (by omega)))
    ((div_le_iff₀ (by positivity)).2 (by exact_mod_cast c3)) (side h).2.2.2.1
  have w1 : ∀ σ u, wt r.n r.q r.t0 σ u ≤ r.w 1 σ u := fun σ u => by
    simpa [w] using wt_wt0 (by positivity) (eb 1 le_rfl) r.t0 σ u
  have L0 : ∀ k σ u, 0 ≤ r.Lx k σ u := fun k σ u => mul_nonneg (by positivity)
    (div_nonneg (sub_nonneg.2 (one_le_pow₀ q1.le)) (by linarith))
  have sH : ∀ (L : ℕ → ℕ → ℚ) (b : ℚ), 0 ≤ b → (∀ σ u, 0 ≤ L σ u) → (∀ σ u, σ + u < r.t0 → ¬ r.low σ u →
      L σ u * r.w 2 σ u ≤ b) → 0 ≤ sumHi r.q r.n r.t0 r.low L ∧ sumHi r.q r.n r.t0 r.low L ≤ r.t0 ^ 2 * b :=
    fun L b b0 l0 e => ⟨sum_nonneg fun c _ => mul_nonneg (l0 _ _) (by
      split_ifs; exacts [le_rfl, wt_nonneg _ (by positivity) _ _ _]), cls_sum b0 fun c k => by
      split_ifs with z
      · simpa using b0
      · exact (mul_le_mul_of_nonneg_left (wt_wt0 (by positivity) (eb 2 one_le_two) _ _ _) (l0 _ _)).trans
          (e _ _ k z)⟩
  have H3 := high_one_sample (low := r.low) (β := β) (δ := 2 * r.κ + 3 * r.t0) W
    (by positivity) c1 (fun _ : Unit => S) (fun _ => hS) (by positivity) (by omega) La (wX := 1 / 2 ^ h3)
    (fun σ u e l => by
      obtain ⟨b, c, -⟩ := hi_spec h hh e l
      rw [hq, hι]; exact ⟨b, (w1 σ u).trans c⟩)
    (by rw [hq, hι]; exact (sH _ _ (by positivity) (fun _ _ => by positivity) fun σ u e l =>
      (mul_comm _ _).trans_le (hi_spec h hh e l).2.2).2.trans f0)
  have sf : ∀ i j (c : ℕ → ℚ), (∀ ρ, 0 ≤ c ρ) → 0 ≤ r.n.choose r.a * ∑ ρ ∈ Ico i j, c ρ / (r.q : ℚ) ^ (ρ + (r.a - r.κ)) ∧
      r.n.choose r.a * ∑ ρ ∈ Ico i j, c ρ / (r.q : ℚ) ^ (ρ + (r.a - r.κ)) ≤ r.sF ka i j c := fun i j c e =>
    have := sum_nonneg fun ρ (_ : ρ ∈ Ico i j) =>
      div_nonneg (e ρ) (show 0 ≤ (r.q : ℚ) ^ (ρ + (r.a - r.κ)) by positivity)
    ⟨mul_nonneg (by positivity) this, mul_le_mul_of_nonneg_right ((chs h le_rfl).le (.two ka) (by omega)) this⟩
  obtain ⟨εB, βB, FS, b1, b2⟩ : ∃ εB βB, FullSpec x v r.κ r.a r.t0 (fun (ω : Unit → S × C) j => (ω j).1.1)
      (fun ω j => φ (ω j).2) ρ1 t' εB βB ∧ εB ≤ r.E t (r.κ + 2 * r.t0) *
        r.sF ka (r.a - r.κ - t') ρB (cntB r.q (r.a - r.κ)) ^ 2 / β ^ 2 ∧ βB ≤ β + r.sF ka ρB r.t0 fun _ => 1 := by
    refine ⟨_, _, (full_counted G (t0 := ρB) (δ := r.κ + 2 * r.t0) (by omega) le_rfl m2 (by omega) c9).cut r.t0, ?_,
      by rw [hq, hι]; exact add_le_add le_rfl (sf _ _ _ fun _ => zero_le_one).2⟩
    obtain ⟨a, b⟩ := sf (r.a - r.κ - t') ρB (cntB r.q (r.a - r.κ)) fun _ => le_max_of_le_left zero_le_one
    rw [hq, hι, add_zero]
    exact div_le_div_of_nonneg_right (mul_le_mul (E2 _ _ le_rfl) (pow_le_pow_left₀ a b 2) (by positivity)
      (by unfold E; positivity)) (by positivity)
  obtain ⟨x1, x2⟩ := sumP_le h hp c4 hA c5 (om := r.κ + 2 * a0) (mu := mu) (P0 := 3 * (1 / r.q ^ t))
    (p := pK r.q (fun _ : Unit => S.card) (1 / r.q ^ t) 1) (by positivity) (by positivity) fun ω e => by
    have a : (1 : ℚ) / r.q ^ ω ≤ 1 / r.q ^ min ω r.ωs := by gcongr; exacts [q1.le, min_le_left _ _]
    have b : (if ω = 0 then 0 else Ecal (fun _ : Unit => S.card) (ω - 1) (1 / r.q ^ t)) ≤ 1 / r.q ^ min ω r.ωs := by
      split_ifs with z
      · positivity
      refine (E2 _ _ le_rfl).trans (le_trans ?_ (show (1 : ℚ) / r.q ^ r.ωs ≤ _ by
        gcongr; exacts [q1.le, min_le_right _ _]))
      rw [E, ← c6, pow_succ', ← div_div]
      gcongr
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega)
    simp only [pK, Fintype.card_unique, pow_one, one_mul, div_one]
    rw [mul_comm 3, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linear_combination 2 * a + b
  have lo : ∀ σ u, r.low σ u → σ < a0 := fun σ u e => by
    by_contra n
    simp [low, tb, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (c8.trans_le (Nat.pow_le_pow_right two_pos
      (show 32 * a0 ≤ 32 * σ by omega)))] at e
  have := staggered_bound_base (x := x) (v := v) _ _ s0 t' (mu := mu) (ε := ε) (β := β)
    (w := r.w 1) (om := r.κ + 2 * a0) (p := pK r.q (fun _ : Unit => S.card) (1 / r.q ^ t) 1)
    (sB := fun ρ ρ' => (r.q : ℚ) ^ (ρ + ρ) * r.q ^ ρ' * ((r.t0 + 1) / (1 / 2) ^ 3 * (1 / r.q ^ t) * r.E t (r.κ + 2 * r.t0)))
    G (by omega) hK c1 c2 ka' (by positivity) (by positivity) (by positivity) (by positivity)
    (by rwa [hq, hι]) (fun ω => mul_nonneg (by positivity) (add_nonneg (by positivity) (by
      split_ifs; exacts [le_rfl, mul_nonneg (by positivity) (Ecal_nonneg _ _ (by positivity))]))) L0 La LX
    (fun σ u σ' u' a b => by have := lo _ _ a; have := lo _ _ b; omega) x1
    (fun ω P π a b c => by
      have c := (mem_Cand x v _ _ _).1 c
      have := (nrm_le.1 (le_refl (nrm r.κ π))).1
      have := twowise_seed_bound W (by positivity) le_rfl (by rw [cK]; field_simp; rfl) (by simp) (fun _ : Unit => S) dj
        (fun _ => hK ▸ hS) (t0 := r.t0) (fun _ => by simp; exact_mod_cast c12.trans hN) a b c.1.1.ne_zero (by omega)
      rwa [hq] at this)
    (fun _ _ => by unfold E; positivity) (fun ρ ρ' T T' a b c d e f => by
      refine (two_planes_bound W (by positivity) hK c1 c e d f (by simp) (fun _ : Unit => S) dj (fun _ => N0) (fun _ => hS)
        (f := 1 / 2) (by norm_num) (by
          have := one_div_le_one_div_of_le two_pos q2
          rw [hq]; simp only [Fintype.card_unique, Nat.cast_one]; linarith) ρ ρ').trans ?_
      rw [hq, show max ρ (3 * ρ + 2 - (ρ + 1 + 1)) = ρ + ρ by omega, show ρ' - (ρ' + 1 - min (ρ' + 1)
        ((ρ' + 1 + 1 + ρ') / 2)) = ρ' by omega, Fintype.card_unique, pow_one]
      refine le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (mul_le_mul (show
        (((ρ + 1 : ℕ) : ℚ) + 1) / (1 / 2) ^ 3 * (1 / r.q ^ t) ≤ _ by gcongr; omega)
        (E2 (r.κ + (ρ + 1) + (ρ' + 1)) _ (by omega)) (Ecal_nonneg _ _ (by positivity)) (by positivity))
        (by positivity))) H3 FS
  rw [hq, hι] at this
  have s1 : 0 ≤ sumHi r.q r.n r.t0 r.low (r.Lx 0) := sum_nonneg fun c _ => mul_nonneg (L0 _ _ _) (by
    split_ifs; exacts [le_rfl, wt_nonneg _ (by positivity) _ _ _])
  have s2 : sumHi r.q r.n r.t0 r.low (r.Lx 0) ≤ _ := le_trans (sum_le_sum fun c _ => by
    split_ifs; exacts [(mul_zero _).le, mul_le_mul_of_nonneg_left
      (wt_wt0 (by positivity) (eb 2 one_le_two) _ _ _) (L0 _ _ _)]) (hs_le h hA2)
  refine this.mono' (le_trans ?_ f1) (le_trans ?_ f2) (le_trans ?_ f3)
  · rw [zero_add]
    refine add_le_add (div_le_div_of_nonneg_right (splS_le h ho fun ρ e => ⟨G.pos _ _ le_rfl, by
      simpa only [add_zero] using E2 _ _ e⟩) (by positivity)) (add_le_add (div_le_div_of_nonneg_right
      (sumI_le h ho (by unfold E; positivity) fun _ _ _ _ => le_rfl) (by positivity)) (add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul ?_ (pow_le_pow_left₀ s1 s2 3) (by positivity)
        (by unfold E; positivity)) (by positivity)) (add_le_add b1 (div_le_div_of_nonneg_right x2 (by positivity)))))
    have := E1 _ _ (le_refl (2 * r.κ + 3 * r.t0))
    gcongr
  · unfold epsG1
    have := tailB_le h ho
    have := (ratioChoose h (y' := r.κ + r.t0) (M := r.a - r.t0) (y := r.κ) ka' (by omega) (by omega)).le (.two kz) (by omega)
    rw [← mul_div_assoc (r.n.choose _ : ℚ), Fintype.card_unique, Nat.cast_one]
    gcongr
  · unfold epsG2
    gcongr
    exact wt_ee q1.le (by simpa using eb 1 le_rfl) _ _ _

lemma blocks {f : ℕ → ℕ} {g : ℕ} {b : ℕ → ℕ} : ∀ {k}, (∀ i < k, sumN (fun j => f (g * i + j)) g ≤ b i) →
    ∑ σ ∈ range (g * k), f σ ≤ sumN b k
  | 0, _ => by simp
  | k + 1, e => by
    have := blocks fun i c => e i (Nat.lt_succ_of_lt c)
    have := e k (by omega)
    rw [sumN_eq] at *
    rw [mul_add, mul_one, sum_range_add, sum_range_succ]; omega
end SRow
end SampledLists
#print axioms SampledLists.SRow.cert
