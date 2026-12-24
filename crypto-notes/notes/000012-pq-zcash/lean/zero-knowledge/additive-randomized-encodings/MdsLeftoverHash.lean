import Mathlib
import LeftoverHash
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Finset
namespace ZeroErrorEncodings
/-- second-moment bound, general chi^2 -/
theorem lhl_chi {Ω J : Type*} [Fintype Ω] [DecidableEq J] (𝒮 : Finset J) (hne : 𝒮.Nonempty) (p : ℝ)
    (I : J → Ω → ℝ) (χ : ℝ)
    (h1 : ∀ s ∈ 𝒮, p * ∑ ω, I s ω = Fintype.card Ω)
    (h2 : ∑ s ∈ 𝒮, ∑ t ∈ 𝒮, (p ^ 2 * ∑ ω, I s ω * I t ω - Fintype.card Ω) ≤ #𝒮 ^ 2 * χ * Fintype.card Ω)
    (g : Ω → ℝ) (g0 : ∀ ω, 0 ≤ g ω) (g1 : ∀ ω, g ω ≤ 1) :
    |(∑ s ∈ 𝒮, p * ∑ ω, I s ω * g ω) / #𝒮 - ∑ ω, g ω|
      ≤ Fintype.card Ω * (√χ / 2) := by
  have M0 : (0:ℝ) < #𝒮 := by exact_mod_cast hne.card_pos
  set d : Ω → ℝ := fun ω => ∑ s ∈ 𝒮, (p * I s ω - 1) with hd
  have d0 : ∑ ω, d ω = 0 := by
    rw [sum_comm]; refine sum_eq_zero fun s hs => ?_
    simp [sum_sub_distrib, ← mul_sum, h1 s hs]
  have d2 : ∑ ω, d ω ^ 2 ≤ #𝒮 ^ 2 * χ * Fintype.card Ω := by
    refine le_trans (le_of_eq ?_) h2
    simp only [hd, sq (∑ s ∈ 𝒮, _), sum_mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun s hs => ?_
    rw [sum_comm]
    have e : ∀ t ∈ 𝒮, ∑ ω, (p * I s ω - 1) * (p * I t ω - 1)
        = p ^ 2 * ∑ ω, I s ω * I t ω - Fintype.card Ω := by
      intro t ht
      have : ∀ ω, (p * I s ω - 1) * (p * I t ω - 1)
        = p ^ 2 * (I s ω * I t ω) - p * I s ω - p * I t ω + 1 := by intro ω; ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1 s hs, h1 t ht]
      simp
    exact sum_congr rfl e
  have eq : (∑ s ∈ 𝒮, p * ∑ ω, I s ω * g ω) / #𝒮 - ∑ ω, g ω
      = (∑ ω, (g ω - 1/2) * d ω) / #𝒮 := by
    have : ∑ ω, (g ω - 1/2) * d ω = ∑ ω, g ω * d ω := by
      simp only [sub_mul, sum_sub_distrib, ← mul_sum, d0]; simp
    rw [this, eq_div_iff M0.ne', sub_mul, div_mul_cancel₀ _ M0.ne']
    simp only [hd, mul_sum, sum_mul]
    rw [sum_comm (s := 𝒮), ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    simp only [mul_sub, sum_sub_distrib, mul_one, sum_const, nsmul_eq_mul]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · ring
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun ω => g ω - 1/2) d
  have q : ∑ ω, (g ω - 1/2) ^ 2 ≤ Fintype.card Ω * (1/4 : ℝ) := by
    rw [← nsmul_eq_mul, ← card_univ]
    exact sum_le_card_nsmul _ _ _ fun ω _ => by nlinarith [g0 ω, g1 ω]
  have dn : 0 ≤ ∑ ω, d ω ^ 2 := by positivity
  have cs2 := cs.trans (mul_le_mul_of_nonneg_right q dn)
  rw [eq]
  have R : (Fintype.card Ω : ℝ) * (√χ / 2)
      = √((Fintype.card Ω / 2) ^ 2 * χ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  rw [R]; apply Real.abs_le_sqrt
  rw [div_pow, div_le_iff₀ (by positivity)]
  refine cs2.trans ((mul_le_mul_of_nonneg_left d2 (by positivity)).trans (le_of_eq ?_)); ring

variable {K ι G : Type*} [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
  [AddCommGroup G] [Fintype G] [DecidableEq G]
def u (S : K → Finset ι) (c : K → ι → G) : K → G := fun k => ∑ e ∈ S k, c k e
lemma u_add (S : K → Finset ι) (c d : K → ι → G) : u S (c + d) = u S c + u S d := by
  funext k; simp [u, sum_add_distrib]
lemma solve (S T : Finset ι) (hS : S.Nonempty) (hc : #S = #T) (x y : G) (h : S = T → y = x) :
    ∃ c : ι → G, ∑ e ∈ S, c e = x ∧ ∑ e ∈ T, c e = y := by
  by_cases e : S = T
  · obtain ⟨a, ha⟩ := hS; subst e; exact ⟨Pi.single a x, by simp [Pi.single_apply, ha, h]⟩
  · have := pairwise S T e hc x y
    obtain ⟨c, hc⟩ := card_pos.1 (Nat.pos_of_mul_pos_left (this ▸ Fintype.card_pos))
    exact ⟨c, (mem_filter.1 hc).2⟩
variable {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
/-- L = ker H takes every value on every set of at most s coordinates (MDS) -/
def MDS (H : (K → G) →+ Q) (s : ℕ) : Prop :=
  ∀ J : Finset K, #J ≤ s → ∀ d : K → G, ∃ l, H l = 0 ∧ ∀ k ∈ J, l k = d k

lemma pair_le (H : (K → G) →+ Q) (hH : Function.Surjective H) (s) (hm : MDS H s)
    (S T : K → Finset ι) (hS : ∀ k, (S k).Nonempty) (hc : ∀ k, #(S k) = #(T k)) (b : Q) :
    Fintype.card Q ^ 2 * #{c : K → ι → G | H (u S c) = b ∧ H (u T c) = b}
      ≤ Fintype.card (K → ι → G) * Fintype.card G ^ (#{k | S k = T k} - s) := by
  obtain ⟨J', hJ, hj⟩ := exists_subset_card_eq (s := ({k | S k = T k} : Finset K))
    (min_le_left _ s)
  set D := ({k | S k = T k} : Finset K) \ J' with hD
  have cD : #D = #{k | S k = T k} - s := by rw [hD, card_sdiff_of_subset hJ, hj]; omega
  let ex : (D → G) → K → G := fun v k => if h : k ∈ D then v ⟨k, h⟩ else 0
  have exa : ∀ v w, ex (v + w) = ex v + ex w := by
    intro v w; funext k; simp only [ex, Pi.add_apply]; split_ifs <;> simp
  let Φ : ((K → ι → G) × (D → G)) →+ Q × Q := AddMonoidHom.mk'
    (fun x => (H (u S x.1), H (u T x.1 + ex x.2))) (by
      intro x y; simp only [Prod.fst_add, Prod.snd_add, u_add, exa, map_add, Prod.mk_add_mk]
      congr 1; abel)
  have sj : Function.Surjective Φ := by
    rintro ⟨x, y⟩
    obtain ⟨x, rfl⟩ := hH x; obtain ⟨y, rfl⟩ := hH y
    obtain ⟨l, hl, hl'⟩ := hm J' (by rw [hj]; omega) (y - x)
    choose c hc1 hc2 using fun k => solve (S k) (T k) (hS k) (hc k) (x k)
      (if S k = T k then x k else y k - l k) (fun h => if_pos h)
    refine ⟨(c, fun k => y k - x k - l k), Prod.ext (congrArg H (funext hc1)) ?_⟩
    have : u T c + ex (fun k => y k - x k - l k) = y - l := by
      funext k; simp only [u, ex, Pi.add_apply, Pi.sub_apply, hc2]
      by_cases h1 : S k = T k <;> by_cases h2 : k ∈ J'
      · simp [hD, h1, h2, hl' k h2]
      · simp [hD, h1, h2]; abel
      · simp [hD, h1]
      · simp [hD, h1]
    show H _ = H y
    rw [this, map_sub, hl, sub_zero]
  have F := fiber Φ sj (b, b)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun (α := D), Fintype.card_coe, cD] at F
  rw [← F, sq]
  refine Nat.mul_le_mul_left _ (card_le_card_of_injOn (fun c => (c, 0)) ?_ ?_)
  · intro c hc
    have e0 : ex 0 = 0 := by funext k; simp [ex]
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hc ⊢
    show (H _, H (_ + ex 0)) = _
    rw [e0, add_zero, hc.1, hc.2]
  · intro c _ d _ h; exact congrArg Prod.fst h

lemma agree_sum {A : Type*} [DecidableEq A] (𝒮 : Finset A) (S : K → A) (hS : ∀ k, S k ∈ 𝒮)
    (q : ℝ) (hq : 0 ≤ q) (s : ℕ) :
    ∑ T ∈ Fintype.piFinset fun _ : K => 𝒮, (q ^ (#{k | S k = T k} - s) - 1)
      ≤ #𝒮 ^ Fintype.card K * ∑ j ∈ range (Fintype.card K + 1),
        (Fintype.card K).choose j * if s < j then q ^ (j - s) / #𝒮 ^ j else 0 := by
  have e := sum_powerset_apply_card (x := (univ : Finset K))
    fun j => if s < j then q ^ (j - s) / (#𝒮:ℝ) ^ j else 0
  simp only [nsmul_eq_mul, card_univ] at e
  rw [← e, mul_sum]
  calc _ ≤ ∑ T ∈ Fintype.piFinset fun _ : K => 𝒮, ∑ J ∈ powerset (univ : Finset K),
        (if s < #J then q ^ (#J - s) else 0) *
          ∏ k, (if k ∈ J then (if S k = T k then 1 else 0) else 1 : ℝ) := by
        refine sum_le_sum fun T _ => le_trans ?_ (single_le_sum (a := ({k | S k = T k} : Finset K))
          (f := fun J : Finset K => (if s < #J then q ^ (#J - s) else 0) *
          ∏ k, (if k ∈ J then (if S k = T k then 1 else 0) else 1 : ℝ))
          (fun J _ => by positivity) (mem_powerset.2 (subset_univ _)))
        rw [prod_eq_one fun k _ => by simp, mul_one]
        split_ifs with h
        · linarith
        · rw [Nat.sub_eq_zero_of_le (by omega)]; simp
    _ = _ := by
        rw [sum_comm]; refine sum_congr rfl fun J _ => ?_
        rw [← mul_sum, ← prod_univ_sum (fun _ : K => 𝒮)
          fun k t => (if k ∈ J then (if S k = t then 1 else 0) else 1 : ℝ)]
        have : ∀ k, ∑ t ∈ 𝒮, (if k ∈ J then (if S k = t then 1 else 0) else 1 : ℝ)
            = #𝒮 * if k ∈ J then (#𝒮 : ℝ)⁻¹ else 1 := by
          intro k
          have : (#𝒮 : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨_, hS k⟩).ne'
          split_ifs <;> simp [hS k, this]
        simp only [this, prod_mul_distrib, prod_const, card_univ, prod_ite_mem, univ_inter]
        split_ifs
        · rw [inv_pow]; ring
        · simp

/-- Packed security, multiset part: N = |K| blocks, block sums on S0 uniform in a coset H⁻¹(b) of the code ker H,
with MDS H s. Any blockwise symmetric test: advantage ≤ (1/2) sqrt(Σ_{j>s} C(N,j) |G|^(j-s) C^-j). -/
theorem packed_lhl (H : (K → G) →+ Q) (hH : Function.Surjective H) (s) (hm : MDS H s)
    (S0 : Finset ι) (hS : S0.Nonempty) (b : Q) (g : (K → ι → G) → ℝ)
    (g0 : ∀ c, 0 ≤ g c) (g1 : ∀ c, g c ≤ 1)
    (hg : ∀ (σ : K → Equiv.Perm ι) (c : K → ι → G), g (fun k => c k ∘ σ k) = g c) :
    |Fintype.card Q * ∑ c with H (u (fun _ => S0) c) = b, g c - ∑ c, g c|
      ≤ Fintype.card (K → ι → G) * (√(∑ j ∈ range (Fintype.card K + 1),
        (Fintype.card K).choose j * if s < j then
          (Fintype.card G : ℝ) ^ (j - s) / ((Fintype.card ι).choose #S0) ^ j else 0) / 2) := by
  set 𝒮 := powersetCard #S0 (univ : Finset ι) with h𝒮
  have cS : (Fintype.card ι).choose #S0 = #𝒮 := by simp [h𝒮]
  have mem : ∀ T ∈ Fintype.piFinset fun _ : K => 𝒮, ∀ k, #(T k) = #S0 := fun T hT k =>
    (mem_powersetCard.1 (Fintype.mem_piFinset.1 hT k)).2
  have ne : ∀ T ∈ Fintype.piFinset fun _ : K => 𝒮, ∀ k, (T k).Nonempty := fun T hT k => by
    rw [← card_pos, mem T hT]; exact hS.card_pos
  have hm0 : (fun _ => S0) ∈ Fintype.piFinset fun _ : K => 𝒮 := by simp [h𝒮]
  rw [cS]
  have H2 := lhl_chi (Fintype.piFinset fun _ : K => 𝒮) ⟨_, hm0⟩ (Fintype.card Q)
    (fun T (c : K → ι → G) => if H (u T c) = b then 1 else 0)
    (∑ j ∈ range (Fintype.card K + 1), (Fintype.card K).choose j * if s < j then
          (Fintype.card G : ℝ) ^ (j - s) / (#𝒮) ^ j else 0)
    (by
      intro T hT
      rw [sum_boole]
      have := fiber (H.comp (AddMonoidHom.mk' (u T) (u_add T))) (fun x => by
        obtain ⟨x, rfl⟩ := hH x
        choose c hc _ using fun k => solve (T k) (T k) (ne T hT k) rfl (x k) (x k) fun _ => rfl
        exact ⟨c, congrArg H (funext hc)⟩) b
      exact_mod_cast this)
    (by
      rw [sq (# _ : ℝ), mul_assoc, mul_assoc, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun S hS => ?_
      have := agree_sum 𝒮 S (Fintype.mem_piFinset.1 hS) (Fintype.card G) (by positivity) s
      rw [Fintype.card_piFinset, prod_const, card_univ, Nat.cast_pow, ← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right this (by positivity))
      rw [sum_mul]; refine sum_le_sum fun T hT => ?_
      simp only [ite_zero_mul_ite_zero, mul_one, sum_boole]
      rw [sub_mul, one_mul, mul_comm (_ ^ (_ - s))]
      refine sub_le_sub_right ?_ _
      exact_mod_cast pair_le H hH s hm S T (ne S hS)
        (fun k => (mem S hS k).trans (mem T hT k).symm) b) g g0 g1
  have E : ∀ T ∈ Fintype.piFinset fun _ : K => 𝒮,
      (Fintype.card Q : ℝ) * ∑ c : K → ι → G, (if H (u T c) = b then 1 else 0) * g c
       = Fintype.card Q * ∑ c with H (u (fun _ => S0) c) = b, g c := by
    intro T hT
    choose σ hσ using fun k => Equiv.Perm.exists_map_finset_eq S0 (T k) (mem T hT k).symm
    congr 1
    rw [sum_filter]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun k =>
      Equiv.arrowCongr (σ k).symm (Equiv.refl G)) _ _ fun c => ?_
    have : (Equiv.piCongrRight fun k => Equiv.arrowCongr (σ k).symm (Equiv.refl G)) c
      = fun k => c k ∘ σ k := by ext; simp
    have e : u (fun _ => S0) (fun k => c k ∘ σ k) = u T c := by
      funext k; simp [u, ← hσ k]
    rw [this, hg, e]; simp
  rwa [sum_congr rfl E, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (by
    exact_mod_cast (card_pos.2 ⟨_, hm0⟩).ne')] at H2

open Polynomial in
/-- the code {(Z r)(z_k) : deg r < s} is MDS: any H killing it satisfies the hypothesis. -/
theorem rs_mds {F : Type*} [Field F] [Fintype F] [DecidableEq F] (H : (K → F) →+ Q) (s : ℕ)
    (z : K → F) (hz : Function.Injective z) (Z : F[X]) (hZ : ∀ k, Z.eval (z k) ≠ 0)
    (h : ∀ r : F[X], r.degree < s → H (fun k => (Z * r).eval (z k)) = 0) : MDS H s := by
  intro J hJ d
  refine ⟨_, h (Lagrange.interpolate J z fun k => d k / Z.eval (z k))
    ((Lagrange.degree_interpolate_lt _ hz.injOn).trans_le (by exact_mod_cast hJ)), fun k hk => ?_⟩
  rw [eval_mul, Lagrange.eval_interpolate_at_node _ hz.injOn hk, mul_div_cancel₀ _ (hZ k)]
/-- instance: N = 2, s = 1, H(x) = x0 + x1 over Z/3 -/
example : Function.Surjective (ss (G := ZMod 3) (univ : Finset (Fin 2))) ∧
    MDS (ss (G := ZMod 3) (univ : Finset (Fin 2))) 1 := by
  refine ⟨fun x => ⟨Pi.single 0 x, by simp [ss_single]⟩, fun J hJ d => ?_⟩
  by_cases h : (0 : Fin 2) ∈ J
  · refine ⟨![d 0, -d 0], by simp [ss], fun k hk => ?_⟩
    rw [card_le_one.1 hJ k hk 0 h]; rfl
  · refine ⟨![-d 1, d 1], by simp [ss], fun k hk => ?_⟩
    fin_cases k
    · exact absurd hk h
    · rfl
end ZeroErrorEncodings
#print axioms ZeroErrorEncodings.lhl_chi
#print axioms ZeroErrorEncodings.packed_lhl
#print axioms ZeroErrorEncodings.rs_mds
