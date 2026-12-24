import StaggeredLivingVectors
import StaggeredCountAndItems

/-! Instances of HighSpec (high_one_sample) and FullSpec (full_one, full_counted). -/
open Polynomial Finset Module Submodule
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)

/-- Σ_high L w_2 -/
def sumHi (q n t0 : ℕ) (low : ℕ → ℕ → Bool) (L : ℕ → ℕ → ℚ) : ℚ :=
  ∑ c ∈ cls t0, L c.1 c.2 * if low c.1 c.2 then 0 else wt n (q ^ 2) t0 c.1 c.2
/-- C(n,a) Σ_ρ c(ρ) Q^(-ρ-m) -/
def sumFull (q n κ a t0 t' : ℕ) (c : ℕ → ℚ) : ℚ :=
  n.choose a * ∑ ρ ∈ Ico (a - κ - t') t0, c ρ / (q : ℚ) ^ (ρ + (a - κ))
def cntB (q m ρ : ℕ) : ℚ := max 1 (((q : ℚ) ^ (2 * ρ + 2 - m) - 1) / (q - 1))
/-- size of a class in high_one_sample -/
def cntHigh (n κ a D σ u : ℕ) : ℚ := n.choose (κ + 2 * σ + 1 - D) / (a - u).choose (κ + 2 * σ + 1 - D)

variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K] [Fintype K] {x : ι → F} {v : ι → R → F} {κ a t0 ρ1 t' D δ δm : ℕ}
  {low : ℕ → ℕ → Bool} {La : ℕ → ℕ → ℚ} {β : ℚ}

open Classical in
lemma hi_sum (p : PG F R → Prop) (h : ∀ σ u, σ + u < t0 → ¬ low σ u → ∀ P : Finset (PG F R),
      (∀ π ∈ P, Red π ∧ nrm κ π ≤ σ ∧ uu x v a π ≤ u ∧ p π) → (P.card : ℚ) ≤ La σ u) (S : Finset (PG F R))
    (hS : ∀ π ∈ S, π ∈ Cand x v κ a t0 ∧ ¬ low (nrm κ π) (uu x v a π) ∧ p π) :
    ∑ π ∈ S, wt (Fintype.card ι) (Fintype.card F ^ 2) t0 (nrm κ π) (uu x v a π) ≤
      sumHi (Fintype.card F) (Fintype.card ι) t0 low La := by
  rw [← sum_fiberwise_of_maps_to (t := cls t0) (g := fun π => (nrm κ π, uu x v a π)) (fun π h => by
    have := ((mem_Cand x v κ a t0).1 (hS π h).1).2
    simp only [cls, mem_filter, mem_product, mem_range]; omega)]
  refine sum_le_sum fun c hc => ?_
  split_ifs with z
  · rw [mul_zero]
    exact (sum_eq_zero fun π e => absurd (by rw [← (mem_filter.1 e).2] at z; exact z) (hS π (mem_filter.1 e).1).2.1).le
  rw [sum_congr rfl (g := fun _ => wt (Fintype.card ι) (Fintype.card F ^ 2) t0 c.1 c.2) fun π h => by
    rw [← (mem_filter.1 h).2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (h _ _ (mem_filter.1 hc).2 z _ fun π h => ?_) (wt_nonneg _ (by positivity) _ _ _)
  obtain ⟨h1, rfl⟩ := mem_filter.1 h
  exact ⟨((mem_Cand x v κ a t0).1 (hS π h1).1).1, le_rfl, le_rfl, (hS π h1).2.2⟩

section Gen
variable {Ω : Type} [Fintype Ω] {ξ : Ω → J → K} {φ : Ω → J → R → K} {e0 : ℚ} {Em : ℕ → ℚ → ℚ}
open Classical in
lemma pairs (H : SGen F ξ φ D δm e0 Em) (h1 : κ + 2 * t0 ≤ δ + 2) (h2 : δ ≤ δm) (hβ : 0 < β)
    (S : Finset (PG F R)) (hS : ∀ π ∈ S, Red π ∧ nrm κ π < t0) (w : PG F R → ℚ) (hw : ∀ π, 0 ≤ w π) {W : ℚ}
    (hW : ∑ π ∈ S, w π ≤ W) : ∃ bad : Ω → Prop, Pr bad ≤ Em δ 0 * W ^ 2 / β ^ 2 ∧ ∀ ω, ¬ bad ω → ∀ y : J → K,
      ∃ π1, ∑ π ∈ (S.filter fun π => ∀ j, Fit (ξ ω j) (φ ω j) (y j) π).erase π1, w π < β := by
  have p : ∀ ω π π', 0 ≤ w π * w π' * 0 ^ miss (ξ ω) (φ ω) (cross π π') := fun _ _ _ =>
    mul_nonneg (mul_nonneg (hw _) (hw _)) (by positivity)
  have E0 := H.pos δ 0 le_rfl
  refine ⟨fun ω => β ^ 2 ≤ ∑ π ∈ S, ∑ π' ∈ S.erase π, w π * w π' * 0 ^ miss (ξ ω) (φ ω) (cross π π'),
    (markovE _ (fun ω => sum_nonneg fun _ _ => sum_nonneg fun _ _ => p _ _ _) (by positivity)).trans
      (div_le_div_of_nonneg_right ?_ (by positivity)), fun ω b y => rest_sum _ w hβ hw (lt_of_le_of_lt ?_ (not_le.1 b))⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => hw _) hW 2) E0)
    rw [Ex_sum, sq, sum_mul_sum, mul_sum]
    refine sum_le_sum fun π hπ => ?_
    rw [Ex_sum, mul_sum]
    refine le_trans (sum_le_sum fun π' e => ?_) (sum_le_sum_of_subset_of_nonneg (erase_subset π S)
      fun _ _ _ => mul_nonneg E0 (mul_nonneg (hw _) (hw _)))
    obtain ⟨e, h'⟩ := mem_erase.1 e
    have := hS _ hπ; have := hS _ h'
    rw [Ex_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (H.mom δ h2 _ (fun c => e (red_eq (hS _ hπ).1 (hS _ h').1 c).symm)
      (fun i => (cross_deg2 κ le_rfl le_rfl i).trans (by omega)) 0 le_rfl zero_le_one) (mul_nonneg (hw _) (hw _))
  · refine le_trans (sum_le_sum fun π e => le_trans (sum_le_sum fun π' e' => ?_) (sum_le_sum_of_subset_of_nonneg
      (erase_subset_erase _ (filter_subset _ _)) fun _ _ _ => p _ _ _))
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sum_nonneg fun _ _ => p _ _ _)
    rw [miss_zero.2 fun j => fit_col ((mem_filter.1 e).2 j) ((mem_filter.1 (mem_of_mem_erase e')).2 j)]
    simp

open Classical in
theorem full_one : FullSpec x v κ a t0 ξ φ ρ1 t' 0 (sumFull (Fintype.card F) (Fintype.card ι) κ a t0 t' fun _ => 1) :=
  ⟨fun _ => False, (Pr_false fun _ => id).le, fun _ _ _ => ⟨0, (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun _ _ _ => by positivity).trans (le_of_eq (by rw [sum_product, sumFull, mul_sum]; simp))⟩⟩

lemma obj_card {E : Finset ι} (hE : Tr x E) {m ρ : ℕ} (hc : E.card = κ + m) (h1 : ρ < m) (P : Finset (PG F R))
    (h : ∀ π ∈ P, Red π ∧ nrm κ π + (E \ Ag x v π).card ≤ ρ) : (P.card : ℚ) ≤ cntB (Fintype.card F) m ρ := by
  classical
  by_cases hP : P.card ≤ 1
  · exact le_max_of_le_left (by exact_mod_cast hP)
  have q1 : (1 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  let f := fun π : PG F R => Z x (E \ Ag x v π) • π
  have mem : ∀ π ∈ P, f π ∈ Lv x v κ E ⊤ (ρ + 1) := fun π hπ => by
    obtain ⟨a1, a2⟩ := nrm_le'.1 (le_refl (nrm κ π))
    have := (h π hπ).2
    refine ⟨⟨fun n hn => coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by rw [Z_deg]; omega)),
      fun i n hn => coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by
        have := a2 i; rw [Z_deg]; omega)), fun s hs i => ?_⟩, trivial⟩
    show (_ * π.1).eval _ * _ = (_ * π.2 i).eval _
    rw [eval_mul, eval_mul, mul_assoc]
    by_cases c : s ∈ Ag x v π
    · rw [mem_Ag.1 c]
    · rw [show (Z x (E \ Ag x v π)).eval (x s) = 0 by
        rw [Z, eval_prod]; exact prod_eq_zero (mem_sdiff.2 ⟨hs, c⟩) (by simp)]; simp
  have cr : ∀ π ∈ P, ∀ π' ∈ P, cross (f π) (f π') = 0 → π = π' := fun π p π' p' e =>
    red_eq (h _ p).1 (h _ p').1 (funext fun i => mul_left_cancel₀ (mul_ne_zero
      (Z_monic (x := x) (S := E \ Ag x v π)).ne_zero (Z_monic (x := x) (S := E \ Ag x v π')).ne_zero) (by
      have := congrFun e i
      simp only [f, cross, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      linear_combination this))
  have f0 : ∀ π ∈ P, f π ≠ 0 := fun π p e => mul_ne_zero Z_monic.ne_zero (h _ p).1.1.ne_zero (congrArg Prod.fst e)
  obtain ⟨b, hb, b', hb', n⟩ := one_lt_card.1 (not_le.1 hP)
  have d := Vs_dim (j := ρ + 1) hE hc.ge h1 (mem b hb).1 (mem b' hb').1 fun e => n (cr _ hb _ hb' e)
  have := (Vs_top (v := v) (κ := κ) (m := ρ + 1) hE (by omega)).1
  have k := card_le_card_of_injOn (s := ((univ : Finset F).erase 0) ×ˢ P)
    (t := (fs (Vs x v κ E (ρ + 1))).erase 0) (fun j => j.1 • f j.2)
    (fun j hj => by
      obtain ⟨c1, c2⟩ := mem_product.1 hj
      exact mem_coe.2 (mem_erase.2 ⟨smul_ne_zero (mem_erase.1 c1).1 (f0 _ c2), mem_fs.2 (smul_mem _ _ (mem _ c2).1)⟩))
    (by
      rintro ⟨c, π⟩ hj ⟨c', π'⟩ hj' e
      obtain ⟨c1, c2⟩ := mem_product.1 hj
      obtain ⟨-, c2'⟩ := mem_product.1 hj'
      have e : c • f π = c' • f π' := e
      obtain rfl : π = π' := cr _ c2 _ c2' (by
        rw [← inv_smul_smul₀ (mem_erase.1 c1).1 (f π), e]; funext i; simp [cross])
      rw [smul_left_injective F (f0 _ c2) e])
  rw [card_product, card_erase_of_mem (mem_univ _), card_erase_of_mem (mem_fs.2 (zero_mem _)), card_fs, card_univ] at k
  have c := (Nat.cast_le (α := ℚ)).2 k
  rw [Nat.cast_mul, Nat.cast_pred Fintype.card_pos, Nat.cast_pred (Nat.pow_pos Fintype.card_pos), Nat.cast_pow] at c
  refine le_max_of_le_right ((le_div_iff₀' (by linarith)).2 (c.trans ?_))
  gcongr; exacts [q1.le, by omega]

theorem full_counted (H : SGen F ξ φ D δm e0 Em) (h1 : κ + 2 * t0 ≤ δ + 2) (h2 : δ ≤ δm) (hβ : 0 < β)
    (ha : κ + t0 ≤ a) (hρ : ρ1 ≤ a - κ - t') : FullSpec x v κ a t0 ξ φ ρ1 t' (Em δ 0 *
      sumFull (Fintype.card F) (Fintype.card ι) κ a t0 t' (cntB (Fintype.card F) (a - κ)) ^ 2 / β ^ 2) β := by
  classical
  let S := (fin_nrm (F := F) (R := R) κ t0).toFinset.filter fun π => Red π ∧ nrm κ π < t0
  let g : PG F R → ℕ × Finset ι → ℚ := fun π j => if Tr x j.2 ∧ nrm κ π + (j.2 \ Ag x v π).card ≤ j.1 then
    1 / (Fintype.card F : ℚ) ^ (j.1 + (a - κ)) else 0
  have g0 : ∀ π j, 0 ≤ g π j := fun _ _ => by simp only [g]; positivity
  obtain ⟨bad, b1, b2⟩ := pairs H h1 h2 hβ S (fun π h => (mem_filter.1 h).2)
    (fun π => ∑ j ∈ Ico (a - κ - t') t0 ×ˢ powersetCard a univ, g π j) (fun _ => sum_nonneg fun _ _ => g0 _ _)
    (W := sumFull (Fintype.card F) (Fintype.card ι) κ a t0 t' (cntB (Fintype.card F) (a - κ))) (by
      rw [sum_comm, sum_product, sumFull, mul_sum]
      refine sum_le_sum fun ρ hr => (sum_le_card_nsmul _ _ (cntB (Fintype.card F) (a - κ) ρ /
        (Fintype.card F : ℚ) ^ (ρ + (a - κ))) fun E hE => ?_).trans (by simp)
      have := mem_Ico.1 hr
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      by_cases t : Tr x E
      · exact obj_card t (by rw [(mem_powersetCard.1 hE).2]; omega) (by omega) _ fun π h =>
          ⟨(mem_filter.1 (mem_filter.1 h).1).2.1, (mem_filter.1 h).2.2⟩
      · simp [t, cntB])
  refine ⟨bad, b1, fun ω b y => (b2 ω b y).imp fun π1 e => le_trans ?_ e.le⟩
  rw [sum_comm]
  refine le_trans (sum_le_sum fun j hj => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun _ _ _ => sum_nonneg fun _ _ => g0 _ _)
  obtain ⟨j1, t, π, r, k, n, o⟩ := mem_filter.1 hj
  have := mem_Ico.1 (mem_product.1 j1).1
  refine le_trans (le_of_eq (ite_eq_left ⟨t, n⟩).symm) (single_le_sum (f := fun π => g π j) (fun _ _ => g0 _ _)
    (mem_erase.2 ⟨o.resolve_right (by omega), mem_filter.2 ⟨mem_filter.2 ⟨?_, r, by omega⟩, k⟩⟩))
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; omega
end Gen

lemma classHigh (hD : 2 ≤ D) {ξ : K} (hξ : D ≤ (minpoly F ξ).natDegree) (e : K × (R → K)) {σ u : ℕ}
    (hj : κ + 2 * σ + 1 - D ≤ a - u) (P : Finset (PG F R))
    (h : ∀ π ∈ P, Red π ∧ nrm κ π ≤ σ ∧ uu x v a π ≤ u ∧ ∃ c : K, c • e = evx F R ξ π) :
    (P.card : ℚ) ≤ cntHigh (Fintype.card ι) κ a D σ u := by
  classical
  choose T t1 t2 t3 using fun π : PG F R => tr_sub (x := x) (Ag x v π)
  have k := card_mul_le_card_mul (s := P) (t := powersetCard (κ + 2 * σ + 1 - D) (univ : Finset ι))
    (fun π U => U ⊆ T π) (m := (a - u).choose (κ + 2 * σ + 1 - D)) (n := 1)
    (fun π hπ => by
      have : bipartiteAbove (fun π U => U ⊆ T π) (powersetCard (κ + 2 * σ + 1 - D) univ) π =
          powersetCard (κ + 2 * σ + 1 - D) (T π) := by
        ext S; simp [mem_bipartiteAbove, mem_powersetCard, and_comm]
      rw [this, card_powersetCard]
      have a1 := (h π hπ).2.2.1
      rw [uu, t3] at a1
      exact Nat.choose_le_choose _ (by omega))
    (fun U hU => card_le_one.2 fun π p π' p' => by
      obtain ⟨p1, p2⟩ := (mem_bipartiteBelow _).1 p
      obtain ⟨q1, q2⟩ := (mem_bipartiteBelow _).1 p'
      obtain ⟨r, n, -, c, e1⟩ := h π p1
      obtain ⟨r', n', -, c', e2⟩ := h π' q1
      refine red_eq r r' (funext fun i => by_contra fun z => ?_)
      obtain ⟨b, hb⟩ : Z x U ∣ cross π π' i := Z_dvd ((t2 π).mono p2) fun s hs => by
        simp only [cross, eval_sub, eval_mul, ← mem_Ag.1 (t1 _ (p2 hs)), ← mem_Ag.1 (t1 _ (q2 hs))]; ring
      have b0 : b ≠ 0 := fun w => z (by rw [hb, w]; simp)
      have a0 : aeval ξ (cross π π' i) = 0 := by
        have a1 : c * e.1 = aeval ξ π.1 := congrArg Prod.fst e1
        have a2 : c * e.2 i = aeval ξ (π.2 i) := congrFun (congrArg Prod.snd e1) i
        have a3 : c' * e.1 = aeval ξ π'.1 := congrArg Prod.fst e2
        have a4 : c' * e.2 i = aeval ξ (π'.2 i) := congrFun (congrArg Prod.snd e2) i
        simp only [cross, map_sub, map_mul, ← a1, ← a2, ← a3, ← a4]; ring
      rw [hb, map_mul, (Z_unit ((Fold.gen_of_minpoly hξ).unit hD)).mul_right_eq_zero] at a0
      have d1 := natDegree_le_of_dvd (minpoly.dvd F ξ a0) b0
      have d2 := cross_deg2 κ n n' i
      rw [hb, natDegree_mul Z_monic.ne_zero b0, Z_deg, (mem_powersetCard.1 hU).2] at d2
      omega)
  rw [card_powersetCard, card_univ, mul_one] at k
  rw [cntHigh, le_div_iff₀ (by exact_mod_cast Nat.choose_pos hj)]
  exact_mod_cast k

variable {C : Type} [Fintype C] {φ : C → R → K} {c0 : ℚ}
lemma triple (W : TwoWise φ c0) (c1 : 0 ≤ c0) (A : Finset K) {π π' π'' : PG F R} (r : Red π) (r' : Red π')
    (n : nrm κ π + nrm κ π' + nrm κ π'' + 2 * κ ≤ δ) :
    Pr (fun o : A × C => (LinearIndependent K fun t => evx F R o.1.1 (![π, π'] t)) ∧
      π'' ∉ satu (span F[X] {π, π'}) ∧ ∃ y, ∀ t, Fit o.1.1 (φ o.2) y (![π'', π', π] t)) ≤ c0 * (δ / A.card + c0) := by
  classical
  by_cases z : π ≠ π' ∧ π'' ∉ satu (span F[X] {π, π'})
  swap
  · rw [Pr_false fun o h => z ⟨fun e => zero_ne_one (h.1.injective (a₁ := 0) (a₂ := 1) (by simp [e])), h.2.1⟩]
    positivity
  obtain ⟨i, k, d⟩ := det3_ne r.1.ne_zero (fun e => z.1 (red_eq r r' e)) z.2
  have d1 := det3_deg (Lw_nrm (κ := κ) π) (Lw_nrm π') (Lw_nrm π'') d
  have pr : Pr (fun u : A => ((det3 π π' π'' i k).map (algebraMap F K)).eval u.1 = 0) ≤ δ / A.card := by
    rw [Pr_sub A fun u => ((det3 π π' π'' i k).map (algebraMap F K)).eval u = 0]
    gcongr
    exact (roots_le _ (by simpa)).trans (natDegree_map_le.trans (by omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add pr (Ex_const_le (Ω := A) c1)) c1)
  rw [Pr_eq_Ex, Ex_prod, Pr_eq_Ex, ← Ex_add, ← Ex_mul]
  refine Ex_mono fun ξ => (Pr_eq_Ex _).ge.trans ?_
  split_ifs with c
  · by_cases h : LinearIndependent K fun t => evx F R ξ.1 (![π, π'] t)
    · obtain ⟨w, w1, w2⟩ := plane h
      refine le_trans (Pr_mono ?_) ((W.one _ (w1.ne_zero 0)).trans (le_mul_of_one_le_right c1 (by linarith)))
      rintro o ⟨-, -, y, e⟩
      exact w2 _ y (Fin.forall_fin_two.2 ⟨e 2, e 1⟩) 0
    · rw [Pr_false fun _ k => h k.1]; positivity
  · obtain ⟨w, w1, w2⟩ := plane (det_li (by rwa [eval_map_algebraMap] at c))
    refine le_trans (Pr_mono ?_) ((W.two' w1).trans (le_of_eq (by ring)))
    rintro o ⟨-, -, y, e⟩
    exact w2 _ y e

/-- one sample -/
theorem high_one_sample [Unique J] [DecidableEq J] (W : TwoWise φ c0) (c1 : 0 ≤ c0) (hD : 2 ≤ D) (A : J → Finset K)
    (hG : ∀ j, ∀ ξ ∈ A j, D ≤ (minpoly F ξ).natDegree) (hβ : 0 < β) (hδ : 2 * κ + 3 * t0 ≤ δ + 3)
    (hLa : ClassBound x v κ a t0 La) {wX : ℚ}
    (hh : ∀ σ u, σ + u < t0 → ¬ low σ u → κ + 2 * σ + 1 - D ≤ a - u ∧
      wt (Fintype.card ι) (Fintype.card F) t0 σ u ≤ wX)
    (h3 : sumHi (Fintype.card F) (Fintype.card ι) t0 low (cntHigh (Fintype.card ι) κ a D) ≤ β / 2) :
    HighSpec x v κ a t0 (fun (ω : ∀ j, A j × C) j => (ω j).1.1) (fun ω j => φ (ω j).2) low
      (2 * (c0 * (δ / (A default).card + c0)) * sumHi (Fintype.card F) (Fintype.card ι) t0 low La ^ 3 / β ^ 3)
      β wX := by
  classical
  have mC := fun π => (mem_Cand x v κ a t0 (π := π)).1
  set S := (Cand x v κ a t0).filter fun π => ¬ low (nrm κ π) (uu x v a π) with hS
  set w := fun π : PG F R => wt (Fintype.card ι) (Fintype.card F ^ 2) t0 (nrm κ π) (uu x v a π) with hw
  have w0 : ∀ π, 0 ≤ w π := fun _ => wt_nonneg _ (by positivity) _ _ _
  let li := fun (ξ : K) (π π' : PG F R) => LinearIndependent K fun t => evx F R ξ (![π, π'] t)
  let ev := fun (j : (PG F R × PG F R) × PG F R) (o : A default × C) => li o.1.1 j.1.1 j.1.2 ∧
    j.2 ∉ satu (span F[X] {j.1.1, j.1.2}) ∧ ∃ y, ∀ t, Fit o.1.1 (φ o.2) y (![j.2, j.1.2, j.1.1] t)
  let bad := fun o => β ^ 3 / 2 ≤ ∑ j ∈ (S ×ˢ S) ×ˢ S, if ev j o then w j.1.1 * w j.1.2 * w j.2 else 0
  have w3 : ∀ j : (PG F R × PG F R) × PG F R, 0 ≤ w j.1.1 * w j.1.2 * w j.2 := fun j =>
    mul_nonneg (mul_nonneg (w0 _) (w0 _)) (w0 _)
  refine ⟨fun ω => bad (ω default), (Pr_equiv (Equiv.piUnique fun j => A j × C) bad).le.trans
    ((markov _ _ (fun j _ => w3 j) ev (c := β ^ 3 / 2) (by positivity) _ fun ω h => by convert h).trans ?_),
    fun ω b y => ?_⟩
  · rw [div_div_eq_mul_div, mul_comm, mul_assoc]
    gcongr
    have := hi_sum (low := low) (fun _ => True) (fun σ u e _ P h => hLa σ u e P
      fun π c => ⟨(h π c).1, (h π c).2.1, (h π c).2.2.1⟩) S fun π h => ⟨(mem_filter.1 h).1, (mem_filter.1 h).2, trivial⟩
    refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (?_ : _ ≤ c0 * (δ / (A default).card + c0)) (w3 j)).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => w0 _) this 3)
        (by positivity)))
    · simp only [hS, mem_product, mem_filter] at hj
      have a1 := mC _ hj.1.1.1; have a2 := mC _ hj.1.2.1; have a3 := mC _ hj.2.1
      exact triple (κ := κ) W c1 _ a1.1 a2.1 (by omega)
    · simp only [sum_product, ← sum_mul, ← mul_sum]; ring
  set H := S.filter fun π => ∀ j, Fit (ω j).1.1 (φ (ω j).2) (y j) π with hH
  have mH : ∀ π ∈ H, π ∈ Cand x v κ a t0 ∧ ¬ low (nrm κ π) (uu x v a π) := fun π h =>
    mem_filter.1 (mem_filter.1 h).1
  by_cases c : ∑ π ∈ H, w π ≤ β
  · exact ⟨fun _ => False, le_trans (le_of_eq (sum_congr (by ext; simp [hH, hS, and_assoc])
      fun _ _ => rfl)) c, by simp, by simp⟩
  obtain ⟨π, p, π', p', l, o⟩ : ∃ π ∈ H, ∃ π' ∈ H, li (ω default).1.1 π π' ∧
      ∑ u ∈ H.filter (· ∉ satu (span F[X] {π, π'})), w u ≤ β := by
    by_contra! n
    refine b (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (product_subset_product (product_subset_product
      (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _) : (H ×ˢ H) ×ˢ H ⊆ _)
      fun j _ _ => by have := w3 j; positivity))
    rw [sum_product, sum_product]
    refine le_trans ?_ (sum_le_sum (f := fun π => w π * (β / 2 * β)) fun π p => ?_)
    · rw [← sum_mul]; nlinarith [mul_pos hβ hβ]
    have e0 : evx F R (ω default).1.1 π ≠ 0 := fun z => by
      obtain ⟨-, s, t, e⟩ := (mC _ (mH _ p).1).1
      have a1 : aeval (ω default).1.1 π.1 = 0 := congrArg Prod.fst z
      have a2 : ∀ i, aeval (ω default).1.1 (π.2 i) = 0 := congrFun (congrArg Prod.snd z)
      simpa [a1, a2] using congrArg (aeval (ω default).1.1) e
    have k := (hi_sum (fun u => ∃ c : K, c • evx F R (ω default).1.1 π = evx F R (ω default).1.1 u)
      (fun σ u e z => classHigh hD (hG _ _ (ω default).1.2) _ (hh σ u e z).1)
      (H.filter fun u => ¬ li (ω default).1.1 π u) fun u h => ⟨(mH _ (mem_filter.1 h).1).1,
        (mH _ (mem_filter.1 h).1).2, by_contra fun z => (mem_filter.1 h).2 (by
          have := (LinearIndependent.pair_iff' e0).2 (not_exists.1 z)
          show LinearIndependent K _
          convert this using 1
          ext1 t; fin_cases t <;> rfl)⟩).trans h3
    have s := sum_filter_add_sum_filter_not H (li (ω default).1.1 π) w
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show β / 2 ≤ ∑ u ∈ H.filter (li (ω default).1.1 π), w u by linarith) hβ.le) (w0 _)) ?_
    rw [sum_mul, mul_sum]
    refine le_trans (sum_le_sum fun π' p' => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun π' _ _ => sum_nonneg fun u _ => by have := w3 ((π, π'), u); positivity)
    obtain ⟨p', l⟩ := mem_filter.1 p'
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (n π p π' p' l).le (mul_nonneg (w0 _) (w0 _))).trans ?_
    rw [mul_sum, sum_filter]
    refine sum_le_sum fun u hu => ?_
    by_cases z : u ∉ satu (span F[X] {π, π'})
    · have : ev ((π, π'), u) (ω default) := ⟨l, z, y default, fun t => by
        fin_cases t
        exacts [(mem_filter.1 hu).2 default, (mem_filter.1 p').2 default, (mem_filter.1 p).2 default]⟩
      rw [ite_eq_left z, ite_eq_left this]
    · have := w3 ((π, π'), u)
      rw [ite_eq_right z]; positivity
  refine ⟨fun u => u ∈ H ∧ u ∈ satu (span F[X] {π, π'}),
    le_trans (le_of_eq (sum_congr (by ext; simp only [hH, hS, mem_filter]; tauto) fun _ _ => rfl)) o,
    fun u h => ?_, fun u u' ν h h' k n => satX_le (sat_swap (fun f g e => ?_) h.2 h'.2) k.2⟩
  · have := hh _ _ (mC _ (mH _ h.1).1).2 (mH _ h.1).2
    exact this.2
  · obtain ⟨i, z⟩ := Function.ne_iff.1 fun e => n (red_eq (mC _ (mH _ h.1).1).1 (mC _ (mH _ h'.1).1).1 e)
    have e1 : f * u.1 + g * u'.1 = 0 := congrArg Prod.fst e
    have e2 : f * u.2 i + g * u'.2 i = 0 := congrFun (congrArg Prod.snd e) i
    constructor <;> refine (mul_eq_zero.1 ?_).resolve_right z <;> simp only [cross]
    · linear_combination u'.1 * e2 - u'.2 i * e1
    · linear_combination u.2 i * e1 - u.1 * e2
end SampledLists
#print axioms SampledLists.high_one_sample
#print axioms SampledLists.full_one
#print axioms SampledLists.full_counted
