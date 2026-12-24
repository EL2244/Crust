import LayoutProtocol.NamingStep
/-! The last step of the proof and the test theorem. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
open DualParityCount (dual I Z P Tr)
section
variable {B W R : Type} [Field B] [Fintype B] [Fintype W] [CommRing R] [Algebra B R] [Finite R]
  {t : R} {ψ : W → R} {η : R} {U : B → W → B} {d : ℕ} {m : B[X]} {R' : W → B[X]} {S : Finset B}

theorem deletion_count (Good : Finset B → Prop) {l : ℕ} (hS : Good S) (up : ∀ T T', T ⊆ T' → T' ⊆ S → Good T → Good T')
    (ex : ∀ E ⊆ S, Good E → ∀ S₀ ⊆ E, #S₀ = d → ∃ T ⊆ E, S₀ ⊆ T ∧ #T ≤ d + l ∧ Good T) (h : d + l ≤ #S) :
    (#S - l).choose d ≤ #{T ∈ powersetCard (d + l) S | Good T} := deletion Good hS up ex h

lemma piX_coeff (π : R →ₗ[B] B) (H : R[X]) (n : ℕ) : (piX π H).coeff n = π (H.coeff n) := by
  simp only [piX, Polynomial.sum, finsetSum_coeff, coeff_monomial, sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]
lemma piX_eval (π : R →ₗ[B] B) (H : R[X]) (x : B) : (piX π H).eval x = π (H.eval (algebraMap B R x)) := by
  rw [eval_eq_sum (p := H)]
  simp only [piX, Polynomial.sum, eval_finsetSum, eval_monomial, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← map_pow, mul_comm (H.coeff n), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma Xi_lt {φ : Vec B W} {n : ℕ} (h1 : φ.1.degree < (n + 1 : ℕ)) (h2 : ∀ i, (φ.2 i).degree < (n + 1 : ℕ))
    (π : R →ₗ[B] B) : (piX π (Xi t ψ η φ)).degree < n := by
  rw [degree_lt_iff_coeff_zero] at h1 ⊢
  simp only [degree_lt_iff_coeff_zero] at h2
  intro j hj
  rw [piX_coeff, Xi, coeff_divByMonic_X_sub_C, sum_eq_zero, map_zero]
  intro a ha
  have := (mem_Icc.1 ha).1
  simp [finsetSum_coeff, coeff_C_mul, coeff_map, h1 a (by omega), fun i => h2 i a (by omega)]

lemma zOf_eval {φ : Vec B W} (h : dot t ψ φ.2 = aeval t φ.1 * η) (π : R →ₗ[B] B) {x : B} {u : W → B}
    (hx : Free t x) (hu : Fitted φ x u) : (zOf t ψ η m R' π φ).eval x =
      φ.1.eval x * (∑ i, (R' i).eval x * u i + m.eval x * π (qu t ψ η x u)) := by
  have e : (Xi t ψ η φ).eval (algebraMap B R x) = φ.1.eval x • qu t ψ η x u := by
    refine hx.mul_left_cancel ?_
    have := congrArg (eval (algebraMap B R x)) (mul_divByMonic_eq_iff_isRoot (a := t)
      (p := ∑ i, C (ψ i) * (φ.2 i).map (algebraMap B R) - C η * φ.1.map (algebraMap B R)).2 (by
        simp only [IsRoot, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap]
        rw [mul_comm η, ← h, dot, sub_self]))
    simp only [eval_sub, eval_finsetSum, eval_mul, eval_C, eval_X, eval_map_algebraMap,
      aeval_algebraMap_apply_eq_algebraMap_eval, ← hu _] at this
    rw [mul_smul_comm, qu_mul hx, Xi, this]
    simp only [Algebra.smul_def, mul_sub, mul_sum, map_mul]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · ring
  simp only [zOf, eval_add, eval_finsetSum, eval_mul, piX_eval, e, map_smul, smul_eq_mul, ← hu _, mul_add, mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · ring

lemma nat_lt {f : B[X]} {n : ℕ} (h : f.natDegree < n) : f.degree < n := (deg_lt_iff _ _).2 (.inr h)

theorem star_identity {k p : ℕ} {φ : Vec B W} (hφ : Named t ψ η k p φ) {δ : ℕ} (hm : m.natDegree ≤ δ)
    (hR : ∀ i, (R' i).natDegree ≤ δ) {π : R →ₗ[B] B} {z : B[X]} (hz : z.degree < (k + δ : ℕ))
    (hS : ∀ x ∈ S, Fitted φ x (U x) ∧ Agrees t ψ η m R' π z x (U x)) (hc : k + δ + p < #S) :
    φ.1 * z = zOf t ψ η m R' π φ := by
  have h1 := hφ.degD
  refine eq_of_degrees_lt_of_eval_index_eq S (tr S) (deg_mul_lt h1 hz (by omega))
    (deg_add_lt (deg_sum_lt _ fun i _ => deg_mul_lt (hR i) (nat_lt (Nat.lt_succ_of_le (hφ.degP i))) (by omega))
      (deg_mul_lt hm (Xi_lt (n := k + p) (nat_lt (by omega)) (fun i => nat_lt (Nat.lt_succ_of_le (hφ.degP i))) π)
        (by omega))) fun x hx => ?_
  rw [id, zOf_eval hφ.zero π (hS x hx).2.1 (hS x hx).1, eval_mul, (hS x hx).2.2]

theorem star_agrees {k p : ℕ} {φ : Vec B W} (hφ : Named t ψ η k p φ) {π : R →ₗ[B] B} {z : B[X]}
    (h : φ.1 * z = zOf t ψ η m R' π φ) {x : B} {u : W → B} (hx : Free t x) (hu : Fitted φ x u) :
    Agrees t ψ η m R' π z x u :=
  ⟨hx, mul_left_cancel₀ (hφ.ne x u hx hu) (by rw [← zOf_eval hφ.zero π hx hu, ← h, eval_mul])⟩

theorem honest_agrees {k δ : ℕ} (f : W → B[X]) (hf : ∀ i, (f i).degree < k) (hm : m.natDegree ≤ δ)
    (hR : ∀ i, (R' i).natDegree ≤ δ) (π : R →ₗ[B] B) :
    (zOf t ψ (dot t ψ f) m R' π (1, f)).degree < (k + δ : ℕ) ∧ ∀ x, Free t x →
      Agrees t ψ (dot t ψ f) m R' π (zOf t ψ (dot t ψ f) m R' π (1, f)) x fun i => (f i).eval x :=
  ⟨deg_add_lt (deg_sum_lt _ fun i _ => deg_mul_lt (hR i) (hf i) le_rfl)
    (deg_mul_lt hm (Xi_lt (n := k) (nat_lt (by simp)) (fun i => deg_lt_mono (hf i) (by omega)) π) le_rfl),
    fun x hx => ⟨hx, by rw [zOf_eval (u := fun i => (f i).eval x) (by simp) π hx fun i => by simp]; simp⟩⟩

lemma frac_fit (D : B[X]) {x : B} (hx : x ∈ S) : Fitted (frac U m S D) x (U x) := fun i => by
  rw [frac, eval_mul]
  exact (Lagrange.eval_interpolate_at_node (v := id) (fun x => D.eval x * m.eval x * U x i) (tr S) hx).symm

lemma cost_add : cost t ψ η U d m S + finrank B
    (degreeLT B (#S - d) ⊓ LinearMap.ker (del t ψ η U m S) : Submodule B B[X]) = #S - d := by
  have : FiniteDimensional B (degreeLT B (#S - d)) := (degreeLTEquiv B _).symm.finiteDimensional
  rw [cost, DualParityCount.rank_null, (degreeLTEquiv B _).finrank_eq, finrank_fin_fun]

lemma ker_ne (h : cost t ψ η U d m S < #S - d) : ∃ D ≠ 0, Ker t ψ η U d m S D := by
  have e := cost_add (t := t) (ψ := ψ) (η := η) (U := U) (d := d) (m := m) (S := S)
  obtain ⟨D, h1, h2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := degreeLT B (#S - d) ⊓ LinearMap.ker (del t ψ η U m S)) fun h0 => by
      rw [h0, finrank_bot] at e; omega
  exact ⟨D, h2, mem_degreeLT.1 h1.1, h1.2⟩

theorem whole_set_cost {k : ℕ} (hS : ∀ x ∈ S, Free t x) (hm : m.Monic) (hd : d = k + m.natDegree) (hc : d ≤ #S)
    (hr : ∀ x ∈ S, m.eval x ≠ 0) {φ : Vec B W} (h0 : φ.1 ≠ 0)
    (whole : ∀ D, Ker t ψ η U d m S D → ∃ f : B[X], frac U m S D = f • φ) :
    min (#S - d) (max φ.1.natDegree (univ.sup fun i => (φ.2 i).natDegree - k) +
      #{x ∈ S | ¬ Fitted φ x (U x)} - (EuclideanDomain.gcd m φ.1).natDegree) ≤ cost t ψ η U d m S := by
  set p := max φ.1.natDegree (univ.sup fun i => (φ.2 i).natDegree - k)
  set E := {x ∈ S | ¬ Fitted φ x (U x)}
  set g := EuclideanDomain.gcd m φ.1
  obtain ⟨m', e1⟩ : g ∣ m := EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨D', e2⟩ : g ∣ φ.1 := EuclideanDomain.gcd_dvd_right _ _
  have g0 : g ≠ 0 := fun e => h0 (by rw [e2, e, zero_mul])
  have m0 : m' ≠ 0 := fun e => hm.ne_zero (by rw [e1, e, mul_zero])
  have cop : IsCoprime m' D' := ⟨EuclideanDomain.gcdA m φ.1, EuclideanDomain.gcdB m φ.1, mul_left_cancel₀ g0 (by
    have bz : g = _ := EuclideanDomain.gcd_eq_gcd_ab m φ.1
    linear_combination (-1) * bz - EuclideanDomain.gcdA m φ.1 * e1 - EuclideanDomain.gcdB m φ.1 * e2)⟩
  have dm : m.natDegree = g.natDegree + m'.natDegree := by rw [← natDegree_mul g0 m0, ← e1]
  set n := #S - d + g.natDegree - (p + #E)
  have : FiniteDimensional B (degreeLT B n) := (degreeLTEquiv B _).symm.finiteDimensional
  have le : degreeLT B (#S - d) ⊓ LinearMap.ker (del t ψ η U m S) ≤
      (degreeLT B n).map (LinearMap.mulRight B (Z id E * D')) := fun D hD => by
    by_cases D0 : D = 0
    · simp [D0]
    have hD1 := mem_degreeLT.1 hD.1
    obtain ⟨f, hf⟩ := whole D ⟨hD1, hD.2⟩
    have f1 : D * m = f * φ.1 := congrArg Prod.fst hf
    have f0 : f ≠ 0 := fun e => mul_ne_zero D0 hm.ne_zero (by rw [f1, e, zero_mul])
    have f2 : D * m' = f * D' := mul_left_cancel₀ g0 (by linear_combination f1 - D * e1 + f * e2)
    obtain ⟨f', rfl⟩ : m' ∣ f := cop.dvd_of_dvd_mul_right ⟨D, by rw [← f2, mul_comm]⟩
    obtain ⟨f'', rfl⟩ : Z id E ∣ f' := DualParityCount.Z_dvd (tr E) fun x hx => by
      obtain ⟨x1, x2⟩ := mem_filter.1 hx
      by_contra hn
      refine x2 fun i => mul_left_cancel₀ (mul_ne_zero (fun e : m'.eval x = 0 => hr x x1 (by rw [e1, eval_mul, e, mul_zero])) hn) ?_
      have := frac_fit (U := U) (m := m) D x1 i
      rw [hf] at this
      simpa [mul_assoc] using this
    refine ⟨f'', mem_degreeLT.2 (nat_lt ?_), mul_right_cancel₀ m0 (by
      rw [f2, LinearMap.mulRight_apply]; ring)⟩
    have d1 : (m' * (Z id E * f'')).natDegree = m'.natDegree + (#E + f''.natDegree) := by
      have := right_ne_zero_of_mul f0
      rw [natDegree_mul m0 this, natDegree_mul DualParityCount.Z_monic.ne_zero (right_ne_zero_of_mul this), DualParityCount.Z_deg]
    have d2 := congrArg natDegree f1
    rw [natDegree_mul D0 hm.ne_zero, natDegree_mul f0 h0, d1] at d2
    have d3 := ((deg_lt_iff _ _).1 hD1).resolve_left D0
    have d4 : p ≤ #S - d + g.natDegree - (#E + f''.natDegree + 1) := max_le (by omega) (Finset.sup_le fun i _ => by
      by_cases h : φ.2 i = 0
      · simp [h]
      have h1 : (frac U m S D).2 i = m' * (Z id E * f'') * φ.2 i := congrFun (congrArg Prod.snd hf) i
      have h2 : ((frac U m S D).2 i).degree < #S := Lagrange.degree_interpolate_lt _ (tr S)
      rw [h1] at h2
      have h3 := ((deg_lt_iff _ _).1 h2).resolve_left (mul_ne_zero f0 h)
      rw [natDegree_mul f0 h, d1] at h3
      omega)
    omega
  have h1 := (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  rw [(degreeLTEquiv B _).finrank_eq, finrank_fin_fun] at h1
  have := cost_add (t := t) (ψ := ψ) (η := η) (U := U) (d := d) (m := m) (S := S)
  omega

lemma whole_sub {k p : ℕ} {φ : Vec B W} (hφ : Named t ψ η k p φ) (hS : ∀ x ∈ S, Free t x) (hm : m.natDegree ≤ d)
    {T : Finset B} (h : T ⊆ S) (hd : d ≤ #T)
    (whole : ∀ D, Ker t ψ η U d m S D → ∃ f : B[X], frac U m S D = f • φ) (D : B[X])
    (hD : Ker t ψ η U d m T D) : ∃ f : B[X], frac U m T D = f • φ := by
  obtain ⟨l, hl, rfl⟩ := ex_P hd hD.1
  have hl' := DualParityCount.dual_mono h hl
  have hd' := hd.trans (card_le_card h)
  have h2 := hD.2
  rw [del_eq, frac_P hm hd hl] at h2
  obtain ⟨f, hf⟩ := whole (P id S l) ⟨P_dual hl', by
    rw [del_eq, frac_P hm hd' hl', fr_sub h hl, dl_smul, h2, mul_zero]⟩
  rw [frac_P hm hd' hl', fr_sub h hl] at hf
  rw [frac_P hm hd hl]
  obtain ⟨f', rfl⟩ : Z id (S \ T) ∣ f := DualParityCount.Z_dvd (tr _) fun x hx => by
    by_contra hn
    have z : (Z id (S \ T)).eval x = 0 := DualParityCount.Z_root (x := id) hx
    have a : φ.1.eval x = 0 := (mul_eq_zero.1 (by
      simpa [z] using (congrArg (fun v => eval x v.1) hf).symm)).resolve_left hn
    exact hφ.ne x 0 (hS x (mem_sdiff.1 hx).1) (fun i => by
      rw [a, zero_mul]
      exact ((mul_eq_zero.1 (by simpa [z] using (congrArg (fun v => eval x (v.2 i)) hf).symm)).resolve_left hn).symm) a
  rw [mul_smul] at hf
  exact ⟨f', smul_right_injective _ DualParityCount.Z_monic.ne_zero hf⟩

/-- the fitted points with E pass, at cost at least n -/
def Ev (t : R) (ψ : W → R) (η : R) (U : B → W → B) (d : ℕ) (m : B[X]) (R' : W → B[X]) (φ : Vec B W)
    (E : Finset B) (n : ℕ) (π : R →ₗ[B] B) : Prop :=
  d ≤ #(({x | Free t x ∧ Fitted φ x (U x)} : Finset B) ∪ E) ∧ n ≤ cost t ψ η U d m (({x | Free t x ∧ Fitted φ x (U x)} : Finset B) ∪ E) ∧
    Passes t ψ η U d m R' π (({x | Free t x ∧ Fitted φ x (U x)} : Finset B) ∪ E)

lemma Pr_Ev (hm : m.natDegree ≤ d) (φ : Vec B W) (E : Finset B) (n : ℕ) :
    Pr (Ev t ψ η U d m R' φ E n) ≤ 1 / (Fintype.card B : ℝ) ^ n := by
  have hQ := Q_gt (B := B)
  by_cases h : ∃ π, Ev t ψ η U d m R' φ E n π
  · obtain ⟨_, h1, h2, -⟩ := h
    exact ((Pr_mono fun π h => h.2.2).trans (set_pass_chance hm h1)).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hQ.le h2))
  · rw [Pr_false fun π hπ => h ⟨π, hπ⟩]; positivity

lemma main_step {k p δ mm : ℕ} {φ : Vec B W} (hφ : Named t ψ η k p φ)
    (hp : p = max φ.1.natDegree (univ.sup fun i => (φ.2 i).natDegree - k)) (hm : m.Monic) (hδ : m.natDegree = δ)
    (hr : ∀ x, m.eval x ≠ 0) (hR : ∀ i, (R' i).natDegree ≤ δ) {π : R →ₗ[B] B} {z : B[X]}
    (hz : z.degree < (k + δ : ℕ)) (hS : ∀ x ∈ S, Agrees t ψ η m R' π z x (U x))
    (hc : cost t ψ η U (k + δ) m S ≤ mm) (hg : k + δ + mm + (EuclideanDomain.gcd m φ.1).natDegree < #S)
    (whole : ∀ D, Ker t ψ η U (k + δ) m S D → ∃ f : B[X], frac U m S D = f • φ) :
    φ.1 * z = zOf t ψ η m R' π φ ∧ ∀ E ⊆ S, (∀ x ∈ E, ¬ Fitted φ x (U x)) →
      ∀ n, n + (EuclideanDomain.gcd m φ.1).natDegree ≤ p + #E → Ev t ψ η U (k + δ) m R' φ E n π := by
  have hF : ∀ x ∈ S, Free t x := fun x hx => (hS x hx).1
  have c1 := whole_set_cost (k := k) hF hm (by omega) (by omega) (fun x _ => hr x) hφ.monic.ne_zero whole
  have c2 := card_filter_add_card_filter_not (s := S) fun x => Fitted φ x (U x)
  rw [← hp] at c1
  have star := star_identity (S := {x ∈ S | Fitted φ x (U x)}) (U := U) hφ hδ.le hR hz
    (fun x hx => ⟨(mem_filter.1 hx).2, hS x (mem_filter.1 hx).1⟩) (by omega)
  refine ⟨star, fun E hE hn n h => ?_⟩
  set T := {x ∈ S | Fitted φ x (U x)} ∪ E
  have t1 : T ⊆ S := union_subset (filter_subset _ _) hE
  have t2 : #T = #{x ∈ S | Fitted φ x (U x)} + #E :=
    card_union_of_disjoint (disjoint_left.2 fun x a b => hn x b (mem_filter.1 a).2)
  have t3 : #E ≤ #{x ∈ T | ¬ Fitted φ x (U x)} :=
    card_le_card fun x hx => mem_filter.2 ⟨mem_union_right _ hx, hn x hx⟩
  have t4 : T ⊆ ({x | Free t x ∧ Fitted φ x (U x)} : Finset B) ∪ E := union_subset_union_left fun x hx =>
    mem_filter.2 ⟨mem_univ _, hF x (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩
  have ag : ∀ x ∈ ({x | Free t x ∧ Fitted φ x (U x)} : Finset B) ∪ E, Agrees t ψ η m R' π z x (U x) := fun x hx =>
    (mem_union.1 hx).elim (fun a => star_agrees hφ star (mem_filter.1 a).2.1 (mem_filter.1 a).2.2)
      fun a => hS x (hE a)
  have c3 := whole_set_cost (k := k) (fun x hx => hF x (t1 hx)) hm (by omega) (by omega) (fun x _ => hr x)
    hφ.monic.ne_zero (whole_sub hφ hF (by omega) t1 (by omega) whole)
  rw [← hp] at c3
  exact ⟨le_trans (by omega) (card_le_card t4), le_trans (by omega)
    (cost_mono (fun x hx => (ag x hx).1) (by omega) t4 (by omega)), z, hz, ag⟩
end

section
variable {B Θ : Type} [Field B] [Fintype Θ] {m : Θ → B[X]} {δ g c : ℕ}
lemma dvd_deg (h : Mult m δ g c) (θ : Θ) (f : B[X]) : f ∣ m θ → g ∣ f.natDegree := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu => simp [natDegree_eq_zero_of_isUnit hu]
  | mul a i ha hi ih =>
    intro hd
    rw [natDegree_mul hi.ne_zero ha]
    exact dvd_add (h.fac θ i hi (dvd_of_mul_right_dvd hd)) (ih (dvd_of_mul_left_dvd hd))

lemma no_root (h : Mult m δ g c) (hg : 2 ≤ g) (θ : Θ) (x : B) : (m θ).eval x ≠ 0 := fun e => by
  have := Nat.le_of_dvd (by simp) (dvd_deg h θ _ (dvd_iff_isRoot.2 e))
  rw [natDegree_X_sub_C] at this; omega

lemma cls_count (h : Mult m δ g c) {D : B[X]} (hD : D ≠ 0) {a : ℕ} (ha : 0 < a) :
    #{θ | a ≤ (EuclideanDomain.gcd (m θ) D).natDegree} ≤ c * (D.natDegree / a) := by
  set T : Finset Θ := {θ | a ≤ (EuclideanDomain.gcd (m θ) D).natDegree}
  refine (card_le_mul_card_image (f := m) T c fun b hb => ?_).trans (Nat.mul_le_mul_left _ ?_)
  · obtain ⟨θ, -, rfl⟩ := mem_image.1 hb
    exact le_trans (card_le_card (filter_subset_filter _ (subset_univ _))) (h.cls θ)
  rw [Nat.le_div_iff_mul_le ha]
  have dv : ∏ b ∈ T.image m, EuclideanDomain.gcd b D ∣ D := Finset.prod_dvd_of_coprime (fun b hb b' hb' e => by
    obtain ⟨θ, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    obtain ⟨θ', -, rfl⟩ := mem_image.1 (mem_coe.1 hb')
    exact (((h.cop θ θ').resolve_left e).of_isCoprime_of_dvd_left
      (EuclideanDomain.gcd_dvd_left _ _)).of_isCoprime_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _))
    fun b _ => EuclideanDomain.gcd_dvd_right _ _
  refine le_trans ?_ (natDegree_le_of_dvd dv hD)
  rw [natDegree_prod _ (fun b => EuclideanDomain.gcd b D) fun b _ e => hD (EuclideanDomain.gcd_eq_zero_iff.1 e).2]
  refine card_nsmul_le_sum _ _ a fun b hb => ?_
  obtain ⟨θ, hθ, rfl⟩ := mem_image.1 hb
  exact (mem_filter.1 hθ).2
end

theorem test_theorem {B W Ω Θ : Type} [Field B] [Fintype B] [Fintype W] [Fintype Ω] [Fintype Θ]
    {R : Ω → Type} [∀ o, CommRing (R o)] [∀ o, Algebra B (R o)] [∀ o, Finite (R o)]
    (t : ∀ o, R o) (ψ : ∀ o, W → R o) (Dom : Finset B) (U : B → W → B) {k δ As mm g c e : ℕ}
    {m : Θ → B[X]} (hm : Mult m δ g c) (hg : 2 ≤ g) (hA : k + δ + mm + 2 * g ≤ As) (he : e ≤ As)
    {ε' col : ℝ} (hε : 0 < ε') (h0 : 0 ≤ col)
    (hcol : ∀ N : W → B[X], N ≠ 0 → (∀ i, (N i).natDegree ≤ k + 2 * δ + 2 * mm) →
      Pr (fun o => dot (t o) (ψ o) N = 0) ≤ col) :
    Off (epsLong (Fintype.card B) #Dom (k + δ) As mm ε' col) fun o => ∀ η : R o, ∃ φs : Option (Vec B W),
      (∀ φ ∈ φs, Named (t o) (ψ o) η k (2 * g - 1) φ) ∧
      ∀ R' : Θ → W → B[X], (∀ θ i, (R' θ i).natDegree ≤ δ) →
      Off (bb #Dom (k + δ) As (mm + 1) / (Fintype.card B : ℝ) ^ (mm + 1) + ε' +
        if φs.isSome then (#Dom).choose e / (Fintype.card B : ℝ) ^ e else
          1 / (Fintype.card B : ℝ) ^ g + (c * badCls (k + δ) δ As mm g : ℕ) / Fintype.card Θ)
        fun a : Θ × (R o →ₗ[B] B) => Pins (t o) (ψ o) η Dom U (k + δ) As e φs (m a.1) (R' a.1) a.2 := by
  refine (naming_chance t ψ Dom U m (fun θ => ⟨(hm.monic θ).ne_zero, (hm.deg θ).le⟩) (by omega) hε h0 hcol).mono le_rfl
    fun o ho η => ?_
  obtain ⟨φs, hN, hlow⟩ := ho η
  have hQ := Q_gt (B := B)
  have hd : ∀ θ, (m θ).natDegree ≤ k + δ := fun θ => (hm.deg θ).le.trans (by omega)
  -- off the bad sets, every passing A-set is whole and of cost at most mm
  have key : ∀ (R' : Θ → W → B[X]) (x : ℝ) (Pn : Θ × (R o →ₗ[B] B) → Prop),
      Off x (fun a : Θ × (R o →ₗ[B] B) => (∀ S ⊆ Dom, #S = As →
        Passes (t o) (ψ o) η U (k + δ) (m a.1) (R' a.1) a.2 S → cost (t o) (ψ o) η U (k + δ) (m a.1) S ≤ mm ∧
          ∀ D ≠ 0, Ker (t o) (ψ o) η U (k + δ) (m a.1) S D → ∃ φ ∈ φs, ∃ f : B[X], frac U (m a.1) S D = f • φ) →
        Pn a) →
      Off (bb #Dom (k + δ) As (mm + 1) / (Fintype.card B : ℝ) ^ (mm + 1) + ε' + x) Pn := by
    rintro R' x Pn ⟨Bad, b1, b2⟩
    refine ⟨_, (Pr_or_le _ Bad).trans (add_le_add ((Pr_or_le (fun a : Θ × (R o →ₗ[B] B) =>
      ∃ S ⊆ Dom, #S = As ∧ mm + 1 ≤ cost (t o) (ψ o) η U (k + δ) (m a.1) S ∧
        Passes (t o) (ψ o) η U (k + δ) (m a.1) (R' a.1) a.2 S) _).trans (add_le_add
      (Pr_prod_le' (by unfold bb; positivity) fun θ => high_cost_chance (t := t o) (ψ := ψ o) (η := η) (U := U) (R' := R' θ) (As := As) (ρ := mm + 1)
        (hd θ) Dom (by omega)) (hlow R'))) b1),
      fun a ha => b2 a (fun h => ha (.inr h)) fun S s1 s2 s3 => ?_⟩
    have c : cost (t o) (ψ o) η U (k + δ) (m a.1) S ≤ mm :=
      not_lt.1 fun h => ha (.inl (.inl ⟨S, s1, s2, h, s3⟩))
    exact ⟨c, fun D d0 d1 => by_contra fun h => ha (.inl (.inr ⟨S, s1, s2, c, s3, D, d0, d1,
      fun φ p1 p2 => h ⟨φ, p1, p2⟩⟩))⟩
  have sub : ∀ {p : B → Prop} {E : Finset B}, As ≤ #{x ∈ Dom | p x} → E ⊆ {x ∈ Dom | p x} → #E ≤ As →
      ∃ S ⊆ Dom, #S = As ∧ E ⊆ S ∧ ∀ x ∈ S, p x := fun h1 h2 h3 =>
    let ⟨S, a, b, c⟩ := exists_subsuperset_card_eq h2 h3 h1
    ⟨S, b.trans (filter_subset _ _), c, a, fun x hx => (mem_filter.1 (b hx)).2⟩
  cases φs with
  | none =>
    refine ⟨none, by simp, fun R' _ => key R' _ _ ⟨fun _ => False, by
      rw [Pr_false fun _ h => h]; simp only [Option.isSome_none, Bool.false_eq_true, if_false]; positivity,
      fun a _ h z hz hA' => ?_⟩⟩
    obtain ⟨S, s1, s2, -, s3⟩ := sub hA' (empty_subset _) (by simp)
    obtain ⟨c, hk⟩ := h S s1 s2 ⟨z, hz, s3⟩
    obtain ⟨D, d0, d1⟩ := ker_ne (c.trans_lt (by omega))
    simpa using hk D d0 d1
  | some φ =>
    have hφ := hN φ rfl
    set p := max φ.1.natDegree (univ.sup fun i => (φ.2 i).natDegree - k) with hp
    have up : ∀ q, p ≤ q → Named (t o) (ψ o) η k q φ := fun q hq =>
      ⟨hφ.monic, (le_max_left _ _).trans hq, fun i => by
        have := ((le_sup (f := fun i => (φ.2 i).natDegree - k) (mem_univ i)).trans (le_max_right _ _)).trans hq
        omega, hφ.zero, hφ.ne⟩
    have wh : ∀ {θ S}, (∀ D ≠ 0, Ker (t o) (ψ o) η U (k + δ) (m θ) S D →
        ∃ φ' ∈ some φ, ∃ f : B[X], frac U (m θ) S D = f • φ') →
        ∀ D, Ker (t o) (ψ o) η U (k + δ) (m θ) S D → ∃ f : B[X], frac U (m θ) S D = f • φ := fun h D hD => by
      by_cases d0 : D = 0
      · exact ⟨0, by simp [d0, frac, Lagrange.interpolate_apply]; rfl⟩
      · simpa using h D d0 hD
    have gl : ∀ θ, (EuclideanDomain.gcd (m θ) φ.1).natDegree ≤ p := fun θ =>
      (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right _ _) hφ.monic.ne_zero).trans (le_max_left _ _)
    by_cases hp2 : p ≤ 2 * g - 1
    · refine ⟨some φ, by rintro _ ⟨⟩; exact up _ hp2, fun R' hR => key R' _ _
        ⟨fun a => ∃ E ∈ powersetCard e Dom, Ev (t o) (ψ o) η U (k + δ) (m a.1) (R' a.1) φ E e a.2, ?_,
          fun a ha h z hz hA' => ?_⟩⟩
      · simp only [Option.isSome_some, if_true]
        refine Pr_prod_le' (by positivity) fun θ => (union_le (powersetCard e Dom)
          (fun E => Ev (t o) (ψ o) η U (k + δ) (m θ) (R' θ) φ E e) (fun E _ => Pr_Ev (hd θ) φ E e)
          fun _ h => h).trans_eq ?_
        rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_one_div]
      have ms := fun S (s1 : S ⊆ Dom) (s2 : #S = As)
        (s3 : ∀ x ∈ S, Agrees (t o) (ψ o) η (m a.1) (R' a.1) a.2 z x (U x)) => main_step (up p le_rfl) hp (hm.monic a.1) (hm.deg a.1)
        (no_root hm hg a.1) (hR a.1) hz s3 (h S s1 s2 ⟨z, hz, s3⟩).1 (by have := gl a.1; omega)
        (wh (h S s1 s2 ⟨z, hz, s3⟩).2)
      obtain ⟨S, s1, s2, -, s3⟩ := sub hA' (empty_subset _) (by simp)
      refine ⟨φ, rfl, (ms S s1 s2 s3).1, not_le.1 fun hE => ha ?_⟩
      obtain ⟨E, e1, e2⟩ := exists_subset_card_eq hE
      obtain ⟨S, s1, s2, s4, s3⟩ := sub (E := E) hA' (fun x hx =>
        mem_filter.2 ⟨(mem_filter.1 (e1 hx)).1, (mem_filter.1 (e1 hx)).2.1⟩) (by omega)
      exact ⟨E, mem_powersetCard.2 ⟨s4.trans s1, e2⟩, (ms S s1 s2 s3).2 E s4
        (fun x hx => (mem_filter.1 (e1 hx)).2.2) e (by have := gl a.1; omega)⟩
    · set i8 := g * ((As - (k + δ) - mm + g - 1) / g) with hi
      refine ⟨none, by simp, fun R' hR => key R' _ _
        ⟨fun a => (p / 2 + 1 ≤ (EuclideanDomain.gcd (m a.1) φ.1).natDegree ∨
          i8 ≤ (EuclideanDomain.gcd (m a.1) φ.1).natDegree) ∨
          Ev (t o) (ψ o) η U (k + δ) (m a.1) (R' a.1) φ ∅ g a.2, ?_, fun a ha h z hz hA' => (ha ?_).elim⟩⟩
      · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
        refine (Pr_prod_le (Bad := fun θ => p / 2 + 1 ≤ (EuclideanDomain.gcd (m θ) φ.1).natDegree ∨
          i8 ≤ (EuclideanDomain.gcd (m θ) φ.1).natDegree) zero_le_one (by positivity) (fun _ _ => Pr_le_one _)
          fun θ hθ => (Pr_mono fun π h => h.resolve_left hθ).trans (Pr_Ev (t := t o) (ψ := ψ o) (η := η) (U := U) (R' := R' θ) (hd θ) φ ∅ g)).trans ?_
        rw [mul_one, add_comm, badCls, ← hi, mul_add, Nat.cast_add, add_div]
        refine add_le_add le_rfl ((Pr_or_le _ _).trans (add_le_add (Pr_le_of_card ?_) (Pr_le_of_card ?_)))
        · convert (cls_count hm hφ.monic.ne_zero (a := p / 2 + 1) (by omega)).trans (Nat.mul_le_mul_left c
            (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (?_ : _ < 2 * _))))
          have : φ.1.natDegree ≤ p := le_max_left _ _
          omega
        · convert (cls_count hm hφ.monic.ne_zero (a := i8) (Nat.mul_pos (by omega)
            (Nat.div_pos (by omega) (by omega)))).trans (Nat.mul_le_mul_left c (Nat.div_le_div_right hφ.degD))
      by_contra hb
      rw [not_or, not_or, not_le, not_le] at hb
      obtain ⟨S, s1, s2, -, s3⟩ := sub hA' (empty_subset _) (by simp)
      obtain ⟨j, hj⟩ := dvd_deg hm a.1 _ (EuclideanDomain.gcd_dvd_left (m a.1) φ.1)
      have h3 := hb.1.2
      rw [hj] at h3
      have h4 := (Nat.le_div_iff_mul_le (by omega)).1 (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left h3))
      rw [Nat.succ_mul, mul_comm, ← hj] at h4
      exact hb.2 ((main_step (up p le_rfl) hp (hm.monic a.1) (hm.deg a.1) (no_root hm hg a.1) (hR a.1) hz s3
        (h S s1 s2 ⟨z, hz, s3⟩).1 (by omega) (wh (h S s1 s2 ⟨z, hz, s3⟩).2)).2 ∅ (empty_subset _) (by simp) g
        (by have := hb.1.1; omega))
end ClaimLayer.LayerProofs
