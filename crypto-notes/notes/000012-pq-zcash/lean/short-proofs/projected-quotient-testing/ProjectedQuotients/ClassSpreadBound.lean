import ProjectedQuotients.ShortSampleGap
import ProjectedQuotients.DeterministicPinStep
import ProjectedQuotients.DualityDeletion
/-! The bound `spFine` for short samples: the chain of steps. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_nonneg IsGenerator)
open SampledLists (dl KK Kev Kth Kp NF rp GoThick EvThick EndThick Sat)
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d : ℕ} {x : ι → B} {U : ι → W → B} {T : Finset ι} {j w : ℕ} {e : W → ℕ} {be : W → K}

lemma ker_raw {l : ℕ} (A : Fin l → Finset K) (o : ∀ t, A t × K) (v) (N : Submodule B[X] (Vec B W)) (m : ℕ) :
    kerOn (rawPsi B e be A o) v (LvN d x U T N m) = LvN d x U T (KK N (fun t => (o t).1.1)
      (fun t i => (o t).2 ^ e i * be i) ((AEval.of B (Fin l → K) _).symm v)) m := by
  ext φ
  have : defect (rawPsi B e be A o) v φ = 0 ↔ ∀ t, PinProtocolCounts.Fit (o t).1.1 (fun i => (o t).2 ^ e i * be i)
      ((AEval.of B (Fin l → K) _).symm v t) φ := by
    rw [co_zero, defect_apply]
    refine forall_congr' fun t => ?_
    rw [map_sub, Pi.sub_apply, co_sum, co_smul, sub_eq_zero, PinProtocolCounts.Fit, mul_comm (aeval _ φ.1)]
  rw [mem_kerOn, this]
  exact ⟨fun h => ⟨h.1.1, SampledLists.mem_KK.2 ⟨h.1.2, h.2⟩⟩,
    fun h => ⟨⟨h.1, (SampledLists.mem_KK.1 h.2).1⟩, (SampledLists.mem_KK.1 h.2).2⟩⟩

lemma LvN_rank (N : Submodule B[X] (Vec B W)) (l : ℕ) : finrank B (LvN d x U T N l) = dl x U d T N l := rfl

lemma end_raw (hT : Tr x T) (hc : #T = d + j) {l : ℕ} {A : Fin l → Finset K}
    (hA : ∀ t, ∀ ξ ∈ A t, 2 ≤ (minpoly B ξ).natDegree) (θ ν n : ℕ) (N : Submodule B[X] (Vec B W)) {E : ℝ}
    (h : Col B (rawPsi B e be A) (j - 2) (1 / Fintype.card B) E) :
    Pr (fun o : ∀ t, A t × K => EndThick x U d T j θ ν N n (fun t => (o t).1.1) fun t i => (o t).2 ^ e i * be i) ≤
      (ν + 2) * (Fintype.card B / (Fintype.card B - 1)) ^ 2 * Fintype.card B ^ n * E := by
  have q := Q_gt (B := B)
  have E0 := h.1
  have hD : dl x U d T N j ≤ j := SampledLists.dl_le hT hc.ge
  obtain ⟨ν', hν⟩ : ∃ ν', ν' = min ν (min n ((n + dl x U d T N j - (θ + 1)) / 3)) := ⟨_, rfl⟩
  refine (Pr_mono ?_).trans ((end_lev (U := U) (fun o => gap_pi fun t => hA t _ (o t).1.2) hT hc N ν'
    (l0 := min j (j + 1 + ν' + θ - dl x U d T N j)) (min_le_left _ _) h).trans ?_)
  · rintro o ⟨y, h1, h0, h2, h3, i, i1, i2, i3⟩
    refine ⟨AEval.of B _ _ y, ?_⟩
    simp only [ker_raw, LinearEquiv.symm_apply_apply]
    refine ⟨?_, (rank2_iff hT hc.ge Lv_le).2 h1, fun z => i2 (le_bot_iff.1 (z ▸ LvN_mono (by omega)))⟩
    rw [ker_raw, LinearEquiv.symm_apply_apply, LvN_rank, LvN_rank]
    omega
  · have : (ν' : ℝ) ≤ ν := by exact_mod_cast (by omega : ν' ≤ ν)
    have := pow_le_pow_right₀ q.le
      (show max ν' (2 * ν' - (j - min j (j + 1 + ν' + θ - dl x U d T N j))) ≤ n by omega)
    gcongr

variable (d x U T j e be) in
/-- the factors of `𝖤'`, one a step -/
def Ch (θ : ℕ) : (l : ℕ) → (Fin l → Finset K) → Submodule B[X] (Vec B W) → ℝ → Prop
  | 0, _, _, E => 1 ≤ E
  | l + 1, A, N, E => Col B (rawPsi B e be A) (j - 2) (1 / Fintype.card B) E ∧
      ∃ s E' : ℝ, 0 ≤ E' ∧ s * E' ≤ E ∧ (GoThick x U d T j θ N → Ex (fun o : A 0 × K =>
        (1 / Fintype.card B : ℝ) ^ rp x U d T j N o.1.1 fun i => o.2 ^ e i * be i) ≤ s) ∧
      ∀ ξ ∈ A 0, ∀ N', (∀ ζ : K, minpoly B ξ ≠ minpoly B ζ → Sat N ζ → Sat N' ζ) →
        Ch θ l (fun t => A t.succ) N' E'

theorem chain (hT : Tr x T) (hc : #T = d + j) {θ : ℕ} (hθ : finrank B K ≤ θ) (ν : ℕ) :
    ∀ (l : ℕ) (A : Fin l → Finset K) (N : Submodule B[X] (Vec B W)) (n : ℕ) (E : ℝ),
      (∀ t, ∀ ξ ∈ A t, 2 ≤ (minpoly B ξ).natDegree) → Ch d x U T j e be θ l A N E →
      Pr (fun o : ∀ t, A t × K => EvThick x U d T j θ ν N n (fun t => (o t).1.1) fun t i => (o t).2 ^ e i * be i) ≤
        (l + 1) * (ν + 2) * (Fintype.card B / (Fintype.card B - 1)) ^ (l + 2) * Fintype.card B ^ n * E := by
  have : Module.Finite B K := Module.Finite.of_finite
  have q1 := Q_gt (B := B)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Fintype.card B := ⟨_, rfl⟩
  rw [← hq] at q1 ⊢
  have q2 : 0 < q - 1 := by linarith
  have t1 : 1 + 1 / q ≤ q / (q - 1) := by
    rw [le_div_iff₀ q2]; field_simp; nlinarith
  have t2 : 1 ≤ q / (q - 1) := le_trans (le_add_of_nonneg_right (by positivity)) t1
  have n0 : (0 : ℝ) ≤ ν := by positivity
  intro l
  induction l with
  | zero =>
    intro A N n E _ hE
    exact (PolyMultLevels.Pr_le_one _).trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by simp; linarith) (one_le_pow₀ t2)) (one_le_pow₀ q1.le)) hE)
  | succ l ih =>
    rintro A N n E hA ⟨hcol, s, E', E0, hs, hgo, hch⟩
    have E1 := hcol.1
    have p1 := end_raw (U := U) hT hc hA θ ν n N hcol
    rw [← hq] at p1 hgo
    choose N1 n1 n2 using SampledLists.step_pin (v := U) hT hc.ge ν hθ N
    obtain ⟨cS, hcS⟩ : ∃ cS : ℝ, cS = (l + 1) * (ν + 2) * (q / (q - 1)) ^ (l + 2) := ⟨_, rfl⟩
    rw [← hcS] at ih
    have cs : 0 ≤ cS := by rw [hcS]; positivity
    refine (Pr_mono fun o h => n2 _ _ _ _ n rfl rfl h).trans ((PolyMultLevels.Pr_or_le _ _).trans ((add_le_add p1
      (show _ ≤ cS * (1 + 1 / q) * q ^ n * E from ?_)).trans ?_))
    swap
    · rw [← add_mul, ← add_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) E1
      push_cast
      have u1 : (q / (q - 1)) ^ 2 ≤ (q / (q - 1)) ^ (l + 1 + 2) := pow_le_pow_right₀ t2 (by omega)
      have u2 : (q / (q - 1)) ^ (l + 2) * (1 + 1 / q) ≤ (q / (q - 1)) ^ (l + 1 + 2) := by
        rw [show l + 1 + 2 = l + 2 + 1 by omega, pow_succ _ (l + 2)]; gcongr
      have u3 := mul_le_mul_of_nonneg_left u1 (show (0 : ℝ) ≤ ν + 2 by positivity)
      have u4 := mul_le_mul_of_nonneg_left u2 (show (0 : ℝ) ≤ (l + 1) * (ν + 2) by positivity)
      rw [hcS]
      linarith
    by_cases g : GoThick x U d T j θ N
    swap
    · rw [Pr_false fun _ h => g h.1]; positivity
    have rest : ∀ N' k, Ch d x U T j e be θ l (fun t => A t.succ) N' E' →
        Pr (fun o : ∀ t : Fin l, A t.succ × K => ∃ n', n' + k = n ∧ EvThick x U d T j θ ν N' n'
          (fun t => (o t).1.1) fun t i => (o t).2 ^ e i * be i) ≤ cS * q ^ n * E' * (1 / q) ^ k := fun N' k h => by
      by_cases hk : k ≤ n
      swap
      · rw [Pr_false fun _ ⟨_, a, _⟩ => by omega]; positivity
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hk
      refine (Pr_mono fun _ ⟨n'', a, b⟩ => (show n'' = n' by omega) ▸ b).trans
        ((ih (fun t => A t.succ) N' n' E' (fun t => hA t.succ) h).trans (le_of_eq ?_))
      rw [one_div_pow, pow_add]; field_simp
    rw [Prs_eq, Exs_cons]
    refine (Exs_mono (g := fun o : A 0 × K => cS * (1 + 1 / q) * q ^ n * E' *
      (1 / q) ^ rp x U d T j N o.1.1 fun i => o.2 ^ e i * be i) fun o => ?_).trans ?_
    · have sF : ∀ ζ : K, minpoly B o.1.1 ≠ minpoly B ζ → Sat N ζ →
          Sat (NF N o.1.1 fun i => o.2 ^ e i * be i) ζ := fun ζ a b => (b.inf a 0 1).inf a _ 0
      have s1 : ∀ ζ : K, minpoly B o.1.1 ≠ minpoly B ζ → Sat N ζ →
          Sat (N1 o.1.1 fun i => o.2 ^ e i * be i) ζ := by
        rcases n1 o.1.1 (fun i => o.2 ^ e i * be i) with h | ⟨y, h⟩ <;> rw [h]
        exacts [sF, fun ζ a b => b.inf a _ _]
      have := add_le_add (rest _ (rp x U d T j N o.1.1 fun i => o.2 ^ e i * be i) (hch _ o.1.2 _ s1))
        (rest _ ((rp x U d T j N o.1.1 fun i => o.2 ^ e i * be i) + 1) (hch _ o.1.2 _ sF))
      refine (Prs_eq _).ge.trans ((Pr_mono fun o' h => ?_).trans ((PolyMultLevels.Pr_or_le _ _).trans
        (this.trans (le_of_eq (by ring)))))
      simpa only [Fin.cons_zero, Fin.cons_succ] using h.2
    · rw [Exs_mul, mul_assoc _ E']
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_left (hgo g) E0).trans (by rwa [mul_comm])

lemma c0_eq (hw : 0 < w) : ((w - 1 : ℕ) : ℝ) / Fintype.card K + (1 / Fintype.card B) ^ finrank B K =
    w / Fintype.card K := by
  have : Module.Finite B K := Module.Finite.of_finite
  rw [one_div_pow, ← Nat.cast_pow, ← Module.card_eq_pow_finrank, ← add_div, Nat.cast_pred hw]; simp

lemma mean_thick (hT : Tr x T) (hc : #T = d + j) (hw : 0 < w) (he : ∀ i, e i < w) {N : Submodule B[X] (Vec B W)}
    {ξ : K} (h : dl x U d T (N ⊓ Kev B e be ξ) j + 2 * finrank B K ≤ dl x U d T N j) :
    Ex (fun a : K => (1 / Fintype.card B : ℝ) ^ rp x U d T j N ξ fun i => a ^ e i * be i) ≤ w / Fintype.card K := by
  have h1 := SampledLists.step_mean hT hc.ge he N ξ h
  have h2 := Ex_cast fun a : K => (1 / Fintype.card B : ℚ) ^ rp x U d T j N ξ fun i => a ^ e i * be i
  push_cast at h2
  rw [h2]
  refine ((Rat.cast_le (K := ℝ)).2 h1).trans ?_
  push_cast
  rw [← add_div, Nat.cast_pred hw]; simp

variable (d x U T j e be) in
/-- at a thick state all but `δs` fresh generators are good -/
def Good (θ δs : ℕ) : Prop := ∀ N, GoThick x U d T j θ N → ∃ f : K[X], f ≠ 0 ∧ f.natDegree ≤ δs ∧
  ∀ ξ, finrank B K ≤ (minpoly B ξ).natDegree → f.eval ξ ≠ 0 → Sat N ξ →
    dl x U d T (N ⊓ Kev B e be ξ) j + 2 * finrank B K ≤ dl x U d T N j

lemma dp_gen {ξ : K} {c : ℕ} (h : c ≤ (minpoly B ξ).natDegree) : PinProtocolCounts.Gen B ξ c := fun G hG hd =>
  Ne.isUnit fun z => absurd (h.trans (natDegree_le_of_dvd (minpoly.dvd B _ z) hG)) (by omega)

lemma kappa_pk {c : ℕ} (h : 2 ≤ c) : 2 * c * c ≤ 2 * c ^ 2 - 2 * c + 2 * c ∧ c ≤ 2 * c ^ 2 - 2 * c := by
  have : 2 * c ≤ c ^ 2 := by nlinarith
  have : 2 * c * c = 2 * c ^ 2 := by ring
  omega

variable (hT : Tr x T) (hc : #T = d + j) (h2 : 2 ≤ finrank B K)
  (hb : ∀ t, LinearIndependent B fun i : {i // e i = t} => be i.1)
include hT hc h2 hb
lemma good_un (hi : Function.Injective e) (δs : ℕ) : Good d x U T j e be (2 * finrank B K - 2) δs := by
  intro N g
  have hb' : ∀ i, be i ≠ 0 := fun i => LinearIndependent.ne_zero (⟨i, rfl⟩ : {i' // e i' = e i}) (hb (e i))
  exact ⟨1, one_ne_zero, by simp, fun ξ h _ s => SampledLists.thick_unpacked hT hc.ge hi hb' h2 h s g⟩
lemma good_pk : Good d x U T j e be (2 * finrank B K ^ 2 - 2 * finrank B K) j := fun N g => by
  obtain ⟨f, f1, f2, f3⟩ := SampledLists.thick_packed hb hT hc.ge rfl h2 (kappa_pk h2).1 g
  exact ⟨f, f1, f2, fun ξ h z _ => f3 ξ (dp_gen h) z⟩

variable (hw : 0 < w) (he : ∀ i, e i < w) {θ δs : ℕ} (hg : Good d x U T j e be θ δs)
include hw he hg
lemma step_le {A : Finset K} {N : Submodule B[X] (Vec B W)} {g : B[X]} (g0 : g ≠ 0) {a : ℕ} (ha : g.natDegree ≤ a)
    (hA : ∀ ξ ∈ A, finrank B K ≤ (minpoly B ξ).natDegree ∧ (aeval ξ g ≠ 0 → Sat N ξ)) (go : GoThick x U d T j θ N) :
    Ex (fun o : A × K => (1 / Fintype.card B : ℝ) ^ rp x U d T j N o.1.1 fun i => o.2 ^ e i * be i) ≤
      (δs + a : ℕ) / #A + w / Fintype.card K := by
  have q := Q_gt (B := B)
  obtain ⟨f, f1, f2, f3⟩ := hg N go
  refine le_trans ?_ (add_le_add (Prs_root A (f := f * g.map (algebraMap B K)) (mul_ne_zero f1 (by simpa))
    (natDegree_mul_le.trans (add_le_add f2 (natDegree_map_le.trans ha)))) le_rfl)
  refine Exs_step _ _ (by positivity) (fun o => ?_) fun ξ h => ?_
  · exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; exact q.le)
  rw [eval_mul, eval_map_algebraMap, mul_eq_zero, not_or] at h
  have := mean_thick hT hc hw he (f3 _ (hA _ ξ.2).1 h.1 ((hA _ ξ.2).2 h.2))
  dsimp only
  exact this

lemma ch_cl : ∀ (l : ℕ) (A : Fin l → Finset K) (N : Submodule B[X] (Vec B W)) (E : ℝ),
    (∀ t, ∀ ξ ∈ A t, finrank B K ≤ (minpoly B ξ).natDegree ∧ Sat N ξ) →
    (∀ t t', t ≠ t' → ∀ ξ ∈ A t, ∀ ξ' ∈ A t', minpoly B ξ ≠ minpoly B ξ') →
    (∀ r r' : Fin l → ℕ, ∑ t, r' t ≤ j - 2 → (∀ t, r t = r' t ∨ r t = δs) →
      ∏ t, ((r t : ℝ) / #(A t) + w / Fintype.card K) ≤ E) → Ch d x U T j e be θ l A N E := by
  have q := Q_gt (B := B)
  have kp : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  intro l
  induction l with
  | zero => exact fun A N E _ _ hE => by simpa [Ch] using hE 0 0 (by simp) (by simp)
  | succ l ih =>
    intro A N E hA hX hE
    have hcol : Col B (rawPsi B e be A) (j - 2) (1 / Fintype.card B) E :=
      col_cl he hb (fun t ξ h => (hA t ξ h).1) hX (by positivity)
        (by rw [div_le_one (by positivity)]; exact q.le) fun r hr => by
          rw [c0_eq hw]; exact hE r r hr fun _ => .inl rfl
    have s1 : (0 : ℝ) < δs / #(A 0) + w / Fintype.card K := by positivity
    refine ⟨hcol, _, E / (δs / #(A 0) + w / Fintype.card K), div_nonneg hcol.1 s1.le,
      (mul_div_cancel₀ _ s1.ne').le, fun go => step_le hT hc h2 hb hw he hg (a := 0) one_ne_zero (by simp)
        (fun ξ h => ⟨(hA 0 ξ h).1, fun _ => (hA 0 ξ h).2⟩) go, fun ξ hξ N' hN =>
      ih _ _ _ (fun t ζ h => ⟨(hA _ ζ h).1, hN ζ (hX 0 _ (Fin.succ_ne_zero t).symm _ hξ _ h) (hA _ ζ h).2⟩)
        (fun t t' z => hX _ _ fun y => z (Fin.succ_injective _ y)) fun r r' a b => ?_⟩
    have := hE (Fin.cons δs r) (Fin.cons 0 r') (by simpa [Fin.sum_univ_succ] using a)
      (Fin.forall_fin_succ.2 ⟨.inr rfl, b⟩)
    rw [Fin.prod_univ_succ] at this
    rw [le_div_iff₀' s1]; exact this

lemma ch_one (hj : j - 2 ≤ δs) {a : ℕ} : ∀ (l : ℕ) (A : Fin l → Finset K) (N : Submodule B[X] (Vec B W))
    (g : B[X]) (h : ℕ), (∀ t, #(A t) = a) → (∀ t, ∀ ξ ∈ A t, finrank B K ≤ (minpoly B ξ).natDegree) →
    g ≠ 0 → g.natDegree ≤ finrank B K * h → (∀ ζ : K, aeval ζ g ≠ 0 → Sat N ζ) →
    Ch d x U T j e be θ l A N
      (∏ t ∈ range l, (((δs + finrank B K * (h + t) : ℕ) : ℝ) / a + w / Fintype.card K)) := by
  have : Module.Finite B K := Module.Finite.of_finite
  have q := Q_gt (B := B)
  intro l
  induction l with
  | zero => exact fun A N g h _ _ _ _ _ => by simp [Ch]
  | succ l ih =>
    intro A N g h ha hA g0 g1 hS
    have hcol := col_one (db := j - 2) he hb rfl hA ha (ω := 1 / Fintype.card B) (by positivity)
      (by rw [div_le_one (by positivity)]; exact q.le)
    rw [c0_eq hw] at hcol
    refine ⟨⟨prod_nonneg fun _ _ => by positivity, fun b b0 hd => (hcol.2 b b0 hd).trans ?_⟩, _, _,
      prod_nonneg fun _ _ => by positivity, ?_, fun go => step_le hT hc h2 hb hw he hg g0 g1
        (fun ξ k => ⟨hA 0 ξ k, hS ξ⟩) go, fun ξ hξ N' hN =>
      ih _ N' (g * minpoly B ξ) (h + 1) (fun t => ha _) (fun t => hA _) (mul_ne_zero g0 (minp_ne _))
        (natDegree_mul_le.trans (by
          have := minpoly.natDegree_le (A := B) ξ
          rw [mul_add]; omega)) fun ζ z => ?_⟩
    · unfold Eone
      gcongr with t
      omega
    · rw [prod_range_succ', mul_comm, ha]
      simp only [add_assoc, add_comm 1, add_zero, le_refl]
    · rw [map_mul, mul_ne_zero_iff] at z
      exact hN ζ (fun y => z.2 (y ▸ minpoly.aeval B ζ)) (hS ζ z.1)

omit hT hc hb hw he hg in
theorem sp_of_ch (hθ : finrank B K ≤ θ) {l : ℕ} {A : Fin l → Finset K}
    (hA : ∀ t, ∀ ξ ∈ A t, finrank B K ≤ (minpoly B ξ).natDegree) {E : ℝ} (E0 : 0 ≤ E)
    (h : ∀ T, Tr x T → #T = d + j → Ch d x U T j e be θ l A ⊤ E) (ν : ℕ) :
    Sp d x U (rawPsi B e be A) j ν (spFine (Fintype.card B) l θ j ν E) := by
  have q := Q_gt (B := B)
  have q2 : (0 : ℝ) < Fintype.card B - 1 := by linarith
  refine ⟨by unfold spFine; positivity, fun T hT hc => (Pr_mono ?_).trans
    (chain hT hc hθ ν l A ⊤ _ E (fun t ξ k => h2.trans (hA t ξ k)) (h T hT hc))⟩
  rintro o ⟨v, k1, k2⟩
  have e1 : VS d x U T = LvN d x U T ⊤ j := by
    rw [← Part_eq (N := ⊤) hc, Part, Submodule.restrictScalars_top, inf_top_eq]
  have r := VS_rank (U := U) hT (show d ≤ #T by omega)
  rw [e1] at r
  rw [e1, ker_raw] at k1 k2
  rw [LvN_rank] at r
  rw [LvN_rank, LvN_rank] at k1
  exact ⟨_, (rank2_iff hT hc.ge Lv_le).1 k2, k1, by omega, by omega⟩
end ProjQuotientTest
