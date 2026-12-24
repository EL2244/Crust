import Support.PinStepMean
import Support.EndBound

/-! The bound on `SpT`: induction on the pins; the unpacked case with shared roots. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F ι R K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  [Field K] [Algebra F K] [Fintype K]
  {x : ι → F} {v : ι → R → F} {κ : ℕ} {T : Finset ι} {m : ℕ}

/-- N is saturated at the place of ξ -/
def Sat (N : Submodule F[X] (PG F R)) (ξ : K) : Prop := ∀ π, minpoly F ξ • π ∈ N → π ∈ N

lemma Sat.inf {N : Submodule F[X] (PG F R)} {ξ ξ0 : K} (h : Sat N ξ) (hx : minpoly F ξ0 ≠ minpoly F ξ)
    (φ y) : Sat (N ⊓ Kth F ξ0 φ y) ξ := fun π hπ => ⟨h π hπ.1, by
  have : Module.Finite F K := Module.Finite.of_finite
  have u : aeval ξ0 (minpoly F ξ) ≠ 0 := fun e => hx (minpoly.eq_of_irreducible_of_monic
    (minpoly.irreducible (.of_finite F _)) e (minpoly.monic (.of_finite F _))).symm
  have : Fit ξ0 φ y (minpoly F ξ • π) := hπ.2
  simp only [Fit, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_mul, Prod.smul_fst,
    mul_left_comm _ (aeval ξ0 (minpoly F ξ)), ← mul_sum] at this
  exact mul_left_cancel₀ u this⟩

lemma coeff_div {M f : F[X]} (hM : M ≠ 0) {D k : ℕ} (hD : D ≤ M.natDegree)
    (h : ∀ n, k ≤ n → (M * f).coeff n = 0) (n : ℕ) (hn : k ≤ n + D) : f.coeff n = 0 := by
  by_cases f0 : f = 0
  · simp [f0]
  refine coeff_eq_zero_of_natDegree_lt (lt_of_not_ge fun e => mul_ne_zero hM f0
    (leadingCoeff_eq_zero.1 (h _ ?_)))
  rw [natDegree_mul hM f0]; omega

theorem thick_un (hT : Tr x T) (hc : κ + m ≤ T.card) {e : R → ℕ} {be : R → K} (he : Function.Injective e)
    (hb : ∀ i, be i ≠ 0) {D : ℕ} (hD : 2 ≤ D) {ξ : K} (hξ : D ≤ (minpoly F ξ).natDegree) {N}
    (hS : Sat N ξ) (g : Go x v κ T m (2 * D - 2) N) :
    dl x v κ T (N ⊓ Kev F e be ξ) m + 2 * D ≤ dl x v κ T N m := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  obtain ⟨N', h0, i1, i2, a1, a2, a3, a4, a5, a6⟩ := g
  have s1 := dl_sub (v := v) hT hc (Nat.sub_le m D) h0
  have s2 : dl x v κ T N' (m - D) + 2 * D ≤ dl x v κ T N' m := by
    by_cases c : i2 + D ≤ m
    · have := dl_twos hT (l := m - D) (a5.mono (Lv_mono (by omega) le_rfl)) D (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    · have := dl_rank1 hT a3 (j := m - D) (by omega) fun r => a4 (r.mono (Lv_mono (by omega) le_rfl))
      omega
  have irr := minpoly.irreducible (A := F) (x := ξ) (.of_finite F _)
  have s3 : dl x v κ T (N ⊓ Kev F e be ξ) m ≤ dl x v κ T N (m - D) := by
    have := Lv_fin (v := v) (N := N) (κ := κ) hT (j := m - D) (by omega)
    refine le_trans (Submodule.finrank_mono fun π h => ?_) (Submodule.finrank_map_le
      ((LinearMap.lsmul F[X] (PG F R) (minpoly F ξ)).restrictScalars F) _)
    obtain ⟨⟨v1, v2, v3⟩, n1, n2⟩ := h
    obtain ⟨k1, k2⟩ := mem_Kev.1 n2
    obtain ⟨p, hp⟩ := minpoly.dvd F ξ k1
    choose g hg using fun i => minpoly.dvd F ξ (p := π.2 i) (by
      have := k2 (e i)
      simp only [he.eq_iff, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at this
      exact (mul_eq_zero.1 this).resolve_left (hb i))
    have E : minpoly F ξ • (p, g) = π := Prod.ext hp.symm (funext fun i => (hg i).symm)
    refine ⟨(p, g), ⟨⟨fun n hn => coeff_div irr.ne_zero hξ (hp ▸ v1) n (by omega),
      fun i n hn => coeff_div irr.ne_zero hξ (hg i ▸ v2 i) n (by omega), fun s hs i => ?_⟩,
      hS _ (E ▸ n1)⟩, E⟩
    have u : (minpoly F ξ).eval (x s) ≠ 0 := fun z => by
      have : (minpoly F ξ).natDegree = 1 := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root irr z)
      omega
    have := v3 s hs i
    rw [hp, hg, eval_mul, eval_mul, mul_assoc] at this
    exact mul_left_cancel₀ u this
  omega

theorem strata_roots_ind (hT : Tr x T) (hc : T.card = κ + m) {w : ℕ} {e : R → ℕ} {be : R → K}
    (he : ∀ i, e i < w) (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1) {D θ δs : ℕ}
    (hK : finrank F K = D) (hD : 2 ≤ D) (hθ : D ≤ θ)
    (hs : ∀ (A : Finset K) N, (∀ ξ ∈ A, D ≤ (minpoly F ξ).natDegree ∧ Sat N ξ) → Go x v κ T m θ N →
      Pr (fun ξ : A => ¬ dl x v κ T (N ⊓ Kev F e be ξ.1) m + 2 * D ≤ dl x v κ T N m) ≤ δs / A.card) :
    ∀ (l : ℕ) (A : Fin l → Finset K) (N) (n : ℕ) (E : ℚ),
      (∀ j, ∀ ξ ∈ A j, D ≤ (minpoly F ξ).natDegree ∧ Sat N ξ) →
      (∀ j j', j ≠ j' → ∀ ξ ∈ A j, ∀ ξ' ∈ A j', minpoly F ξ ≠ minpoly F ξ') →
      (∀ δ δ' : Fin l → ℕ, ∑ j, δ' j ≤ m - 2 → (∀ j, δ j = δ' j ∨ δ j = δs) →
        ∏ j, ((δ j : ℚ) / (A j).card + (((w - 1 : ℕ) : ℚ) / Fintype.card K + 1 / Fintype.card K)) ≤ E) →
      Pr (fun ω : ∀ j, A j × K => Ev x v κ T m θ N n (fun j => (ω j).1.1)
        fun j i => (ω j).2 ^ e i * be i) ≤ cS (Fintype.card F) l m * Fintype.card F ^ n * E := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  have q1 : (1 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have kp : (0 : ℚ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  set q : ℚ := (Fintype.card F : ℚ) with hq
  have q2 : 0 < q - 1 := by linarith
  have t1 : 1 + 1 / q ≤ q / (q - 1) := by
    rw [le_div_iff₀ q2]; field_simp; nlinarith
  have t2 : 1 ≤ q / (q - 1) := le_trans (le_add_of_nonneg_right (by positivity)) t1
  set c : ℚ := ((w - 1 : ℕ) : ℚ) / Fintype.card K + 1 / Fintype.card K with hcc
  have c0 : 0 < c := by positivity
  clear_value c q
  intro l
  induction l with
  | zero =>
    intro A N n E _ _ hE
    have := hE 0 0 (by simp) (by simp)
    refine (Pr_le_one _).trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ?_
      (one_le_pow₀ q1.le)) (by simpa using this))
    unfold cS
    rw [← hq]
    exact one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ t2)
  | succ l ih =>
    intro A N n E hG hX hE
    have E0 : 0 ≤ E := le_trans (prod_nonneg fun _ _ => add_nonneg (by positivity) c0.le)
      (hE 0 0 (by simp) fun _ => .inl rfl)
    have hA : Pairwise fun j j' => Disjoint (A j) (A j') := fun j j' h =>
      disjoint_left.2 fun ξ a b => hX j j' h ξ a ξ b rfl
    have p1 := pin_end_lemma (v := v) hT hc N n (fun (ω : ∀ j, A j × K) j => (ω j).1.1)
      (fun ω j i => (ω j).2 ^ e i * be i) hK hD (fun ω => sep_of (fun j => (hG j _ (ω j).1.2).1)
        fun j j' h => by_contra fun z => hX j j' z _ (ω j).1.2 _ (ω j').1.2 h) E0 fun b b0 hd => by
      obtain ⟨t, ht⟩ := pk_ne' he hb b0
      refine (prod_mom' (O := fun j => A j × K)
        (fun j o => ∑ i, o.2 ^ e i * be i * aeval o.1.1 (b i) = 0) (by positivity) _ fun j => ?_).trans
        (hE _ _ ((roots_sum A hA ht).trans (pk_deg _ _ hd t)) fun _ => .inl rfl)
      have := node_two (e := fun i => ((⟨e i, he i⟩ : Fin w), i)) (be := be) (b := b) (A j) t
      rw [Pr_sub _ fun a => (pk _ be b t).eval a = 0] at this
      rw [hcc, ← add_assoc]
      exact add_le_add this le_rfl
    choose N1 n1 n2 using step (v := v) hT hc.ge (hK.le.trans hθ) N
    set s0 : ℚ := δs / (A 0).card + c with hs0
    have s1 : 0 < s0 := by positivity
    have cs : 0 ≤ cS (Fintype.card F) l m := by unfold cS; rw [← hq]; positivity
    rw [← hq] at p1
    refine (Pr_mono fun ω h => n2 _ _ _ _ n rfl rfl h).trans ((Pr_or p1 (show _ ≤
      cS (Fintype.card F) l m * q ^ n * (E / s0) * (1 + 1 / q) * s0 from ?_)).trans ?_)
    swap
    · rw [mul_right_comm _ _ s0, mul_assoc _ _ s0, div_mul_cancel₀ _ s1.ne', mul_right_comm _ E,
        mul_right_comm _ (q ^ n) (1 + 1 / q), ← add_mul, ← add_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) E0
      unfold cS
      rw [← hq]
      push_cast
      have u1 : (q / (q - 1)) ^ 2 ≤ (q / (q - 1)) ^ (l + 1 + 2) := pow_le_pow_right₀ t2 (by omega)
      have u2 : (q / (q - 1)) ^ (l + 2) * (1 + 1 / q) ≤ (q / (q - 1)) ^ (l + 1 + 2) := by
        rw [show l + 1 + 2 = l + 2 + 1 by omega, pow_succ _ (l + 2)]; gcongr
      have u3 := mul_le_mul_of_nonneg_left u1 (show (0 : ℚ) ≤ 1 + (m + 1).choose 2 by positivity)
      have u4 := mul_le_mul_of_nonneg_left u2
        (show (0 : ℚ) ≤ (l + 1) * (1 + (m + 1).choose 2) by positivity)
      linarith
    by_cases g : Go x v κ T m θ N
    swap
    · rw [Pr_false fun _ h => g h.1]; positivity
    have rest : ∀ N' k, (∀ j : Fin l, ∀ ξ ∈ A j.succ, Sat N' ξ) →
        Pr (fun ω : ∀ j : Fin l, A j.succ × K => ∃ n', n' + k = n ∧ Ev x v κ T m θ N' n'
          (fun j => (ω j).1.1) fun j i => (ω j).2 ^ e i * be i) ≤
        cS (Fintype.card F) l m * q ^ n * (E / s0) * (1 / q) ^ k := fun N' k h => by
      by_cases hk : k ≤ n
      swap
      · rw [Pr_false fun _ ⟨_, a, _⟩ => by omega]; positivity
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hk
      refine (Pr_mono fun _ ⟨n'', a, b⟩ => (show n'' = n' by omega) ▸ b).trans
        ((ih (fun j => A j.succ) N' n' (E / s0) (fun j ξ a => ⟨(hG _ ξ a).1, h j ξ a⟩)
          (fun j j' z => hX _ _ fun y => z (Fin.succ_injective _ y)) fun δ δ' a b => ?_).trans
          (le_of_eq ?_))
      · have := hE (Fin.cons δs δ) (Fin.cons 0 δ') (by simpa [Fin.sum_univ_succ] using a)
          (Fin.forall_fin_succ.2 ⟨.inr rfl, b⟩)
        rw [Fin.prod_univ_succ] at this
        rw [le_div_iff₀' s1]; exact this
      · rw [one_div_pow, pow_add]; field_simp
    rw [← Pr_equiv (Fin.consEquiv fun j => A j × K), Pr_eq_Ex, Ex_prod]
    refine (Ex_mono (g := fun o : A 0 × K => cS (Fintype.card F) l m * q ^ n * (E / s0) * (1 + 1 / q) *
      (1 / q) ^ rp x v κ T m N o.1.1 fun i => o.2 ^ e i * be i) fun o => ?_).trans ?_
    · have sat : ∀ (N' : Submodule F[X] (PG F R)) φ y, (∀ j : Fin l, ∀ ξ ∈ A j.succ, Sat N' ξ) →
          ∀ j : Fin l, ∀ ξ ∈ A j.succ, Sat (N' ⊓ Kth F o.1.1 φ y) ξ := fun N' φ y h j ξ a =>
        (h j ξ a).inf (hX _ _ (Fin.succ_ne_zero j).symm _ o.1.2 _ a) φ y
      have sN : ∀ j : Fin l, ∀ ξ ∈ A j.succ, Sat N ξ := fun j ξ a => (hG _ ξ a).2
      have sF : ∀ j : Fin l, ∀ ξ ∈ A j.succ, Sat (NF N o.1.1 fun i => o.2 ^ e i * be i) ξ := sat _ (fun i => o.2 ^ e i * be i) 0 (sat _ 0 1 sN)
      have s1 : ∀ j : Fin l, ∀ ξ ∈ A j.succ, Sat (N1 o.1.1 fun i => o.2 ^ e i * be i) ξ := by
        rcases n1 o.1.1 (fun i => o.2 ^ e i * be i) with h | ⟨y, h⟩ <;> rw [h]
        exacts [sF, sat _ _ _ sN]
      have := Pr_or (rest _ (rp x v κ T m N o.1.1 fun i => o.2 ^ e i * be i) s1)
        (rest _ ((rp x v κ T m N o.1.1 fun i => o.2 ^ e i * be i) + 1) sF)
      refine (Pr_eq_Ex _).ge.trans ((Pr_mono fun ω h => ?_).trans (this.trans (le_of_eq (by ring))))
      simpa only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ] using h.2
    rw [Ex_mul, Ex_prod]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ (add_le_add (hs (A 0) N (hG 0) g) (Ex_const_le (Ω := A 0) c0.le))
    rw [Pr_eq_Ex, ← Ex_add]
    refine Ex_mono fun ξ => ?_
    by_cases h : dl x v κ T (N ⊓ Kev F e be ξ.1) m + 2 * D ≤ dl x v κ T N m
    · rw [ite_eq_right (not_not.2 h), zero_add, hcc, hq]
      exact step_mean hT hc.ge he N ξ.1 (by rwa [hK])
    · rw [ite_eq_left h]
      refine le_trans ((Ex_mono fun a => ?_).trans (Ex_const_le zero_le_one)) (le_add_of_nonneg_right c0.le)
      exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; exact q1.le)

lemma sep_places {p D : ℕ} (hK : finrank F K = D) (hD : 2 ≤ D) (A : Fin p → Finset K)
    (hN : ∀ j, 0 < (A j).card) (hS : ∀ ξ : Fin p → K, (∀ j, ξ j ∈ A j) → Sep F ξ D) :
    (∀ j, ∀ ξ ∈ A j, D ≤ (minpoly F ξ).natDegree) ∧
    ∀ j j', j ≠ j' → ∀ ξ ∈ A j, ∀ ξ' ∈ A j', minpoly F ξ ≠ minpoly F ξ' := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  choose z hz using fun j => card_pos.1 (hN j)
  have up : ∀ (z : Fin p → K) j, (∀ j, z j ∈ A j) → ∀ ξ ∈ A j, ∀ i, Function.update z j ξ i ∈ A i :=
    fun z j h ξ a i => by
      by_cases e : i = j
      · subst e; simpa using a
      · rw [Function.update_of_ne e]; exact h i
  refine ⟨fun j ξ a => ?_, fun j j' n ξ a ξ' a' e => ?_⟩
  · refine le_trans (Nat.le_mul_of_pos_right _ (card_pos.2 ⟨j, ?_⟩))
      (hS _ (up z j hz ξ a) _ (minpoly.ne_zero (.of_finite F ξ)))
    simp
  · have h := (hS _ (up _ j (up z j' hz ξ' a') ξ a) _ (minpoly.ne_zero (.of_finite F ξ))).trans
      ((minpoly.natDegree_le ξ).trans hK.le)
    have := (Nat.mul_le_mul_left D (one_lt_card.2 ⟨j, by simp, j', by
      simp [Function.update_of_ne n.symm, e], n⟩)).trans h
    omega

lemma sp_ev (hT : Tr x T) (hc : T.card = κ + m) {J : Type} [Fintype J] {ξ : J → K} {φ : J → R → K}
    {ρ θ n : ℕ} (h1 : ρ ≤ n) (h2 : 3 * ρ + θ + 1 ≤ n + m) (h : SpT x v κ T m ρ ξ φ) :
    Ev x v κ T m θ ⊤ n ξ φ := by
  obtain ⟨y, a, b⟩ := h
  have := dl_le (v := v) (N := ⊤) hT hc.ge
  exact ⟨y, a, by omega, by omega⟩

/-- Unpacked rows, strata: the roots are shared -/
theorem strata_roots_unpacked (hT : Tr x T) (hc : T.card = κ + m) {w p D ρ X : ℕ} {e : R → ℕ} {be : R → K}
    (he : ∀ i, e i < w) (hi : Function.Injective e) (hb : ∀ i, be i ≠ 0) (hK : finrank F K = D)
    (hD : 2 ≤ D) (hp : 0 < p) (hw : 0 < w) (A : Fin p → Finset K) (hN : ∀ j, 0 < (A j).card)
    (hS : ∀ ξ : Fin p → K, (∀ j, ξ j ∈ A j) → Sep F ξ D) (h1 : ρ ≤ X) (h2 : 3 * ρ + 2 * D ≤ X + m + 1) :
    Pr (fun ω : ∀ j, A j × K => SpT x v κ T m ρ (fun j => (ω j).1.1) fun j i => (ω j).2 ^ e i * be i) ≤
      cS (Fintype.card F) p m * Fintype.card F ^ X *
        Ecal (fun j => (A j).card) (m - 2) (w / Fintype.card K) := by
  obtain ⟨a, b⟩ := sep_places hK hD A hN hS
  refine (Pr_mono fun ω => sp_ev hT hc (θ := 2 * D - 2) h1 (by omega)).trans
    (strata_roots_ind hT hc he (fun t => ?_) (δs := 0) hK hD (by omega) (fun A N h g => ?_) p A ⊤ X _
      (fun j ξ h => ⟨a j ξ h, fun _ _ => trivial⟩) b fun δ δ' c d => ?_)
  · have : Subsingleton {l // e l = t} := ⟨fun a b => Subtype.ext (hi (a.2.trans b.2.symm))⟩
    exact linearIndependent_subsingleton_index_iff _ |>.2 fun l => hb _
  · rw [Pr_false fun ξ z => z (thick_un hT hc.ge hi hb hD (h _ ξ.2).1 (h _ ξ.2).2 g)]; simp
  · rw [← add_div, show ((w - 1 : ℕ) : ℚ) + 1 = w by exact_mod_cast Nat.sub_add_cancel hw]
    exact prod_Ecal _ _ hN (by simpa) ((sum_le_sum fun j _ => by have := d j; omega).trans c)
      (by positivity)
end SampledLists
