import Support.PinInduction
import Support.PackedStepBound
import BlockFoldMonic

/-! Bound on Pr Sp(T,ρ), sharper packed form: pins with r = 0 are skipped. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F ι R K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  [Field K] [Algebra F K] [Fintype K]
  (x : ι → F) (v : ι → R → F) (κ : ℕ) (T : Finset ι) (m : ℕ)

def EvY {J : Type} (θ : ℕ) (N : Submodule F[X] (PG F R)) (e : ℕ) (ξ : J → K) (φ : J → R → K) (y : J → K) : Prop :=
  Rk2 (Lv x v κ T (KK N ξ φ y) m) ∧ dl x v κ T N m ≤ dl x v κ T (KK N ξ φ y) m + e ∧
    2 * dl x v κ T N m + θ + 1 ≤ 3 * dl x v κ T (KK N ξ φ y) m + e

lemma all_cv {J J' : Type} {j0 : J} {em : J' → J} (cv : ∀ j, j = j0 ∨ ∃ j', em j' = j) {P : J → Prop} :
    (∀ j, P j) ↔ P j0 ∧ ∀ j', P (em j') :=
  ⟨fun h => ⟨h _, fun _ => h _⟩, fun h j => by
    rcases cv j with rfl | ⟨j', rfl⟩
    exacts [h.1, h.2 _]⟩

/-- conditioning on one coordinate -/
lemma Pr_coord {J : Type} [Fintype J] [DecidableEq J] {O : J → Type} [∀ j, Fintype (O j)] (j : J)
    [Nonempty (O j)] (P : O j → (∀ j, O j) → Prop) (h : ∀ o o' ω, P o (Function.update ω j o') ↔ P o ω) :
    Pr (fun ω => P (ω j) ω) = Ex fun o => Pr (P o) := by
  classical
  have inv : Function.Involutive fun z : O j × ∀ j, O j => (z.2 j, Function.update z.2 j z.1) :=
    fun z => by simp
  have := Pr_bij inv.bijective fun z => P z.1 z.2
  simp only [h] at this
  rw [Pr_eq_Ex, Pr_eq_Ex, Ex_prod, Ex_prod] at this
  simp only [Pr_eq_Ex]
  refine Eq.trans ?_ this
  have c : (Fintype.card (O j) : ℚ) ≠ 0 := by simp
  have k : ∀ a : ℚ, a = Ex fun _ : O j => a := fun a => by
    unfold Ex; rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ c]
  exact k _

variable {x v κ T m}
theorem step2 (hT : Tr x T) (hc : κ + m ≤ T.card) {θ : ℕ} (hθ : finrank F K ≤ θ) (N) (ξ0 : K) (φ0 : R → K) :
    ∃ N1 ≤ N, ∀ (J J' : Type) [Fintype J] [Fintype J'] (j0 : J) (em : J' → J)
      (_ : ∀ j, j = j0 ∨ ∃ j', em j' = j) (ξ : J → K) (φ : J → R → K) (y : J → K) (e : ℕ),
      ξ j0 = ξ0 → φ j0 = φ0 → EvY x v κ T m θ N e ξ φ y →
      EndEv x v κ T m N e ξ φ ∨ (Go x v κ T m θ N ∧
        (dl x v κ T N m ≤ dl x v κ T (N ⊓ Kth F ξ0 φ0 (y j0)) m ∨
         (∃ e', e' + max 1 (rp x v κ T m N ξ0 φ0) = e ∧
            EvY x v κ T m θ N1 e' (fun j => ξ (em j)) (fun j => φ (em j)) fun j => y (em j)) ∨
         (∃ e', e' + (rp x v κ T m N ξ0 φ0 + 1) = e ∧
            EvY x v κ T m θ (NF N ξ0 φ0) e' (fun j => ξ (em j)) (fun j => φ (em j)) fun j => y (em j)))) := by
  have : Module.Finite F K := Module.Finite.of_finite
  have mF : ∀ {π}, π ∈ NF N ξ0 φ0 ↔ π ∈ N ∧ aeval ξ0 π.1 = 0 ∧ ∑ i, φ0 i * aeval ξ0 (π.2 i) = 0 := by
    simp [NF, mem_Kp, mem_Kth, Fit, and_assoc]
  have Fy : ∀ y, NF N ξ0 φ0 ≤ N ⊓ Kth F ξ0 φ0 y := fun y π h =>
    ⟨(mF.1 h).1, mem_Kth.2 (by rw [Fit, (mF.1 h).2.1, (mF.1 h).2.2, mul_zero])⟩
  have yp : ∀ y π, π ∈ N → Fit ξ0 φ0 y π → aeval ξ0 π.1 = 0 → π ∈ NF N ξ0 φ0 := fun y π a b c =>
    mF.2 ⟨a, c, by rwa [Fit, c, mul_zero] at b⟩
  have m1 : ∀ y, _ := fun y => dl_mod (v := v) hT hc (A := N ⊓ Kth F ξ0 φ0 y) (B := N ⊓ Kp F R ξ0)
    inf_le_left inf_le_left fun π h => yp y π h.1.1 h.1.2 (mem_Kp.1 h.2.2)
  have m2 : ∀ y y', y ≠ y' → _ := fun y y' e => dl_mod (v := v) hT hc (A := N ⊓ Kth F ξ0 φ0 y)
    (B := N ⊓ Kth F ξ0 φ0 y') inf_le_left inf_le_left fun π h => yp y π h.1.1 h.1.2 (by
      have a : Fit ξ0 φ0 y π := h.1.2
      have b : Fit ξ0 φ0 y' π := h.2.2
      exact (mul_eq_mul_right_iff.1 (a.symm.trans b)).resolve_left e)
  have m3 := dl_mono (v := v) hT hc (A := NF N ξ0 φ0) (B := N ⊓ Kp F R ξ0) inf_le_left
  -- the free step, with any charge χ ≤ r
  have free : ∀ (J J' : Type) [Fintype J] [Fintype J'] (j0 : J) (em : J' → J)
      (_ : ∀ j, j = j0 ∨ ∃ j', em j' = j) (ξ : J → K) (φ : J → R → K) (e χ i : ℕ) y, ξ j0 = ξ0 →
      φ j0 = φ0 → dl x v κ T N m ≤ dl x v κ T (KK N ξ φ y) m + e →
      2 * dl x v κ T N m + θ + 1 ≤ 3 * dl x v κ T (KK N ξ φ y) m + e → i < m →
      Lv x v κ T (KK N ξ φ y) i = ⊥ → m + θ + 1 ≤ dl x v κ T (KK N ξ φ y) m + i →
      2 * dl x v κ T (N ⊓ Kth F ξ0 φ0 (y j0)) m ≤ dl x v κ T N m + dl x v κ T (NF N ξ0 φ0) m →
      χ + dl x v κ T (N ⊓ Kth F ξ0 φ0 (y j0)) m ≤ dl x v κ T N m →
      ∃ e', e' + χ = e ∧ EvY x v κ T m θ (NF N ξ0 φ0) e' (fun j => ξ (em j)) (fun j => φ (em j))
        fun j => y (em j) := by
    rintro J J' _ _ j0 em cv ξ φ e χ i y rfl rfl h2 h3 i1 i2 i3 r1 r2
    set κ' := KK (NF N (ξ j0) (φ j0)) (fun j => ξ (em j)) (fun j => φ (em j)) fun j => y (em j)
    have k1 : κ' ≤ KK N ξ φ y := fun π h => mem_KK.2 ⟨(mF.1 (mem_KK.1 h).1).1,
      (all_cv cv).2 ⟨(Fy _ (mem_KK.1 h).1).2, (mem_KK.1 h).2⟩⟩
    have k2 := dl_mod (v := v) hT hc (A := KK N ξ φ y) (E := κ') (C := N ⊓ Kth F (ξ j0) (φ j0) (y j0))
      (fun π h => ⟨(mem_KK.1 h).1, (mem_KK.1 h).2 j0⟩) (Fy (y j0))
      fun π h => mem_KK.2 ⟨h.2, fun j => (mem_KK.1 h.1).2 _⟩
    have k3 := dl_mono (v := v) hT hc (A := κ') (B := NF N (ξ j0) (φ j0)) inf_le_left
    have k4 := dl_Kp (v := v) hT hc (N ⊓ Kth F (ξ j0) (φ j0) (y j0)) (ξ j0)
    have k5 := dl_mono (v := v) hT hc (A := N ⊓ Kth F (ξ j0) (φ j0) (y j0) ⊓ Kp F R (ξ j0))
      fun π h => yp _ π h.1.1 h.1.2 (mem_Kp.1 h.2)
    refine ⟨e - χ, by omega, by_contra fun n => ?_, ?_, ?_⟩
    · have := dl_rank1 hT (le_bot_iff.1 (i2 ▸ Lv_mono le_rfl k1 : Lv x v κ T κ' i ≤ ⊥)) hc n
      omega
    · show _ ≤ dl x v κ T κ' m + _
      omega
    · show _ ≤ 3 * dl x v κ T κ' m + _
      omega
  by_cases rich : ∃ y, dl x v κ T N m + dl x v κ T (NF N ξ0 φ0) m < 2 * dl x v κ T (N ⊓ Kth F ξ0 φ0 y) m
  · obtain ⟨y1, hy⟩ := rich
    refine ⟨N ⊓ Kth F ξ0 φ0 y1, inf_le_left, ?_⟩
    rintro J J' _ _ j0 em cv ξ φ y e e1 e2 ⟨h1, h2, h3⟩
    refine (ev_cases hT hc h1 h2 h3).imp_right fun ⟨g, i, i1, i2, i3⟩ => ⟨g, ?_⟩
    refine or_iff_not_imp_left.2 fun sk => ?_
    have a := m1 y1
    by_cases c : y j0 = y1
    · have k : KK (N ⊓ Kth F ξ0 φ0 y1) (fun j => ξ (em j)) (fun j => φ (em j)) (fun j => y (em j)) =
          KK N ξ φ y := by
        ext π
        simp only [mem_KK, Submodule.mem_inf, mem_Kth, all_cv cv, e1, e2, c, and_assoc]
      rw [c] at sk
      have k3 := dl_mono (v := v) hT hc (k.ge.trans inf_le_left)
      refine .inl ⟨e - max 1 (rp x v κ T m N ξ0 φ0), ?_, ?_⟩
      · unfold rp; omega
      · unfold EvY rp; rw [k]; exact ⟨h1, by omega, by omega⟩
    · have b := m2 _ _ c
      exact .inr (free J J' j0 em cv ξ φ e _ i y e1 e2 h2 h3 i1 i2 i3 (by omega) (by unfold rp; omega))
  · push Not at rich
    refine ⟨NF N ξ0 φ0, inf_le_left.trans inf_le_left, ?_⟩
    rintro J J' _ _ j0 em cv ξ φ y e e1 e2 ⟨h1, h2, h3⟩
    refine (ev_cases hT hc h1 h2 h3).imp_right fun ⟨g, i, i1, i2, i3⟩ => ⟨g, ?_⟩
    refine or_iff_not_imp_left.2 fun sk => ?_
    have a := m1 (y j0)
    exact .inl (free J J' j0 em cv ξ φ e _ i y e1 e2 h2 h3 i1 i2 i3 (rich _) (by unfold rp; omega))

variable {J : Type} [Fintype J] [DecidableEq J] (A : J → Finset K) (e : R → ℕ) (be : R → K)
variable (x v κ T m) in
/-- S = pins that made no step, L ⊆ S = pins still to be read -/
def EvPass (θ : ℕ) (S L : Finset J) (N : Submodule F[X] (PG F R)) (n : ℕ) (ω : ∀ j, A j × K) : Prop :=
  EndEv x v κ T m N n (fun j : S => (ω j).1.1) (fun j i => (ω j).2 ^ e i * be i) ∨
  ∃ y : S → K, EvY x v κ T m θ N n (fun j : S => (ω j).1.1) (fun j i => (ω j).2 ^ e i * be i) y ∧
    ∀ j : S, j.1 ∉ L → ∀ π ∈ Lv x v κ T N m, Fit (ω j).1.1 (fun i => (ω j).2 ^ e i * be i) (y j) π

variable {A e be}
theorem split_bound_ind (hT : Tr x T) (hc : T.card = κ + m) {w : ℕ}
    (he : ∀ i, e i < w) (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1) {D θ : ℕ}
    (hK : finrank F K = D) (hD : 2 ≤ D) (hθ : 2 * D * D ≤ θ + 2 * D) (hw : 0 < w)
    (hN : ∀ j, 0 < (A j).card) (hG : ∀ j, ∀ ξ ∈ A j, D ≤ (minpoly F ξ).natDegree)
    (hX : ∀ j j', j ≠ j' → ∀ ξ ∈ A j, ∀ ξ' ∈ A j', minpoly F ξ ≠ minpoly F ξ')
    {z : ℚ} (hz : 1 ≤ z) {t ε : J → ℚ}
    (ht : ∀ j, ∀ δ : ℕ, δ ≤ m - 2 → (δ : ℚ) / (A j).card + w / Fintype.card K ≤ t j * z ^ δ)
    (hε : ∀ j, (1 + 1 / Fintype.card F : ℚ) * (w / Fintype.card K) +
      2 / Fintype.card F * (m / (A j).card) ≤ ε j) (L : Finset J) :
    ∀ (S : Finset J) (N) (n : ℕ), L ⊆ S → Pr (EvPass x v κ T m A e be θ S L N n) ≤
      cS (Fintype.card F) 0 m * z ^ (m - 2) * Fintype.card F ^ n * (∏ j ∈ S \ L, t j) *
        ∏ j ∈ L, (t j + ε j) := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  have q1 : (1 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have kp : (0 : ℚ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have cw : ((w - 1 : ℕ) : ℚ) / Fintype.card K + 1 / Fintype.card K = w / Fintype.card K := by
    rw [← add_div, show ((w - 1 : ℕ) : ℚ) + 1 = w by exact_mod_cast Nat.sub_add_cancel hw]
  have t0 : ∀ j, 0 ≤ t j := fun j => by
    simpa using le_trans (by positivity) (ht j 0 (Nat.zero_le _))
  have e0 : ∀ j, 0 ≤ ε j := fun j => le_trans (by positivity) (hε j)
  have cs : 0 ≤ cS (Fintype.card F) 0 m := by
    have := sub_pos.2 q1
    unfold cS; positivity
  have z0 : 0 ≤ z := zero_le_one.trans hz
  have hA : Pairwise fun j j' => Disjoint (A j) (A j') := fun j j' h =>
    disjoint_left.2 fun ξ a b => hX j j' h ξ a ξ b rfl
  induction L using Finset.induction_on with
  | empty =>
    intro S N n _
    refine (Pr_mono fun ω h => ?_).trans ((pin_end_lemma (v := v) hT hc N n (fun (ω : ∀ j, A j × K) (j : S) => (ω j).1.1)
      (fun ω j i => (ω j).2 ^ e i * be i) hK hD (fun ω => sep_of (fun j => hG _ _ (ω j).1.2)
        fun j j' h => by_contra fun z => hX j j' (fun c => z (Subtype.ext c)) _ (ω j).1.2 _ (ω j').1.2 h)
        (E := z ^ (m - 2) * ∏ j ∈ S, t j) (mul_nonneg (by positivity) (prod_nonneg fun j _ => t0 j))
        fun b b0 hd => ?_).trans (le_of_eq ?_))
    · rcases h with h | ⟨y, ⟨h1, -, -⟩, h2⟩
      · exact h
      have := Lv_fin (v := v) (N := KK N (fun j : S => (ω j).1.1) (fun j i => (ω j).2 ^ e i * be i) y) hT hc.ge
      have : dl x v κ T N m ≤ dl x v κ T (KK N _ _ y) m := Submodule.finrank_mono fun π a =>
        ⟨a.1, mem_KK.2 ⟨a.2, fun j => h2 j (by simp) π a⟩⟩
      exact ⟨y, m, m, le_rfl, le_rfl, h1.ne_bot, h1, by omega, by omega⟩
    · obtain ⟨s, hs⟩ := pk_ne' he hb b0
      have rs := (roots_sum A hA hs).trans (pk_deg _ _ hd s)
      set r : J → ℕ := fun j => ((A j).filter fun a =>
        (pk (fun i => ((⟨e i, he i⟩ : Fin w), i)) be b s).eval a = 0).card
      let f : ∀ j, A j × K → ℚ := fun j o => if j ∈ S then
        (if ∑ i, o.2 ^ e i * be i * aeval o.1.1 (b i) = 0 then 1 else 1 / Fintype.card K) else 1
      have : ∀ ω : ∀ j, A j × K, (1 / Fintype.card K : ℚ) ^ miss (fun j : S => (ω j).1.1)
          (fun j i => (ω j).2 ^ e i * be i) b = ∏ j, f j (ω j) := fun ω => by
        simp only [f]
        rw [Fintype.prod_ite_mem, ← prod_coe_sort S]
        simp [miss, prod_ite]
      simp only [this]
      rw [Ex_pi]
      refine le_trans (prod_le_prod₀ (g := fun j => z ^ r j * if j ∈ S then t j else 1) (fun j _ =>
        div_nonneg (sum_nonneg fun _ _ => by simp only [f]; split_ifs <;> positivity) (by positivity))
        fun j _ => ?_) ?_
      · simp only [f]
        split_ifs with c
        · rw [mul_comm]
          refine le_trans ?_ (ht j (r j) ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans rs))
          have := node_two (e := fun i => ((⟨e i, he i⟩ : Fin w), i)) (be := be) (b := b) (A j) s
          rw [Pr_sub _ fun a => (pk _ be b s).eval a = 0, Pr_eq_Ex] at this
          rw [← cw, ← add_assoc]
          refine le_trans (Ex_mono fun a => ?_) ((Ex_add _ _).le.trans (add_le_add this
            (Ex_const_le (by positivity))))
          split_ifs
          · exact le_add_of_nonneg_right (by positivity)
          · rw [zero_add]
        · exact (Ex_const_le zero_le_one).trans (by simpa using one_le_pow₀ hz)
      · rw [prod_mul_distrib, prod_pow_eq_pow_sum, Fintype.prod_ite_mem]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz rs) (prod_nonneg fun j _ => t0 j)
    · simp [cS]; ring
  | insert j L hj ih =>
    intro S N n hS
    have jS : j ∈ S := hS (mem_insert_self _ _)
    have LS : L ⊆ S.erase j := subset_erase.2 ⟨(subset_insert _ _).trans hS, hj⟩
    choose N1 n1 n2 using step2 (v := v) hT hc.ge (θ := θ) (by nlinarith) N
    set B : ℚ := cS (Fintype.card F) 0 m * z ^ (m - 2) * Fintype.card F ^ n * (∏ j ∈ S \ insert j L, t j) *
        ∏ j ∈ L, (t j + ε j) with hB
    have B0 : 0 ≤ B := mul_nonneg (mul_nonneg (by positivity) (prod_nonneg fun j _ => t0 j))
      (prod_nonneg fun j _ => add_nonneg (t0 j) (e0 j))
    let ph : A j × K → R → K := fun o i => o.2 ^ e i * be i
    let P : A j × K → (∀ j, A j × K) → Prop := fun o ω =>
      (∃ n', n' + max 1 (rp x v κ T m N o.1.1 (ph o)) = n ∧
        EvPass x v κ T m A e be θ (S.erase j) L (N1 o.1.1 (ph o)) n' ω) ∨
      (∃ n', n' + (rp x v κ T m N o.1.1 (ph o) + 1) = n ∧
        EvPass x v κ T m A e be θ (S.erase j) L (NF N o.1.1 (ph o)) n' ω)
    refine (Pr_mono fun ω h => ?_).trans ((Pr_or (ih S N n ((subset_insert _ _).trans hS))
      (p' := fun ω => Go x v κ T m θ N ∧ P (ω j) ω) (show _ ≤ B * ε j from ?_)).trans (le_of_eq ?_))
    · rcases h with h | ⟨y, h1, h2⟩
      · exact .inl (.inl h)
      have kl : ∀ N' ≤ N, ∀ i : S.erase j, i.1 ∉ L → ∀ π ∈ Lv x v κ T N' m, Fit (ω i).1.1
          (fun r => (ω i).2 ^ e r * be r) (y ⟨i.1, mem_of_mem_erase i.2⟩) π := fun N' a i b π c =>
        h2 ⟨i.1, _⟩ (by simp [b, ne_of_mem_erase i.2]) π (Lv_mono le_rfl a c)
      rcases n2 _ _ S (S.erase j) ⟨j, jS⟩ (fun i => ⟨i.1, mem_of_mem_erase i.2⟩) (fun i => by
          by_cases c : i.1 = j
          exacts [.inl (Subtype.ext c), .inr ⟨⟨i.1, mem_erase.2 ⟨c, i.2⟩⟩, rfl⟩]) _ _ y n rfl rfl h1 with
        h | ⟨g, h | ⟨n', a, h⟩ | ⟨n', a, h⟩⟩
      · exact .inl (.inl h)
      · refine .inl (.inr ⟨y, h1, fun i b π c => ?_⟩)
        by_cases d : i.1 = j
        · obtain rfl : i = ⟨j, jS⟩ := Subtype.ext d
          have := Lv_fin (v := v) (N := N) hT hc.ge
          rw [← Submodule.eq_of_le_of_finrank_le (Lv_mono le_rfl inf_le_left) h] at c
          exact c.2.2
        · exact h2 i (by simp [b, d]) π c
      · exact .inr ⟨g, .inl ⟨n', a, .inr ⟨_, h, kl _ (n1 _ _)⟩⟩⟩
      · exact .inr ⟨g, .inr ⟨n', a, .inr ⟨_, h, kl _ (inf_le_left.trans inf_le_left)⟩⟩⟩
    swap
    · rw [prod_insert hj, show S \ L = insert j (S \ insert j L) by
        ext i; by_cases c : i = j <;> simp [c, jS, hj], prod_insert (by simp), hB]
      ring
    by_cases g : Go x v κ T m θ N
    swap
    · rw [Pr_false fun _ h => g h.1]; exact mul_nonneg B0 (e0 j)
    have rest : ∀ N' k, Pr (fun ω => ∃ n', n' + k = n ∧ EvPass x v κ T m A e be θ (S.erase j) L N' n' ω) ≤
        B * (1 / Fintype.card F) ^ k := fun N' k => by
      by_cases hk : k ≤ n
      swap
      · rw [Pr_false fun _ ⟨_, a, _⟩ => by omega]; positivity
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hk
      refine (Pr_mono fun _ ⟨n'', a, b⟩ => (show n'' = n' by omega) ▸ b).trans
        ((ih _ N' n' LS).trans (le_of_eq ?_))
      rw [hB, show S.erase j \ L = S \ insert j L by ext i; simp; tauto, one_div_pow, pow_add]
      field_simp
    have : Nonempty (A j × K) := ⟨(⟨_, (card_pos.1 (hN j)).choose_spec⟩, 0)⟩
    refine (Pr_mono fun ω h => h.2).trans ((Pr_coord (O := fun j => A j × K) j P fun o o' ω => ?_).le.trans ?_)
    · have : ∀ i : S.erase j, Function.update ω j o' i = ω i := fun i =>
        Function.update_of_ne (ne_of_mem_erase i.2) _ _
      simp only [P, EvPass, this]
    refine (Ex_mono fun o => (Pr_or (rest _ _) (rest _ _)).trans (mul_add _ _ _).ge).trans ?_
    rw [Ex_mul, Ex_prod]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hε j)) B0
    obtain ⟨f, f0, f1, f2⟩ := thick_pack hb hT hc.ge hK hD hθ g
    have pf : Pr (fun ξ : A j => f.eval ξ.1 = 0) ≤ m / (A j).card := by
      rw [Pr_sub (A j) fun a => f.eval a = 0]
      gcongr
      exact (roots_le _ f0).trans f1
    refine le_trans ?_ (add_le_add (Ex_const_le (Ω := A j) (by positivity))
      (mul_le_mul_of_nonneg_left pf (by positivity)))
    rw [Pr_eq_Ex, ← Ex_mul, ← Ex_add]
    have i0 : (0 : ℚ) ≤ 1 / Fintype.card F := by positivity
    have i1 : (1 / Fintype.card F : ℚ) ≤ 1 := by rw [div_le_one (by positivity)]; exact q1.le
    refine Ex_mono fun ξ => ?_
    by_cases h : f.eval ξ.1 = 0
    · rw [ite_eq_left h, mul_one]
      refine le_trans ((Ex_mono fun a => ?_).trans (Ex_const_le (by positivity)))
        (le_add_of_nonneg_left (by positivity))
      refine (add_le_add (pow_le_pow_of_le_one i0 i1 (le_max_left _ _))
        (pow_le_pow_of_le_one i0 i1 (Nat.le_add_left _ _))).trans (le_of_eq (by ring))
    · rw [ite_eq_right h, mul_zero, add_zero, ← cw]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (step_mean hT hc.ge he N ξ.1 (by
        rw [hK]; exact f2 _ (Fold.gen_of_minpoly (hG _ _ ξ.2)) h)) (by positivity))
      rw [← Ex_mul]
      exact Ex_mono fun a => (add_le_add (pow_le_pow_of_le_one i0 i1 (le_max_right _ _)) le_rfl).trans
        (le_of_eq (by simp only [ph]; ring))

/-- **bound on Pr Sp(T,ρ), sharper packed form**: any z ≥ 1, t_j with δ/|A_j| + w/|K| ≤ t_j z^δ -/
theorem split_bound_pk_sharp (hT : Tr x T) (hc : T.card = κ + m) {w p D ρ X θ : ℕ} {e : R → ℕ} {be : R → K}
    (he : ∀ i, e i < w) (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1)
    (hK : finrank F K = D) (hD : 2 ≤ D) (hθ : 2 * D * D ≤ θ + 2 * D) (hw : 0 < w)
    (A : Fin p → Finset K) (hN : ∀ j, 0 < (A j).card)
    (hS : ∀ ξ : Fin p → K, (∀ j, ξ j ∈ A j) → Sep F ξ D) (h1 : ρ ≤ X) (h2 : 3 * ρ + θ + 1 ≤ X + m)
    {z : ℚ} (hz : 1 ≤ z) {t : Fin p → ℚ}
    (ht : ∀ j, ∀ δ : ℕ, δ ≤ m - 2 → (δ : ℚ) / (A j).card + w / Fintype.card K ≤ t j * z ^ δ) :
    Pr (fun ω : ∀ j, A j × K => SpT x v κ T m ρ (fun j => (ω j).1.1) fun j i => (ω j).2 ^ e i * be i) ≤
      cS (Fintype.card F) 0 m * Fintype.card F ^ X * (z ^ (m - 2) * ∏ j, (t j +
        ((1 + 1 / Fintype.card F : ℚ) * (w / Fintype.card K) + 2 / Fintype.card F * (m / (A j).card)))) := by
  obtain ⟨a, b⟩ := sep_places hK hD A hN hS
  refine (Pr_mono fun ω h => ?_).trans ((split_bound_ind (v := v) hT hc he hb hK hD hθ hw hN a b hz ht
    (fun _ => le_rfl) univ univ ⊤ X Subset.rfl).trans (le_of_eq (by simp; ring)))
  obtain ⟨y, h⟩ := sp_ev hT hc h1 h2 h
  refine .inr ⟨fun j => y j, ?_, by simp⟩
  have : KK (⊤ : Submodule F[X] (PG F R)) (fun j : (univ : Finset (Fin p)) => (ω j).1.1)
      (fun j i => (ω j).2 ^ e i * be i) (fun j => y j) =
      KK ⊤ (fun j => (ω j).1.1) (fun j i => (ω j).2 ^ e i * be i) y := by
    ext π; simp [mem_KK]
  unfold EvY; rwa [this]
end SampledLists
#print axioms SampledLists.split_bound_pk_sharp
