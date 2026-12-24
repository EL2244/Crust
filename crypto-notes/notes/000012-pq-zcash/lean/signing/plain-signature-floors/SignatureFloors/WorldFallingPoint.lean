-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldInvariantBounds
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable [Tilt R0 X Y]

lemma r_exists_le {ι : Type} (s : Finset ι) {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) {p : Prop}
    (h : p → ∃ i ∈ s, 1 ≤ g i) : ind p ≤ ∑ i ∈ s, g i := by
  by_cases hp : p
  · obtain ⟨i, hi, h1⟩ := h hp
    rw [ind_pos hp]; exact h1.trans (single_le_sum (fun i _ => hg i) hi)
  · rw [ind_neg hp]; exact sum_nonneg fun i _ => hg i

lemma r_fall {Ω β β' : Type} [Fintype Ω] (L : Law Ω) (F : Ω → β) (F' : Ω → β')
    (hF : ∀ ω ω', F' ω' = F' ω → F ω' = F ω) (ψ h1 h2 : Ω → ℝ)
    (hψ : ∀ ω ω', F ω' = F ω → ψ ω' = ψ ω) (ψ0 : ∀ ω, 0 ≤ ψ ω) (p1 : ∀ ω, 0 ≤ h1 ω)
    (p2 : ∀ ω, 0 ≤ h2 ω) {C b : ℝ} (h : ∀ ω, h1 ω ≤ C * h2 ω) (hb : 0 < b) :
    (L.E fun ω => ψ ω * ind (b * L.rat F' (F' ω) h1 h2 < L.rat F (F ω) h1 h2) * h1 ω)
      ≤ 1 / b * L.E fun ω => ψ ω * h1 ω := by
  rw [← L.E_rat_eq F' (fun ω => ψ ω * ind (b * L.rat F' (F' ω) h1 h2 < L.rat F (F ω) h1 h2)) h1 h2
    (fun ω ω' e => by simp only [e, hF _ _ e, hψ _ _ (hF _ _ e)]) p1 h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (L.E_rat_le F ψ h1 h2 hψ ψ0 p1) (by positivity))
  rw [← Law.E_mul]
  refine L.E_mono fun ω => ?_
  have r0 := L.rat_nonneg F (F ω) p1 p2
  have a := ψ0 ω
  have c := p2 ω
  by_cases hf : b * L.rat F' (F' ω) h1 h2 < L.rat F (F ω) h1 h2
  · rw [ind_pos hf, mul_one, one_div, ← div_eq_inv_mul, le_div_iff₀ hb]
    have := mul_le_mul_of_nonneg_left hf.le (mul_nonneg a c)
    nlinarith
  · rw [ind_neg hf]; simp only [mul_zero, zero_mul]; positivity

lemma r_count {n k J : ℕ} (T : Finset (Fin n)) (c : Fin n → ℕ) (r : Fin n → ℝ) {e b : ℝ}
    (hb : 0 < b) (hc : ∀ s ∈ T, c s ≤ k) (h1 : ∀ s ∈ T, e ≤ r s) (h2 : ∀ s ∈ T, r s < e * b ^ J)
    (h3 : ∀ s1 ∈ T, ∀ s2 ∈ T, s1 < s2 → c s2 = c s1 → b * r s1 ≤ r s2) : T.card ≤ (k + 1) * J := by
  let lv : Fin n → ℕ := fun s => sInf {j | r s < e * b ^ j}
  have m1 : ∀ s ∈ T, r s < e * b ^ lv s := fun s hs =>
    Nat.sInf_mem (s := {j | r s < e * b ^ j}) ⟨J, h2 s hs⟩
  have m2 : ∀ s ∈ T, 1 ≤ lv s := fun s hs => by
    by_contra hn
    have h0 : lv s = 0 := by omega
    have := m1 s hs
    rw [h0] at this
    have := h1 s hs
    simp at *; linarith
  have m3 : ∀ s1 ∈ T, ∀ s2 ∈ T, s1 < s2 → c s2 = c s1 → lv s1 < lv s2 := by
    intro s1 a1 s2 a2 lt e'
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (m2 s2 a2)
    have := (h3 s1 a1 s2 a2 lt e').trans_lt (m1 s2 a2)
    rw [hj, pow_succ, ← mul_assoc, mul_comm] at this
    have : lv s1 ≤ j := Nat.sInf_le (lt_of_mul_lt_mul_right this hb.le)
    omega
  have := card_le_card_of_injOn (s := T) (t := range (k + 1) ×ˢ Icc 1 J) (fun s => (c s, lv s))
    (fun s hs => by
      have hs : s ∈ T := hs
      have a := hc s hs
      have b' : lv s ≤ J := Nat.sInf_le (h2 s hs)
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range, mem_Icc]
      exact ⟨by omega, m2 s hs, b'⟩)
    (fun s1 a1 s2 a2 e' => by
      simp only [Prod.mk.injEq] at e'
      rcases lt_trichotomy s1 s2 with l | l | l
      · have := m3 s1 a1 s2 a2 l e'.1.symm; omega
      · exact l
      · have := m3 s2 a2 s1 a1 l e'.1; omega)
  simpa using this

namespace Scheme
variable {sc : Scheme X Y M R0 R SK PK S} {pa : Par} {st : State X (Om X Y M R0 R pa)} {n : ℕ}

lemma r_mpos (h : sc.Hyp pa) : (0 : ℝ) < pa.m := by
  have := h.hm; have := h.hk; exact_mod_cast (by omega)
lemma r_c3 : 1 ≤ pa.c3 := one_le_pow₀ (by have : (0 : ℝ) ≤ pa.k := by positivity
                                          linarith)

lemma r_cons_part (hi : sc.Inv st n) {ω : (Om X Y M R0 R pa)} {τ : Fam X} (h : st.cons pa.k ω τ) :
    IsPart (τ.biUnion id) τ := by
  have := hi.part ω (τ.biUnion id); rwa [h.1] at this

lemma r_key (hi : sc.Inv st n) (ω : (Om X Y M R0 R pa)) (φ : Fam X → X → ℝ) :
    ∑ τ, ∑ y, ind (st.cons pa.k ω τ) * φ τ y * sc.h1 τ y ω = pa.m * sc.rho.E fun ρ =>
      ∑ y ∈ sc.Vr ω ρ, ind (sc.good ω ρ) * φ (st.pi ω (sc.W ω ρ)) y := by
  simp only [h1, ← Law.E_mul, ← Law.E_sum]
  congr 1; funext ρ
  have hp := (hi.part ω (sc.W ω ρ)).union
  rw [sum_eq_single (st.pi ω (sc.W ω ρ))]
  · rw [mul_sum, ← sum_subset (subset_univ (sc.Vr ω ρ)) fun y _ hy => by
      rw [ind_neg (p := _ ∧ _ ∧ _) fun H => hy H.2.2]; simp]
    refine sum_congr rfl fun y hy => ?_
    by_cases hg : sc.good ω ρ
    · rw [ind_pos (p := st.cons _ _ _) ⟨by rw [hp], by rw [hp]; exact hg.2⟩,
        ind_pos ⟨hg, hp.symm, hy⟩, ind_pos hg]; ring
    · rw [ind_neg (p := _ ∧ _ ∧ _) fun H => hg H.1, ind_neg hg]; ring
  · intro τ _ hτ
    refine sum_eq_zero fun y _ => ?_
    by_cases hc : st.cons pa.k ω τ
    · rw [ind_neg (p := _ ∧ _ ∧ _) fun H => hτ (by rw [H.2.1, hc.1])]; simp
    · rw [ind_neg hc]; simp
  · simp

lemma r_total (h : sc.Hyp pa) (hi : sc.Inv st n) :
    ∑ τ, ∑ y, ((sc.PO pa).E fun ω => ind (st.cons pa.k ω τ) * sc.h1 τ y ω) ≤ pa.m * pa.v := by
  simp only [← Law.E_sum]
  refine Law.E_le _ fun ω => ?_
  have := r_key hi ω fun _ _ => 1
  simp only [mul_one] at this
  rw [this]
  refine mul_le_mul_of_nonneg_left (Law.E_le _ fun ρ => ?_) (by positivity)
  refine (sum_le_card_nsmul _ _ 1 fun _ _ => ind_le_one _).trans ?_
  simpa using sc.Vr_card h ω ρ

lemma r_Cl {s : Fin pa.S} {x : ℕ} (hi : sc.Inv st s) {ω ω' : (Om X Y M R0 R pa)}
    (h : sc.PubN st s x ω' = sc.PubN st s x ω) (hA : sc.Adv (s + 1) ω' = sc.Adv (s + 1) ω) :
    sc.CC st s ω' = sc.CC st s ω ∧ sc.Cl st s ω' = sc.Cl st s ω ∧
      ∀ U ∈ sc.Cl st s ω, ∀ y ∈ st.Lam ω U, ω'.f y = ω.f y := by
  obtain ⟨a1, a2⟩ := hi.next_CC h hA
  refine ⟨a1, by simp only [Cl, ClA, a2], fun U hU y hy => ?_⟩
  obtain ⟨j, -, hj⟩ := mem_biUnion.1 hU
  exact (PubN_eq h).2.2.1 y (hi.Lam_PC hj hy)

lemma r_filt (h : sc.Hyp pa) {s1 s2 : Fin pa.S} (lt : s1 < s2) (τ : Fam X) (ω ω' : (Om X Y M R0 R pa))
    (e : sc.view (sc.St pa s2) s2 τ ω' = sc.view (sc.St pa s2) s2 τ ω) :
    sc.Gp (sc.St pa s1) s1 τ ω' = sc.Gp (sc.St pa s1) s1 τ ω := by
  have lt' : (s1 : ℕ) < s2 := lt
  have hi := sc.inv h s1 s1.2.le
  simp only [view, Prod.mk.injEq, true_and] at e
  have c1 := sc.CC_le h (n := s1 + 1) lt' s2.2.le e.1
  rw [St_succ] at c1
  have c2 : sc.PubN _ s1 _ ω' = sc.PubN _ s1 _ ω := congrArg Prod.fst c1
  obtain ⟨a1, a2, a3⟩ := r_Cl hi c2 (congrArg Prod.snd c1)
  have ag : ∀ y ∈ (sc.St pa s1).O ω (sc.Cl (sc.St pa s1) s1 ω ∪ τ), ω'.f y = ω.f y := by
    intro y hy
    obtain ⟨U, hU, hy⟩ := mem_biUnion.1 hy
    by_cases hc : U ∈ sc.Cl (sc.St pa s1) s1 ω
    · exact a3 U hc y hy
    · refine (Om.tab_eq.1 e.2).2 y (mem_biUnion.2 ⟨U, ?_, sc.Lam_le lt'.le ω U hy⟩)
      simp only [mem_insert, mem_union] at hU ⊢; tauto
  simp only [Gp, a1, a2, (PubN_eq c2).2.2.2.1]
  rw [Om.tab_eq.2 ⟨hi.O_stop _ (PubN_eq c2).1 ag, ag⟩]

lemma r_Gp_cons {s : Fin pa.S} (hi : sc.Inv st s) (τ : Fam X) (ω ω' : (Om X Y M R0 R pa))
    (e : sc.Gp st s τ ω' = sc.Gp st s τ ω) : st.cons pa.k ω' τ ↔ st.cons pa.k ω τ := by
  simp only [Gp, Prod.mk.injEq] at e
  exact (hi.view_eq τ e.1.1 fun y hy =>
    (Om.tab_eq.1 e.1.2.2).2 y (O_mono st ω subset_union_right hy)).2

variable (sc) in
def r_fl (s1 s2 : Fin pa.S) (τ : Fam X) (y : X) (ω : (Om X Y M R0 R pa)) : Prop :=
  pa.bb * sc.Rs (sc.St pa s2) s2 τ y ω < sc.Rp (sc.St pa s1) s1 τ y (sc.Gp (sc.St pa s1) s1 τ ω)

lemma r_fall_E (h : sc.Hyp pa) (s1 s2 : Fin pa.S) :
    (sc.Ef pa fun ω ρ => ∑ y ∈ sc.Vr ω ρ, ind (sc.good ω ρ) *
      ind (s1 < s2 ∧ sc.r_fl s1 s2 ((sc.St pa s1).pi ω (sc.W ω ρ)) y ω)) ≤ pa.v / pa.bb := by
  have hb : 0 < pa.bb := by linarith [h.bb]
  by_cases lt : s1 < s2
  swap
  · simp only [lt, false_and, ind_neg not_false, mul_zero, sum_const_zero, Ef, Law.E_const]
    positivity
  have hi := sc.inv h s1 s1.2.le
  simp only [lt, true_and]
  refine le_of_mul_le_mul_left ?_ (r_mpos h)
  rw [Ef, ← Law.E_mul]
  calc _ = (sc.PO pa).E fun ω => ∑ τ, ∑ y, ind ((sc.St pa s1).cons pa.k ω τ) *
          ind (sc.r_fl s1 s2 τ y ω) * sc.h1 τ y ω := by
        congr 1; funext ω; exact (r_key hi ω fun τ y => ind (sc.r_fl s1 s2 τ y ω)).symm
    _ ≤ ∑ τ, ∑ y, 1 / pa.bb * (sc.PO pa).E fun ω => ind ((sc.St pa s1).cons pa.k ω τ) * sc.h1 τ y ω := by
        simp only [Law.E_sum]
        refine sum_le_sum fun τ _ => sum_le_sum fun y _ => ?_
        by_cases hp : IsPart (τ.biUnion id) τ
        · exact r_fall (sc.PO pa) _ _ (r_filt h lt τ) _ _ _
            (fun ω ω' e => by rw [r_Gp_cons hi τ ω ω' e]) (fun _ => ind_nonneg _)
            (sc.h1_nonneg τ y) (sc.h2_nonneg τ) (fun ω => sc.h1_le h ω hp y) hb
        · have : ∀ ω, ind ((sc.St pa s1).cons pa.k ω τ) = 0 := fun ω =>
            ind_neg fun H => hp (r_cons_part hi H)
          simp [this]
    _ ≤ _ := by
        simp only [← mul_sum]
        refine (mul_le_mul_of_nonneg_left (r_total h hi) (by positivity)).trans_eq (by ring)

lemma r_point (h : sc.Hyp pa) {J : ℕ} (hJ : pa.m * pa.c3 ^ pa.k < pa.e3 * pa.bb ^ J) (ω : (Om X Y M R0 R pa))
    (ρ : M × R) (y : X) :
    ∑ s : Fin pa.S, ind (sc.good ω ρ ∧ sc.jump (sc.St pa s) s ((sc.St pa s).pi ω (sc.W ω ρ)) y ω)
      ≤ (pa.k + 1) * J + pa.S * ∑ s1 : Fin pa.S, ∑ s2 : Fin pa.S, ind (sc.good ω ρ) *
        ind (s1 < s2 ∧ sc.r_fl s1 s2 ((sc.St pa s1).pi ω (sc.W ω ρ)) y ω) := by
  have hb : 0 < pa.bb := by linarith [h.bb]
  have nn : ∀ s1 s2 : Fin pa.S, 0 ≤ ind (sc.good ω ρ) *
        ind (s1 < s2 ∧ sc.r_fl s1 s2 ((sc.St pa s1).pi ω (sc.W ω ρ)) y ω) :=
    fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
  by_cases hg : sc.good ω ρ
  swap
  · simp only [hg, false_and, ind_neg not_false, zero_mul, sum_const_zero]; positivity
  by_cases hf : ∃ s1 s2 : Fin pa.S, s1 < s2 ∧ sc.r_fl s1 s2 ((sc.St pa s1).pi ω (sc.W ω ρ)) y ω
  · obtain ⟨s1, s2, hf⟩ := hf
    have a1 := (single_le_sum (fun s2 _ => nn s1 s2) (mem_univ s2)).trans
      (single_le_sum (f := fun s1 : Fin pa.S => ∑ s2 : Fin pa.S, ind (sc.good ω ρ) *
        ind (s1 < s2 ∧ sc.r_fl s1 s2 ((sc.St pa s1).pi ω (sc.W ω ρ)) y ω))
        (fun s1 _ => sum_nonneg fun s2 _ => nn s1 s2) (mem_univ s1))
    rw [ind_pos hf] at a1
    nth_rewrite 1 [ind_pos hg] at a1
    refine (sum_le_card_nsmul _ _ 1 fun _ _ => ind_le_one _).trans ?_
    have a2 := mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg (α := ℝ) pa.S)
    have a3 : (0 : ℝ) ≤ (pa.k + 1) * J := by positivity
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  refine le_add_of_le_of_nonneg ?_
    (mul_nonneg (by positivity) (sum_nonneg fun s1 _ => sum_nonneg fun s2 _ => nn s1 s2))
  have := r_count (k := pa.k) (J := J) (e := pa.e3) (univ.filter fun s : Fin pa.S =>
      sc.jump (sc.St pa s) s ((sc.St pa s).pi ω (sc.W ω ρ)) y ω)
    (fun s => ((sc.St pa s).pi ω (sc.W ω ρ)).card)
    (fun s => sc.Rp (sc.St pa s) s ((sc.St pa s).pi ω (sc.W ω ρ)) y
      (sc.Gp (sc.St pa s) s ((sc.St pa s).pi ω (sc.W ω ρ)) ω)) hb
    (fun s _ => ((sc.inv h s s.2.le).part ω _).card_le.trans hg.2)
    (fun s hs => (mem_filter.1 hs).2.1)
    (fun s _ => lt_of_le_of_lt (Law.rat_le _ _ _
      (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans r_c3) _)) (sc.h2_nonneg _)
      fun ω' _ => sc.h1_le h ω' ((sc.inv h s s.2.le).part ω _) y) hJ)
    (fun s1 _ s2 a2 lt e => by
      have e' := (sc.pi_le h (n := s1) (n' := s2) (le_of_lt lt) s2.2.le ω (sc.W ω ρ)).2.2 e
      have j2 := (mem_filter.1 a2).2.2
      have nf := not_lt.1 fun H => hf ⟨s1, s2, lt, H⟩
      simp only [e'] at j2 ⊢
      have := mul_le_mul_of_nonneg_left nf hb.le
      nlinarith)
  simp only [hg, true_and, ind, sum_boole]
  exact_mod_cast this

variable (sc) in
theorem jump_sum_bound (h : sc.Hyp pa) : sc.JumpSumLe pa := by
  intro J hJ
  calc _ ≤ sc.Ef pa fun ω ρ => pa.v * ((pa.k + 1) * J) + pa.S * ∑ s1 : Fin pa.S, ∑ s2 : Fin pa.S,
        ∑ y ∈ sc.Vr ω ρ, ind (sc.good ω ρ) *
          ind (s1 < s2 ∧ sc.r_fl s1 s2 ((sc.St pa s1).pi ω (sc.W ω ρ)) y ω) := by
        simp only [Ef, ← Law.E_sum]
        refine Law.E_mono _ fun ω => Law.E_mono _ fun ρ => ?_
        rw [sum_comm]
        refine (sum_le_sum fun y _ => r_point h hJ ω ρ y).trans ?_
        rw [sum_add_distrib, ← mul_sum _ _ (pa.S : ℝ), sum_const, nsmul_eq_mul]
        refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast sc.Vr_card h ω ρ)
          (by positivity)) (le_of_eq ?_)
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ pa.v * ((pa.k + 1) * J) + pa.S * ∑ s1 : Fin pa.S, ∑ s2 : Fin pa.S, pa.v / pa.bb := by
        simp only [Ef, Law.E_add, Law.E_const, Law.E_mul, Law.E_sum _ (univ : Finset (Fin pa.S))]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (sum_le_sum fun s1 _ => sum_le_sum fun s2 _ => r_fall_E h s1 s2) (by positivity))
    _ = _ := by simp [b1]; ring
end Scheme
end PlainSigFloors
