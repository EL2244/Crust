-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.PointExistence
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

lemma IsPart.r_subset {A : Finset X} {τ τ2 : Fam X} (h : IsPart A τ) (h2 : τ2 ⊆ τ) :
    IsPart (τ2.biUnion id) τ2 :=
  ⟨rfl, fun H => h.ne (h2 H), fun U a U' b => h.disj U (h2 a) U' (h2 b)⟩
lemma IsPart.r_card {A : Finset X} {τ : Fam X} (h : IsPart A τ) : A.card = ∑ U ∈ τ, U.card := by
  rw [← h.union, card_biUnion (t := id) (fun U hU U' hU' hne => h.disj U hU U' hU' hne)]; rfl

namespace Scheme
variable {sc : Scheme X Y M R0 R SK PK S} {pa : Par} {st : State X (Om X Y M R0 R pa)} {s : Fin pa.S}

lemma r_scp (ω : (Om X Y M R0 R pa)) (τ : Fam X) : 0 ≤ sc.scp ω τ :=
  Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _

lemma r_early (ω : (Om X Y M R0 R pa)) (z : pa.PJ ⊕ Fin pa.N) (c) :
    ∀ a, pa.early s a → (ω.set (.inr (s, z)) c).cell a = ω.cell a := fun a ha =>
  ω.set_cell_ne (by rintro rfl; simp [Par.early] at ha) c
lemma r_h0 (ω : (Om X Y M R0 R pa)) (z) (c) : ∀ i, (ω.set (.inr z) c).cell (.inl i) = ω.cell (.inl i) := fun _ =>
  ω.set_cell_ne (by simp) c

lemma r_pool (h : sc.Hyp pa) (hi : sc.Inv st s) (τ : Fam X) : IsPart (τ.biUnion id) τ →
    (τ.biUnion id).card ≤ pa.k → ∀ ψ : (Om X Y M R0 R pa) → ℝ,
    (∀ ω, 0 ≤ ψ ω) → (∀ (ω : (Om X Y M R0 R pa)) j c, ψ (ω.set (.inr (s, .inl j)) c) = ψ ω) →
    ((sc.PO pa).E fun ω => ψ ω * ind (τ ⊆ sc.Cl st s ω))
      ≤ pa.c3 ^ (∑ U ∈ τ, U.card) * (sc.PO pa).E fun ω => ψ ω * sc.h2 τ ω := by
  induction τ using Finset.strongInduction with
  | H τ ih =>
  intro hp hk ψ ψ0 hψ
  have hsub : ∀ τ2 ⊆ τ, (τ2.biUnion id).card ≤ pa.k := fun τ2 h2 =>
    (card_le_card (biUnion_subset_biUnion_of_subset_left _ h2)).trans hk
  have c0 : 0 ≤ pa.c3 := zero_le_one.trans r_c3
  by_cases hne : τ = ∅
  · subst hne; simp [h2, DD_empty, ind]
  have step : ∀ j : pa.PJ, ∀ τ2 ∈ τ.ssubsets,
      ((sc.PO pa).E fun ω => ψ ω * (ind (sc.good ω (ω.pool s j).1 ∧
        (τ \ τ2).biUnion id ⊆ sc.W ω (ω.pool s j).1) * ind (τ2 ⊆ sc.ClA st s (· ≠ j) ω)))
      ≤ pa.c3 ^ (∑ U ∈ τ, U.card) * (sc.PO pa).E fun ω => ψ ω * sc.scp ω (τ \ τ2) * sc.h2 τ2 ω := by
    intro j τ2 h2
    have ss := mem_ssubsets.1 h2
    have I := ih τ2 ss (hp.r_subset ss.1) (hsub _ ss.1) (fun ω => ψ ω * sc.scp ω (τ \ τ2))
      (fun ω => mul_nonneg (ψ0 ω) (r_scp _ _)) fun ω j c => by
        rw [hψ, (sc.h0_congr (ω := ω) (ω' := ω.set _ c) rfl rfl (r_h0 ω _ c)).2.2.2.2.2.1]
    rw [← sum_sdiff ss.1, pow_add, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left I (pow_nonneg c0 _))
    rw [sc.PO_run (.inr (s, .inl j)), ← Law.E_mul]
    refine Law.E_mono _ fun ω => ?_
    have hp' := hp.r_subset (sdiff_subset (t := τ2))
    have f1 := sc.family_cover_bound h ω hp' (fun e => ss.2 (sdiff_eq_empty_iff_subset.1 e)) (hsub _ sdiff_subset)
    rw [hp'.r_card] at f1
    refine le_trans (b := sc.rho.E fun ρ => (ψ ω * ind (τ2 ⊆ sc.Cl st s ω)) *
      ind (sc.good ω ρ ∧ (τ \ τ2).biUnion id ⊆ sc.W ω ρ)) (Law.E_mono _ fun ρ => ?_) ?_
    · obtain ⟨-, -, a3, a4, -⟩ := sc.h0_congr (ω := ω)
        (ω' := ω.set (.inr (s, .inl j)) (ρ, (ω.cell (.inr (s, .inl j))).2)) rfl rfl (r_h0 ω _ _)
      have a5 := (hi.loc' (ω := ω)
        (ω' := ω.set (.inr (s, .inl j)) (ρ, (ω.cell (.inr (s, .inl j))).2)) rfl rfl
        (r_early ω _ _)).2.1
      rw [hψ, a3, a4, Om.pool_eq, Om.set_cell, mul_assoc, mul_comm (ind _)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ind_mono fun H U hU => ?_)
        (ind_nonneg _)) (ψ0 ω)
      obtain ⟨j', a, b⟩ := mem_biUnion.1 (H hU)
      have hj : j' ≠ j := by simpa using a
      rw [a5, Om.pool_eq, Om.set_cell_ne _ (by simpa using hj)] at b
      exact mem_biUnion.2 ⟨j', by simp, b⟩
    · rw [Law.E_mul]
      exact (mul_le_mul_of_nonneg_left f1 (mul_nonneg (ψ0 ω) (ind_nonneg _))).trans_eq (by ring)
  calc _ ≤ (sc.PO pa).E fun ω => ∑ j : pa.PJ, ∑ τ2 ∈ τ.ssubsets, ψ ω * (ind (sc.good ω (ω.pool s j).1 ∧
        (τ \ τ2).biUnion id ⊆ sc.W ω (ω.pool s j).1) * ind (τ2 ⊆ sc.ClA st s (· ≠ j) ω)) := by
        refine Law.E_mono _ fun ω => ?_
        simp only [← mul_sum]
        refine mul_le_mul_of_nonneg_left (r_exists_le _ (fun j => sum_nonneg fun _ _ =>
          mul_nonneg (ind_nonneg _) (ind_nonneg _)) fun H => ?_) (ψ0 ω)
        obtain ⟨U0, h0⟩ := nonempty_iff_ne_empty.2 hne
        obtain ⟨j, -, hj⟩ := mem_biUnion.1 (H h0)
        refine ⟨j, mem_univ _, ?_⟩
        refine le_trans (ind_pos trivial).ge (r_exists_le _
          (fun _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) fun _ =>
          ⟨τ \ sc.leak st ω (ω.pool s j), mem_ssubsets.2 ⟨sdiff_subset, fun H' =>
            (mem_sdiff.1 (H' h0)).2 hj⟩, ?_⟩)
        rw [ind_pos, ind_pos, mul_one]
        · intro U hU
          obtain ⟨a, b⟩ := mem_sdiff.1 hU
          obtain ⟨j', -, hj'⟩ := mem_biUnion.1 (H a)
          have hne' : j' ≠ j := fun e => b (e ▸ hj')
          exact mem_biUnion.2 ⟨j', by simpa using hne', hj'⟩
        · refine ⟨(hi.leak_mem hj).1, biUnion_subset.2 fun U hU => ?_⟩
          have : U ∈ sc.leak st ω (ω.pool s j) := by
            simp only [mem_sdiff] at hU; tauto
          exact (hi.leak_mem this).2.2.1
    _ ≤ ∑ j : pa.PJ, ∑ τ2 ∈ τ.ssubsets, pa.c3 ^ (∑ U ∈ τ, U.card) *
          (sc.PO pa).E fun ω => ψ ω * sc.scp ω (τ \ τ2) * sc.h2 τ2 ω := by
        simp only [Law.E_sum]
        exact sum_le_sum fun j _ => sum_le_sum (step j)
    _ = _ := by
        rw [sum_const, card_univ, card_PJ, nsmul_eq_mul, ← mul_sum, mul_left_comm, ← Law.E_sum,
          ← Law.E_mul]
        congr 2; funext ω
        simp only [h2]
        rw [DD_ne _ hne, mul_sum, mul_sum]
        exact sum_congr rfl fun _ _ => by ring

variable (sc) in
def r_wt (U : Finset X) (ω : (Om X Y M R0 R pa)) : ℝ :=
  (sc.rho.E fun ρ => ind (sc.good ω ρ ∧ U ⊆ sc.W ω ρ)) / pa.LU U

lemma r_LU (h : sc.Hyp pa) (U : Finset X) : 0 < pa.LU U := by
  have := r_mpos h; have := h.L
  unfold Par.LU; split_ifs <;> positivity

lemma r_wt_le (h : sc.Hyp pa) {τ : Fam X} (hp : IsPart (τ.biUnion id) τ)
    (hk : (τ.biUnion id).card ≤ pa.k) {U : Finset X} (hU : U = ∅ ∨ U ∈ τ) (ω : (Om X Y M R0 R pa)) :
    pa.c3 ^ (∑ U ∈ τ.erase U, U.card) * (sc.r_wt U ω * sc.h2 (τ.erase U) ω)
      ≤ pa.c3 ^ pa.k / (pa.m * pa.L) * sc.h2 τ ω := by
  have hm := r_mpos h
  have hL := h.L
  have c0 : 0 ≤ pa.c3 := zero_le_one.trans r_c3
  have hk0 := hk
  rw [hp.r_card] at hk
  have pw := pow_le_pow_right₀ (r_c3 (pa := pa)) hk
  have n2 := sc.h2_nonneg τ ω
  rcases hU with rfl | hU
  · rw [erase_eq_of_notMem hp.ne, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ n2
    rw [r_wt, Par.LU, if_pos rfl, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (mul_le_of_le_one_right (pow_nonneg c0 _) (Law.E_le _ fun _ => ind_le_one _)).trans pw
  · have hne : U ≠ ∅ := fun e => hp.ne (e ▸ hU)
    have f1 := sc.family_cover_bound h ω (τ := {U}) (A := U) ⟨by simp, by simpa using hne.symm, by simp⟩ (by simp)
      ((card_le_card (hp.sub hU)).trans hk0)
    have e1 : pa.m * sc.scp ω {U} * sc.h2 (τ.erase U) ω ≤ sc.h2 τ ω := by
      have := single_le_sum (f := fun τ2 => pa.m * sc.scp ω (τ \ τ2) * sc.h2 τ2 ω)
        (fun τ2 _ => mul_nonneg (mul_nonneg hm.le (r_scp _ _)) (sc.h2_nonneg τ2 ω))
        (mem_ssubsets.2 (erase_ssubset hU))
      rw [sdiff_erase_self hU] at this
      refine this.trans_eq ?_
      simp only [h2]
      rw [DD_ne _ (ne_empty_of_mem hU)]
    rw [← add_sum_erase _ _ hU, pow_add] at pw
    have n3 := sc.h2_nonneg (τ.erase U) ω
    have n4 := r_scp (sc := sc) ω {U}
    rw [r_wt, Par.LU, if_neg hne]
    refine le_trans ?_ (mul_le_mul (div_le_div_of_nonneg_right pw (by positivity)) e1
      (by positivity) (by positivity))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right f1 hL.le) n3) (pow_nonneg c0 _)).trans_eq ?_
    field_simp

lemma r_Rs (n : ℕ) (τ : Fam X) (y : X) (ω : (Om X Y M R0 R pa)) : 0 ≤ sc.Rs st n τ y ω :=
  Law.rat_nonneg _ _ _ (sc.h1_nonneg τ y) (sc.h2_nonneg τ)

lemma r_term (h : sc.Hyp pa) (hi : sc.Inv st s) (τ : Fam X) (y : X) :
    ∑ U : Finset X, ((sc.PO pa).E fun ω => sc.r_wt U ω *
      (ind (IsFam pa.k τ ∧ (U = ∅ ∨ U ∈ τ) ∧ τ.erase U ⊆ sc.Cl st s ω) * sc.Rs st s τ y ω))
    ≤ (pa.k + 1) * (pa.c3 ^ pa.k / (pa.m * pa.L)) *
      (sc.PO pa).E fun ω => ind (IsFam pa.k τ) * sc.h1 τ y ω := by
  have hm := r_mpos h
  have hL := h.L
  have c0 : 0 ≤ pa.c3 := zero_le_one.trans r_c3
  by_cases hc : IsFam pa.k τ
  swap
  · simp [hc, ind]
  have hp := hc.1
  have E0 : 0 ≤ (sc.PO pa).E fun ω => ind (IsFam pa.k τ) * sc.h1 τ y ω :=
    Law.E_nonneg _ fun ω => mul_nonneg (ind_nonneg _) (sc.h1_nonneg _ _ _)
  rw [← sum_subset (subset_univ (insert ∅ τ)) fun U _ hU => by
    rw [mem_insert] at hU; simp [hU, ind]]
  refine (sum_le_card_nsmul _ _ (pa.c3 ^ pa.k / (pa.m * pa.L) *
    (sc.PO pa).E fun ω => ind (IsFam pa.k τ) * sc.h1 τ y ω) fun U hU => ?_).trans ?_
  swap
  · rw [nsmul_eq_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := card_insert_le ∅ τ
    have := hp.card_le.trans hc.2
    exact_mod_cast (by omega)
  rw [mem_insert] at hU
  have w0 : ∀ ω : (Om X Y M R0 R pa), 0 ≤ sc.r_wt U ω := fun ω =>
    div_nonneg (Law.E_nonneg _ fun _ => ind_nonneg _) (r_LU h U).le
  have P := r_pool h hi (τ.erase U) (hp.r_subset (erase_subset _ _))
    ((card_le_card (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _))).trans hc.2)
    (fun ω => ind (IsFam pa.k τ) * sc.Rs st s τ y ω * sc.r_wt U ω)
    (fun ω => mul_nonneg (mul_nonneg (ind_nonneg _) (r_Rs ..)) (w0 ω)) fun ω j c => by
      obtain ⟨-, -, a3, a4, -⟩ := sc.h0_congr (ω := ω) (ω' := ω.set (.inr (s, .inl j)) c) rfl rfl
        (r_h0 ω _ _)
      have a5 := (hi.loc' (ω := ω) (ω' := ω.set (.inr (s, .inl j)) c) rfl rfl (r_early ω _ _)).2.2.2.1
      simp only [r_wt, Rs, a3, a4, a5]
  have Q := (sc.PO pa).E_rat_le (sc.view st s τ) (fun ω => ind (IsFam pa.k τ)) (sc.h1 τ y) (sc.h2 τ)
    (fun ω ω' e => rfl) (fun _ => ind_nonneg _) (sc.h1_nonneg τ y)
  refine le_trans (le_of_eq ?_) (P.trans (le_trans ?_ (mul_le_mul_of_nonneg_left Q (by positivity))))
  · congr 1; funext ω
    simp only [hU, true_and, ind_and']; ring
  · rw [← Law.E_mul, ← Law.E_mul]
    refine Law.E_mono _ fun ω => ?_
    have := mul_le_mul_of_nonneg_left (r_wt_le h hp hc.2 hU ω)
      (mul_nonneg (ind_nonneg (IsFam pa.k τ)) (r_Rs (sc := sc) (st := st) s τ y ω))
    refine le_trans (le_of_eq (by ring)) (this.trans_eq ?_)
    simp only [Rs]; ring

lemma r_Omg (ω : (Om X Y M R0 R pa)) (U : Finset X) (y : X) : 0 ≤ sc.Omg st s ω U y :=
  sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (r_Rs ..)

variable (sc) in
theorem rare_list_bound (h : sc.Hyp pa) (tok : Finset ℕ) : sc.RareListLe pa tok := by
  intro s
  have hi := sc.inv h tok s s.2.le
  set st := sc.St pa tok s
  have hm := r_mpos h
  have hL := h.L
  have he := h.e2
  have c0 : 0 ≤ pa.c3 := zero_le_one.trans r_c3
  calc _ ≤ sc.Ef pa fun ω ρ => ∑ U : Finset X, ind (sc.good ω ρ ∧ U ⊆ sc.W ω ρ) *
        ((∑ y, sc.Omg st s ω U y) / (pa.e2 * pa.LU U)) := by
        refine Law.E_mono _ fun ω => Law.E_mono _ fun ρ => r_exists_le _ (fun U =>
          mul_nonneg (ind_nonneg _) (div_nonneg (sum_nonneg fun _ _ => r_Omg ..)
            (mul_pos he (r_LU h U)).le)) fun ⟨hg, U, hU, hl⟩ => ⟨U, mem_univ _, ?_⟩
        have hUW : U ⊆ sc.W ω ρ := by
          rcases mem_insert.1 hU with rfl | hU
          · exact empty_subset _
          · exact ((hi.part ω _).1.1.sub hU).trans (hi.part ω _).2
        rw [ind_pos ⟨hg, hUW⟩, one_mul, one_le_div (mul_pos he (r_LU h U))]
        · have a := card_nsmul_le_sum (sc.Lis st s ω U) (fun y => sc.Omg st s ω U y) pa.e2
            fun y hy => (mem_filter.1 hy).2
          have b := sum_le_sum_of_subset_of_nonneg (f := fun y => sc.Omg st s ω U y)
            (subset_univ (sc.Lis st s ω U)) fun _ _ _ => r_Omg ..
          rw [nsmul_eq_mul] at a
          nlinarith
    _ = 1 / pa.e2 * ∑ τ, ∑ y, ∑ U : Finset X, ((sc.PO pa).E fun ω => sc.r_wt U ω *
      (ind (IsFam pa.k τ ∧ (U = ∅ ∨ U ∈ τ) ∧ τ.erase U ⊆ sc.Cl st s ω) * sc.Rs st s τ y ω)) := by
        simp only [← Law.E_sum, ← Law.E_mul (sc.PO pa), Ef]
        congr 1; funext ω
        rw [Law.E_sum, sum_comm, sum_congr rfl fun y _ => sum_comm, sum_comm, mul_sum]
        refine sum_congr rfl fun U _ => ?_
        simp only [← mul_sum]
        rw [Law.E_mul', r_wt]
        simp only [Omg]
        have := (r_LU h U).ne'
        field_simp
    _ ≤ 1 / pa.e2 * ((pa.k + 1) * (pa.c3 ^ pa.k / (pa.m * pa.L)) * (pa.m * (pa.v * pa.c3 ^ pa.k))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_le_sum fun τ _ => sum_le_sum fun y _ => r_term h hi τ y).trans ?_
        simp only [← mul_sum]
        exact mul_le_mul_of_nonneg_left (r_total h) (by positivity)
    _ = _ := by rw [bRare, two_mul, pow_add]; field_simp
end Scheme
end PlainSigFloors
