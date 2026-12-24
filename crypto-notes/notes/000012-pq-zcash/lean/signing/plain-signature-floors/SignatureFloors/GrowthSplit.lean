-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.PalmBound
import SignatureFloors.TailPick
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

lemma hit_grow (g : ℕ → ℕ) : ∀ n : ℕ, (∀ i < n, g i ≤ g (i + 1)) →
    ∑ i ∈ range n, ind (g i < g (i + 1)) ≤ g n
  | 0, _ => by simp
  | n + 1, h => by
      have h1 := hit_grow g n fun i hi => h i (by omega)
      have h2 : (g n : ℝ) ≤ g (n + 1) := by exact_mod_cast h n (by omega)
      rw [sum_range_succ]
      by_cases e : g n < g (n + 1)
      · have : (g n : ℝ) + 1 ≤ g (n + 1) := by exact_mod_cast e
        rw [ind_pos e]; linarith
      · rw [ind_neg e]; linarith

lemma hit_post_add {Ω β : Type} [Fintype Ω] (L : Law Ω) (F : Ω → β) (b : β) (g h : Ω → ℝ) :
    L.post F b (fun ω => g ω + h ω) = L.post F b g + L.post F b h := by
  simp only [Law.post, Law.rat, add_mul, Law.E_add, add_div]

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par} (st : State X (Om X Y M R0 R pa)) (s : Fin pa.S)

def lRareRp (b : View X Y M R0 R pa) (τ : Fam X) (y : X) : ℝ :=
  sc.Rp st s τ y ((b.1, b.2.1 \ τ, b.2.2), True)
def lRareJ (ω : (Om X Y M R0 R pa)) (τ : Fam X) (y : X) : Prop :=
  pa.e3 ≤ sc.lRareRp st s (sc.sig st s ω) τ y ∧
    pa.bb ^ 2 * sc.Rs st s τ y ω < sc.lRareRp st s (sc.sig st s ω) τ y
def lRarec (y : X) (ω : (Om X Y M R0 R pa)) : ℝ := ∑ j, ind (sc.ok st s j ω ∧ y ∈ sc.Vr ω (ω.pool s j).1)
def lRarecJ (y : X) (ω : (Om X Y M R0 R pa)) : ℝ := ∑ j, ind ((sc.ok st s j ω ∧ y ∈ sc.Vr ω (ω.pool s j).1) ∧
  sc.lRareJ st s ω (st.pi ω (sc.W ω (ω.pool s j).1)) y)
def lRarep (b : View X Y M R0 R pa) (y : X) : ℝ := (sc.PO pa).post (sc.sig st s) b (sc.lRarec st s y)
def lRarepJ (b : View X Y M R0 R pa) (y : X) : ℝ := (sc.PO pa).post (sc.sig st s) b (sc.lRarecJ st s y)
def lRarePhi (th : ℝ) (j : pa.PJ) (ω : (Om X Y M R0 R pa)) : Prop :=
  sc.ok st s j ω ∧ ∃ y ∈ sc.Vr ω (ω.pool s j).1, y ∈ sc.Hv st s (sc.sig st s ω) ∧
    th ≤ sc.lRarep st s (sc.sig st s ω) y ∧
    2 * sc.lRarepJ st s (sc.sig st s ω) y < sc.lRarep st s (sc.sig st s ω) y

lemma hit_typical : ((sc.PO pa).E fun ω => ind (¬ pa.m ≤ 8 * (ω.un s + 1))) ≤ (0.92 : ℝ) ^ pa.m := by
  let g : Cell X M R pa.k → ℝ := fun c => if c.2.1 = 0 then 1 / 2 else 1
  have hg : (sc.cellLaw pa.k pa.v).E g = 5 / 6 := by
    have : ((Law.unif (Fin 3)).E fun ty => if ty = 0 then (1 / 2 : ℝ) else 1) = 5 / 6 := by
      rw [Law.E, Fin.sum_univ_three, if_pos rfl, if_neg (Fin.ne_of_val_ne (by norm_num)),
        if_neg (Fin.ne_of_val_ne (by norm_num))]
      simp only [Law.unif, Fintype.card_fin]; norm_num
    rw [cell_E, ← sc.rho.E_const (5 / 6), ← this]
    congr 1; funext ρ; congr 1; funext ty
    exact Law.E_const _ (if ty = 0 then (1 / 2 : ℝ) else 1)
  have key : ∀ A : Finset pa.PJ,
      ((sc.PO pa).E fun ω => ∏ j ∈ A, g (ω.pool s j)) = (5 / 6) ^ A.card := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert j A hj ih =>
      rw [card_insert_of_notMem hj, pow_succ, ← ih, ← Law.E_mul', sc.PO_set (closure_slot s j)]
      congr 1; funext ω
      rw [← hg, ← Law.E_mul]
      congr 1; funext c
      rw [prod_insert hj, mul_comm, Om.pool_eq, Om.set_cell]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [Om.pool_eq, Om.set_cell_ne _ (by simpa using fun e : i = j => hj (e ▸ hi))]; rfl
  calc _ ≤ (sc.PO pa).E fun ω => 1.1 ^ pa.m * ∏ j, g (ω.pool s j) := by
        refine Law.E_mono _ fun ω => ?_
        have e : ∏ j, g (ω.pool s j) = (1 / 2) ^ ω.un s := by
          simp only [g, Om.un]; rw [prod_ite]; simp
        rw [e]
        by_cases h : pa.m ≤ 8 * (ω.un s + 1)
        · rw [ind_neg (not_not.2 h)]; positivity
        · rw [ind_pos h]
          calc (1 : ℝ) ≤ (1.1 ^ 8 * (1 / 2)) ^ ω.un s := one_le_pow₀ (by norm_num)
            _ ≤ _ := by
              rw [mul_pow, ← pow_mul]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                (by positivity)
    _ ≤ _ := by
        rw [Law.E_mul, key, card_univ, card_PJ, ← mul_pow]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

variable {sc st s}

lemma hit_unclean (h : sc.Hyp pa) (hi : sc.Inv st s) (j : pa.PJ) :
    ((sc.PO pa).E fun ω => ind (¬ Disjoint (st.pi ω (sc.W ω (ω.pool s j).1))
      (sc.ClA st s (· ≠ j) ω))) ≤ pa.v * pa.m / (pa.t + 1) := by
  calc _ ≤ (sc.PO pa).E fun ω => ∑ i ∈ univ.erase j, ind (∃ x ∈ sc.Vr ω (ω.cell (closure_slot s j)).1,
          x ∈ sc.V ω.1 ω.f (ω.cell (closure_slot s i)).1 ω.f ∧
          ∀ i, x ∉ sc.V ω.1 ω.f (ω.cell (.inl i)).1 ω.f) := by
        refine Law.E_mono _ fun ω => leak_exists_le _ _ fun H => ?_
        obtain ⟨U, h1, h2⟩ := not_disjoint_iff.1 H
        obtain ⟨i, h3, h4⟩ := mem_biUnion.1 h2
        obtain ⟨-, h5, h6, -⟩ := hi.leak_mem h4
        obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 h5
        refine ⟨i, by simpa using h3, x, (mem_inter.1 ((hi.part _ _).2 ((hi.part _ _).1.1.sub h1 hx))).1,
          (mem_inter.1 (h6 hx)).1, fun i' hi' => (mem_sdiff.1 (mem_inter.1 (h6 hx)).2).2 ?_⟩
        exact mem_biUnion.2 ⟨i', mem_univ _, hi'⟩
    _ ≤ _ := by
        rw [Law.E_sum]
        refine (sum_le_card_nsmul _ _ _ fun i hi' => sc.meet h (fun r f ρ => sc.V r f ρ f)
          (s, .inl j) (s, .inl i) (by simpa using (ne_of_mem_erase hi').symm)).trans ?_
        have : ((univ.erase j).card : ℝ) ≤ pa.m := by
          rw [← card_PJ]; exact_mod_cast card_le_univ _
        rw [nsmul_eq_mul, mul_comm (pa.v : ℝ), mul_div_assoc]
        exact mul_le_mul_of_nonneg_right this (by positivity)

lemma hit_hv_card (h : sc.Hyp pa) (b : View X Y M R0 R pa) :
    ((sc.Hv st s b).card : ℝ) ≤ 2 * pa.v * pa.d := by
  have hv : (1 : ℝ) ≤ pa.v := by exact_mod_cast h.hv
  have h1 := card_nsmul_le_sum (sc.Hv st s b)
    (fun y => (sc.PO pa).post (sc.sig st s) b fun ω => ind (y ∈ sc.dom ω fun _ => True))
    (1 / (2 * pa.v)) fun y hy => (mem_filter.1 hy).2.2
  simp only [Law.post] at h1
  rw [← Law.rat_sum, nsmul_eq_mul, mul_one_div] at h1
  have h2 := h1.trans (Law.rat_le _ _ _ (C := pa.d) (by positivity) (fun _ => zero_le_one)
    fun ω _ => by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => ind_nonneg _).trans ?_
      have : ((sc.dom ω fun _ => True).card : ℝ) ≤ pa.d := by exact_mod_cast sc.dom_card h ω _
      rw [sum_ind_mem, mul_one]; exact this)
  rw [div_le_iff₀ (by positivity)] at h2
  linarith

lemma lRarec0 (y : X) (ω : (Om X Y M R0 R pa)) : 0 ≤ sc.lRarec st s y ω := sum_nonneg fun _ _ => ind_nonneg _
lemma lRarecJ0 (y : X) (ω : (Om X Y M R0 R pa)) : 0 ≤ sc.lRarecJ st s y ω := sum_nonneg fun _ _ => ind_nonneg _

lemma hit_low_weight (h : sc.Hyp pa) {th : ℝ} (hth : 0 < th) :
    ((sc.PO pa).E fun ω => ∑ y, ind (y ∈ sc.Hv st s (sc.sig st s ω) ∧
      sc.lRarep st s (sc.sig st s ω) y < th) * sc.lRarec st s y ω) ≤ th * (2 * pa.v * pa.d) := by
  rw [Law.E_sum, sum_congr rfl fun y _ => (Law.E_post _ (sc.sig st s) _ _
    (fun ω ω' e => by rw [e]) (lRarec0 y)).symm, ← Law.E_sum]
  refine Law.E_le _ fun ω => le_trans (b := ∑ y, th * ind (y ∈ sc.Hv st s (sc.sig st s ω)))
    (sum_le_sum fun y _ => ?_) ?_
  · by_cases e : y ∈ sc.Hv st s (sc.sig st s ω) ∧ sc.lRarep st s (sc.sig st s ω) y < th
    · rw [ind_pos e, ind_pos e.1, one_mul, mul_one]; exact e.2.le
    · rw [ind_neg e, zero_mul]; exact mul_nonneg hth.le (ind_nonneg _)
  · rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hth.le
    rw [sum_ind_mem]; exact hit_hv_card (st := st) (s := s) h (sc.sig st s ω)

lemma hit_doubling (hi : sc.Inv st s) :
    ((sc.PO pa).E fun ω => ∑ y, ind (sc.lRarep st s (sc.sig st s ω) y ≤
      2 * sc.lRarepJ st s (sc.sig st s ω) y) * sc.lRarec st s y ω) ≤
      2 * (pa.m * sc.Ef pa fun ω ρ => ∑ y ∈ sc.Vr ω ρ, ind (sc.good ω ρ ∧
        sc.jump st s (st.pi ω (sc.W ω ρ)) y ω)) := by
  calc _ ≤ ∑ y, (sc.PO pa).E fun ω => 2 * sc.lRarecJ st s y ω := by
        rw [Law.E_sum]
        refine sum_le_sum fun y _ => ?_
        rw [← Law.E_post _ (sc.sig st s) _ _ (fun ω ω' e => by rw [e]) (lRarec0 y),
          ← Law.E_post _ (sc.sig st s) (fun _ => 2) _ (fun _ _ _ => rfl) (lRarecJ0 y)]
        refine Law.E_mono _ fun ω => ?_
        by_cases e : sc.lRarep st s (sc.sig st s ω) y ≤ 2 * sc.lRarepJ st s (sc.sig st s ω) y
        · rw [ind_pos e, one_mul]; exact e
        · rw [ind_neg e, zero_mul]
          exact mul_nonneg (by norm_num) (Law.rat_nonneg _ _ _ (lRarecJ0 y) fun _ => zero_le_one)
    _ ≤ _ := by
        simp only [Law.E_mul]
        rw [← mul_sum, ← Law.E_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        simp only [lRarecJ]
        refine le_trans (le_of_eq (congrArg _ (funext fun ω => sum_comm))) ?_
        refine leak_palm_le (s := s) _ _ (fun _ _ => sum_nonneg fun _ _ => ind_nonneg _)
          (fun j ω e => sum_eq_zero fun y _ => ind_neg fun H => e H.1.1.1.1) fun j ω ρ l h0 => ?_
        have F := leak_set hi j ω (ρ, 1, l)
        rw [← sum_subset (subset_univ (sc.Vr ω ρ)) fun y _ hy => ind_neg fun H => hy (by
          have := H.1.2; rwa [F.Vr, F.pool] at this)]
        refine sum_le_sum fun y _ => ind_mono fun ⟨⟨a1, _⟩, a3⟩ => ?_
        obtain ⟨b1, b2, bRare⟩ := leak_ok hi h0 a1
        refine ⟨b1, ?_⟩
        rw [F.pi, F.W, F.pool] at a3
        rw [jump, bRare _ b2]
        simpa only [lRareJ, lRareRp, Rs, F.view] using a3

lemma hit_key (h : sc.Hyp pa) (hi : sc.Inv st s) {th : ℝ} {ω : (Om X Y M R0 R pa)} {W0 : Finset X} {y : X}
    {b : View X Y M R0 R pa} (hb : b = sc.view st s (sc.Cl st s ω ∪ st.pi ω W0) ω)
    (hc : b.2.1.card ≤ pa.m * pa.k)
    (h2 : ∀ τ, ((sc.PO pa).post (sc.sig st s) b fun ω => ∑ j, ind (sc.ok st s j ω ∧
      st.pi ω (sc.W ω (ω.pool s j).1) = τ ∧ y ∈ sc.Vr ω (ω.pool s j).1)) ≤ pa.c2 * sc.lRareRp st s b τ y)
    (t1 : pa.e3 * pa.c2 * (pa.m * pa.k + 1) ^ pa.k ≤ th / 8) (t2 : pa.k ^ 2 * pa.dl ≤ th / 8)
    (t3 : pa.e2 * (pa.k + 1) * pa.c2 * pa.bb ^ 2 ≤ th / 4)
    (p1 : th ≤ sc.lRarep st s b y) (p2 : 2 * sc.lRarepJ st s b y < sc.lRarep st s b y)
    (hL : ¬ sc.Link st s ω W0) : ∃ U ∈ insert ∅ (st.pi ω W0), y ∈ sc.Lis st s ω U := by
  by_contra hn
  set π0 := st.pi ω W0
  have hπ : π0.card ≤ pa.k := (hi.part ω W0).1.1.card_le.trans (hi.part ω W0).1.2
  have hπ' : (π0.card : ℝ) ≤ pa.k := by exact_mod_cast hπ
  have hc2 : 0 ≤ pa.c2 := by unfold Par.c2; positivity
  let A : Fam X → Finset X → Prop := fun τ U =>
    IsFam pa.k τ ∧ (U = ∅ ∨ U ∈ τ) ∧ τ.erase U ⊆ sc.Cl st s ω
  let G : Fam X → Prop := fun τ => sc.lRareRp st s b τ y < pa.e3 ∨
    (sc.lRareRp st s b τ y ≤ pa.bb ^ 2 * sc.Rs st s τ y ω ∧ ∃ U ∈ insert ∅ π0, A τ U)
  let T := (small pa.k b.2.1).filter G
  have hRs : ∀ τ, 0 ≤ sc.Rs st s τ y ω := fun τ =>
    Law.rat_nonneg _ _ _ (sc.h1_nonneg τ y) (sc.h2_nonneg τ)
  have q1 : sc.lRarep st s b y ≤ sc.lRarepJ st s b y + (∑ pr ∈ π0.offDiag, sc.lk st s b pr.1 pr.2
      + ∑ τ ∈ T, (sc.PO pa).post (sc.sig st s) b fun ω => ∑ j, ind (sc.ok st s j ω ∧
      st.pi ω (sc.W ω (ω.pool s j).1) = τ ∧ y ∈ sc.Vr ω (ω.pool s j).1)) := by
    simp only [lk, Law.post]
    rw [← Law.rat_sum, ← Law.rat_sum]
    refine le_trans ?_ (le_of_eq ((hit_post_add _ _ _ _ _).trans
      (congrArg _ (hit_post_add _ _ _ _ _))))
    refine Law.rat_mono _ _ _ (fun _ => zero_le_one) fun ω' e => ?_
    simp only [lRarec, lRarecJ]
    rw [sum_comm (s := π0.offDiag), sum_comm (s := T), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    set τ := st.pi ω' (sc.W ω' (ω'.pool s j).1) with hτ
    have n1 := ind_nonneg ((sc.ok st s j ω' ∧ y ∈ sc.Vr ω' (ω'.pool s j).1) ∧ sc.lRareJ st s ω' τ y)
    have n2 : 0 ≤ ∑ pr ∈ π0.offDiag, ind (sc.ok st s j ω' ∧ pr.1 ∈ τ ∧ pr.2 ∈ τ) :=
      sum_nonneg fun _ _ => ind_nonneg _
    have n3 : 0 ≤ ∑ τ' ∈ T, ind (sc.ok st s j ω' ∧ τ = τ' ∧ y ∈ sc.Vr ω' (ω'.pool s j).1) :=
      sum_nonneg fun _ _ => ind_nonneg _
    by_cases c1 : sc.lRareJ st s ω' τ y
    · exact le_add_of_le_of_nonneg (ind_mono fun H => ⟨H, c1⟩) (add_nonneg n2 n3)
    by_cases c2 : ∃ pr ∈ π0.offDiag, pr.1 ∈ τ ∧ pr.2 ∈ τ
    · obtain ⟨pr, d1, d2⟩ := c2
      exact le_add_of_nonneg_of_le n1 (le_add_of_le_of_nonneg
        (leak_exists_le _ _ fun H => ⟨pr, d1, H.1, d2⟩) n3)
    refine le_add_of_nonneg_of_le n1 (le_add_of_nonneg_of_le n2
      (leak_exists_le _ _ fun H => ⟨τ, ?_, H.1, rfl, H.2⟩))
    have hp := hi.part ω' (sc.W ω' (ω'.pool s j).1)
    have e' := e.trans hb
    simp only [sig, view, Prod.mk.injEq] at e'
    obtain ⟨e1, e2, e3⟩ := e'
    have hsub : τ ⊆ sc.Cl st s ω ∪ π0 := e2 ▸ leak_ok_subset H.1
    have v1 := hi.view_eq τ e1 fun x hx => (Om.tab_eq.1 e3).2 x (O_mono st ω hsub hx)
    have hcons : IsFam pa.k τ := hp.1
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2 (hb ▸ hsub), hp.1.1.card_le.trans hp.1.2⟩, ?_⟩
    by_cases c3 : sc.lRareRp st s b τ y < pa.e3
    · exact Or.inl c3
    refine Or.inr ⟨?_, ?_⟩
    · by_contra c4
      refine c1 ?_
      rw [lRareJ, e, Rs, v1]
      exact ⟨not_lt.1 c3, not_le.1 c4⟩
    · by_cases c5 : ∃ U ∈ π0, U ∈ τ
      · obtain ⟨U, u1, u2⟩ := c5
        refine ⟨U, mem_insert_of_mem u1, hcons, Or.inr u2, fun U' hU' => ?_⟩
        obtain ⟨u3, u4⟩ := mem_erase.1 hU'
        exact (mem_union.1 (hsub u4)).resolve_right fun u5 =>
          c2 ⟨(U', U), mem_offDiag.2 ⟨u5, u1, u3⟩, u4, u2⟩
      · exact ⟨∅, mem_insert_self _ _, hcons, Or.inl rfl, fun U' hU' =>
          (mem_union.1 (hsub (mem_of_mem_erase hU'))).resolve_right fun u5 =>
            c5 ⟨U', u5, mem_of_mem_erase hU'⟩⟩
  have q2 : ∑ pr ∈ π0.offDiag, sc.lk st s b pr.1 pr.2 ≤ pa.k ^ 2 * pa.dl := by
    refine (sum_le_card_nsmul _ _ pa.dl fun pr hpr => ?_).trans ?_
    · obtain ⟨u1, u2, u3⟩ := mem_offDiag.1 hpr
      exact le_of_not_ge fun u4 => hL ⟨pr, u1, u2, u3, by rw [linkP, ← hb]; exact u4⟩
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ h.dl.le
      have : π0.offDiag.card ≤ pa.k ^ 2 := by
        rw [offDiag_card, sq]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hπ hπ)
      exact_mod_cast this
  have hA0 : ∀ τ, 0 ≤ ∑ U ∈ insert ∅ π0, ind (A τ U) * sc.Rs st s τ y ω := fun τ =>
    sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (hRs τ)
  have q3 : ∑ τ ∈ T, sc.lRareRp st s b τ y ≤
      ∑ τ ∈ T, (pa.e3 + pa.bb ^ 2 * ∑ U ∈ insert ∅ π0, ind (A τ U) * sc.Rs st s τ y ω) := by
    refine sum_le_sum fun τ hτ => ?_
    rcases (mem_filter.1 hτ).2 with g | ⟨g1, g2⟩
    · exact le_add_of_le_of_nonneg g.le (mul_nonneg (by positivity) (hA0 τ))
    · refine le_add_of_nonneg_of_le h.e3.le (g1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      rw [← sum_mul]
      exact le_mul_of_one_le_left (hRs τ)
        ((ind_pos trivial).ge.trans (leak_exists_le _ _ fun _ => g2))
  have q4 : ∑ τ ∈ T, ∑ U ∈ insert ∅ π0, ind (A τ U) * sc.Rs st s τ y ω ≤ (pa.k + 1) * pa.e2 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun τ _ _ => hA0 τ).trans ?_
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ pa.e2 fun U hU => ?_).trans ?_
    · exact le_of_not_ge fun u => hn ⟨U, hU, mem_filter.2 ⟨mem_univ _, u⟩⟩
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ h.e2.le
      exact_mod_cast (card_insert_le _ _).trans (Nat.succ_le_succ hπ)
  have q5 : (T.card : ℝ) ≤ (pa.m * pa.k + 1) ^ pa.k := by
    exact_mod_cast (card_filter_le _ _).trans ((card_small _ _).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ hc) _))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at q3
  have q6 := sum_le_sum fun τ (_ : τ ∈ T) => h2 τ
  rw [← mul_sum] at q6
  have q7 := mul_le_mul_of_nonneg_left (q3.trans (add_le_add
    (mul_le_mul_of_nonneg_right q5 h.e3.le) (mul_le_mul_of_nonneg_left q4 (sq_nonneg _)))) hc2
  nlinarith

variable (sc) in
def lRareg (tok : Finset ℕ) (ω : (Om X Y M R0 R pa)) (ρ : M × R) (n : ℕ) : ℕ :=
  (sc.Vr ω ρ ∩ (sc.St pa tok n).O ω ((sc.St pa tok n).pi ω (sc.W ω ρ))).card

lemma hit_pool_bound (h : sc.Hyp pa) (tok : Finset ℕ) (s : Fin pa.S) {th : ℝ}
    (t1 : pa.e3 * pa.c2 * (pa.m * pa.k + 1) ^ pa.k ≤ th / 8) (t2 : pa.k ^ 2 * pa.dl ≤ th / 8)
    (t3 : pa.e2 * (pa.k + 1) * pa.c2 * pa.bb ^ 2 ≤ th / 4) :
    ((sc.PO pa).E fun ω => ∑ j, ind (sc.lRarePhi (sc.St pa tok s) s th j ω)) ≤ pa.m * sc.Ef pa fun ω ρ =>
      (ind (sc.good ω ρ) * ind (sc.Link (sc.St pa tok s) s ω (sc.W ω ρ))
        + ind (sc.lRareg tok ω ρ s < sc.lRareg tok ω ρ (s + 1)))
      + (ind (sc.good ω ρ ∧ ∃ U ∈ insert ∅ ((sc.St pa tok s).pi ω (sc.W ω ρ)),
          pa.LU U < (sc.Lis (sc.St pa tok s) s ω U).card)
        + ind (sc.badHit (sc.St pa tok s) s (sc.pick (sc.St pa tok s) s) ω ρ)) := by
  have hi := sc.inv h tok s s.2.le
  have hi' := sc.inv h tok (s + 1) s.2
  simp only [← ind_and']
  refine leak_palm_le (s := s) _ _ (fun _ _ => add_nonneg (add_nonneg (ind_nonneg _) (ind_nonneg _))
    (add_nonneg (ind_nonneg _) (ind_nonneg _))) (fun j ω e => ind_neg fun H => e H.1.1.1)
    fun j ω ρ l h0 => ?_
  have four : ∀ P a b c d : Prop, (P → ¬ a → ¬ c → ¬ d → b) →
      ind P ≤ (ind a + ind b) + (ind c + ind d) := by
    intro P a b c d H
    by_cases P <;> by_cases a <;> by_cases b <;> by_cases c <;> by_cases d <;> simp_all [ind] <;>
      norm_num
  refine four _ _ _ _ _ fun ⟨a1, y, a2, a3, a4, a5⟩ n1 n2 n3 => ?_
  have F := leak_set hi j ω (ρ, 1, l)
  obtain ⟨b1, b2, -⟩ := leak_ok hi h0 a1
  rw [F.Vr, F.pool] at a2
  obtain ⟨U, u1, u2⟩ := hit_key h hi b2 (by
      refine (card_biUnion_le_card_mul _ _ pa.k fun i _ => hi.leak_card _ _).trans ?_
      rw [← card_PJ]; exact Nat.mul_le_mul_right _ (card_le_univ _))
    (fun τ => le_trans (Law.rat_mono _ _ _ (fun _ => zero_le_one) fun ω' _ => sum_le_sum fun j _ =>
      ind_mono fun H => ⟨closure_ok_to_ok2 H.1, H.1.1.1, (leak_of_one H.1.1.1 H.1.1.2).trans H.2.1, H.2.2⟩)
      (sc.palm_bound h tok s 1 _ τ y)) t1 t2 t3 a4 a5 fun hl => n1 ⟨b1, hl⟩
  have hU0 : U ⊆ ((sc.St pa tok s).pi ω (sc.W ω ρ)).biUnion id := by
    rcases mem_insert.1 u1 with rfl | u
    · exact empty_subset _
    · exact (hi.part _ _).1.1.sub u
  have hUW := hU0.trans (hi.part _ _).2
  have hy : y ∈ (sc.St pa tok (s + 1)).Lam ω U := by
    rw [St_succ]
    by_contra hy
    exact n3 ⟨U, mem_filter.2 ⟨mem_powerset.2 (hUW.trans inter_subset_left),
      (card_le_card hU0).trans (hi.part _ _).1.2⟩, le_of_not_gt fun c => n2 ⟨b1, U, u1, c⟩, y, a2, u2, hy⟩
  obtain ⟨m1, m2, -⟩ := sc.pi_le (tok := tok) h (Nat.le_succ s) s.2 ω (sc.W ω ρ)
  refine card_lt_card ⟨inter_subset_inter_left m2, fun hs => ?_⟩
  have y1 : y ∈ (sc.St pa tok (s + 1)).O ω ((sc.St pa tok (s + 1)).pi ω (sc.W ω ρ)) := by
    rcases mem_insert.1 u1 with rfl | u
    · exact mem_biUnion.2 ⟨∅, mem_insert_self _ _, hy⟩
    · obtain ⟨U', w1, w2⟩ := m1 U u
      exact mem_biUnion.2 ⟨U', mem_insert_of_mem w1, hi'.mono ω _ _ w2 hy⟩
  have y2 := O_mono _ ω (subset_union_right (s₁ := sc.Cl (sc.St pa tok s) s ω))
    (mem_inter.1 (hs (mem_inter.2 ⟨a2, y1⟩))).2
  have y3 := (mem_filter.1 a3).2.1
  rw [b2] at y3
  simp [view, Om.tab, y2] at y3

lemma hit_split (th : ℝ) (ω : (Om X Y M R0 R pa)) :
    ∑ j, ind (sc.fg s j ω ∧ ∃ y ∈ sc.Vr ω (ω.pool s j).1, y ∈ sc.Hv st s (sc.sig st s ω)) ≤
      ∑ _j : pa.PJ, ind (¬ pa.m ≤ 8 * (ω.un s + 1))
      + ∑ j, ind (¬ Disjoint (st.pi ω (sc.W ω (ω.pool s j).1)) (sc.ClA st s (· ≠ j) ω))
      + ∑ y, ind (y ∈ sc.Hv st s (sc.sig st s ω) ∧
          sc.lRarep st s (sc.sig st s ω) y < th) * sc.lRarec st s y ω
      + ∑ y, ind (sc.lRarep st s (sc.sig st s ω) y ≤
          2 * sc.lRarepJ st s (sc.sig st s ω) y) * sc.lRarec st s y ω
      + ∑ j, ind (sc.lRarePhi st s th j ω) := by
  simp only [lRarec, mul_sum, ← ind_and']
  rw [sum_comm (s := (univ : Finset X)), sum_comm (s := (univ : Finset X))]
  simp only [← sum_add_distrib (s := (univ : Finset pa.PJ))]
  refine sum_le_sum fun j _ => ?_
  have five : ∀ (P a b e : Prop) (c d : X → Prop), (P → a → b → (∀ y, ¬ c y) → (∀ y, ¬ d y) → e) →
      ind P ≤ ind (¬ a) + ind (¬ b) + ∑ y, ind (c y) + ∑ y, ind (d y) + ind e := by
    intro P a b e c d H
    have h1 := leak_exists_le univ c (Q := ¬ ∀ y, ¬ c y) fun h => by simpa using h
    have h2 := leak_exists_le univ d (Q := ¬ ∀ y, ¬ d y) fun h => by simpa using h
    generalize (∀ y, ¬ c y) = c' at *
    generalize (∀ y, ¬ d y) = d' at *
    refine le_trans (b := ind (¬ a) + ind (¬ b) + ind (¬ c') + ind (¬ d') + ind e) ?_ (by linarith)
    clear h1 h2
    by_cases P <;> by_cases a <;> by_cases b <;> by_cases c' <;> by_cases d' <;> by_cases e <;>
      simp_all [ind] <;> norm_num
  refine five _ _ _ _ _ _ fun ⟨a1, y, a2, a3⟩ b1 b2 bRare bHit => ?_
  have ok : sc.ok st s j ω := ⟨a1, b2, b1⟩
  exact ⟨ok, y, a2, a3, le_of_not_gt fun c => bRare y ⟨⟨a3, c⟩, ok, a2⟩,
    lt_of_not_ge fun c => bHit y ⟨c, ok, a2⟩⟩

variable (sc)
theorem hit_sum_bound (h : sc.Hyp pa) (tok : Finset ℕ) : sc.HitSumLe pa tok := by
  intro J th htok hJ hth t1 t2 t3
  have h3 := sc.rare_list_bound h tok
  have h4 := sc.bad_hit_bound h tok
  have hm : (0 : ℝ) ≤ pa.m := by positivity
  let A : Fin pa.S → ℝ := fun s => sc.Ef pa fun ω ρ => ∑ y ∈ sc.Vr ω ρ, ind (sc.good ω ρ ∧
    sc.jump (sc.St pa tok s) s ((sc.St pa tok s).pi ω (sc.W ω ρ)) y ω)
  let B : Fin pa.S → ℝ := fun s => sc.Ef pa fun ω ρ =>
    ind (sc.good ω ρ) * ind (sc.Link (sc.St pa tok s) s ω (sc.W ω ρ))
        + ind (sc.lRareg tok ω ρ s < sc.lRareg tok ω ρ (s + 1))
  have hA : ∑ s, A s ≤ b1 pa J := (sc.jump_sum_bound h tok J hJ).1
  have hB : ∑ s, B s ≤ 2 * pa.k + pa.v := by
    simp only [B, Ef]
    rw [← Law.E_sum]
    refine Law.E_le _ fun ω => ?_
    rw [← Law.E_sum]
    refine Law.E_le _ fun ρ => ?_
    rw [sum_add_distrib, ← mul_sum]
    refine add_le_add ?_ ?_
    · by_cases g : sc.good ω ρ
      · rw [ind_pos g, one_mul]
        exact (sc.links_le h ω _).trans (by exact_mod_cast Nat.mul_le_mul_left 2 htok)
      · rw [ind_neg g, zero_mul]; positivity
    · rw [Fin.sum_univ_eq_sum_range (fun i => ind (sc.lRareg tok ω ρ i < sc.lRareg tok ω ρ (i + 1)))]
      refine (hit_grow _ _ fun i hi => card_le_card (inter_subset_inter_left
        (sc.pi_le h (Nat.le_succ i) hi ω _).2.1)).trans ?_
      exact_mod_cast (card_le_card inter_subset_left).trans (sc.Vr_card h ω ρ)
  have one : ∀ s : Fin pa.S, ∑ j, sc.Hit (sc.St pa tok s) s j ≤
      (pa.m * (0.92 : ℝ) ^ pa.m + pa.m * (pa.v * pa.m / (pa.t + 1)) + th * (2 * pa.v * pa.d)
        + pa.m * (bRare pa + bHit pa)) + (2 * pa.m * A s + pa.m * B s) := by
    intro s
    have hi := sc.inv h tok s s.2.le
    simp only [Hit]
    rw [← Law.E_sum]
    refine (Law.E_mono _ (hit_split th)).trans ?_
    simp only [Law.E_add]
    have e1 : ((sc.PO pa).E fun ω => ∑ _j : pa.PJ, ind (¬ pa.m ≤ 8 * (ω.un s + 1)))
        ≤ pa.m * (0.92 : ℝ) ^ pa.m := by
      rw [Law.E_sum, ← nsmul_eq_mul]
      exact (sum_le_card_nsmul _ _ _ fun _ _ => sc.hit_typical s).trans (by rw [card_univ, card_PJ])
    have e2 : ((sc.PO pa).E fun ω => ∑ j, ind (¬ Disjoint ((sc.St pa tok s).pi ω
        (sc.W ω (ω.pool s j).1)) (sc.ClA (sc.St pa tok s) s (· ≠ j) ω)))
        ≤ pa.m * (pa.v * pa.m / (pa.t + 1)) := by
      rw [Law.E_sum, ← nsmul_eq_mul]
      exact (sum_le_card_nsmul _ _ _ fun j _ => hit_unclean h hi j).trans
        (by rw [card_univ, card_PJ])
    have e3 := hit_low_weight (st := sc.St pa tok s) (s := s) h hth
    have e4 : _ ≤ 2 * (pa.m * A s) := hit_doubling hi
    have e5 := hit_pool_bound h tok s t1 t2 t3
    have ef : ∀ g g' : (Om X Y M R0 R pa) → M × R → ℝ,
        (sc.Ef pa fun ω ρ => g ω ρ + g' ω ρ) = sc.Ef pa g + sc.Ef pa g' := fun g g' => by
      simp only [Ef, Law.E_add]
    rw [ef, ef (fun ω ρ => ind (sc.good ω ρ ∧ _))] at e5
    have e6 := e5.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (B s)) (add_le_add (h3 s) (h4 s))) hm)
    linarith
  refine (sum_le_sum fun s _ => one s).trans ?_
  rw [sum_add_distrib, sum_add_distrib (f := fun s => 2 * pa.m * A s), ← mul_sum, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hA hm, mul_le_mul_of_nonneg_left hB hm]
end Scheme
end PlainSigFloors
#print axioms PlainSigFloors.Scheme.palm_bound
#print axioms PlainSigFloors.Scheme.hit_sum_bound
