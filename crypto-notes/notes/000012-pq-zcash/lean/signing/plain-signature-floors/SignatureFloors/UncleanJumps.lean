-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.GrowthSplit
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

lemma jump_type_split {t : Fin 3} (h : t ≠ 0) (p : Prop) : ind p ≤ ind (t = 1 ∧ p) + ind (t = 2 ∧ p) := by
  have : t = 1 ∨ t = 2 := by
    have := t.2
    simp only [ne_eq, Fin.ext_iff] at *
    simp at *; omega
  rcases this with e | e
  · exact le_add_of_le_of_nonneg (ind_mono fun H => ⟨e, H⟩) (ind_nonneg _)
  · exact le_add_of_nonneg_of_le (ind_nonneg _) (ind_mono fun H => ⟨e, H⟩)
lemma jump_type_split' {t : Fin 3} {p : Prop} (h : p → t ≠ 0) : ind p ≤ ind (t = 1 ∧ p) + ind (t = 2 ∧ p) := by
  by_cases hp : p
  · exact jump_type_split (h hp) p
  · rw [ind_neg hp]; exact add_nonneg (ind_nonneg _) (ind_nonneg _)

lemma jump_five_split (P a b c d e : Prop) (H : P → a → b → ¬ c → ¬ e → d) :
    ind P ≤ ind (¬ a) + ind (¬ b) + ind c + ind d + ind e := by
  by_cases P <;> by_cases a <;> by_cases b <;> by_cases c <;> by_cases d <;> by_cases e <;>
    simp_all [ind] <;> norm_num

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par} (st : State X (Om X Y M R0 R pa)) (s : Fin pa.S)

def lPostcJ (y : X) (ω : (Om X Y M R0 R pa)) : ℝ := ∑ j, ind ((sc.okTypical st s j ω ∧ y ∈ sc.Vr ω (ω.pool s j).1) ∧
  sc.lRareJ st s ω (sc.leak st ω (ω.pool s j)) y)
def lPostpJ (b : View X Y M R0 R pa) (y : X) : ℝ := (sc.PO pa).post (sc.sig st s) b (sc.lPostcJ st s y)
def lPostk (b : View X Y M R0 R pa) (y : X) (U U' : Finset X) : ℝ :=
  (sc.PO pa).post (sc.sig st s) b fun ω => ∑ j, ind (sc.okTypical st s j ω ∧ y ∈ sc.Vr ω (ω.pool s j).1 ∧
    U ∈ sc.leak st ω (ω.pool s j) ∧ U' ∈ sc.leak st ω (ω.pool s j))
def lPostJP (ω : (Om X Y M R0 R pa)) (ρ : M × R) : Prop :=
  sc.good ω ρ ∧ Disjoint (st.pi ω (sc.W ω ρ)) (sc.Cl st s ω) ∧ pa.m ≤ 4 * ω.un s ∧ ∃ y ∈ sc.Vr ω ρ,
    sc.py st s (sc.view st s (sc.Cl st s ω ∪ st.pi ω (sc.W ω ρ)) ω) y
      ≤ 4 * sc.lPostpJ st s (sc.view st s (sc.Cl st s ω ∪ st.pi ω (sc.W ω ρ)) ω) y

lemma jump_typical : ((sc.PO pa).E fun ω => ind (¬ pa.m ≤ 4 * ω.un s)) ≤ (0.992 : ℝ) ^ pa.m := by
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
  calc _ ≤ (sc.PO pa).E fun ω => 1.19 ^ pa.m * ∏ j, g (ω.pool s j) := by
        refine Law.E_mono _ fun ω => ?_
        have e : ∏ j, g (ω.pool s j) = (1 / 2) ^ ω.un s := by
          simp only [g, Om.un]; rw [prod_ite]; simp
        rw [e]
        by_cases h : pa.m ≤ 4 * ω.un s
        · rw [ind_neg (not_not.2 h)]; positivity
        · rw [ind_pos h]
          calc (1 : ℝ) ≤ (1.19 ^ 4 * (1 / 2)) ^ ω.un s := one_le_pow₀ (by norm_num)
            _ ≤ _ := by
              rw [mul_pow, ← pow_mul]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                (by positivity)
    _ ≤ _ := by
        rw [Law.E_mul, key, card_univ, card_PJ, ← mul_pow]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

variable {sc st s}
lemma jump_kernel_eq (b : View X Y M R0 R pa) (y : X) (U U' : Finset X) :
    sc.lPostk st s b y U U' = sc.lky st s b y U U' * sc.py st s b y := by
  rw [py, Law.post, Law.rat, ← mul_div_assoc, lky, Law.rat_mul_eq _ _ _ (C := 1)
    (fun ω => sum_nonneg fun _ _ => ind_nonneg _) fun ω => by
      rw [one_mul]; exact sum_le_sum fun j _ => ind_mono fun H => ⟨H.1, H.2.1⟩]
  rfl

lemma jump_key (h : sc.Hyp pa) (hi : sc.Inv st s) {th : ℝ} {ω : (Om X Y M R0 R pa)} {W0 : Finset X} {y : X}
    {b : View X Y M R0 R pa} (hb : b = sc.view st s (sc.Cl st s ω ∪ st.pi ω W0) ω)
    (hth : 0 < th)
    (h2 : ∀ τ, ((sc.PO pa).post (sc.sig st s) b fun ω => ∑ j, ind (sc.okTypical st s j ω ∧
      sc.leak st ω (ω.pool s j) = τ ∧ y ∈ sc.Vr ω (ω.pool s j).1)) ≤ 2 * pa.c2 * sc.lRareRp st s b τ y)
    (t1 : pa.e3 * pa.c2 * (pa.m * pa.k + 1) ^ pa.k ≤ th / 8)
    (t2 : pa.e2 * (pa.k + 1) * pa.c2 * pa.bb ^ 2 ≤ th / 8)
    (p1 : th ≤ sc.py st s b y) (p2 : 4 * sc.lPostpJ st s b y < sc.py st s b y)
    (hL : ¬ ∃ pr : Finset X × Finset X, pr.1 ∈ st.pi ω W0 ∧ pr.2 ∈ st.pi ω W0 ∧
      pr.1 ≠ pr.2 ∧ sc.tripP st s ω W0 y pr.1 pr.2) :
    ∃ U ∈ insert ∅ (st.pi ω W0), y ∈ sc.Lis st s ω U := by
  by_contra hn
  have hc : b.2.1.card ≤ pa.m * pa.k := by
    by_contra hc
    have : sc.py st s b y ≤ 0 := Law.rat_le _ _ _ le_rfl (fun _ => zero_le_one) fun ω' e => by
      refine absurd ?_ hc
      rw [← e]
      refine (card_biUnion_le_card_mul _ _ pa.k fun i _ => hi.leak_card _ _).trans ?_
      rw [← card_PJ]; exact Nat.mul_le_mul_right _ (card_le_univ _)
    linarith
  set π0 := st.pi ω W0
  have hπ : π0.card ≤ pa.k := (hi.part ω W0).1.1.card_le.trans (hi.part ω W0).1.2
  have hπ' : (π0.card : ℝ) ≤ pa.k := by exact_mod_cast hπ
  have hc2 : 0 ≤ 2 * pa.c2 := by unfold Par.c2; positivity
  let A : Fam X → Finset X → Prop := fun τ U =>
    IsFam pa.k τ ∧ (U = ∅ ∨ U ∈ τ) ∧ τ.erase U ⊆ sc.Cl st s ω
  let G : Fam X → Prop := fun τ => sc.lRareRp st s b τ y < pa.e3 ∨
    (sc.lRareRp st s b τ y ≤ pa.bb ^ 2 * sc.Rs st s τ y ω ∧ ∃ U ∈ insert ∅ π0, A τ U)
  let T := (small pa.k b.2.1).filter G
  have hRs : ∀ τ, 0 ≤ sc.Rs st s τ y ω := fun τ =>
    Law.rat_nonneg _ _ _ (sc.h1_nonneg τ y) (sc.h2_nonneg τ)
  have q1 : sc.py st s b y ≤ sc.lPostpJ st s b y + (∑ pr ∈ π0.offDiag, sc.lPostk st s b y pr.1 pr.2
      + ∑ τ ∈ T, (sc.PO pa).post (sc.sig st s) b fun ω => ∑ j, ind (sc.okTypical st s j ω ∧
      sc.leak st ω (ω.pool s j) = τ ∧ y ∈ sc.Vr ω (ω.pool s j).1)) := by
    simp only [lPostk, Law.post]
    rw [← Law.rat_sum, ← Law.rat_sum]
    refine le_trans ?_ (le_of_eq ((hit_post_add _ _ _ _ _).trans
      (congrArg _ (hit_post_add _ _ _ _ _))))
    refine Law.rat_mono _ _ _ (fun _ => zero_le_one) fun ω' e => ?_
    simp only [nY, lPostcJ]
    rw [sum_comm (s := π0.offDiag), sum_comm (s := T), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    set τ := sc.leak st ω' (ω'.pool s j) with hτ
    have n1 := ind_nonneg ((sc.okTypical st s j ω' ∧ y ∈ sc.Vr ω' (ω'.pool s j).1) ∧ sc.lRareJ st s ω' τ y)
    have n2 : 0 ≤ ∑ pr ∈ π0.offDiag, ind (sc.okTypical st s j ω' ∧ y ∈ sc.Vr ω' (ω'.pool s j).1 ∧
        pr.1 ∈ τ ∧ pr.2 ∈ τ) :=
      sum_nonneg fun _ _ => ind_nonneg _
    have n3 : 0 ≤ ∑ τ' ∈ T, ind (sc.okTypical st s j ω' ∧ τ = τ' ∧ y ∈ sc.Vr ω' (ω'.pool s j).1) :=
      sum_nonneg fun _ _ => ind_nonneg _
    by_cases c1 : sc.lRareJ st s ω' τ y
    · exact le_add_of_le_of_nonneg (ind_mono fun H => ⟨H, c1⟩) (add_nonneg n2 n3)
    by_cases c2 : ∃ pr ∈ π0.offDiag, pr.1 ∈ τ ∧ pr.2 ∈ τ
    · obtain ⟨pr, d1, d2⟩ := c2
      exact le_add_of_nonneg_of_le n1 (le_add_of_le_of_nonneg
        (leak_exists_le _ _ fun H => ⟨pr, d1, H.1, H.2, d2⟩) n3)
    refine le_add_of_nonneg_of_le n1 (le_add_of_nonneg_of_le n2
      (leak_exists_le _ _ fun H => ⟨τ, ?_, H.1, rfl, H.2⟩))
    have hp := hi.leak_fam ω' (ω'.pool s j)
    have e' := e.trans hb
    simp only [sig, view, Prod.mk.injEq] at e'
    obtain ⟨e1, e2, e3⟩ := e'
    have hsub : τ ⊆ sc.Cl st s ω ∪ π0 := e2 ▸ closure_leak_sub j ω'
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
  have q2 : ∑ pr ∈ π0.offDiag, sc.lPostk st s b y pr.1 pr.2 ≤ sc.py st s b y / 4 := by
    have k0 : (0 : ℝ) < pa.k := by exact_mod_cast h.hk
    have p0 : 0 ≤ sc.py st s b y := by linarith
    refine (sum_le_card_nsmul _ _ (1 / (4 * pa.k ^ 2) * sc.py st s b y) fun pr hpr => ?_).trans ?_
    · obtain ⟨u1, u2, u3⟩ := mem_offDiag.1 hpr
      rw [jump_kernel_eq]
      exact mul_le_mul_of_nonneg_right
        (le_of_not_ge fun u4 => hL ⟨pr, u1, u2, u3, by rw [tripP, ← hb]; exact u4⟩) p0
    · rw [nsmul_eq_mul]
      have : π0.offDiag.card ≤ pa.k ^ 2 := by
        rw [offDiag_card, sq]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hπ hπ)
      have h' : (π0.offDiag.card : ℝ) ≤ pa.k ^ 2 := by exact_mod_cast this
      refine (mul_le_mul_of_nonneg_right h' (by positivity)).trans_eq ?_
      field_simp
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

lemma jump_unclean (h : sc.Hyp pa) (hi : sc.Inv st s) :
    (sc.Ef pa fun ω ρ => ind (¬ Disjoint (st.pi ω (sc.W ω ρ)) (sc.Cl st s ω)))
      ≤ pa.v * pa.m / (pa.t + 1) := by
  let z : Fin pa.N := ⟨0, h.hN⟩
  calc _ ≤ (sc.PO pa).E fun ω => ∑ i, ind (∃ x ∈ sc.Vr ω (ω.cell (.inr (s, .inr z))).1,
          x ∈ sc.V ω.1 ω.f (ω.cell (closure_slot s i)).1 ω.f ∧
          ∀ i, x ∉ sc.V ω.1 ω.f (ω.cell (.inl i)).1 ω.f) := by
        rw [sc.PO_run (.inr (s, .inr z))]
        refine Law.E_mono _ fun ω => Law.E_mono _ fun ρ => leak_exists_le _ _ fun H => ?_
        obtain ⟨U, h1, h2⟩ := not_disjoint_iff.1 H
        obtain ⟨i, h3, h4⟩ := mem_biUnion.1 h2
        obtain ⟨-, h5, h6, -⟩ := hi.leak_mem h4
        obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 h5
        refine ⟨i, mem_univ _, x, ?_, ?_, fun i' hi' => (mem_sdiff.1 (mem_inter.1 (h6 hx)).2).2 ?_⟩
        · rw [Om.set_cell]; exact (mem_inter.1 ((hi.part _ _).2 ((hi.part _ _).1.1.sub h1 hx))).1
        · rw [Om.set_cell_ne _ (by simp)]; exact (mem_inter.1 (h6 hx)).1
        · rw [Om.set_cell_ne _ (by simp)] at hi'
          exact mem_biUnion.2 ⟨i', mem_univ _, hi'⟩
    _ ≤ _ := by
        rw [Law.E_sum]
        refine (sum_le_card_nsmul _ _ _ fun i _ => sc.meet h (fun r f ρ => sc.V r f ρ f)
          (s, .inr z) (s, .inl i) (by simp)).trans_eq ?_
        rw [card_univ, card_PJ, nsmul_eq_mul]; ring

lemma jump_pool_bound (hi : sc.Inv st s) (ty : Fin 3) :
    ((sc.PO pa).E fun ω => ∑ j, ∑ y, ind ((ω.pool s j).2.1 = ty ∧
      (sc.okTypical st s j ω ∧ y ∈ sc.Vr ω (ω.pool s j).1) ∧ sc.lRareJ st s ω (sc.leak st ω (ω.pool s j)) y))
      ≤ pa.m * sc.Ef pa fun ω ρ => (labs X pa.k pa.v).E fun l => ∑ y ∈ sc.Vr ω ρ,
        ind (sc.good ω ρ ∧ sc.jump st s (sc.leak st ω (ρ, ty, l)) y ω) := by
  refine closure_palm_type (s := s) ty _ _ (fun _ _ _ => sum_nonneg fun _ _ => ind_nonneg _)
    (fun j ω e => sum_eq_zero fun y _ => ind_neg fun H => e H.1) fun j ω ρ l h0 => ?_
  have F := leak_set hi j ω (ρ, ty, l)
  rw [← sum_subset (subset_univ (sc.Vr ω ρ)) fun y _ hy => ind_neg fun H => hy (by
    have := H.2.1.2; rwa [F.Vr, F.pool] at this)]
  refine sum_le_sum fun y _ => ind_mono fun ⟨_, ⟨a1, _⟩, a3⟩ => ?_
  obtain ⟨b1, b2, bRare⟩ := closure_ok2_fill hi h0 a1
  refine ⟨b1, ?_⟩
  rw [F.leak, F.pool] at a3
  rw [jump, bRare _ b2]
  simpa only [lRareJ, lRareRp, Rs, F.view] using a3

lemma jump_prob_bound (h : sc.Hyp pa) (hi : sc.Inv st s) :
    (sc.Ef pa fun ω ρ => ind (sc.lPostJP st s ω ρ)) ≤ 16 *
      ((sc.Ef pa fun ω ρ => ∑ y ∈ sc.Vr ω ρ, ind (sc.good ω ρ ∧ sc.jump st s (st.pi ω (sc.W ω ρ)) y ω))
      + sc.Ef pa fun ω ρ => (labs X pa.k pa.v).E fun l => ∑ y ∈ sc.Vr ω ρ,
        ind (sc.good ω ρ ∧ sc.jump st s (scat (sc.W ω ρ) l) y ω)) := by
  have hm := r_mpos h
  have n0 : ∀ y ω, 0 ≤ sc.nY st s y ω := fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
  have j0 : ∀ y ω, 0 ≤ sc.lPostcJ st s y ω := fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
  refine le_of_mul_le_mul_left ?_ hm
  calc _ ≤ (sc.PO pa).E fun ω => 4 * ∑ j, ind ((ω.cell (closure_slot s j)).2.1 = 0) *
          sc.rho.E fun ρ => ind (sc.lPostJP st s ω ρ) := by
        rw [Ef, ← Law.E_mul]
        refine Law.E_mono _ fun ω => ?_
        rw [← sum_mul, ← leak_unfilled_count, ← mul_assoc]
        by_cases ht : pa.m ≤ 4 * ω.un s
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht)
            (Law.E_nonneg _ fun _ => ind_nonneg _)
        · have : ∀ ρ, ind (sc.lPostJP st s ω ρ) = 0 := fun ρ => ind_neg fun H => ht H.2.2.1
          simp [this]
    _ ≤ 4 * ∑ j, (sc.PO pa).E fun ω => ∑ y, ind (sc.py st s (sc.sig st s ω) y ≤
          4 * sc.lPostpJ st s (sc.sig st s ω) y ∧ sc.okTypical st s j ω ∧ y ∈ sc.Vr ω (ω.pool s j).1) := by
        rw [Law.E_mul, Law.E_sum]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num)
        refine le_trans (le_trans ?_ (sc.PO_palm (closure_slot s j) 1 _).ge) (Law.E_mono _ fun ω =>
          mul_le_of_le_one_left (sum_nonneg fun _ _ => ind_nonneg _) (ind_le_one _))
        refine Law.E_mono _ fun ω => ?_
        by_cases h0 : (ω.cell (closure_slot s j)).2.1 = 0
        swap
        · simp [ind_neg h0]
        refine mul_le_mul_of_nonneg_left (Law.E_mono _ fun ρ => Law.le_E _ fun l =>
          leak_exists_le _ _ fun ⟨g1, g2, g3, y, g4, g5⟩ => ⟨y, mem_univ _, ?_⟩) (ind_nonneg _)
        have F := leak_set hi j ω (ρ, 1, l)
        have ne : ((ρ, 1, l) : Cell X M R pa.k).2.1 ≠ 0 := by simp
        have lk : sc.leak st ω (ρ, 1, l) = st.pi ω (sc.W ω ρ) := leak_of_one rfl g1
        have ok : sc.okTypical st s j (ω.set (closure_slot s j) (ρ, 1, l)) := by
          refine ⟨by rw [F.pool]; exact ne, by rw [F.good, F.pool]; exact g1,
            by rw [F.leak, F.pool, F.ClA h0, lk]; exact g2, ?_⟩
          rw [F.un h0 ne]; omega
        refine ⟨?_, ok, by rw [F.Vr, F.pool]; exact g4⟩
        rw [(closure_ok2_fill hi h0 ok).2.1, lk]; exact g5
    _ = 4 * ∑ y, (sc.PO pa).E fun ω => ind (sc.py st s (sc.sig st s ω) y ≤
          4 * sc.lPostpJ st s (sc.sig st s ω) y) * sc.nY st s y ω := by
        congr 1
        simp only [nY, mul_sum, ← ind_and', Law.E_sum]
        exact sum_comm
    _ ≤ 4 * ∑ y, (sc.PO pa).E fun ω => 4 * sc.lPostcJ st s y ω := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by norm_num)
        rw [← Law.E_post _ (sc.sig st s) _ _ (fun ω ω' e => by rw [e]) (n0 y),
          ← Law.E_post _ (sc.sig st s) (fun _ => 4) _ (fun _ _ _ => rfl) (j0 y)]
        refine Law.E_mono _ fun ω => ?_
        by_cases e : sc.py st s (sc.sig st s ω) y ≤ 4 * sc.lPostpJ st s (sc.sig st s ω) y
        · rw [ind_pos e, one_mul]; exact e
        · rw [ind_neg e, zero_mul]
          exact mul_nonneg (by norm_num) (Law.rat_nonneg _ _ _ (j0 y) fun _ => zero_le_one)
    _ ≤ _ := by
        simp only [Law.E_mul]
        rw [← mul_sum, ← Law.E_sum]
        have a1 := (jump_pool_bound hi 1).trans (mul_le_mul_of_nonneg_left (b := _) (c := sc.Ef pa fun ω ρ =>
          ∑ y ∈ sc.Vr ω ρ, ind (sc.good ω ρ ∧ sc.jump st s (st.pi ω (sc.W ω ρ)) y ω))
          (Law.E_mono _ fun ω => Law.E_mono _ fun ρ => Law.E_le _ fun l => sum_le_sum fun y _ =>
            ind_mono fun H => ⟨H.1, by have := H.2; rwa [leak_of_one rfl H.1] at this⟩) hm.le)
        have a2 := (jump_pool_bound hi 2).trans (mul_le_mul_of_nonneg_left (b := _) (c := sc.Ef pa fun ω ρ =>
          (labs X pa.k pa.v).E fun l => ∑ y ∈ sc.Vr ω ρ,
            ind (sc.good ω ρ ∧ sc.jump st s (scat (sc.W ω ρ) l) y ω))
          (Law.E_mono _ fun ω => Law.E_mono _ fun ρ => Law.E_mono _ fun l => sum_le_sum fun y _ =>
            ind_mono fun H => ⟨H.1, by have := H.2; rwa [leak_scatter rfl H.1] at this⟩) hm.le)
        have a3 := add_le_add a1 a2
        rw [← Law.E_add] at a3
        have a4 := le_trans (a := (sc.PO pa).E fun ω => ∑ y, sc.lPostcJ st s y ω)
          (Law.E_mono _ fun ω => by
            simp only [lPostcJ]
            rw [sum_comm, ← sum_add_distrib]
            refine sum_le_sum fun j _ => ?_
            rw [← sum_add_distrib]
            exact sum_le_sum fun y _ => jump_type_split' fun H => H.1.1.1) a3
        linarith

variable (sc)
theorem jump_bound (h : sc.Hyp pa) (tok : Finset ℕ) : sc.LNext pa tok := by
  intro J hJ t1 t3
  obtain ⟨j1, j2⟩ := sc.jump_sum_bound h tok J hJ
  have j3 := mul_le_mul_of_nonneg_left (add_le_add j1 j2) (show (0 : ℝ) ≤ 16 by norm_num)
  rw [← sum_add_distrib, mul_sum] at j3
  have j4 := (sum_le_sum fun (s : Fin pa.S) _ => jump_prob_bound h (sc.inv h tok s s.2.le)).trans j3
  have one : ∀ s : Fin pa.S, (sc.Ef pa fun ω ρ => ind (sc.badNext (sc.St pa tok s) s ω ρ)) ≤
      ((0.992 : ℝ) ^ pa.m + pa.v * pa.m / (pa.t + 1) + bRare pa + bHit pa)
        + sc.Ef pa fun ω ρ => ind (sc.lPostJP (sc.St pa tok s) s ω ρ) := by
    intro s
    have hi := sc.inv h tok s s.2.le
    have e1 : (sc.Ef pa fun ω _ => ind (¬ pa.m ≤ 4 * ω.un s)) ≤ (0.992 : ℝ) ^ pa.m := by
      simp only [Ef, Law.E_const]; exact sc.jump_typical s
    refine le_trans ?_ (add_le_add (add_le_add (add_le_add (add_le_add e1 (jump_unclean h hi))
      (sc.rare_list_bound h tok s)) (sc.bad_hit_bound h tok s)) le_rfl)
    simp only [Ef, ← Law.E_add]
    refine Law.E_mono _ fun ω => Law.E_mono _ fun ρ => ?_
    refine jump_five_split _ _ _ _ _ _ fun ⟨g, y, y1, y2, y3⟩ n1 n2 n3 n4 => ?_
    obtain ⟨y4, y5⟩ := mem_sdiff.1 y1
    have yV := (mem_inter.1 y4).1
    obtain ⟨U, u1, u2⟩ := jump_key h hi rfl h.θ (fun τ => by
        rw [mul_assoc, two_mul]
        refine le_trans ?_ (add_le_add (sc.palm_bound h tok s 1 _ τ y) (sc.palm_bound h tok s 2 _ τ y))
        rw [← hit_post_add]
        refine Law.rat_mono _ _ _ (fun _ => zero_le_one) fun ω' _ => ?_
        rw [← sum_add_distrib]
        exact sum_le_sum fun j _ => (jump_type_split' fun H => H.1.1).trans (add_le_add
          (ind_mono fun H => ⟨H.2.1, H.1, H.2.2⟩) (ind_mono fun H => ⟨H.2.1, H.1, H.2.2⟩)))
      t1 t3 (le_of_not_gt fun c => y3 ⟨c, n2, n1⟩) (lt_of_not_ge fun c => n4 ⟨g, n2, n1, y, yV, c⟩) y2
    have hU0 : U ⊆ ((sc.St pa tok s).pi ω (sc.W ω ρ)).biUnion id := by
      rcases mem_insert.1 u1 with rfl | u
      · exact empty_subset _
      · exact (hi.part _ _).1.1.sub u
    exact ⟨U, mem_small.2 ⟨(hU0.trans (hi.part _ _).2).trans inter_subset_left,
      (card_le_card hU0).trans (hi.part _ _).1.2⟩, le_of_not_gt fun c => n3 ⟨g, U, u1, c⟩, y, yV, u2,
      fun c => y5 (mem_biUnion.2 ⟨U, u1, c⟩)⟩
  let g : Om X Y M R0 R pa → M × R → ℕ → ℕ := fun ω ρ n =>
    (sc.W ω ρ ∩ (sc.St pa tok n).O ω ((sc.St pa tok n).pi ω (sc.W ω ρ))).card
  have two : ∑ s : Fin pa.S, (sc.Ef pa fun ω ρ => ind (g ω ρ s < g ω ρ (s + 1))) ≤ pa.v := by
    simp only [Ef, ← Law.E_sum]
    refine Law.E_le _ fun ω => Law.E_le _ fun ρ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun i => ind (g ω ρ i < g ω ρ (i + 1)))]
    refine (hit_grow _ _ fun i hi => card_le_card (inter_subset_inter_left
      (sc.pi_le h (Nat.le_succ i) hi ω _).2.1)).trans ?_
    exact_mod_cast (card_le_card inter_subset_left).trans (sc.W_card h ω ρ)
  have three : ∀ s : Fin pa.S, (sc.Ef pa fun ω ρ => ind (sc.badTok (sc.St pa tok s) s ω ρ)) ≤
      (sc.Ef pa fun ω ρ => ind (sc.badNext (sc.St pa tok s) s ω ρ))
        + sc.Ef pa fun ω ρ => ind (g ω ρ s < g ω ρ (s + 1)) := fun s => by
    simp only [Ef, ← Law.E_add]
    refine Law.E_mono _ fun ω => Law.E_mono _ fun ρ => ?_
    by_cases b : sc.badNext (sc.St pa tok s) s ω ρ
    · rw [ind_pos b]; exact (ind_le_one _).trans (le_add_of_nonneg_right (ind_nonneg _))
    rw [ind_neg b, zero_add]
    refine ind_mono fun H => ?_
    obtain ⟨y, y1, y2⟩ := not_subset.1 (H.resolve_left b)
    obtain ⟨m1, m2, -⟩ := sc.pi_le (tok := tok) h (Nat.le_succ s) s.2 ω (sc.W ω ρ)
    refine card_lt_card ((ssubset_iff_of_subset (inter_subset_inter_left m2)).2
      ⟨y, mem_inter.2 ⟨(mem_inter.1 y1).1, ?_⟩, fun c => y2 (mem_inter.1 c).2⟩)
    have e : (sc.St pa tok (s + 1)).Lam = (sc.next (sc.St pa tok s) s (sc.pick (sc.St pa tok s) s)).Lam := by
      rw [St_succ]; rfl
    rcases mem_O.1 (mem_inter.1 y1).2 with c | ⟨U, c1, c2⟩
    · exact mem_O.2 (Or.inl (e ▸ c))
    · obtain ⟨U', d1, d2⟩ := m1 U c1
      exact mem_O.2 (Or.inr ⟨U', d1, (sc.inv h tok (s + 1) s.2).mono ω _ _ d2 (e ▸ c2)⟩)
  refine (sum_le_sum fun s _ => (three s).trans (add_le_add (one s) le_rfl)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith
end Scheme
end PlainSigFloors
#print axioms PlainSigFloors.Scheme.jump_bound
