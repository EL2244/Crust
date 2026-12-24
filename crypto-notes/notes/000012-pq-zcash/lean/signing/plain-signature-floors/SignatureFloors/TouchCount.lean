-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.OpenedSlots
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable {tok : Finset ℕ}
namespace Scheme
variable {sc : Scheme X Y M R0 R SK PK S} {pa : Par}
variable {st : State X (Om X Y M R0 R pa)} (s : Fin pa.S) (c : Fin pa.np)

lemma fewBad {η : ℝ} (h1 : η ≤ 1) (A : Finset (Fin pa.mp)) :
    ((sc.PO pa).E fun ω => ind (sc.E0 η ω) * ∏ i ∈ A, (1 - ind (sc.fg s (c, i) ω) / 2))
      ≤ (1 - η / 12) ^ A.card := by
  have nn : ∀ (ω : (Om X Y M R0 R pa)) (A : Finset (Fin pa.mp)), 0 ≤ ∏ i ∈ A, (1 - ind (sc.fg s (c, i) ω) / 2) :=
    fun ω A => prod_nonneg fun i _ => by have := ind_le_one (sc.fg s (c, i) ω); linarith
  induction A using Finset.induction_on with
  | empty => simpa using Law.E_le _ fun _ => ind_le_one _
  | insert i A hA ih =>
    rw [card_insert_of_notMem hA, pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by linarith))
    rw [sc.PO_set (slotBad s c i), ← Law.E_mul]
    refine Law.E_mono _ fun ω => ?_
    have g : ∀ cl, sc.good (ω.set (slotBad s c i) cl) = sc.good ω := fun cl =>
      (sc.h0_congr (ω := ω) (ω' := ω.set (slotBad s c i) cl) rfl rfl
        fun i => ω.set_cell_ne (by simp) cl).2.2.2.1
    have e : ∀ cl, ind (sc.E0 η (ω.set (slotBad s c i) cl)) *
        ∏ j ∈ insert i A, (1 - ind (sc.fg s (c, j) (ω.set (slotBad s c i) cl)) / 2)
        = (ind (sc.E0 η ω) * ∏ j ∈ A, (1 - ind (sc.fg s (c, j) ω) / 2))
          * (1 - 1 / 2 * (ind (cl.2.1 = 1) * ind (sc.good ω cl.1))) := by
      intro cl
      rw [prod_insert hA, prod_congr rfl (g := fun j => 1 - ind (sc.fg s (c, j) ω) / 2) fun j hj => by
        have : slotBad s c j ≠ slotBad s c i := fun e => hA (by
          simp only [Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq, true_and] at e; exact e ▸ hj)
        simp only [fg, g, Om.pool_eq, ω.set_cell_ne this]]
      simp only [E0, fg, g, Om.pool_eq, Om.set_cell, ind_and']
      ring
    have u : ((Law.unif (Fin 3)).E fun t => ind (t = 1)) = 1 / 3 := by
      simp only [Law.E, Law.unif, ind]
      rw [sum_eq_single 1] <;> simp +contextual
    simp only [e, Law.E_mul, Law.E_sub, Law.E_const, cell_E, Law.E_mul', u]
    by_cases h0 : sc.E0 η ω
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (ind_nonneg _) (nn ω A))
      unfold E0 at h0; linarith
    · simp [ind_neg h0]

variable {s c}
lemma touchBad (hi : sc.Inv st s) (ω : (Om X Y M R0 R pa)) (Ys : Finset X) :
    ∑ i, ind (∃ x ∈ Ys, sc.foBad st s (c, i) ω ∧ ¬ sc.meetBad s c i ω ∧ x ∈ sc.Vr ω (ω.pool s (c, i)).1 ∧
      x ∉ st.O ω (sc.Cl st s ω)) ≤ Ys.card := by
  refine (sum_le_sum fun i _ => ind_exists_le _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ 1 fun x _ => ?_).trans_eq (by simp)
  by_cases h : ∃ i, sc.foBad st s (c, i) ω ∧ ¬ sc.meetBad s c i ω ∧ x ∈ sc.Vr ω (ω.pool s (c, i)).1 ∧
      x ∉ st.O ω (sc.Cl st s ω)
  · obtain ⟨i, h⟩ := h
    rw [sum_eq_single i]
    · exact ind_le_one _
    · intro j _ hj
      exact ind_neg fun H => h.2.2.2 (nomeetBad hi h.1 h.2.1 h.2.2.1 (a := slotBad s c j)
        (by simpa using hj) (mem_union_right _ H.2.2.1))
    · simp
  · rw [sum_eq_zero fun i _ => ind_neg fun H => h ⟨i, H⟩]; exact zero_le_one

theorem lCodeK (h : sc.Hyp pa) : sc.LCodeK pa tok := by
  intro s c A0 κ Bx H η G z n cd xx hc η0 η1 κ0 G0 hn hH hz
  have hi := sc.inv h tok s s.2.le
  set st := sc.St pa tok s
  have mp0 : (0 : ℝ) < pa.mp := by
    have a := h.hm; have b := h.hk
    have : pa.mp ≠ 0 := fun e => by simp [Par.m, e] at a; omega
    positivity
  have k0 : (0 : ℝ) < pa.k := by exact_mod_cast h.hk
  have lg : Real.log (η / 2) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
  have H0 : 0 ≤ H := by linarith
  let Ys : PK → View X Y M R0 R pa → Finset X := fun pk b => Classical.epsilon fun Z =>
    Z.card ≤ n ∧ ∀ sk' ct, sc.bet pk b.2.2 (sc.Hv st s b ∪ Z) sk' ct < Real.exp (-H)
  let BadF : PK → View X Y M R0 R pa → Finset X := fun pk b => sc.Hv st s b ∪ Ys pk b
  have hY : (sc.PO pa).E (sc.YBad st s c BadF (η / 2) (Real.exp (-H)) cd) ≤ 1 :=
    mixBad BadF hi (by positivity) (by linarith) (Real.exp_pos _) cd hc.nonneg hc.sum_le hc.meas
  let hit : Fin pa.mp → (Om X Y M R0 R pa) → Prop := fun i ω =>
    sc.fg s (c, i) ω ∧ ∃ y ∈ sc.Vr ω (ω.pool s (c, i)).1, y ∈ sc.Hv st s (sc.sig st s ω)
  have pt : ∀ ω, ind (sc.E0 η ω ∧ ¬ sc.GdK st s (Real.exp (-H)) n ω) ≤
      Real.exp (η * pa.mp / 24) * (ind (sc.E0 η ω) * ∏ i, (1 - ind (sc.fg s (c, i) ω) / 2))
      + 96 / (η * pa.mp) * (∑ i, ind (sc.meetBad s c i ω) + ∑ i, ind (hit i ω)
        + ∑ i, ind (sc.unBad st s (c, i) ω))
      + 1 / (η * pa.k * pa.mp) * xx ω
      + Real.exp (-z) * sc.YBad st s c BadF (η / 2) (Real.exp (-H)) cd ω := by
    intro ω
    have t1 : 0 ≤ Real.exp (η * pa.mp / 24) *
        (ind (sc.E0 η ω) * ∏ i, (1 - ind (sc.fg s (c, i) ω) / 2)) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (ind_nonneg _) (prod_nonneg fun i _ => by
        have := ind_le_one (sc.fg s (c, i) ω); linarith))
    have t2 : 0 ≤ 96 / (η * pa.mp) * (∑ i, ind (sc.meetBad s c i ω) + ∑ i, ind (hit i ω)
        + ∑ i, ind (sc.unBad st s (c, i) ω)) :=
      mul_nonneg (by positivity) (add_nonneg (add_nonneg (sum_nonneg fun _ _ => ind_nonneg _)
        (sum_nonneg fun _ _ => ind_nonneg _)) (sum_nonneg fun _ _ => ind_nonneg _))
    have t3 : 0 ≤ 1 / (η * pa.k * pa.mp) * xx ω := mul_nonneg (by positivity) (hc.xx0 ω)
    have t4 : 0 ≤ Real.exp (-z) * sc.YBad st s c BadF (η / 2) (Real.exp (-H)) cd ω :=
      mul_nonneg (Real.exp_pos _).le (meeting_core BadF hi (c0 := η / 2) (by positivity) (by linarith) H0 cd ω
        (hc.pos ω) True fun hg => absurd trivial hg).1.le
    by_cases ev : sc.E0 η ω ∧ ¬ sc.GdK st s (Real.exp (-H)) n ω
    swap
    · rw [ind_neg ev]; linarith
    rw [ind_pos ev]
    by_contra hlt
    push Not at hlt
    have spec : (Ys (sc.pkO ω) (sc.sig st s ω)).card ≤ n ∧ ∀ sk' ct, sc.bet (sc.pkO ω)
        (sc.sig st s ω).2.2 (BadF (sc.pkO ω) (sc.sig st s ω)) sk' ct < Real.exp (-H) := by
      have := ev.2
      unfold GdK at this
      push Not at this
      exact Classical.epsilon_spec this
    obtain ⟨p1, p2⟩ := meeting_core BadF hi (c0 := η / 2) (by positivity) (by linarith) H0 cd ω (hc.pos ω)
      False fun _ => spec.2
    rw [ind_neg not_false] at p2
    set nG := ∑ i, ind (sc.fg s (c, i) ω)
    set nE := ∑ i, ind (sc.fineBad st s c BadF i ω)
    have a1 : η * pa.mp / 24 ≤ nG := by
      by_contra hn'
      have b1 : Real.exp (-nG) ≤ ∏ i, (1 - ind (sc.fg s (c, i) ω) / 2) := by
        rw [← sum_neg_distrib, Real.exp_sum]
        refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
        by_cases f : sc.fg s (c, i) ω
        · rw [ind_pos f, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          have := Real.add_one_le_exp 1; norm_num at this ⊢; linarith
        · simp [ind_neg f]
      have b2 : 1 ≤ Real.exp (η * pa.mp / 24) * Real.exp (-nG) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have b3 := mul_le_mul_of_nonneg_left b1 (Real.exp_pos (η * pa.mp / 24)).le
      rw [ind_pos ev.1, one_mul] at hlt
      linarith
    have a2 : 96 * (∑ i, ind (sc.meetBad s c i ω) + ∑ i, ind (hit i ω)
        + ∑ i, ind (sc.unBad st s (c, i) ω)) ≤ η * pa.mp := by
      have : 96 / (η * pa.mp) * (∑ i, ind (sc.meetBad s c i ω) + ∑ i, ind (hit i ω)
        + ∑ i, ind (sc.unBad st s (c, i) ω)) ≤ 1 := by linarith
      rwa [div_mul_eq_mul_div, div_le_one (by positivity)] at this
    have a3 : xx ω ≤ η * pa.k * pa.mp := by
      have : 1 / (η * pa.k * pa.mp) * xx ω ≤ 1 := by linarith
      rwa [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)] at this
    have a4 : Real.log (sc.YBad st s c BadF (η / 2) (Real.exp (-H)) cd ω) < z := by
      have : Real.exp (-z) * sc.YBad st s c BadF (η / 2) (Real.exp (-H)) cd ω < 1 := by linarith
      rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one] at this
      exact (Real.log_lt_iff_lt_exp p1).2 this
    have a5 := touchBad (c := c) hi ω (Ys (sc.pkO ω) (sc.sig st s ω))
    have a6 : ((Ys (sc.pkO ω) (sc.sig st s ω)).card : ℝ) ≤ n := by exact_mod_cast spec.1
    have a7 : nG ≤ nE + (∑ i, ind (sc.meetBad s c i ω) + ∑ i, ind (hit i ω)
        + ∑ i, ind (sc.unBad st s (c, i) ω)) +
        ∑ i, ind (∃ x ∈ Ys (sc.pkO ω) (sc.sig st s ω), sc.foBad st s (c, i) ω ∧ ¬ sc.meetBad s c i ω ∧
          x ∈ sc.Vr ω (ω.pool s (c, i)).1 ∧ x ∉ st.O ω (sc.Cl st s ω)) := by
      simp only [nG, nE, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have c1 := ind_nonneg (sc.meetBad s c i ω)
      have c2 := ind_nonneg (hit i ω)
      have c3 := ind_nonneg (sc.fineBad st s c BadF i ω)
      have c4 := ind_nonneg (∃ x ∈ Ys (sc.pkO ω) (sc.sig st s ω), sc.foBad st s (c, i) ω ∧
        ¬ sc.meetBad s c i ω ∧ x ∈ sc.Vr ω (ω.pool s (c, i)).1 ∧ x ∉ st.O ω (sc.Cl st s ω))
      have c5 := ind_nonneg (sc.unBad st s (c, i) ω)
      by_cases b1 : sc.fg s (c, i) ω
      swap
      · rw [ind_neg b1]; linarith
      rw [ind_pos b1]
      by_cases b0 : sc.unBad st s (c, i) ω
      · rw [ind_pos b0]; linarith
      have b1' : sc.foBad st s (c, i) ω := ⟨b1, not_not.1 fun e => b0 ⟨b1.2, e⟩⟩
      by_cases b2 : sc.meetBad s c i ω
      · rw [ind_pos b2]; linarith
      by_cases b3 : hit i ω
      · rw [ind_pos b3]; linarith
      by_cases b4 : sc.fineBad st s c BadF i ω
      · rw [ind_pos b4]; linarith
      have : ∃ x ∈ Ys (sc.pkO ω) (sc.sig st s ω), sc.foBad st s (c, i) ω ∧ ¬ sc.meetBad s c i ω ∧
          x ∈ sc.Vr ω (ω.pool s (c, i)).1 ∧ x ∉ st.O ω (sc.Cl st s ω) := by
        by_contra b5
        refine b4 ⟨b1', b2, fun x h1 h2 => ?_⟩
        rcases mem_union.1 h2 with h2 | h2
        · exact absurd ⟨b1, x, h1, h2⟩ b3
        · by_contra b6; exact b5 ⟨x, h2, b1', b2, h1, b6⟩
      rw [ind_pos this]; linarith
    have a8 : nG / 2 ≤ nE := by linarith
    have nG0 : 0 ≤ nG := le_trans (by positivity) a1
    have a9 : nG / 2 * (2 * κ + G) ≤ nE * (Real.log (η / 2) + H * (1 - 0)) :=
      mul_le_mul a8 (by linarith) (by linarith) (by linarith)
    have a10 := mul_le_mul_of_nonneg_right a1 G0
    have a11 := hc.len ω
    nlinarith
  refine ((sc.PO pa).E_mono pt).trans ?_
  simp only [Law.E_add, Law.E_mul, Law.E_sum, E_unBad s hi, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have m1 := sum_le_card_nsmul univ _ _ fun i _ => meetBad_le s c h i
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at m1
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) (mul_le_of_le_one_right (Real.exp_pos _).le hY)
  · have f := fewBad (sc := sc) s c η1 univ
    rw [card_univ, Fintype.card_fin] at f
    have f2 : (1 - η / 12) ^ pa.mp ≤ Real.exp (-(η / 12)) ^ pa.mp :=
      pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-(η / 12)); linarith) _
    refine (mul_le_mul_of_nonneg_left (f.trans f2) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add m1 le_rfl) le_rfl) (by norm_num))
      (by positivity)
  · rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right hc.xxE (by positivity)
end Scheme
end PlainSigFloors
