import RedrawFloors.NoRewindStatements
import RedrawFloors.EndToEndFloor
/-! Membership facts and an inequality. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

lemma d_ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]
lemma d_sum_ind {ι : Type} [Fintype ι] (A : Finset ι) (g : ι → ℝ) :
    ∑ x, ind (x ∈ A) * g x = ∑ x ∈ A, g x := by
  have : ∀ x, ind (x ∈ A) * g x = if x ∈ A then g x else 0 := fun x => by
    by_cases h : x ∈ A <;> simp [ind, h]
  simp [this]
lemma d_pi_prod {ι Z : Type} [Fintype ι] [Fintype Z] (μ : ι → Law Z) (g : ι → Z → ℝ) :
    ((Law.pi μ).E fun c => ∏ i, g i (c i)) = ∏ i, (μ i).E (g i) := by
  simp only [Law.E, Law.pi, ← prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun x y => (μ x).p y * g x y]
lemma d_pi_one {ι Z : Type} [Fintype ι] [Fintype Z] (μ : ι → Law Z) (i : ι) (g : Z → ℝ) :
    ((Law.pi μ).E fun c => g (c i)) = (μ i).E g := by
  rw [pi_update μ i]; simp

def DTime (n : ℕ) := Fin (n + 1)
instance (n : ℕ) : Fintype (DTime n) := inferInstanceAs (Fintype (Fin (n + 1)))
def DTime.mk (n t : ℕ) : DTime n := Fin.ofNat (n + 1) t
def DTime.val {n : ℕ} (t : DTime n) : ℕ := Fin.val t
lemma DTime.val_mk {n t : ℕ} (h : t ≤ n) : (DTime.mk n t).val = t := Nat.mod_eq_of_lt (by omega)
def oddsLaw (u : ℝ) (hu : 0 < u) : Law Bool where
  p b := if b then u / (1 + u) else 1 / (1 + u)
  nonneg b := by split_ifs <;> positivity
  sum_one := by simp; field_simp; ring

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma En_eq : sc.En = sc.EE := rfl

section mem
variable {sc} {r0 : R0} {f : X → Y} {x : X}
lemma d_V_Q {ρ g} (h : x ∈ sc.V r0 f ρ g) : x ∈ sc.Qc r0 f ρ g := by
  simp only [V, List.mem_toFinset] at h; simp [Qc, h]
lemma d_D_cons {ρ l} : x ∈ sc.D r0 f (ρ :: l) ↔ x ∈ sc.D r0 f l ∨ x ∈ sc.Qc r0 f ρ f := by
  simp only [D, Lst, Seen, Qc, V, mem_union, List.mem_toFinset, List.mem_append]; tauto
lemma d_D : ∀ {l}, x ∈ sc.D r0 f l ↔ x ∈ sc.D r0 f [] ∨ 1 ≤ l.countP fun ρ => x ∈ sc.Qc r0 f ρ f
  | [] => by simp
  | ρ :: l => by
      rw [d_D_cons, d_D (l := l), List.countP_cons]
      by_cases h : x ∈ sc.Qc r0 f ρ f <;> simp [h]
lemma d_Seen : ∀ {l}, x ∈ sc.Seen r0 f l ↔ 1 ≤ l.countP fun ρ => x ∈ sc.V r0 f ρ f
  | [] => by simp [Seen]
  | ρ :: l => by
      rw [Seen, mem_union, d_Seen (l := l), List.countP_cons]
      by_cases h : x ∈ sc.V r0 f ρ f <;> simp [h]
lemma d_Core {l} : x ∈ sc.Core r0 f l ↔
    x ∈ sc.D r0 f [] ∨ 2 ≤ l.countP fun ρ => x ∈ sc.Qc r0 f ρ f := by
  simp only [Core, mem_union, mem_filter, mem_univ, true_and]
lemma d_Core_mid {l2 ρ l1} : x ∈ sc.Core r0 f (l2 ++ ρ :: l1) ↔
    x ∈ sc.Core r0 f (l2 ++ l1) ∨ (x ∈ sc.Qc r0 f ρ f ∧ x ∈ sc.D r0 f (l2 ++ l1)) := by
  rw [d_Core, d_Core, d_D (l := l2 ++ l1)]
  simp only [List.countP_append, List.countP_cons]
  by_cases h0 : x ∈ sc.D r0 f []
  · simp [h0]
  by_cases h : x ∈ sc.Qc r0 f ρ f
  · simp only [h, h0, decide_true, if_true, false_or, true_and]; omega
  · simp [h]
lemma d_Seen_mid {l2 ρ l1} : x ∈ sc.Seen r0 f (l2 ++ ρ :: l1) ↔
    x ∈ sc.Seen r0 f (l2 ++ l1) ∨ x ∈ sc.V r0 f ρ f := by
  rw [d_Seen, d_Seen]
  simp only [List.countP_append, List.countP_cons]
  by_cases h : x ∈ sc.V r0 f ρ f
  · simp only [h, decide_true, if_true, or_true, iff_true]; omega
  · simp [h]
lemma d_Core_D {l} (h : x ∈ sc.Core r0 f l) : x ∈ sc.D r0 f l :=
  d_D.2 ((d_Core.1 h).imp id (by omega))
lemma d_Re : ∀ {l}, x ∈ sc.Re r0 f l → x ∈ sc.Core r0 f l ∧ x ∈ sc.Seen r0 f l
  | [], h => by simp [Re] at h
  | ρ :: l, h => by
      rcases mem_union.1 h with h | h
      · exact ⟨(d_Core_mid (l2 := [])).2 (Or.inl (d_Re h).1), mem_union_left _ (d_Re h).2⟩
      · exact ⟨(d_Core_mid (l2 := [])).2 (Or.inr ⟨d_V_Q (mem_inter.1 h).1, (mem_inter.1 h).2⟩),
          mem_union_right _ (mem_inter.1 h).1⟩
lemma d_tm_le : ∀ l, sc.tm r0 f l x ≤ l.length
  | [] => le_rfl
  | _ :: l => by
      have := d_tm_le l
      simp only [tm, List.length_cons]; split_ifs <;> omega
lemma d_tm_app {l1} (h : x ∈ sc.D r0 f l1) : ∀ l2, sc.tm r0 f (l2 ++ l1) x = sc.tm r0 f l1 x
  | [] => rfl
  | _ :: l2 => by
      simp only [List.cons_append, tm, if_pos (sc.D_sub r0 f l1 l2 h), d_tm_app h l2]
end mem

lemma d_Qc_len {Q0 qS v q : ℕ} (hb : sc.Bounds Q0 qS v) (hq : qS + v ≤ q) (r0 f ρ g) :
    (sc.Qc r0 f ρ g).length ≤ q := by
  have h1 := (hb.sign (sc.sk r0 f) ρ.1 ρ.2).len g
  have h2 : ((sc.verT r0 f ρ g).calls g).length ≤ v := (hb.ver _ _ _).len g
  simp only [Qc, List.length_append]; omega
lemma d_D_card {Q0 qS v q : ℕ} (hb : sc.Bounds Q0 qS v) (hq : qS + v ≤ q) (r0 f) :
    ∀ l, (sc.D r0 f l).card ≤ Q0 + q * l.length
  | [] => by simpa [D, Lst, Seen] using (List.toFinset_card_le _).trans ((hb.gen r0).len f)
  | ρ :: l => by
      have h : sc.D r0 f (ρ :: l) ⊆ sc.D r0 f l ∪ (sc.Qc r0 f ρ f).toFinset := fun x hx => by
        simpa using d_D_cons.1 hx
      have h1 := (card_le_card h).trans (card_union_le _ _)
      have h2 := (List.toFinset_card_le _).trans (sc.d_Qc_len hb hq r0 f ρ f)
      have h3 := d_D_card hb hq r0 f l
      simp only [List.length_cons, mul_add]; omega

lemma tm_hist (r0 : R0) : ∀ l, sc.OfHist r0 l fun f => sc.tm r0 f l
  | [] => fun _ _ _ => rfl
  | ρ :: l => fun f g H => by
      have h1 := (tm_hist r0 l).append sc [ρ] f g H
      have h2 := (sc.D_hist r0 l).append sc [ρ] f g H
      funext x
      simp only at h1 h2
      simp only [tm, h1, h2]

section col
variable (e : ℝ) (r0 : R0) (bl : X → ℕ → Prop)
def evC (l : List (M × R)) (f : X → Y) (ρ : M × R) (g : X → Y) : Prop :=
  sc.Acc r0 f ρ g ∧ ∀ x ∈ sc.V r0 f ρ g ∩ sc.D r0 f l, bl x (sc.tm r0 f l x)
def XC (l : List (M × R)) (f : X → Y) (ρ : M × R) (g : X → Y) : ℝ :=
  1 / (2 * max (sc.EFresh r0 f l fun ρ g => ind (sc.evC r0 bl l f ρ g)) e)
    * ind (sc.evC r0 bl l f ρ g) + 1 / 2
def prodC : List (M × R) → (X → Y) → ℝ
  | [], _ => 1
  | ρ :: l, f => prodC l f * sc.XC e r0 bl l f ρ f

lemma XC_hist (l) : sc.OfHist r0 l (sc.XC e r0 bl l) := fun f g H => by
  obtain ⟨-, -, a3, a4, a5⟩ := sc.all_hist r0 l H
  have h1 : sc.tm r0 g l = sc.tm r0 f l := sc.tm_hist r0 l f g H
  have h2 : sc.D r0 g l = sc.D r0 f l := sc.D_hist r0 l f g H
  funext ρ u
  simp only [XC, evC, a3, a4, a5, h1, h2]
lemma prodC_hist : ∀ l, sc.OfHist r0 l (sc.prodC e r0 bl l)
  | [] => fun _ _ _ => rfl
  | ρ :: l => fun f g H => by
      have a1 := (prodC_hist l).append sc [ρ] f g H
      have a2 := (sc.XC_hist e r0 bl l).append sc [ρ] f g H
      have a3 := sc.head_hist r0 ρ l f g H
      obtain ⟨-, -, a4, a5, -⟩ := sc.all_hist r0 _ H
      simp only [Prod.mk.injEq, a4, a5] at a3
      have : sc.evC r0 bl l f ρ g = sc.evC r0 bl l f ρ f := by simp only [evC, a3.2.1, a3.2.2]
      simp only [prodC, a1, a2]
      simp only [XC, this]
variable {e}
lemma prodC_nonneg (he : 0 < e) (f) : ∀ l, 0 ≤ sc.prodC e r0 bl l f
  | [] => zero_le_one
  | _ :: l => mul_nonneg (prodC_nonneg he f l) (add_nonneg (mul_nonneg
      (div_nonneg zero_le_one (mul_nonneg zero_le_two (le_max_of_le_right he.le))) (ind_nonneg _))
      (by norm_num))
lemma martC (he : 0 < e) : ∀ n,
    (sc.rho.iid n [] fun l => (Law.pi sc.μ).E fun f => sc.prodC e r0 bl l f) ≤ 1
  | 0 => by simp [Law.iid, prodC]
  | n + 1 => by
      refine le_trans ?_ (martC he n)
      rw [Law.iid_succ]
      refine Law.iid_mono _ _ _ fun l => ?_
      rw [Law.E_comm]
      simp only [prodC]
      rw [sc.stopped_law r0 l (fun f ρ g => sc.prodC e r0 bl l f * sc.XC e r0 bl l f ρ g) fun f g H => by
        simp only [sc.prodC_hist e r0 bl l f g H, sc.XC_hist e r0 bl l f g H]]
      refine Law.E_mono _ fun f => ?_
      set b := sc.EFresh r0 f l fun ρ g => ind (sc.evC r0 bl l f ρ g) with hb
      have : sc.EFresh r0 f l (fun ρ g => sc.prodC e r0 bl l f * sc.XC e r0 bl l f ρ g)
          = sc.prodC e r0 bl l f * (1 / (2 * max b e) * b + 1 / 2) := by
        simp only [XC, ← hb]
        simp only [hb, EFresh, Law.E_mul, Law.E_add, Law.E_const]
      rw [this]
      refine mul_le_of_le_one_right (sc.prodC_nonneg r0 bl he f l) ?_
      have hm : 0 < max b e := lt_max_of_lt_right he
      have : 1 / (2 * max b e) * b ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith [le_max_left b e]
      linarith

lemma prodC_ge (he : 0 < e) (f) (Bad : Finset X) : ∀ l,
    (∀ x ∈ sc.Re r0 f l, bl x (sc.tm r0 f l x)) → (∀ x ∈ Bad ∩ sc.D r0 f l, ¬ bl x (sc.tm r0 f l x)) →
    Real.exp (sc.sumLog e r0 f Bad l - l.length * Real.log 2) ≤ sc.prodC e r0 bl l f
  | [], _, _ => by simp [sumLog, prodC]
  | ρ :: l, h1, h2 => by
      have t : ∀ x ∈ sc.D r0 f l, sc.tm r0 f (ρ :: l) x = sc.tm r0 f l x := fun x hx => if_pos hx
      have h2' : ∀ x ∈ Bad ∩ sc.D r0 f l, ¬ bl x (sc.tm r0 f l x) := fun x hx => by
        rw [← t x (mem_inter.1 hx).2]
        exact h2 x (mem_inter.2 ⟨(mem_inter.1 hx).1, d_D_cons.2 (Or.inl (mem_inter.1 hx).2)⟩)
      have ih := prodC_ge he f Bad l (fun x hx => by
        rw [← t x (d_Core_D (d_Re hx).1)]; exact h1 x (mem_union_left _ hx)) h2'
      have e1 : sc.sumLog e r0 f Bad (ρ :: l) - (ρ :: l).length * Real.log 2 =
          (sc.sumLog e r0 f Bad l - l.length * Real.log 2) + (ind (sc.Acc r0 f ρ f) *
            Real.log (1 / max (sc.betaStar r0 f l Bad) e) - Real.log 2) := by
        simp only [sumLog, List.length_cons]; push_cast; ring
      rw [e1, Real.exp_add, prodC]
      refine mul_le_mul ih ?_ (Real.exp_pos _).le (sc.prodC_nonneg r0 bl he f l)
      rw [Real.exp_sub, Real.exp_log two_pos, XC]
      by_cases hA : sc.Acc r0 f ρ f
      · have hE : sc.evC r0 bl l f ρ f := ⟨hA, fun x hx => by
          rw [← t x (mem_inter.1 hx).2]; exact h1 x (mem_union_right _ hx)⟩
        have hb : (sc.EFresh r0 f l fun ρ g => ind (sc.evC r0 bl l f ρ g)) ≤ sc.betaStar r0 f l Bad :=
          Law.E_mono _ fun _ => Law.E_mono _ fun _ => ind_mono fun H => ⟨H.1, disjoint_left.2
            fun x a b => h2' x b (H.2 x (mem_inter.2 ⟨a, (mem_inter.1 b).2⟩))⟩
        have hm := max_le_max_right e hb
        have hp : 0 < max (sc.EFresh r0 f l fun ρ g => ind (sc.evC r0 bl l f ρ g)) e :=
          lt_max_of_lt_right he
        rw [ind_pos hA, ind_pos hE, one_mul, mul_one, Real.exp_log (one_div_pos.2 (hp.trans_le hm)),
          div_div, mul_comm]
        have := one_div_le_one_div_of_le (mul_pos two_pos hp) (mul_le_mul_of_nonneg_left hm zero_le_two)
        linarith
      · rw [ind_neg hA, ind_neg fun H : sc.evC r0 bl l f ρ f => hA H.1]; simp
end col

theorem ineqBadSet : sc.IneqBadSet := by
  intro n u e Bad hu he hd
  let L : Law (X → DTime n → Bool) := Law.pi fun _ => Law.pi fun t => oddsLaw (u t.val) (hu _)
  let bl : (X → DTime n → Bool) → X → ℕ → Prop := fun col x t => col x (DTime.mk n t) = true
  have h1 : (sc.EE n fun r f l => L.E fun col => sc.prodC e r (bl col) l f) ≤ 1 := by
    refine Law.E_le _ fun r => ?_
    simp only [Law.iid_comm]
    rw [Law.E_comm]
    refine Law.E_le _ fun col => ?_
    rw [← Law.iid_comm]
    exact sc.martC r _ he n
  rw [En_eq]
  have h2 := sc.EE_mono (n := n) (G := fun r f l => sc.sumLog e r f (Bad r f l) l)
    (H := fun r f l => (L.E fun col => sc.prodC e r (bl col) l f) + ((n * Real.log 2 - 1) +
      (∑ x ∈ sc.Re r f l, Real.log (1 / u (sc.tm r f l x))
        + ∑ x ∈ sc.Re r f l ∪ Bad r f l, Real.log (1 + u (sc.tm r f l x))))) fun r f l hl => by
    let ev : X → Bool → Prop := fun x b => (x ∈ sc.Re r f l → b = true) ∧ (x ∈ Bad r f l → b = false)
    have a1 : ∀ col : X → DTime n → Bool,
        Real.exp (sc.sumLog e r f (Bad r f l) l - n * Real.log 2)
          * ∏ x, ind (ev x (col x (DTime.mk n (sc.tm r f l x)))) ≤ sc.prodC e r (bl col) l f := by
      intro col
      by_cases H : ∀ x, ev x (col x (DTime.mk n (sc.tm r f l x)))
      · rw [prod_eq_one fun x _ => ind_pos (H x), mul_one]
        have := sc.prodC_ge r (bl col) he f (Bad r f l) l (fun x hx => (H x).1 hx) fun x hx => by
          simp [bl, (H x).2 (mem_inter.1 hx).1]
        rwa [hl] at this
      · push Not at H
        obtain ⟨x, hx⟩ := H
        rw [prod_eq_zero (mem_univ x) (ind_neg hx), mul_zero]
        exact sc.prodC_nonneg r _ he f l
    have a2 := L.E_mono a1
    rw [Law.E_mul, d_pi_prod _ fun x (c : DTime n → Bool) => ind (ev x (c (DTime.mk n (sc.tm r f l x))))] at a2
    have a3 : ∀ x, ((Law.pi fun t : DTime n => oddsLaw (u t.val) (hu _)).E fun c =>
        ind (ev x (c (DTime.mk n (sc.tm r f l x))))) = Real.exp (-(ind (x ∈ sc.Re r f l) *
          Real.log (1 / u (sc.tm r f l x)) + ind (x ∈ sc.Re r f l ∪ Bad r f l) *
          Real.log (1 + u (sc.tm r f l x)))) := by
      intro x
      rw [d_pi_one _ _ fun b => ind (ev x b)]
      have p := hu (sc.tm r f l x)
      simp only [Law.E, oddsLaw, DTime.val_mk (hl ▸ d_tm_le l), Fintype.sum_bool, ev, mem_union]
      by_cases b1 : x ∈ sc.Re r f l
      · have b2 : x ∉ Bad r f l := fun b2 => disjoint_left.1 (hd r f l) b2 b1
        rw [Real.exp_neg, Real.exp_add]
        simp [ind, b1, b2, Real.exp_neg, Real.exp_log p, Real.exp_log (show 0 < 1 + u (sc.tm r f l x) by positivity)]
        field_simp
      · by_cases b2 : x ∈ Bad r f l
        · simp [ind, b1, b2, Real.exp_neg, Real.exp_log (show 0 < 1 + u (sc.tm r f l x) by positivity)]
        · simp [ind, b1, b2]; field_simp; ring
    simp only [a3] at a2
    rw [← Real.exp_sum, ← Real.exp_add, sum_neg_distrib, sum_add_distrib, d_sum_ind, d_sum_ind] at a2
    linarith [(Real.add_one_le_exp _).trans a2]
  rw [EE_add, EE_add, EE_const] at h2
  linarith
end Scheme
end PlainSigFloors
