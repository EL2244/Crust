import MaskedHiding.KeyGraphEvents
import MaskedHiding.TrueCoinHops
import MaskedHiding.QuantumRunLaw
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {B Val Nn Sn St Wd Rc : Type} [LinearOrder Nn] [Fintype B]
  {X P0 : Type} {W Ω Msg J A V Z : X → Type} [∀ x, AddCommGroup (A x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)] [∀ x, Fintype (A x)] [∀ x, Finite (Z x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val]
  {m : X → ℝ} {e : ℝ} {d T C T' C' N : ℕ}

def tabH {Y : Type} (H0 : P0 → Val) (O : Y → Nn → Val) : P0 ⊕ Y × Nn → Val := rdO H0 vR (O, ())
def gap0 (𝒜 : QAdv B (Pts P0 St Wd Sn Nn) Val (Rq I) Rc Bool) (ψ : Vec B) (H0 : P0 → Val) : ℝ :=
  |((unif _).E fun O => 𝒜.win (fun _ => tabH H0 O) (realO I K (tabH H0 O)) () ψ)
    - (unif _).E fun O => 𝒜.win (rdH (tabH H0 O)) (fun L q => simO I K (tabH H0 O) L q.1) (fun _ => none) ψ|

theorem abs_tab {Y : Type} [Finite Y] (Φ Ψ : (P0 ⊕ Y × Nn → Val) → ℝ) {b : ℝ}
    (h : ∀ H0, |((unif _).E fun O => Φ (tabH H0 O)) - (unif _).E fun O => Ψ (tabH H0 O)| ≤ b) :
    |(unif _).E Φ - (unif _).E Ψ| ≤ b := by
  have k : ∀ H : P0 ⊕ Y × Nn → Val, tabH (fun p => H (.inl p)) (fun x ν => H (.inr (x, ν))) = H :=
    fun H => by funext p; rcases p with p | ⟨x, ν⟩ <;> rfl
  have a := zE_split fun H0 O => Φ (tabH H0 O)
  have c := zE_split fun H0 O => Ψ (tabH H0 O)
  simp only [k] at a c
  rw [show (unif _).E Φ = _ from a, show (unif _).E Ψ = _ from c]
  exact abs_E_sub _ h

theorem qframe (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e)
    (𝒜 : QAdv B (Pts P0 St Wd Sn Nn) Val (Rq I) Rc Bool) (hN : 𝒜.Total d T' C' N) {ψ : Vec B} (hψ : ‖ψ‖ = 1)
    (fr : (P0 → Val) → X → ℕ → Prop) (hfr : ∀ H0 x, fr H0 x (I x).s) {t : ℝ}
    (p4 : ∀ H0, |((unif _).E fun O => 𝒜.win (rdO H0 vR) (fun s q => KR0 (I q.1) (K H0 q.1) q.2.1 s) (O, ()) ψ)
      - (unif _).E fun O => 𝒜.win (rdO H0 vR) (fun s q => KR1 (I q.1) (K H0 q.1) (fr H0 q.1) q.2.1 s) (O, ()) ψ| ≤ t)
    (p6 : ∀ H0, |((unif _).E fun O => 𝒜.win (rdO H0 vS) (fun s q => KS0 (I q.1) (K H0 q.1) s) (O, fun _ => none) ψ)
      - (unif _).E fun O => 𝒜.win (rdO H0 vS) (fun s q => KS1 (I q.1) (K H0 q.1) (fr H0 q.1) s)
        (O, fun _ => none) ψ| ≤ t) (H0) :
    gap0 I K 𝒜 ψ H0 ≤ √(2 * (N * e)) + 2 * t := by
  have p3 : ∀ H : Pts P0 St Wd Sn Nn → Val, |𝒜.win (fun _ => H) (realO I K H) () ψ -
      𝒜.win (rdO (fun p => H (.inl p)) vR) (fun s q => KR0 (I q.1) (K (fun p => H (.inl p)) q.1) q.2.1 s)
        (fun x ν => H (.inr (x, ν)), ()) ψ| ≤ √(N * e / 2) := by
    intro H
    rw [win_map (rd := fun _ => H) (O := fun t q => iatt (I q.1) (K (fun p => H (.inl p)) q.1) ((I q.1).P q.2.1)
      (fun t as x => (t, (I q.1).search as fun ν => H (.inr (x, ν)))) t)
      (fun t : Unit => (fun x ν => H (.inr (x, ν)), t))
      (fun s => by funext p; rcases p with p | ⟨x, ν⟩ <;> rfl)
      (fun s q => iatt_map _ _ _ (fun t : Unit => (fun x ν => H (.inr (x, ν)), t)) (fun _ _ _ _ _ => rfl) s)]
    exact QAdv.val_dv _ _ e0
      (fun s q => (att_dv _ _ (hH _).key (hH _).salt ((hH _).cols _ q.2.2) _ _).mono (hn _))
      (fun o _ => by split_ifs <;> norm_num) 𝒜 hN () hψ
  have p7 : ∀ H : Pts P0 St Wd Sn Nn → Val, |𝒜.win (rdH H) (fun L q => simO I K H L q.1) (fun _ => none) ψ -
      𝒜.win (rdO (fun p => H (.inl p)) vS) (fun s q => KS0 (I q.1) (K (fun p => H (.inl p)) q.1) s)
        (fun x ν => H (.inr (x, ν)), fun _ => none) ψ| ≤ √(N * e / 2) := by
    intro H
    rw [win_map (rd := rdH H) (O := fun t q => (I q.1).star.bind fun y =>
      iatt (I q.1) (K (fun p => H (.inl p)) q.1) ((I q.1).Ps y)
      (fun L as x => (I q.1).simG y L as x fun ν => H (.inr (x, ν))) t)
      (fun t => (fun x ν => H (.inr (x, ν)), t))
      (fun s => by funext p; rcases p with p | ⟨x, ν⟩ <;> rfl)
      (fun s q => ext_E fun g => by
        simp only [KS0, E_bind, E_map]
        refine E_congr _ fun y => ?_
        rw [iatt_map _ _ _ (fun t => (fun x ν => H (.inr (x, ν)), t))
          (G := fun L as x => (I q.1).simG y L as x fun ν => H (.inr (x, ν))) (fun _ _ _ _ _ => rfl) s, E_map])]
    refine QAdv.val_dv _ _ e0 (fun s q => ?_) (fun o _ => by split_ifs <;> norm_num) 𝒜 hN _ hψ
    exact (DV.bindR _ (e := fun _ => e) fun y _ =>
      (att_dv _ _ (hH _).key (hH _).salt ((hH _).cols' _ y.2) _ _).mono (hn _)).mono (by simp)
  have q3 : |((unif _).E fun O => 𝒜.win (fun _ => tabH H0 O) (realO I K (tabH H0 O)) () ψ) - (unif _).E fun O =>
      𝒜.win (rdO H0 vR) (fun s q => KR0 (I q.1) (K H0 q.1) q.2.1 s) (O, ()) ψ| ≤ √(N * e / 2) :=
    abs_E_sub _ fun O => p3 (tabH H0 O)
  have q7 : |((unif _).E fun O =>
      𝒜.win (rdH (tabH H0 O)) (fun L q => simO I K (tabH H0 O) L q.1) (fun _ => none) ψ) - (unif _).E fun O =>
      𝒜.win (rdO H0 vS) (fun s q => KS0 (I q.1) (K H0 q.1) s) (O, fun _ => none) ψ| ≤ √(N * e / 2) :=
    abs_E_sub _ fun O => p7 (tabH H0 O)
  have p5 : ∀ H0 O, 𝒜.win (rdO H0 vR) (fun s (q : Rq I) => KR1 (I q.1) (K H0 q.1) (fr H0 q.1) q.2.1 s) (O, ()) ψ
      = 𝒜.win (rdO H0 vS) (fun s (q : Rq I) => KS1 (I q.1) (K H0 q.1) (fr H0 q.1) s) (O, fun _ => none) ψ :=
    fun H0 O => win_map merge (fun s => by funext p; rcases p with p | ⟨x, ν⟩ <;> rfl)
      (fun s q => hop_merge _ _ (hH _) _ (hfr H0 q.1) q.2.2 s) 𝒜 (O, fun _ => none) ψ
  simp only [p5] at p4
  rw [← two_sqrt]
  exact abs_sub_le_iff.mpr ⟨chain4 q7 (p6 H0) (p4 H0) q3, chain4 q3 (p4 H0) (p6 H0) q7⟩

theorem zkq_leaf {δ : ℝ} (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ)
    (hM : ∀ H0 x, Mass (I x) (K H0 x) (I x).s δ)
    (𝒜 : QAdv B (Pts P0 St Wd Sn Nn) Val (Rq I) Rc Bool) (hN : 𝒜.Total d T' C' N) (hE : 𝒜.Early T C 0 0)
    {ψ : Vec B} (hψ : ‖ψ‖ = 1) :
    ∀ H0, gap0 I K 𝒜 ψ H0 ≤ √(2 * (N * e)) + 2 * √(2 * (N * ((T + C + N) * δ))) := by
  have := Fintype.ofFinite (St × Wd × Sn); have := Fintype.ofFinite (Nn → Val)
  have hS := samp_of T C 𝒜 d T' C' N N 0 0 le_rfl hN hE
  rw [← Nat.cast_add T C]
  refine qframe I K hH e0 hn 𝒜 hN hψ (fun _ x j => j = (I x).s) (fun _ _ => rfl) (fun H0 => ?_) fun H0 => ?_
  · exact qouter_abs (cls := fun x => x.2.2) (Jv := fun _ => True)
      (K0 := fun s (q : Rq I) => KR0 (I q.1) (K H0 q.1) q.2.1 s)
      (K1 := fun s (q : Rq I) => KR1 (I q.1) (K H0 q.1) (fun j => j = (I q.1).s) q.2.1 s) h0
      (fun q => (kA (I q.1) (K H0 q.1) (hH _) (hH _).lt h0 (hM H0 _) q.2.2 _ (I q.1).InP trivial (fun _ => id) (WR (I q.1))
        (fun t as x l a hi e g => ⟨hi, search_pass _ e, g⟩) (fun _ _ _ => rfl) fun _ _ _ _ _ => trivial).left
        fun O L _ => KR0_eq _ _ _ _) H0 vR 𝒜 hS () trivial ψ hψ
  · exact qouter_abs (cls := fun x => x.2.2) (Jv := JE fun _ => True)
      (K0 := fun s (q : Rq I) => KS0 (I q.1) (K H0 q.1) s)
      (K1 := fun s (q : Rq I) => KS1 (I q.1) (K H0 q.1) (fun j => j = (I q.1).s) s) h0
      (fun q => (QClose.bind (I q.1).star fun y => kA (I q.1) (K H0 q.1) (hH _) (hH _).lt h0 (hM H0 _) q.2.2
        ((I q.1).Ps y) (fun cs => (I q.1).InP cs ∧ (I q.1).Plan y cs) ⟨trivial, trivial⟩ (fun _ => And.left)
        (WS (I q.1) (fun j => j = (I q.1).s) y)
        (fun t as x l a hi e g => simG_inv _ (hH _).ps y.2 hi e g)
        (fun cs hi hl => (hH _).law _ y cs q.2.2 y.2 hi.1 hi.2 hl) fun _ _ _ _ _ _ h => absurd trivial h).left
        fun O L hL => KS0_eq _ _ _ _ (fun _ _ _ _ => trivial) (fun _ _ _ a b => absurd a b) O L hL)
      H0 vS 𝒜 hS _ (fun _ _ => rfl) ψ hψ

theorem zkq_top {δ p : ℝ} (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ) (p0 : 0 ≤ p)
    (hM : ∀ H0 x, MassTop (I x) (K H0 x) δ p) (Emp : Wd → Prop) (hs : ∀ H0 x, Sep (I x) (K H0 x) Emp)
    (𝒜 : QAdv B (Pts P0 St Wd Sn Nn) Val (Rq I) Rc Bool) (hN : 𝒜.Total d T' C' N) (hE : 𝒜.Early T C 0 0)
    {ψ : Vec B} (hψ : ‖ψ‖ = 1) :
    ∀ H0, gap0 I K 𝒜 ψ H0 ≤ √(2 * (N * e))
      + 2 * (√(2 * (N * ((T + C + N) * δ))) + √(2 * (N * ((T + C + N) * p)))) := by
  have := Fintype.ofFinite (St × Wd × Sn); have := Fintype.ofFinite (Nn → Val)
  have hS := samp_of T C 𝒜 d T' C' N N 0 0 le_rfl hN hE
  rw [← Nat.cast_add T C]
  choose i hi hM hp hx using hM
  have l1 : ∀ H0 x, i H0 x + 1 < (I x).n := fun H0 x => hi H0 x ▸ (hH x).lt
  refine qframe I K hH e0 hn 𝒜 hN hψ (fun H0 x j => j = i H0 x ∨ j = i H0 x + 1) (fun _ _ => Or.inr (hi _ _))
    (fun H0 => ?_) fun H0 => ?_
  · have a := qouter_abs (cls := fun x => x.2.2) (Jv := fun _ => True)
      (K0 := fun s (q : Rq I) => KR0 (I q.1) (K H0 q.1) q.2.1 s)
      (K1 := fun s (q : Rq I) => KR1 (I q.1) (K H0 q.1) (fun j => j = i H0 q.1) q.2.1 s) h0
      (fun q => (kA (I q.1) (K H0 q.1) (hH _) (Nat.lt_of_succ_lt (l1 H0 _)) h0 (hM H0 _) q.2.2 _ (I q.1).InP trivial
        (fun _ => id) (WR (I q.1))
        (fun t as x l a hi e g => ⟨hi, search_pass _ e, g⟩) (fun _ _ _ => rfl) fun _ _ _ _ _ => trivial).left
        fun O L _ => KR0_eq _ _ _ _) H0 vR 𝒜 hS () trivial ψ hψ
    have b := qouter_abs (cls := fun x => x.2.2) (Jv := fun _ => True)
      (K0 := fun s (q : Rq I) => KR1 (I q.1) (K H0 q.1) (fun j => j = i H0 q.1) q.2.1 s)
      (K1 := fun s (q : Rq I) => KR1 (I q.1) (K H0 q.1) (fun j => j = i H0 q.1 ∨ j = i H0 q.1 + 1) q.2.1 s) p0
      (fun q => kB (I q.1) (K H0 q.1) (hH _) (l1 H0 _) p0 (hp H0 _) (hx H0 _) ((I q.1).P q.2.1) (WR (I q.1))
        (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => trivial) H0 vR 𝒜 hS () trivial ψ hψ
    exact (abs_sub_le _ _ _).trans (add_le_add a b)
  · have h1 : ∀ x y u as, as.length = (I x).s → Emp (pp (I x) (K H0 x) ((I x).Ps y) u as).2.1 :=
      fun x y u as c => (hs H0 x _ _ _ _).1 (by simp [Prover.view, fed_len, c])
    have hJ : ∀ x y u L as l, JE Emp L → JE Emp (WS (I x) (fun j => j = i H0 x ∨ j = i H0 x + 1) y L as
        (pp (I x) (K H0 x) ((I x).Ps y) u as) l).1 := fun x y u L as l hL =>
      (WS_je (I x) (fun z : St × Wd × Sn => Emp z.2.1) _ y L as _ l hL (h1 x y u as)).1
    have a := qouter_abs (cls := fun x => x.2.2) (Jv := JE Emp)
      (K0 := fun s (q : Rq I) => KS0 (I q.1) (K H0 q.1) s)
      (K1 := fun s (q : Rq I) => (I q.1).star.bind fun y => KI (I q.1) (K H0 q.1) ((I q.1).Ps y)
        (WS (I q.1) (fun j => j = i H0 q.1 ∨ j = i H0 q.1 + 1) y) (fun j => j = i H0 q.1) s) h0
      (fun q => (QClose.bind (I q.1).star fun y => kA (I q.1) (K H0 q.1) (hH _) (Nat.lt_of_succ_lt (l1 H0 _)) h0
        (hM H0 _) q.2.2
        ((I q.1).Ps y) (fun cs => (I q.1).InP cs ∧ (I q.1).Plan y cs) ⟨trivial, trivial⟩ (fun _ => And.left)
        (WS (I q.1) (fun j => j = i H0 q.1 ∨ j = i H0 q.1 + 1) y)
        (fun t as x l a hi e g => simG_inv _ (hH _).ps y.2 hi e g)
        (fun cs hi hl => (hH _).law _ y cs q.2.2 y.2 hi.1 hi.2 hl) (hJ q.1 y)).left
        fun O L hL => KS0_eq _ _ Emp _ (h1 q.1) (fun y u as a b => (hs H0 q.1 _ _ _ _).2 (by
          have := hi H0 q.1
          simp only [Prover.view, fed_len, List.length_cons, List.length_map]; omega)) O L hL)
      H0 vS 𝒜 hS (fun _ => none) (fun _ _ => rfl) ψ hψ
    have b := qouter_abs (cls := fun x => x.2.2) (Jv := JE Emp)
      (K0 := fun s (q : Rq I) => (I q.1).star.bind fun y => KI (I q.1) (K H0 q.1) ((I q.1).Ps y)
        (WS (I q.1) (fun j => j = i H0 q.1 ∨ j = i H0 q.1 + 1) y) (fun j => j = i H0 q.1) s)
      (K1 := fun s (q : Rq I) => KS1 (I q.1) (K H0 q.1) (fun j => j = i H0 q.1 ∨ j = i H0 q.1 + 1) s) p0
      (fun q => QClose.bind (I q.1).star fun y => kB (I q.1) (K H0 q.1) (hH _) (l1 H0 _) p0 (hp H0 _) (hx H0 _)
        ((I q.1).Ps y) (WS (I q.1) (fun j => j = i H0 q.1 ∨ j = i H0 q.1 + 1) y)
        (fun L as x l e => by simp [WS, Iop.simG, e, hi H0, vw]) (hJ q.1 y))
      H0 vS 𝒜 hS (fun _ => none) (fun _ _ => rfl) ψ hψ
    exact (abs_sub_le _ _ _).trans (add_le_add a b)
end MaskedHiding
