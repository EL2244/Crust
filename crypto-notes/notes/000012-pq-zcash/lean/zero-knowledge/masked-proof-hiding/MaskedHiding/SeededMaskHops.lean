import MaskedHiding.SeedHops
import MaskedHiding.SeededLeafDefs
/-! the first two hops of the seeded bound -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law Adv

theorem Pr_fin {α β : Type} [Finite β] (μ : Law α) (p : β → α → Prop) {P : ℝ}
    (h : ∀ b, μ.Pr (p b) ≤ P) : (μ.Pr fun a => ∃ b, p b a) ≤ Nat.card β * P := by
  have := Fintype.ofFinite β
  have := Pr_list μ p h (univ : Finset β).toList
  simpa using this

theorem Pr_hit {I W : Type} [Finite I] [Finite W] [Nonempty W] (i : I) (v : (I → W) → W)
    (hv : ∀ κ d, v (Function.update κ i d) = v κ) :
    ((unif (I → W)).Pr fun κ => κ i = v κ) ≤ (Nat.card W : ℝ)⁻¹ := by
  unfold Pr
  rw [E_updS i, E_comm]
  refine E_le _ fun κ => ?_
  simp only [Function.update_self, hv]
  have := w_eq (unif W) (v κ)
  rw [w_unif] at this
  rw [this]

namespace Rom
variable {Pt Val Rq Rc NS NF Wd In Dg Tag σ : Type} [Finite Pt] [Finite Val] [Nonempty Val]
  [Finite NS] [Finite NF] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Tag]
  (g : Rom Pt Val Rq Rc NS NF Wd In Dg Tag)

def io (κ : NS ⊕ NF → Wd) (x : Wd × Wd × Dg × Tag) :
    (((NS ⊕ NF) × Wd × Dg) × Tag) ⊕ (Wd × Wd × Dg × Tag) :=
  if h : ∃ n, κ (.inl n) = x.1 then .inl ((.inl h.choose, x.2.1, x.2.2.1), x.2.2.2)
  else if h : ∃ n, κ (.inr n) = x.2.1 then .inl ((.inr h.choose, x.1, x.2.2.1), x.2.2.2) else .inr x

theorem io_inj (κ : NS ⊕ NF → Wd) : Function.Injective (io (Dg := Dg) (Tag := Tag) κ) := by
  refine Function.LeftInverse.injective (g := fun y => match y with
    | .inl ((.inl n, w, d), t) => (κ (.inl n), w, d, t)
    | .inl ((.inr n, w, d), t) => (w, κ (.inr n), d, t)
    | .inr x => x) fun x => ?_
  unfold io
  split_ifs with h h'
  · simp only [h.choose_spec]
  · simp only [h'.choose_spec]
  · rfl

def G (κ : NS ⊕ NF → Wd) (Φ : (NS ⊕ NF) × Wd × Dg → Tag → Val) (Hm : Wd × Wd × Dg × Tag → Val)
    (x : Wd × Wd × Dg × Tag) : Val := Sum.elim (fun i => Φ i.1 i.2) Hm (io κ x)

theorem G_unif (κ : NS ⊕ NF → Wd) (f : (Wd × Wd × Dg × Tag → Val) → ℝ) :
    ((unif _).E fun Φ => (unif _).E fun Hm => f (G κ Φ Hm)) = (unif _).E f := by
  rw [← E_inj (io_inj κ) f]
  let e : ((NS ⊕ NF) × Wd × Dg → Tag → Val) × (Wd × Wd × Dg × Tag → Val) ≃
      ((((NS ⊕ NF) × Wd × Dg) × Tag) ⊕ (Wd × Wd × Dg × Tag) → Val) :=
    { toFun := fun p => Sum.elim (fun i => p.1 i.1 i.2) p.2
      invFun := fun F => (fun i t => F (.inl (i, t)), fun x => F (.inr x))
      left_inv := fun p => rfl
      right_inv := fun F => by funext y; cases y <;> rfl }
  rw [← E_unif_equiv e, E_unif_prod]; rfl

theorem G_call (Φ : (NS ⊕ NF) × Wd × Dg → Tag → Val) (Hm : Wd × Wd × Dg × Tag → Val) (x) :
    ((unif (NS ⊕ NF → Wd)).Pr fun κ => G κ Φ Hm x ≠ Hm x)
      ≤ Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹ := by
  refine le_trans (Pr_mono _ fun κ _ h => ?_) (Pr_fin _
    (fun n κ => κ n = Sum.elim (fun _ => x.1) (fun _ => x.2.1) n) fun n => Pr_hit n _ fun _ _ => rfl)
  by_contra c; push Not at c
  apply h; unfold G io
  rw [dif_neg fun ⟨n, e⟩ => c (.inl n) e, dif_neg fun ⟨n, e⟩ => c (.inr n) e]; rfl

theorem G_req (Φ : (NS ⊕ NF) × Wd × Dg → Tag → Val) (Hm : Wd × Wd × Dg × Tag → Val) (q) (d : Dg) :
    ((unif (NS ⊕ NF → Wd)).Pr fun κ =>
      (fun t => G κ Φ Hm ((g.words κ q).1, (g.words κ q).2, d, t)) ≠ Φ (g.name q, g.o q, d))
      ≤ Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹ := by
  refine le_trans (Pr_mono _ fun κ _ h => ?_) (Pr_fin _
    (fun n κ => n ≠ g.name q ∧ κ n = Sum.elim (fun _ => (g.words κ q).1) (fun _ => (g.words κ q).2) n)
      fun n => ?_)
  · by_contra c; push Not at c
    apply h; funext t; unfold G io
    unfold words at c ⊢
    cases e : g.name q with
    | inl n =>
      simp only [e] at c ⊢
      have h : ∃ m, κ (.inl m) = κ (.inl n) := ⟨n, rfl⟩
      rw [dif_pos h]
      have : h.choose = n := by
        by_contra z; exact c (.inl h.choose) (by simpa using z) h.choose_spec
      simp only [this, Sum.elim_inl]
    | inr n =>
      simp only [e] at c ⊢
      have h : ∃ m, κ (.inr m) = κ (.inr n) := ⟨n, rfl⟩
      rw [dif_neg fun ⟨m, e⟩ => c (.inl m) (by simp) e, dif_pos h]
      have : h.choose = n := by
        by_contra z; exact c (.inr h.choose) (by simpa using z) h.choose_spec
      simp only [this, Sum.elim_inl]
  · by_cases c : n = g.name q
    · simp [c, Pr]
    · refine le_trans (Pr_mono _ fun κ _ h => h.2) (Pr_hit n _ fun κ w => ?_)
      have : ∀ κ' : NS ⊕ NF → Wd, (∀ m, m ≠ n → κ' m = κ m) → g.words κ' q = g.words κ q := by
        intro κ' z
        unfold words
        cases e : g.name q <;> simp only [] <;> rw [z _ (by rw [← e]; exact Ne.symm c)]
      rw [this _ fun m e => by simp [e]]

theorem mask_hop {C N : ℕ} (hC : g.A.Calls C) (hN : g.A.Reqs N) :
    adv g.real ((unif _).bind g.seeded.on) ≤ (C + N) * (Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹) := by
  have e1 : g.real = (unif ((NS ⊕ NF) × Wd × Dg → Tag → Val)).bind fun Φ =>
      (unif ((Wd × Wd × Dg × Tag → Val) × (Pt → Val))).bind fun H => (unif (NS ⊕ NF → Wd)).map fun κ =>
        g.A.eval (Sum.elim (G κ Φ H.1) H.2) fun q => g.att H.2 (g.inp q) fun t =>
          G κ Φ H.1 ((g.words κ q).1, (g.words κ q).2, g.dg H.2 (g.inp q), t) := by
    refine ext_E fun f => ?_
    simp only [real, E_bind, E_map]
    simp only [E_comm (unif ((Wd × Wd × Dg × Tag → Val) × (Pt → Val))) (unif (NS ⊕ NF → Wd))]
    rw [E_comm (unif ((NS ⊕ NF) × Wd × Dg → Tag → Val))]
    refine E_congr _ fun κ => ?_
    simp only [E_unif_prod]
    exact (G_unif κ _).symm
  rw [e1]
  refine (adv_bind' _ _ _).trans (E_le _ fun Φ => (adv_bind' _ _ _).trans (E_le _ fun H => ?_))
  rw [add_mul]
  refine hidden _ g.A _ _ _ _ (by positivity) (by positivity) (fun x => ?_) (fun q => ?_) hC hN
  · cases x with
    | inl x => exact G_call Φ H.1 x
    | inr x => simp [seeded, Pr]; positivity
  · refine le_trans (Pr_mono _ fun κ _ h => ?_) (g.G_req Φ H.1 q (g.dg H.2 (g.inp q)))
    intro e; apply h; rw [e]; rfl

theorem lift_hop [Finite In] (init : σ) (rd : (Pt → Val) → σ → Pt → Val)
    (Sim : (Pt → Val) → σ → In → Law (Rc × σ))
    {N C C' : ℕ} {ε : ℝ} (h : TrueCoin g.att init rd Sim N C C' ε)
    (hN : g.A.Reqs N) (hE : g.A.Early C 0) (hC : g.A.Calls C') :
    adv g.seeded.fresh (g.ideal init rd Sim) ≤ ε := by
  have e1 : g.seeded.fresh = (unif (Wd × Wd × Dg × Tag → Val)).bind fun Hm => (unif (Pt → Val)).bind
      fun H => (strip Hm g.seeded.tri g.inp g.A []).play (fun _ => H)
        (fun _ i => (unif (Tag → Val)).map fun d => (g.att H i d, ())) () := by
    refine ext_E fun f => ?_
    simp only [Seeded.fresh, E_bind]
    refine (E_unif_prod _).trans (E_congr _ fun Hm => E_congr _ fun H => ?_)
    rw [← strip_play]; rfl
  have e2 : g.ideal init rd Sim = (unif (Wd × Wd × Dg × Tag → Val)).bind fun Hm => (unif (Pt → Val)).bind
      fun H => (strip Hm g.seeded.tri g.inp g.A []).play (rd H) (Sim H) init := by
    refine ext_E fun f => ?_
    simp only [ideal, E_bind, strip_play]
    exact E_unif_prod _
  rw [e1, e2]
  refine (adv_bind' _ _ _).trans (E_le _ fun Hm => ?_)
  have b := strip_budget Hm g.seeded.tri g.inp C g.A []
  exact h _ (b.2.1 _ hN) (b.2.2 _ _ le_rfl hE) (b.1 _ hC)

theorem seeded_zk [Finite In] (init : σ) (rd : (Pt → Val) → σ → Pt → Val)
    (Sim : (Pt → Val) → σ → In → Law (Rc × σ))
    {N C C' : ℕ} {ε : ℝ} (h : TrueCoin g.att init rd Sim N C C' ε)
    (hN : g.A.Reqs N) (hE : g.A.Early C 0) (hC : g.A.Calls C') :
    adv g.real (g.ideal init rd Sim)
      ≤ (C' + N) * (Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹) + g.seeded.col + ε :=
  (adv_tr _ _ _).trans (add_le_add ((adv_tr _ _ _).trans (add_le_add (g.mask_hop hC hN)
    g.seeded.col_hop)) (g.lift_hop init rd Sim h hN hE hC))
end Rom
end MaskedHiding
