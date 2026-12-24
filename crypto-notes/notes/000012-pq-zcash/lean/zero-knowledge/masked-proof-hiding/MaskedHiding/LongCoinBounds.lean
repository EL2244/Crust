import MaskedHiding.LongCoinSimulation
import MaskedHiding.LateQueries
import MaskedHiding.FixedAdversary
/-! Long coins: the protocol I may read H on the other tags.  Top, seeded bounds, extraction. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open MaskedHiding Reproofs Law
variable {B Val Nn Sn St Wd Rc X P0 Pf Id Wit Rq' NS NF Wd' Dg Tag D₁ Ws Sl : Type} [LinearOrder Nn] [Fintype B]
  {W Ω Msg J A V Z : X → Type} [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
  (R : ∀ x, W x → Prop)
  (I : (P0 → Val) → ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val]
  {m : X → ℝ} {e δ p : ℝ} {d T C T' C' N : ℕ}

section
variable [∀ x, Finite (A x)] [∀ x, Finite (Z x)] [Finite NS] [Finite NF] [Finite Wd'] [Nonempty Wd']
  [Finite Dg] [Finite Tag] [Finite D₁] [Nonempty D₁] [Finite Ws] [Nonempty Ws] [Finite Sl] [Nonempty Sl]
  [Finite (Σ x, {w // R x w})]

omit [Finite Tag] in
theorem seeded_wi_top_long {Pb : Type} {cut} (hc : ∀ H0, Cut (under R I H0) cut)
    (hH : ∀ H0 x, (under R I H0 x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ) (p0 : 0 ≤ p)
    (hM : ∀ H0 x, MassTop (under R I H0 x) (K H0 x) δ p) (Emp : Wd → Prop)
    (hs : ∀ H0 x, Sep (under R I H0 x) (K H0 x) Emp)
    (𝒜 : QAdv B (Pb ⊕ Pts P0 St Wd Sn Nn) Val Rq' Rc Bool) (ψ : Vec B) (hb : Pb → Val) (name o inp dg)
    (G : Wd' → Wd' → Dg → D₁ × Ws) (st : Ws → Sl) (h1 : ‖ψ‖ = 1) (hN : 𝒜.Total d T' C' N)
    (hE : 𝒜.Early T C 0 0) :
    let g : QSeeded B _ _ Val Rq' Rc NS NF Wd' (Σ x, {w // R x w}) Dg (D₁ × Sl) :=
      ⟨unif _, 𝒜, ψ, fun H => Sum.elim hb H, name, o, inp, dg, attH R I K cut⟩
    |g.real G st - (unif _).E fun H => 𝒜.win (fun t => Sum.elim hb (rdH H t.1))
        (replay g.tri inp (simH R I K H)) (fun _ => none, []) ψ|
      ≤ g.prfs G st + g.col + (√(2 * (N * e))
        + 2 * (√(2 * (N * ((T + C + N) * δ))) + √(2 * (N * ((T + C + N) * p))))) := by
  intro g
  exact seeded_wi_lift_top_quantum g hb rfl (fun _ => rfl) G st _ rdH (simH R I K)
    ((sim_bound_long_true R I K hc hH e0 hn h0).2 p0 hM Emp hs) h1 hN hE

theorem seeded_wi_late_long {cut} (hc : ∀ H0, Cut (under R I H0) cut)
    (hH : ∀ H0 x, (under R I H0 x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ)
    (hM : ∀ H0 x, Mass (under R I H0 x) (K H0 x) (I H0 x).s δ)
    (g : QRom B (Pts P0 St Wd Sn Nn) Val Rq' Rc NS NF Wd' (Σ x, {w // R x w}) Dg Tag)
    (hg : g.att = attH R I K cut) (h1 : ‖g.ψ‖ = 1) (hN : g.A.Total d T' C' N) (hE : g.A.Early T C 0 0) (k : ℕ) :
    let up : ℝ := Nat.card (NS ⊕ NF) * (Nat.card Wd' : ℝ)⁻¹
    let kp : ℝ := k * (Nat.card Wd' : ℝ)⁻¹
    |g.real - g.ideal (fun _ => none) rdH (simH R I K)|
      ≤ 4 * √(d * (T * up)) + (2 * C + N) * up + (2 * √(d * (T' * kp)) + C' * kp)
        + g.chance (fun H q => (g.name q, g.o q, g.dg H (g.inp q))) (g.Many k) + g.col
        + (√(2 * (N * e)) + 2 * √(2 * (N * ((T + C + N) * δ)))) := by
  intro up kp
  have a := g.late_exact h1 hN hE k
  have c := g.lift_hop (fun _ => none) rdH (simH R I K)
    (hg ▸ (sim_bound_long_true R I K hc hH e0 hn h0 (p := 0)).1 hM) h1 hN hE
  rw [abs_sub_comm] at a
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans (add_le_add a g.col_hop)) c)
end

/-- no quantum query: true-coin bounds for leaf and top; seeded_wi_lift lifts the first to seeded coins -/
theorem seeded_wi_classical_long [∀ x, Finite (A x)] [∀ x, Finite (Z x)] {D : Type} [Finite D] [Nonempty D]
    {cut : ∀ x, D → _} (hc : ∀ H0, Cut (under R I H0) cut)
    (hH : ∀ H0 x, (under R I H0 x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ) :
    ((∀ H0 x, Mass (under R I H0 x) (K H0 x) (I H0 x).s δ) →
      TrueCoin (attH R I K cut) (fun _ => none) rdH (simH R I K) N C C'
        (√(2 * (N * e)) + 2 * (N * ((C + N) * δ)))) ∧
    (0 ≤ p → (∀ H0 x, MassTop (under R I H0 x) (K H0 x) δ p) →
      TrueCoin (attH R I K cut) (fun _ => none) rdH (simH R I K) N C C'
        (√(2 * (N * e)) + 2 * (N * ((C + N) * (δ + p))))) := by
  have k : ∀ H, (fun (_ : Unit) q => (unif D).map fun d => (attH R I K cut H q d, ()))
    = realO (under R I fun p => H (.inl p)) K H := fun H => seed_real K (hc _) H
  have key : ∀ ε, (∀ H0 (𝒜 : Adv (Pts Empty St Wd Sn Nn) Val _ Rc Bool), 𝒜.Reqs N → 𝒜.Early C 0 →
      SD (Real (under R I H0) (fun _ => K H0) 𝒜) (Ideal (under R I H0) (fun _ => K H0) 𝒜) ≤ ε) →
      TrueCoin (attH R I K cut) (fun _ => none) rdH (simH R I K) N C C' ε := by
    intro ε h 𝒜 a b _
    simp only [k]
    rw [bind_fix, bind_fix fun H => 𝒜.play (rdH H) _ _]
    refine (adv_bind' _ _ _).trans (E_le _ fun H0 => (adv_le_SD _ _).trans (le_trans (le_of_eq ?_)
      (h H0 (fixL H0 𝒜) ((fixL_bud H0 C 𝒜).1 _ a) ((fixL_bud H0 C 𝒜).2 _ _ le_rfl b))))
    congr 1 <;> refine congrArg _ (funext fun H => congrArg (Law.map · Prod.fst) (Eq.symm ?_))
    · exact fixL_play H0 _ _ (fun _ _ => rfl) (fun _ _ => rfl) _ 𝒜 _
    · exact fixL_play H0 _ _ (fun _ _ => rfl) (fun _ _ => rfl) _ 𝒜 _
  exact ⟨fun hM => key _ fun H0 => sim_bound_true _ _ (hH H0) e0 hn h0 fun _ => hM H0,
    fun p0 hM => key _ fun H0 => sim_bound_true_top _ _ (hH H0) e0 hn h0 p0 fun _ => hM H0⟩

/-- Extraction, quantum (classical: T' = d = 0) -/
theorem extraction_long (Vf : (P0 → Val) → X → Pf → Ver Val Nn Wd) {nxt ι fst}
    (hc : ∀ H0, Chains (Id := Id) (I H0) K Vf nxt ι fst) (𝒜 : QAdv B (Pts P0 St Wd Sn Nn) Val X Rc (X × Pf))
    (ψ : Vec B) {c c' : ℕ} (b : 𝒜.Total d T' C' N) (Rel : X × Pf → Wit → Prop) (Ext) {η ε : ℝ} :
    let I' := fun H : Pts P0 St Wd Sn Nn → Val => I fun p => H (.inl p)
    let run := fun H f ψ => 𝒜.val (fun s => rdH H s.1.1) (fun s _ => s) (simL (I' H) K H) f
      ((fun _ => none, []), []) ψ
    let F := fun H f ψ => run H (fun o s => f (o, s, Acc (I' H) K Vf (rdH H s.1.1) o, Acc (I' H) K Vf H o)) ψ
    (∀ s x, ∃ F, Computes c F fun H => simL (I' H) K H s x) →
    (∀ o (s : Log X Val Nn Sn St Wd), ∃ F, Computes c' F fun H =>
      ret (o, s, Acc (I' H) K Vf (rdH H s.1.1) o, Acc (I' H) K Vf H o)) →
    KSQ (unif _) (fun H => Acc (I' H) K Vf H) Rel Prod.fst ψ Ext d T' (C' + N * c + c') η ε →
    QAlg d T' (C' + N * c + c') F ∧
    ((Ext F).Pr fun r => (r.1.2.2.1 ∧ r.1.1.1 ∉ r.1.2.1.2) ∧ ¬ Rel r.1.1 r.2)
      ≤ ε + (η + (unif _).E fun H => run H (fun o s => if Col (I' H) K Vf nxt ι H o s then 1 else 0) ψ) := by
  intro I' run F hS hV ks
  have hF : QAlg d T' (C' + N * c + c') F := by
    have := composeQ (fun (s : Log X Val Nn Sn St Wd) p y => rdH (fun _ => y) s.1.1 p)
      (fun H => simL (I' H) K H) hS _ hV 𝒜 d T' C' N ((fun _ => none, []), []) b
    convert this using 4 with H f ψ
    exact congrArg (fun rd => QAdv.val rd _ _ _ _ _ _) (funext fun s => rdH_lk H s.1.1)
  refine ⟨hF, ?_⟩
  have k1 := sub_le_iff_le_add.mp (abs_le.mp ((ks F hF).1
    (fun a => if (a.2.2.1 ∧ a.1.1 ∉ a.2.1.2) ∧ ¬ a.2.2.2 then 1 else 0) fun a => by split_ifs <;> norm_num)).2
  have k2 := (ks F hF).2 (fun a => a.2.2.2) fun H => by
    simp only [F, run, and_not_self, if_false, QAdv.val_one, zero_mul]
  refine le_trans (Pr_mono _ fun r _ h => ?_) ((Pr_orS (Ext F) (fun r => r.1.2.2.2 ∧ ¬ Rel r.1.1 r.2)
    fun r => (r.1.2.2.1 ∧ r.1.1.1 ∉ r.1.2.1.2) ∧ ¬ r.1.2.2.2).trans (add_le_add k2 ?_))
  · tauto
  · refine le_trans ((le_of_eq (E_congr _ fun r => by congr)).trans k1) (add_le_add le_rfl (E_mono _ fun H => ?_))
    refine le_trans (le_of_eq ?_) (accept_HQ (hc _) 𝒜 H _ ψ)
    simp only [F, run, I']
end MaskedHiding.HidingStatements
