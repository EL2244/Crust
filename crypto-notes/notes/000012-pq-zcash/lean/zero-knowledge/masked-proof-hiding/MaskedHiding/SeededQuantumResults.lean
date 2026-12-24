import MaskedHiding.QuantumSeededHops
import MaskedHiding.QuantumRunLaw
import MaskedHiding.QuantumSeededDefs
import MaskedHiding.WitnessIndistinguishable
/-! Results for quantum adversaries; links to the compiled prover -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law QAdv

theorem patternQ {B Pt Val Rq Rc Out I I' In σ : Type} [Fintype B] (key : Rq → I) (key' : Rq → I')
    (inp : Rq → In) (rd) (O : σ → In → Law (Rc × σ)) (f) (A : QAdv B Pt Val Rq Rc Out) : ∀ s l ψ,
    A.Always (fun q' q => key q' = key q ↔ key' q' = key' q) (l.map Prod.fst) →
    A.val rd (fun s _ => s) (replay key inp O) f (s, l) ψ
      = A.val rd (fun s _ => s) (replay key' inp O) f (s, l) ψ := by
  induction A with
  | done o => intro s l ψ _; rfl
  | call x k ih => intro s l ψ h; exact ih _ s l ψ (h _)
  | req q k ih =>
    intro s l ψ h
    simp only [QAdv.val]
    simp only [replay, ← look_pat key key' q l h.1]
    cases look key q l with
    | some r => simp only [Option.elim_some, E_ret]; exact ih r s ((q, r) :: l) ψ (h.2 r)
    | none =>
      simp only [Option.elim_none, E_map]
      exact E_congr _ fun a => ih a.1 a.2 ((q, a.1) :: l) ψ (h.2 _)
  | query Q k ih => intro s l ψ h; exact ih _ _ _ h
  | meas n M hM k ih => intro s l ψ h; exact sum_congr rfl fun i _ => ih _ _ _ _ (h i)

namespace QSeeded
open Seeded
variable {B Ω Pt Val Rq Rc NS NF Wd In Dg D₁ Ws Sl : Type} [Fintype B] [Finite NS] [Finite NF]
  [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite In] [Finite D₁] [Nonempty D₁] [Finite Ws] [Nonempty Ws]
  [Finite Sl] [Nonempty Sl] (g : QSeeded B Ω Pt Val Rq Rc NS NF Wd In Dg (D₁ × Sl))
  (G : Wd → Wd → Dg → D₁ × Ws) (st : Ws → Sl)

theorem col_hop : |(unif _).E g.on - g.fresh| ≤ g.col := by
  unfold QSeeded.on
  rw [E_comm]
  refine (abs_E_subS _ _ _).trans (E_mono _ fun ω => ?_)
  have := reindexQ (fun q => (g.name q, g.o q, g.dg ω (g.inp q))) g.tri (fun q => g.att ω (g.inp q))
    (g.h ω) g.A (fun q q' => g.name q = g.name q' ∧ g.o q = g.o q' ∧ g.inp q ≠ g.inp q' ∧
      g.dg ω (g.inp q) = g.dg ω (g.inp q')) (fun q' q n => ?_)
    (f := fun o => if o = true then 1 else 0) (fun o => by cases o <;> simp) g.ψ
  · rw [memo_replay g.tri g.inp (fun q q' e => congrArg (·.2.2) e)] at this
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by congr!)))
    congr 2
    refine E_congr _ fun F => Eq.symm ?_
    unfold win
    refine val_sim (fun _ : List Rq => ()) (fun _ => True) (fun _ _ => ?_) (fun _ _ _ => ⟨?_, trivial⟩)
      (fun s q _ => ⟨?_, fun _ _ => trivial⟩) (fun _ _ _ => ?_) g.A [] g.ψ trivial
    · rfl
    · rfl
    · exact ext_E fun f => by simp
    · rfl
  · simp only [QSeeded.tri, Prod.mk.injEq]
    refine ⟨fun ⟨a, b, c⟩ => ⟨a, b, by tauto⟩, fun ⟨a, b, c⟩ => ⟨a, b, by rw [c]⟩⟩

theorem prf_hop : |g.real G st - (unif _).E g.on| ≤ g.prfs G st := by
  unfold QSeeded.prfs prfQ QSeeded.real
  refine (abs_sub_le _ ((unif (NF → Wd × Dg → D₁ × Ws)).E fun ΦF =>
      (unif (NS → Wd × Dg → D₁ × Ws)).E fun ΦS => g.on (tab st ΦS ΦF)) _).trans
    (add_le_add ((abs_sub_le _ _ _).trans (add_le_add le_rfl (le_of_eq ?_))) (le_of_eq ?_))
  · congr 2
    exact E_comm _ _ _
  · congr 2
    · let e : (NF → Wd × Dg → D₁ × Ws) × (NS → Wd × Dg → D₁ × Ws) ≃
          ((NS ⊕ NF) × Wd × Dg → Ws) × ((NS ⊕ NF) × Wd × Dg → D₁) :=
        { toFun := fun p => (fun i => (Sum.elim p.2 p.1 i.1 i.2).2, fun i => (Sum.elim p.2 p.1 i.1 i.2).1)
          invFun := fun p => (fun n x => (p.2 (.inr n, x), p.1 (.inr n, x)),
            fun n x => (p.2 (.inl n, x), p.1 (.inl n, x)))
          left_inv := fun p => rfl
          right_inv := fun p => by
            ext ⟨n, x⟩ <;> cases n <;> rfl }
      have := E_unif_equiv e fun p => (g.on fun i => (p.2 i, st (p.1 i)))
      rw [E_unif_prod, E_unif_prod] at this
      exact this
    · let e : ((NS ⊕ NF) × Wd × Dg → Sl) × ((NS ⊕ NF) × Wd × Dg → D₁) ≃
          ((NS ⊕ NF) × Wd × Dg → D₁ × Sl) :=
        { toFun := fun p i => (p.2 i, p.1 i)
          invFun := fun p => (fun i => (p i).2, fun i => (p i).1)
          left_inv := fun p => rfl
          right_inv := fun p => rfl }
      have := E_unif_equiv e g.on
      rw [E_unif_prod] at this
      exact this.symm

theorem seed_hop : |g.real G st - g.fresh| ≤ g.prfs G st + g.col :=
  (abs_sub_le _ _ _).trans (add_le_add (g.prf_hop G st) g.col_hop)

theorem fresh_two (inp' : Rq → In) (h1 : ‖g.ψ‖ = 1)
    (hp : g.A.Always (fun q' q => g.tri q' = g.tri q ↔
      QSeeded.tri {g with inp := inp'} q' = QSeeded.tri {g with inp := inp'} q) [])
    {d T C N : ℕ} (hN : g.A.Total d T C N) {η : ℝ} (h0 : 0 ≤ η)
    (hwi : ∀ ω q, ∃ L, DV ((unif _).map (g.att ω (g.inp q))) L η ∧ DV ((unif _).map (g.att ω (inp' q))) L η) :
    |g.fresh - QSeeded.fresh {g with inp := inp'}| ≤ √(2 * (N * η)) := by
  choose L hL using hwi
  refine (abs_E_subS _ _ _).trans (E_le _ fun ω => ?_)
  simp only [win]
  rw [← patternQ g.tri (QSeeded.tri {g with inp := inp'}) inp' _ _ _ g.A () [] _ hp]
  have key : ∀ i : Rq → In, (∀ q, DV ((unif _).map (g.att ω (i q))) (L ω q) η) → ∀ s q,
      DV (replay g.tri i (fun (_ : Unit) i => (unif _).map fun d => (g.att ω i d, ())) s q)
        (replay g.tri id (fun (_ : Unit) q => (L ω q).map fun r => (r, ())) s q) η := by
    intro i hi s q
    unfold replay
    cases look g.tri q s.2 with
    | some r => exact (DV.refl _).mono h0
    | none =>
      have := (hi q).map fun r => (r, (), (q, r) :: s.2)
      simpa only [Reproofs.map_map, Option.elim_none, id] using this
  rw [← two_sqrt]
  refine (abs_sub_le _ _ _).trans (add_le_add (val_dv _ _ h0 (key _ fun q => (hL ω q).1)
    (fun o _ => by cases o <;> simp) _ hN _ h1) ?_)
  rw [abs_sub_comm]
  exact val_dv _ _ h0 (key _ fun q => (hL ω q).2) (fun o _ => by cases o <;> simp) _ hN _ h1
end QSeeded

variable {X P0 Val Nn Sn St Wd Rc D : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
  {I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x)}
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  {cut : ∀ x, D → (V x →+ A x) × Ω x × (J x → V x)} [Finite D] [Nonempty D]

theorem seed_real (hc : Cut I cut) (H) :
    (fun (_ : Unit) q => (unif D).map fun d => (seedAtt I K cut H q d, ())) = realO I K H := by
  funext u q
  refine ext_E fun f => ?_
  have := congrArg (fun μ => Law.E μ fun c => f (det (I q.1) (K (fun p => H (.inl p)) q.1) ((I q.1).P q.2.1)
    (fun t as x => (t, (I q.1).search as fun ν => H (.inr (x, ν)))) () c.1 c.2.1 c.2.2)) (hc q.1 q.2.1 q.2.2)
  simp only [E_map, E_bind] at this
  simp only [realO, prv, attempt, E_map, E_bind]
  exact this

theorem seed_hWitInd [∀ x, Finite (A x)] [∀ x, Finite (Z x)] (hc : Cut I cut) {m : X → ℝ} {e : ℝ}
    (hH : ∀ x, (I x).HypWI (m x)) (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (H)
    (x : X) (w w' : {w // (I x).R w}) : ∃ L, DV ((unif D).map (seedAtt I K cut H ⟨x, w⟩)) L e ∧
      DV ((unif D).map (seedAtt I K cut H ⟨x, w'⟩)) L e := by
  have := fun x => Fintype.ofFinite (A x)
  have d : ∀ w' : {w // (I x).R w}, DV ((unif D).map (seedAtt I K cut H ⟨x, w'⟩))
      ((iatt (I x) (K (fun p => H (.inl p)) x) ((I x).P w.1)
        (fun t as p => (t, (I x).search as fun ν => H (.inr (p, ν)))) ()).map Prod.fst) e := by
    intro w'
    have a : (unif D).map (seedAtt I K cut H ⟨x, w'⟩) = (realO I K H () ⟨x, w'⟩).map Prod.fst := by
      rw [← seed_real K hc H, Reproofs.map_map]
    rw [a, iatt_law _ _ _ ((I x).P w'.1) (I x).InP trivial _
      (fun t as x a hi e g => ⟨hi, search_pass _ e, g⟩)
      fun cs hi hl => (hH _).law _ _ cs w.2 w'.2 hi hl]
    exact ((att_dv _ _ (hH _).key (hH _).salt ((hH _).cols _ w'.2) _ _).mono (hn _)).map _
  exact ⟨_, d w, d w'⟩

theorem adv_le_SD (p q : Law Bool) : adv p q ≤ SD p q := by
  rw [adv_E]; exact le_SD _ _ _ (fun a => by split_ifs <;> norm_num) fun a => by split_ifs <;> norm_num
end MaskedHiding
