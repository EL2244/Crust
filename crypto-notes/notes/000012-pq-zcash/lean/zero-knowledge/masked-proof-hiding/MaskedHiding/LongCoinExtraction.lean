import MaskedHiding.TrueCoinLifting
import MaskedHiding.LongCoinTopInstance
/-! Seeded leaves and extraction with backward queries, long coins. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding

section extraction
variable {B X P0 Pf Id Val Nn Sn St Wd Rc Wit : Type} [Fintype B] [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
  (I₀ : (P0 → Val) → ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val]
  [LinearOrder (Pts P0 St Wd Sn Nn)]

/-- Extraction with inverse queries.  The bound holds for every algorithm F that runs adversary, Sim and verifier
on the tables ext H, and whose last flag is set only on outputs accepted under its table. -/
theorem extraction_inverse_long (Vf : (P0 → Val) → X → Pf → Ver Val Nn Wd) {nxt ι fst}
    (hc : ∀ H0, Chains (Id := Id) (I₀ H0) K Vf nxt ι fst) (𝒜 : QAdv B _ _ X Rc (X × Pf)) (ψ : Vec B)
    {d T' C' N c c' : ℕ} (b : 𝒜.Total d T' C' N)
    (fw : (Pts P0 St Wd Sn Nn ⊕ Val → Val ⊕ Option (Pts P0 St Wd Sn Nn)) → Pts P0 St Wd Sn Nn → Val)
    (hfw : ∀ H, fw (ext H) = H)
    (I : (Pts P0 St Wd Sn Nn → Val) → _) (hI : I = fun H => I₀ fun p => H (.inl p))
    (hS : ∀ s x, ∃ F, Computes c F fun E => simL (I (fw E)) K (fw E) s x)
    (hV : ∀ o (s : Log X Val Nn Sn St Wd), ∃ F, Computes c' F fun E =>
      ret (o, s, Acc (I (fw E)) K Vf (rdH (fw E) s.1.1) o, Acc (I (fw E)) K Vf (fw E) o))
    (R : X × Pf → Wit → Prop) (Ext) {η ε : ℝ}
    (ks : KSQ ((unif _).map ext) (fun E => Acc (I (fw E)) K Vf (fw E)) R Prod.fst ψ Ext d T' (C' + N * c + c') η ε) :
    let run := fun H f ψ => 𝒜.val (fun s => rdI H s.1.1) (fun s _ => s) (simL (I H) K H) f ((fun _ => none, []), []) ψ
    let Runs := fun F => QAlg d T' (C' + N * c + c') F ∧
      (∀ E, F E (fun a => if a.2.2.2 ∧ ¬ Acc (I (fw E)) K Vf (fw E) a.1 then 1 else 0) ψ = 0) ∧
      ∀ H f, F (ext H) f ψ = run H (fun o s => f (o, s, Acc (I H) K Vf (rdH H s.1.1) o, Acc (I H) K Vf H o)) ψ
    (∃ F, Runs F) ∧ ∀ F, Runs F →
    ((Ext F).Pr fun r => (r.1.2.2.1 ∧ r.1.1.1 ∉ r.1.2.1.2) ∧ ¬ R r.1.1 r.2)
      ≤ ε + (η + (unif _).E fun H => run H (fun o s => if Col (I H) K Vf nxt ι H o s then 1 else 0) ψ) := by
  intro run Runs
  let lk := fun (s : Log X Val Nn Sn St Wd) (p : Pts P0 St Wd Sn Nn ⊕ Val) (a : Val ⊕ Option (Pts P0 St Wd Sn Nn)) =>
    p.elim (fun p => a.map (fun y => rdH (fun _ => y) s.1.1 p) id) fun v =>
      if h : ∃ a : (St × Wd × Sn) × Nn, s.1.1 a.1 = some (a.2, v) then .inr (some (.inr h.choose)) else a
  have e : ∀ H, (fun s p => lk s p (ext H p)) = fun s => rdI H s.1.1 := fun H => by
    funext s p
    cases p with
    | inl p => exact congrArg Sum.inl (congrFun (rdH_lk H s.1.1) p).symm
    | inr v => rfl
  have hF := composeQ lk (fun E => simL (I (fw E)) K (fw E)) hS _ hV 𝒜 d T' C' N ((fun _ => none, []), []) b
  refine ⟨⟨_, hF, fun H => by simp only [and_not_self, if_false, QAdv.val_one, zero_mul],
    fun H f => by simp only [e, hfw, run]⟩, fun F ⟨hF, z, eF⟩ => ?_⟩
  have k1 := sub_le_iff_le_add.mp (abs_le.mp ((ks _ hF).1
    (fun a => if (a.2.2.1 ∧ a.1.1 ∉ a.2.1.2) ∧ ¬ a.2.2.2 then 1 else 0) fun a => by split_ifs <;> norm_num)).2
  have k2 := (ks _ hF).2 (fun a => a.2.2.2) fun E => by convert z E
  simp only [E_map, eF, run] at k1
  refine le_trans (Pr_mono _ fun r _ h => ?_) ((Pr_orS _ (fun r => r.1.2.2.2 ∧ ¬ R r.1.1 r.2)
    fun r => (r.1.2.2.1 ∧ r.1.1.1 ∉ r.1.2.1.2) ∧ ¬ r.1.2.2.2).trans (add_le_add k2 ?_))
  · tauto
  · exact le_trans ((le_of_eq (E_congr _ fun r => by congr)).trans k1)
      (add_le_add le_rfl (E_mono _ fun H => accept_HQ (by rw [hI]; exact hc _) 𝒜 H _ ψ))
end extraction
end MaskedHiding.HidingStatements
#print axioms MaskedHiding.HidingStatements.extraction_inverse_long
