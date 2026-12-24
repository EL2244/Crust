import TowerProofs.LedgerHandover
/-! The signed oracle as a game, and the forger as a program that sees only the public key and a signing oracle. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype
namespace TowerProofs
/-- A party of the game: it calls the primitive, and asks for the certificate of a call m that the log shows. -/
inductive CP (Qy Ent M Cert α : Type) : Type
  | ret (a : α)
  | ask (q : Qy) (k : Ent → CP Qy Ent M Cert α)
  | sign (m : M) (k : Option Cert → CP Qy Ent M Cert α)
namespace CP
variable {Qy Ent M Cert α : Type} (Sh : Ent → M → Prop) (sg : M → Cert) (I : Ideal Qy Ent) (ω : I.Ω)
/-- the real game: the challenger certifies shown calls only; the result lists them -/
noncomputable def real : CP Qy Ent M Cert α → Finset Ent → OP Qy Ent (α × List M)
  | ret a, _ => .ret (a, [])
  | ask q k, D => .ask q fun e => real (k e) (insert e D)
  | sign m k, D => if ∃ e ∈ D, Sh e m then (real (k (some (sg m))) D).bind fun r => .ret (r.1, m :: r.2) else real (k none) D
/-- the same run, by a simulator that holds the primitive ω and calls a signing oracle -/
noncomputable def sim : CP Qy Ent M Cert α → Finset Ent → OP M Cert (α × Finset Ent)
  | ret a, D => .ret (a, D)
  | ask q k, D => sim (k (I.ans ω q)) (insert (I.ans ω q) D)
  | sign m k, D => if ∃ e ∈ D, Sh e m then .ask m fun c => sim (k (some c)) D else sim (k none) D
end CP
theorem OP.run_map {A B α β : Type} (h : A → B) (p : OP A B α) (f : α → β) : (p.bind fun r => .ret (f r)).run h = f (p.run h) := by
  induction p <;> simp only [OP.bind, OP.run, *]
theorem OP.calls_map {A B α β : Type} (h : A → B) (p : OP A B α) (f : α → β) : (p.bind fun r => .ret (f r)).calls h = p.calls h := by
  induction p <;> simp only [OP.bind, OP.calls, *]
theorem Ideal.log_map {Qy Ent α β : Type} (I : Ideal Qy Ent) (ω) (p : OP Qy Ent α) (f : α → β) (D) : I.log ω (p.bind fun r => .ret (f r)) D = I.log ω p D := by
  induction p generalizing D <;> simp only [OP.bind, Ideal.log, *]
theorem CP.sim_real {Qy Ent M Cert α : Type} (Sh : Ent → M → Prop) (sg : M → Cert) (I : Ideal Qy Ent) (ω : I.Ω) (p : CP Qy Ent M Cert α) (D) :
    (p.sim Sh I ω D).run sg = (((p.real Sh sg D).run (I.ans ω)).1, I.log ω (p.real Sh sg D) D) ∧
    ((p.sim Sh I ω D).calls sg).map (·.1) = ((p.real Sh sg D).run (I.ans ω)).2 ∧
    ∀ m ∈ ((p.real Sh sg D).run (I.ans ω)).2, ∃ e ∈ I.log ω (p.real Sh sg D) D, Sh e m := by
  induction p generalizing D with
  | ret => exact ⟨rfl, rfl, nofun⟩
  | ask q k ih => exact ih _ _
  | sign m k ih =>
    simp only [sim, real]; split_ifs with h
    · obtain ⟨a, b, c⟩ := ih (some (sg m)) D
      simp only [OP.run_map, Ideal.log_map, OP.run, OP.calls, List.map_cons, a, b, true_and]
      exact List.forall_mem_cons.mpr ⟨h.imp fun e x => ⟨I.sub_log _ _ _ x.1, x.2⟩, c⟩
    · exact ih none D
/-- existential forgery: an output pair that verifies on a message never sent to the signing oracle -/
def EUF {M Cert : Type} (V : M × Cert → Prop) (sg : M → Cert) (F : OP M Cert (List (M × Cert))) : Prop :=
  ∃ g ∈ F.run sg, V g ∧ g.1 ∉ (F.calls sg).map (·.1)
namespace System
open SealedCell
variable {In Out M Cert Qy : Type} [Fintype Out] {σ : Sig In Out} (s : System σ (M × Cert)) (Sh : In × Out → M → Prop) (sg : M → Cert)
  (I : Ideal Qy (In × Out)) (A : CP Qy (In × Out) M Cert (List (Item s.t.N) × Led)) (D0 : Finset (In × Out))
noncomputable def game : OP Qy (In × Out) s.Run := (A.real Sh sg D0).bind fun r => .ret ⟨fun g => g.1 ∈ r.2, r.1.1, r.1.2⟩
/-- run all parties, read the log once, list all gates; sg occurs only as the oracle -/
noncomputable def forger (rank : Item s.t.N → ℕ) (ω : I.Ω) : OP M Cert (List (M × Cert)) :=
  (A.sim Sh I ω D0).bind fun r => .ret (r.1.1.flatMap fun it => s.t.walk (· ∈ r.2) (rank it) it)
theorem forges_euf {rank ω} (f : s.Forges I D0 (s.game Sh sg A D0) rank ω) : EUF s.t.V sg (s.forger Sh I A D0 rank ω) := by
  obtain ⟨a, b, -⟩ := A.sim_real Sh sg I ω D0
  simp only [Forges, Forged, game, OP.run_map, Ideal.log_map] at f
  obtain ⟨it, m, g, n, v, i⟩ := f
  simp only [EUF, forger, OP.run_map, OP.calls_map, a, b]
  exact ⟨g, List.mem_flatMap.mpr ⟨it, m, n⟩, v, i⟩
/-- in the game the first clause of Accepts (issued calls are logged) holds whenever Sh e g.1 implies Hold e g for all e and g -/
theorem game_iss (hS : ∀ e g, Sh e g.1 → s.Hold e g) (ω g) (i : ((s.game Sh sg A D0).run (I.ans ω)).Iss g) : ∃ e ∈ I.log ω (s.game Sh sg A D0) D0, s.Hold e g := by
  simp only [game, OP.run_map, Ideal.log_map] at i ⊢
  exact ((A.sim_real Sh sg I ω D0).2.2 _ i).imp fun e x => ⟨x.1, hS e g x.2⟩
theorem win_le {fw rank} {β : ℝ} (h : I.PrC D0 (fun ω => s.Win I fw D0 (s.game Sh sg A D0) ω ∧ ¬ s.Forges I D0 (s.game Sh sg A D0) rank ω) ≤ β) :
    I.PrC D0 (s.Win I fw D0 (s.game Sh sg A D0)) ≤ β + I.PrC D0 fun ω => EUF s.t.V sg (s.forger Sh I A D0 rank ω) :=
  le_trans (I.PrC_mono fun ω _ w => or_iff_not_imp_right.mpr fun n => ⟨w, fun f => n (s.forges_euf Sh sg I A D0 f)⟩) ((I.PrC_or D0 _ _).trans (add_le_add_left h _))
end System
end TowerProofs
