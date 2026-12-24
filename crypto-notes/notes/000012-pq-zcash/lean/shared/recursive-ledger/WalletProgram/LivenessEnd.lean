import WalletProgram.MinerCut
import WalletProgram.Founding
import WalletProgram.LivenessFounding
/-! The end result of liveness, with groups and founding included. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {pk h} (r : Set cf X pk h)
variable (cf X) in
/-- a host of an all-honest group holds only its members' own leaves and shares -/
def Parts (G : HushGames.Env (netW cf X)) (U : Univ (linkK cf X true).prog) : Prop := ∀ γ ∈ G.grps, γ.bad = 0 → ∀ g (b : ConsentProgram.Host (linkK cf X true) g), U.st ⟨g, b⟩ → g.grp = γ.gp → ∀ x ∈ b.s.parts, x.2 = if x.1.2 then shAt cf X G γ x.1.1 else lfAt cf X G γ x.1.1
theorem group_end (fin : cf.fin ≤ 127) {G ms w} (f : G.wf) (nf : Parts cf X G (.of G ms)) (u : run (P := (linkK cf X true).prog) G ms = some w) (c : Leads w (Words cf))
    (n : ¬(netW cf X).clash (Cs.join [r.liveC G (.of G ms), foundC cf X G]).list) : ∀ x ∈ w.hosts, liveR G w x ∧ (x.ln.edit = false → liveS G w x ∧
      ((∀ i j, ∀ γ ∈ G.grps, ∀ y, (Univ.of G ms).act i (.addr ((netW cf X).many ((linkK cf X true).ro γ.gp y)).au j) ∧ (∃ p d b, ConsentProgram.Gave (linkK cf X true) (.of G ms) G p d ∧ ((linkK cf X true).fn0 γ.gp b).fit y d = true) → j % 4 ≠ 3) → ∀ a ∈ x.armed, w.pay a.id = none → liveD G w x a)) := fun x m => by
  replace c := leads_word r f u c; have O := r.dok; have tg t := (r.quadSetup.tie.tg t).a; have gL := r.lawL true; have gF := gives_fars (st := true) r.toFit
  have gK := lawK_gives (st := true) O r.dq r.off r.pg.la r.ek tg r.at; have gQ := lawQ1_gives (st := true) O r.dq r.off r.at tg; have gG := lawGr_gives (st := true) O r.dq r.off r.at tg
  have g := good_of (by rw [O.z]; rfl) (Cs.Wf.join (forall_mem_cons.2 ⟨.join (by simp [gL.1, gF.1, gK.1, gQ.1]), forall_mem_singleton.2 ((lawFd_gives (st := true) O r.dq r.off).1 G (.of G ms))⟩)) n
  have s0 {x} (m) := Cs.Sub.of_join (l := _) (a := x) (b := Cs.join [r.liveC G (.of G ms), foundC cf X G]) .rfl m; have s {x} (m) := Cs.Sub.of_join (a := x) (s0 (.head _)) m
  have p := play_of (ms := ms) ms.reverse (by simp) (by simpa using u)
  let Λ : ConsentProgram.LawsQ (linkK cf X true) (.of G ms) G := ⟨_, r.mkL true f (s (.head _)) g, gK.2 G ms _ f (s (by simp)) g, gQ.2 G ms _ f (s (by simp)) g, fun _ j => j % 4 ≠ 3, gG.2 G ms _ f ((s (.tail _ (.tail _ (.head _)))).of_join (.head _)) g, f⟩
  have H := lawH_K (U := .of G ms) r.toFit r.time; let Y := lawE_K r.toFit fin (gF.2 G ms _ f (s (by simp)) g); have : Nonempty (env cf true).K := ⟨([] : Ks)⟩; have pc : 3 ≤ 10 := by decide
  have fd := ConsentProgram.Founds.fd Λ fun γ m b => ⟨lawFd O r.off r.dq g (s0 (.tail _ (.head _))) f m b, by unfold lawFd; dsimp only; split; exact nf γ m b⟩
  exact ⟨ConsentProgram.roster_of Λ pc fd p m, fun e => ⟨ConsentProgram.screenS Λ H Y rfl (uq_of u) pc fd p c m e, fun j _ => ConsentProgram.addrS Λ H Y rfl (uq_of u) pc fd j p c m e⟩⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.group_end
