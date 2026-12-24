import WalletProgram.StandardConfigEnds
import WalletProgram.KeyPhaseAnswers
import WalletProgram.SyncEngineLaws
import WalletProgram.StreamingHost
/-! The end of LIVE's screen part on the recursive design, streaming host, single accounts: a screen at a tip of most work. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {pk h} (r : Set cf X pk h)
def Set.liveC (G : HushGames.Env (netW cf X)) (Y : Lst (linkK cf X true).prog) : Cs := let k := callsK (specK r.off) r.F G Y
  .join [r.lossC true G Y, callsC cf X true G Y, .join [k, strF cf X true r.off G Y], .join [k, oneC cf X G]]
/-- no groups; each chain that was best when mined reads; a host whose advice was not edited: off a clash of the list, the screen clause and the debts of address acts hold -/
theorem screen_end (fin : cf.fin ≤ 127) {G ms w} (f : G.wf) (sg : G.grps = []) (u : run (P := (linkK cf X true).prog) G ms = some w) (c : Leads w (Reads cf X))
    (n : ¬(netW cf X).clash (r.liveC G (.of G ms)).list) : ∀ x ∈ w.hosts, x.ln.edit = false → liveS G w x ∧ ∀ a ∈ x.armed, w.pay a.id = none → liveD G w x a := fun x m e => by
  have O := r.dok; have tg t := (r.quadSetup.tie.tg t).a; have gL := r.lawL true; have gF := gives_fars (st := true) r.toFit
  have gK := lawK_gives (st := true) O r.dq r.off r.pg.la r.ek tg r.at; have gQ := lawQ1_gives (st := true) O r.dq r.off r.at tg
  have g := good_of (by rw [O.z]; rfl) (Cs.Wf.join (by simp [gL.1, gF.1, gK.1, gQ.1])) n
  have s {x} (m) := Cs.Sub.of_join (l := _) (a := x) (b := r.liveC G (.of G ms)) .rfl m
  have p := play_of (ms := ms) ms.reverse (by simp) (by simpa using u)
  let Λ : ConsentProgram.LawsQ (linkK cf X true) (.of G ms) G := ⟨_, r.mkL true f (s (.head _)) g, gK.2 G ms _ f (s (by simp)) g, gQ.2 G ms _ f (s (by simp)) g, fun _ _ => True, by simp [sg], f⟩
  have no : ∀ w, Play (.of G ms) G w → ∀ h ∈ w.hosts, ∀ j ∈ h.grp, ∀ γ ∈ h.g G, h.file = false → ConsentProgram.AllOn G h → ConsentProgram.NoLie w γ → (ConsentProgram.Fd.no (U := .of G ms) (G := G)).ok w j := fun _ _ _ _ _ _ γ t => nomatch sg ▸ ConsentProgram.g_mem t
  have H := lawH_K (U := .of G ms) r.toFit r.time; let Y := lawE_K r.toFit fin (gF.2 G ms _ f (s (by simp)) g); have : Nonempty (env cf true).K := ⟨([] : Ks)⟩; have pc : 3 ≤ 10 := by decide
  exact ⟨ConsentProgram.screenS Λ H Y rfl (uq_of u) pc no p c m e, fun _ => ConsentProgram.addrS Λ H Y rfl (uq_of u) pc no (fun _ _ _ _ _ _ => trivial) p c m e⟩
/-- on the standard configuration -/
theorem screen_B (h pin as) (p : Ports) {G ms w} (f : G.wf) (sg : G.grps = []) (u : run (P := (linkK (cfB h pin as) (xB h pin as) true).prog) G ms = some w) (c : Leads w (Reads (cfB h pin as) (xB h pin as)))
    (n : ¬(netW (cfB h pin as) (xB h pin as)).clash ((setB h pin as p).liveC G (.of G ms)).list) : ∀ x ∈ w.hosts, x.ln.edit = false → liveS G w x ∧ ∀ a ∈ x.armed, w.pay a.id = none → liveD G w x a := screen_end _ (by decide : 100 ≤ 127) f sg u c n
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.screen_end
#print axioms WalletNet.PlanLaws.screen_B
