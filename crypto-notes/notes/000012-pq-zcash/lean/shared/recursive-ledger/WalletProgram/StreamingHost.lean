import WalletProgram.AddressLiveness
import WalletProgram.StreamingSync
/-! The streaming host: screen, roster, addresses. f: founding is fair (Fd), or not owed (NoFound). -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames hiding Env Host In Out step Kf
variable {N : Net} {E : ConsentProgram.Env} {L : Link N E} {U : Univ L.prog} {G : HushGames.Env N} {w : World L.prog} {h : WH L} (Λ : LawsQ L U G) {S} (H : LawSy L S U) (X : LawEg L U) (st : E.stream = true) (q : U.Uq) (pc : 3 ≤ N.pace)
/-- each group has a member of the coalition: no founding is owed -/
def NoFound (G : HushGames.Env N) : Prop := ∀ γ ∈ G.grps, 0 < γ.bad
theorem NoFound.cut (nf : NoFound G) {γ} (e : h.g G = some γ) : ¬AllOn G h := fun ⟨_, x, y⟩ => by
  cases e.symm.trans x; obtain ⟨m, u⟩ := mem_iff_getElem?.1 (count_pos_iff.1 (nf γ (g_mem e))); simpa [HushGames.Host.who, e, u] using (y m (List.getElem?_eq_some_iff.1 u).1).2
theorem NoFound.fd (nf : NoFound G) : ∀ w, Play U G w → ∀ h ∈ w.hosts, ∀ j ∈ h.grp, ∀ γ ∈ h.g G, h.file = false → AllOn G h → NoLie w γ → (Fd.no : Fd U G).ok w j := fun _ _ _ _ _ _ _ e _ a _ => nf.cut e a
variable {Φ : Fd U G} (f : ∀ w, Play U G w → ∀ h ∈ w.hosts, ∀ j ∈ h.grp, ∀ γ ∈ h.g G, h.file = false → AllOn G h → NoLie w γ → Φ.ok w j) [Nonempty E.K]
include Λ pc f
theorem keyedS (p : Play U G w) : KeyedL G w (syncS H X st).key := by
  rw [show (syncS H X st).key = key from funext fun s => Option.map_map ..]; exact keyed_of Λ pc f p
include H X st q
theorem screenS (p : Play U G w) (ld : Leads w X.Fine) (m : h ∈ w.hosts) (e : h.ln.edit = false) : liveS G w h := have : Nonempty (syncS H X st).K := ‹_›; live_screen Λ.wf q (fun _ => keyedS Λ H X st pc f) p ld m e
theorem addrS (jk : ∀ i j, ∀ γ ∈ G.grps, ∀ r, U.act i (.addr (N.avk (N.many (L.ro γ.gp r))) j) ∧ (∃ p d b, Gave L U G p d ∧ (L.fn0 γ.gp b).fit r d = true) → Λ.J γ j) (p : Play U G w) (ld : Leads w X.Fine) (m : h ∈ w.hosts) (e : h.ln.edit = false) {a} (u : a ∈ h.armed) (x : w.pay a.id = none) : liveD G w h a := by
  have : Nonempty (syncS H X st).K := ‹_›
  refine addr_of Λ (by omega) (fun _ p => p.cx Λ.wf q (syncS H X st)) jk (fun w p ld h m e s s1 s2 s3 => ?_) H.par.1 p ld m e u x
  obtain ⟨κ, k⟩ := (keyedS Λ H X st pc f p).fn ld; obtain ⟨j, m⟩ := mem_iff_getElem?.1 m; obtain ⟨n, t, -⟩ := ((p.ih Λ.wf q (fun w p => (keyedS Λ H X st pc f p).1) k).hosts j h m).2.2 e; have cx := p.cx Λ.wf q (syncS H X st)
  obtain ⟨-, -, c, c1, c2, d, d1, d2, d3⟩ := t.sh s s1; cases cx.uq _ _ (cx.ch c c1) (cx.ch _ cx.best) (c2.trans s3)
  obtain ⟨rfl, y⟩ := d3.resolve_left (Nat.not_lt.2 (cx.long d d1)); exact ⟨(y s2).1, fun co a => Option.isSome_iff_exists.2 (on_iff.1 (by rw [Nat.mul_div_cancel_left _ (by decide)]; exact (y s2).2))⟩
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.screenS
#print axioms LedgerRules.ConsentProgram.addrS
