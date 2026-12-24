import WalletProgram.ShowTold
import WalletProgram.OnceLaws
import WalletProgram.OnceWorldSide
/-! The once property: what the host's step leaves for the reading of its requests. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI Book Pre)
variable {N : Net} {E : Env} {L : Link N E} (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N) (A : Prop)
abbrev Link.nm (L : Link N E) (p : Fi E) : Nat × N.I := (L.unaid p.2.1, L.up (E.txid p.2.2))
/-- files in work belong to acts said in this life (the consent invariant) -/
def Armd (e : HE L.prog) (V : List E.I) : Prop := 1000 * e.last ≤ e.st.2.s.seen + E.gap → ∀ p, Act e.st.2.s.sig V p → ∃ a ∈ e.armed, a.1 = L.unaid p.2.1
/-- p was planned in this step; its requests l are still to be read -/
def Nw (w : World L.prog) (e : HE L.prog) {g} (h : Host L g) (l : List (GOut L)) (k : E.K × View (L.env g).sys × Nat × Nat) (p : Fi E) : Prop :=
  (∃ y ∈ l, ¬Dull y) ∧ (∀ y ∈ l, Dull y ∨ ∃ m j x, y = .ask m j (g.grp, .press p.1 x)) ∧
  ∃ i y ln lg v x a ins pl co r, w.acts[i]? = some (.pay y ln lg v) ∧ p.2.1 = L.aid i ∧ Is L k.1 i y ln lg v.isSome x ∧ (L.fn g).build a k.1 k.2.1.chain x ins pl co = some p.2.2 ∧
    e.armed.find? (·.1 == i) = some r ∧ (∀ c ∈ w.chains, HushGames.tipOf c = L.up k.2.1.tip → ∀ m ∈ mined c, w.asked i m = false) ∧
    ∀ q : E.Q, q.id ∈ h.s.sig.pl → q.id ≠ p → (q.aid = p.2.1 ∨ r.2.2.1 = true ∧ (k.2.1.due q = false ∨ A ∧ ∀ a ∈ e.armed, a.1 ≠ L.unaid q.aid) ∧
      (∀ f ∈ h.s.sig.pl, f ≠ p → f.2.1 = q.aid → k.2.1.mined.any (·.1 = E.txid f.2.2) = false) ∧ E.acct q.plan = E.src x) → ∃ j ∈ E.ins q.plan, j ∈ E.ins p.2.2
def Old (w : World L.prog) (e : HE L.prog) (p : Fi E) : Prop := w.asked (L.nm p).1 (L.nm p).2 = true ∧ (e.mix = false → L.nm p ∈ e.know)
def FO (f : L.File) : Prop := ∀ q ∈ f.2.2.2.1, FndA L S U f.2.1 q.plan
structure KO (w : World L.prog) (e : HE L.prog) (l : List (GOut L)) : Prop where
  sure : e.st.2.s.sure = 0 ∨ e.st.2.s.sureOf = []
  fa : (∀ f ∈ e.st.2.fs, FO S U f) ∧ ∀ k ∈ e.st.2.s.sig.kv, ∀ p ∈ e.st.2.s.sig.pl, FndA L S U k.1 p.2.2
  fs : e.st.2.s.sig.kv = none → ∀ f ∈ e.st.2.fs, ∀ q ∈ f.2.2.2.1, Old w e q.id
  pl : ∀ k ∈ e.st.2.s.sig.kv, ∀ p ∈ e.st.2.s.sig.pl, Old w e p ∨ Nw A w e e.st.2 l k p
def Acs (w : World L.prog) (k : E.K) : Prop := ∃ u, Le u w ∧ WInv U G u ∧ ∃ e : HE L.prog, S.ks k = (e.accs G u).map (·.1) ∧ e.accs G u ⊆ HushGames.accs G u
/-- a request for a payment is a host's, for a file of its act; the first one comes with the plan -/
def Hq (w : World L.prog) (pr : Nat × N.I → Prop) (r : Nat × L.prog.Req × Option Nat × List (Nat × N.I) × Chain N) : Prop := r.2.2.2.2 ∈ w.chains ∧ ∃ g k a rd d, ∃ p : Fi E,
  r.2.1 = (Cfg.grp g, .press p.1 (E.req a k p.2.2 rd d)) ∧ r.1 = L.unaid p.2.1 ∧ (U.host g k ∧ U.plan k p.2.2 ∧ FndA L S U k p.2.2 ∧ Blt S U w k p ∧ Acs S U G w k) ∧ (L.fn g).cdAcct d = E.acct p.2.2 ∧ (∀ u ∈ r.2.2.1, CardOk L U G g k u d) ∧
  (¬pr (L.nm p) → (∃ a ch x ins pl co, (L.fn g).build a k ch x ins pl co = some p.2.2 ∧ ch.length = r.2.2.2.2.length) ∧ HushGames.Fst U pr r.1 (L.nm p).2 r.2.2.2.1 r.2.2.2.2)
structure GO (w : World L.prog) : Prop where (al : A → .once ∉ w.alarm) (rn : HushGames.RN w) (sb : HushGames.SB U G w) (ur : HushGames.UR (Hq S U G) w)
end LedgerRules.ConsentProgram
