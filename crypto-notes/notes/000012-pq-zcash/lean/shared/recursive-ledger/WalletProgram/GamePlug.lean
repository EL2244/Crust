import WalletProgram.GameFrame
import WalletProgram.StepFacts
/-! Plug: what a game adds to the host's invariant. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI LawL sigOk weight Book Eqv Prim Pre Play emit)
variable {N : Net} {E : Env} {L : Link N E} (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N)
/-- a host at rest -/
structure J (w : World L.prog) (e : HE L.prog) (V : List E.I) : Prop where (own : Own G w e e.st.1) (u : U.st e.st) (m : M S U G w e e.st.2 V)
/-- a host whose outputs are being read; z: the world at the end of the move -/
structure Hot (z w : World L.prog) (i : Nat) (h : HushGames.Host L.prog) (V : List E.I) : Prop where
  (fin : HushGames.Fin U G z) (wi : WInv U G w) (ci : CI w) (at' : w.hosts[i]? = some h) (j : J S U G w h.e V) (le : Le w z) (snap : ∃ s ∈ z.snaps, s.own = h.own ∧ s.grp = h.grp ∧ s.born = h.born)
  got : ∀ k ∈ h.st.2.s.sig.kv, k.2.2.1 ≠ 0 → Gots w h.gots h.st.2.s.sig k.2.2.2 ∧ ∃ y ∈ h.got, (L.up k.2.1.tip, y) ∈ h.gots
structure Plug where
  (Gl : World L.prog → Prop) (F : World L.prog → L.File → Prop) (R : World L.prog → HE L.prog → List E.I → Prop)
  K : World L.prog → HE L.prog → List E.I → List (GOut L) → Prop      -- outputs still to be read
  nil : Gl {}
  (fle : ∀ {w v f}, Le w v → F w f → F v f) (rle : ∀ {w v e V}, Le w v → WInv U G w → WInv U G v → R w e V → R v e V)
  eqv : ∀ {w v}, Eqv w v → (Gl w → Gl v) ∧ ∀ {e V l}, K w e V l → K v e V l
  soft : ∀ {w v}, HushGames.Soft U G w v → WInv U G w → WInv U G v → Gl w → Gl v
  answer : ∀ {w k co no z}, U.word co → WInv U G w → Le (HushGames.answer G w k co no) z → HushGames.Fin U G z → Gl w → Gl (HushGames.answer G w k co no)
  mine : ∀ {w c b z}, Prim U G w (HushGames.mine G w c b) → (∃ t s, U.blk c b t ∧ N.ok c b t = some s ∧ sigOk G w s = true) → c ∈ w.chains → U.ch (b :: c) → (∀ e ∈ w.chains, e.drop N.fin <:+ c) → WInv U G w → CI w → Le (HushGames.mine G w c b) z → HushGames.Fin U G z → Gl w → Gl (HushGames.mine G w c b)
  disk : ∀ {w e V}, J S U G w e V → R w e V → ∀ f ∈ (L.prog.disk e.st).1, F w f
  /-- a new life: the notes of the line come from a snapshot with the same disk, or are empty -/
  boot : ∀ {w e}, WInv U G w → J S U G w e [] → Gl w → e.st.2.s.core = none → e.st.2.s.misc.1 = 0 → e.st.2.s.cards = [] → e.armed = [] → e.shown = none → (∀ f ∈ e.st.2.fs, F w f) → (∀ y ∈ e.st.2.out, Fact U G w e none e.st.2 y) →
    (e.know = [] ∧ e.stop = [] ∧ e.sig = [] ∧ (e.mix = false → e.st.2.fs = []) ∨ ∃ s V, J S U G w s V ∧ R w s V ∧ e.st.2.fs = (L.prog.disk s.st).1 ∧ (e.own, e.grp, e.born, e.know, e.stop, e.sig, e.nay, e.mix) = (s.own, s.grp, s.born, s.know, s.stop, s.sig, s.nay, s.mix)) →
    ∀ a b, K w { e with got := a, gots := b } [] e.st.2.out
  /-- by pstep -/
  step : ∀ {w h b x co V z}, Le w z → HushGames.Fin U G z → (∃ s ∈ z.snaps, s.own = h.own ∧ s.grp = h.grp ∧ s.born = h.born) → Gl w → J S U G w h.e V → R w h.e V → Pre G w h x → Book G w h x b → let h0 := { h.st.2 with out := [] }
    Cx U G w b.e h0 x co → M S U G w b.e h0 V → let t := h0.step (1000 * w.now) co x
    ∃ V, M S U G w b.e t V ∧ (∀ y ∈ t.out, Fact U G w b.e (some x) t y) ∧ ∀ a c, K w { b.e with st := ⟨_, t⟩, got := a, gots := c } V t.out
  emit : ∀ {z w i co h V x y l}, Hot S U G z w i h V → Le (emit G i co w y) z → Fact U G w h.e x h.st.2 y → (∀ j a ag hd, x = some (.act j a ag hd) → w.acts[j]? = some a) → Gl w → K w h.e V (y :: l) →
    Gl (emit G i co w y) ∧ ∀ t ∈ (emit G i co w y).hosts[i]?, K (emit G i co w y) t.e V l
  done : ∀ {w e V}, K w e V [] → R w e V
end LedgerRules.ConsentProgram
