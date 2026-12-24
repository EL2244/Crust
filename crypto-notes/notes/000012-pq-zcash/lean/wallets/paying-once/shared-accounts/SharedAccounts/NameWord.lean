import SharedAccounts.ReadyRule
import SharedAccounts.GateKernelRun
/-! ONE WORD A NAME: hold nm is the avk compared for the name nm, kept by each member till Ready; Join AND Found draw avk and need it. This gives ready_show's premise 'same'. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (E : Firm W) (d : Nat) (hold : W → W) (sd : W)
def wordOk (act : GateAct E) : GateAsk E → Bool
  | .join .. => act.who.all fun w => act.words.head? == some (hold w.2)
  | .found q .. => act.who.all fun w => (opn o d E.m (findKey o sd) q.hd).all (·.avk o d == hold w.2)
  | _ => true
def wordRelease (act : GateAct E) (br : U) (a : GateAsk E) : Option (Rep E) := if E.off 126 || wordOk o E d hold sd act a then gateRelease o E sd act br a else none
end LedgerRules.ChainCircuits
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (Call W)} {r d : Nat} {m : Mask W} {KL : W → W × W} {E E' : Firm W} {tm tm' : Branch W → Nat} {hold : W → W}
  {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)} {iss : W → List (Card W)} {bad : W → Prop}
theorem word_join (ok : P.Ok) (on : E.off 126 = false) (rw' : Rows F r d KL E tm) {sd act br J tx x nm} (h : wordRelease o E d hold sd act br (.join J tx) = some (.card x)) (w : act.who = some (false, nm)) :
    gateRelease o E sd act br (.join J tx) = some (.card x) ∧ x.1.avk o d sd = hold nm := by
  simp only [wordRelease, on, Bool.false_or, Option.ite_none_right_eq_some, wordOk, w, Option.all_some, beq_iff_eq] at h
  obtain ⟨_, ⟨⟩, _, _, _, _, e⟩ := gate_join rw' ok h.2
  exact ⟨h.2, by simpa [e] using h.1⟩
theorem word_found (on : E.off 126 = false) {sd act br q b nk ys y nm u} (h : wordRelease o E d hold sd act br (.found q b nk ys) = some y) (w : act.who = some (false, nm))
    (e : opn o d E.m (findKey o sd) q.hd = some u) : u.avk o d = hold nm := by
  simp only [wordRelease, on, Bool.false_or, Option.ite_none_right_eq_some, wordOk, w, e, Option.all_some, beq_iff_eq] at h; exact h.1
/-- any reply under the name nm, on a card whose tag left at a Join, stands on the word held, however often Join was asked -/
theorem word_named (c : Cx o P D) (on : E.off 126 = false ∧ E.off 135 = false) (rw' : Rows F r d KL E tm) {sd act0 br0 J tx0 x act br a y k tx nm} (j : wordRelease o E d hold sd act0 br0 (.join J tx0) = some (.card x))
    (h : gateRelease o E sd act br a = some y) (e : gate_reads o d KL sd a = some (k, tx)) (t : k.tag o d sd = x.2) (c1 : cardC o d sd k ⊆ D ∧ Small k) (c2 : cardC o d sd x.1 ⊆ D ∧ Small x.1)
    (i : NmInj o E.X tx tx0) (w : act.who = some (false, nm)) : k.avk o d sd = hold nm := by
  have j7 : gateRelease o E sd act0 br0 (.join J tx0) = some (.card x) := (Option.ite_none_right_eq_some.1 j).2
  obtain ⟨a1, _, a3⟩ := name_same c on.2 rw' j7 h e t c1 c2 i
  exact a3.trans (word_join c.ok on.1 rw' j (a1 ▸ w)).2
/-- READY BY NAME: 'same' is no premise -/
theorem ready_word {Lg Lf} (w : World F D r d m KL lv vs Z M iss bad Lg Lf) (on : E.off 126 = false ∧ E'.off 126 = false) (rw' : Rows F r d KL E tm ∧ Rows F r d KL E' tm') {sd act br J tx x sd' act' br' J' tx' x' nm a pk vf mk0 e q n}
    (j : wordRelease o E d hold sd act br (.join J tx) = some (.card x)) (u : act.who = some (false, nm)) (j' : wordRelease o E' d hold sd' act' br' (.join J' tx') = some (.card x')) (u' : act'.who = some (false, nm))
    (h : shwPlain o P d sd x.1 x.2 a = some pk) (k : cardC o d sd x.1 ⊆ D ∧ Small x.1) (n0 : ¬ TagForged o d iss sd x.1) (mi : x'.1 ∈ iss sd')
    (s : sawF o P Hs x'.1 vf mk0 e q (AppendTrees.root2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI (lv.take n)) = true) (sc : shwC F d sd' x'.1 vf mk0 e q ⊆ D) : Rdy F D r d m KL Z iss bad Lf sd x.1 pk n :=
  ready_show w h k n0 mi ((word_join w.c.ok on.2 rw'.2 j' u').2.trans (word_join w.c.ok on.1 rw'.1 j u).2.symm) s sc
end LedgerRules.Safe
namespace LedgerRules.Safe.GateInstances
open LedgerRules.ChainCircuits LedgerRules.Safe.Demo LedgerRules.Safe.SetupScenes List
set_option maxRecDepth 100000
variable (g : G)
def G.hold (_ : Nat) := g.s.x.avk o 2 11
/-- asked again: same label, t, n, text; thieves 14, 15 at places 1, 2; the act repeats what the screen draws -/
def G.thief : Jn Nat := { g.J with lv := (g.J.lv.set 1 (leafOf o KL 14 lab)).set 2 (leafOf o KL 15 lab) }
def G.joinWord (off : Nat) (J : Jn Nat) := wordRelease o (E 11 off) 2 g.hold 11 { kind := 9, who := some (false, 70), words := ((J.withText o 11 XT tx0).card o P0 KL 2 11).avk o 2 11 :: 2 :: 3 :: XT.terms tx0 } 1 (.join J tx0)
def G.foundWord (off w : Nat) := wordRelease o (E 11 off) 2 (fun _ => w) 11 { kind := 7, who := some (false, 70), cap := 10, till := 9 } 1 (.found g.f.q g.f.b g.f.nk ([], []))
/-- INSTANCE and DELETION of the one-word rule: the true Join passes, twice alike; the thief's is refused; without the rule it is tagged and Show by the name takes it. Found: passes on the word, refused on another. -/
theorem del_word : g0.any (fun g => (g.joinWord 0 g.J).any (·.tags == [(g.s.x, g.s.en)]) && (g.joinWord 0 g.thief).isNone &&
    (g.joinWord 126 g.thief).any (·.tags.any fun x => x.1.avk o 2 11 != g.hold 70 && x.1.t == 2 && x.1.root == root o DomainTagNumber.kn 2 [leafOf o KL 11 lab, leafOf o KL 14 lab, leafOf o KL 15 lab] && (shwPlain o P0 2 11 x.1 x.2 3).isSome &&
      (gateRelease o (E 11) 11 { kind := 0, who := some (false, 70), base := some () } 1 (.base (x.1, x.2, g.q, some false) (tx 70))).isSome) &&
    (g.foundWord 0 (g.hold 70)).isSome && (g.foundWord 0 1).isNone && (g.foundWord 126 1).isSome) = true := by decide +kernel
end LedgerRules.Safe.GateInstances
#print axioms LedgerRules.Safe.ready_word
#print axioms LedgerRules.Safe.word_named
#print axioms LedgerRules.Safe.word_found
#print axioms LedgerRules.Safe.GateInstances.del_word
