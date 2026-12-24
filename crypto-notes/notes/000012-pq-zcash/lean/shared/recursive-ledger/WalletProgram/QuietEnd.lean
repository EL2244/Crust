import WalletProgram.StandardConfigEnds
import WalletProgram.QuietLocalClauses
import WalletProgram.BuiltValidity
import WalletProgram.PlanPickLaws
import WalletProgram.TxidNamesAct
import WalletProgram.SaltLaw
import WalletProgram.ReferenceEngine
/-! The game QUIET on the recursive design. -/
variable [WalletNet.Prims]
namespace LedgerRules.HushGames
open List
theorem run_len {N : Net} {P : Prog N} {E : Env N} : ∀ (a : List (Move P)) {v}, run E a.reverse = some v → ∀ c ∈ v.chains, c.length ≤ a.length
  | [], _, h => by cases h; simp
  | m :: a, v, h => fun c u => by
    rw [reverse_cons] at h; obtain ⟨w, x, y⟩ := run_snoc h; have i := run_len a x
    rcases ch_step y with ⟨e, -⟩ | ⟨_, _, _, d, -, f, -, e⟩ <;> rw [e] at u; exact Nat.le_succ_of_le (i c u)
    exact (mem_append.1 u).elim (Nat.le_succ_of_le <| i c ·) fun u => mem_singleton.1 u ▸ Nat.succ_le_succ (i d (mem_of_find?_eq_some f))
theorem ch_len {N : Net} {P : Prog N} {E : Env N} {ms : List (Move P)} : ∀ c, (Univ.of E ms).ch c → c.length ≤ ms.length + 1
  | [], _ => Nat.zero_le _
  | _ :: c, ⟨⟨_, _, ⟨_, _, ⟨l, a, r⟩, _, f⟩, _⟩, _⟩ => Nat.succ_le_succ (Nat.le_trans (run_len l.reverse (by simpa using r) c (mem_of_find?_eq_some f)) (by simpa using a.length_le))
end LedgerRules.HushGames
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {pk h} (r : Set cf X pk h) (st : Bool)
def Set.quietC (G : HushGames.Env (netW cf X)) (Y : Lst (linkK cf X st).prog) : Cs := .join [r.allC st G Y, r.1.1.validC st G Y, callsS cf X st G Y]
/-- a named event, no listed call: files of two acts hold bundles with one txid -/
def Twice (U : Univ (linkK cf X st).prog) : Prop := ∃ k k' p p', U.plan k p ∧ U.plan k' p' ∧ Pl.txid cf p = Pl.txid cf p' ∧ Pl.plan p ≠ none ∧ (Pl.act p).aid ≠ (Pl.act p').aid
/-- two forms of the run use one proof coin for two statements, which takes a fault of the codec or of the hash -/
def Salt (G : HushGames.Env (netW cf X)) (U : Univ (linkK cf X st).prog) : Prop := ¬ConsentProgram.LawSalt (readK cf X st) U G ∧ ¬SaltPre U
/-- QUIET on a play, off a clash: the pair clauses each alone; the rings, counted -/
def Calm (G : HushGames.Env (netW cf X)) (U : Univ (linkK cf X st).prog) (w : World (linkK cf X st).prog) : Prop := Twins w ∧ PicksT w ∧ (¬Twice st U → Shape w) ∧ (Tmp cf X st G U → ¬ConsentProgram.LaneJob U → w.alarm.count .quiet ≤ nPick w w + nForm w) ∧
  (Tmp cf X st G U → ¬Twice st U → ¬Salt st G U → ¬ConsentProgram.LaneJob U → w.alarm.count .quiet ≤ nPick w w + nCoin w)
include r
theorem quiet_K (m : ∀ c, (cf.d.sel c).P.C ≤ (h c).2.1) {G ms w} (f : G.wf) (l : ms.length < 2 ^ 32) (room : ms.length + 2 < 2 ^ cf.d.P.dH) (u : run (P := (linkK cf X st).prog) G ms = some w)
    (n : ¬(netW cf X).clash (r.quietC st G (.of G ms)).list) : Calm st G (.of G ms) w := by
  have O := r.dok; have i := of_in G ms; have bo := r.both st f l u; have a : Play (.of G ms) G w := play_of ms.reverse (by simp) (by simpa using u)
  have gV := lawV_built r.1.1 st r.br2 (fun n => by rw [r.par]; exact r.at n) r.eo m; have gS := gives_salt (cf := cf) (X := X) (st := st)
  have g := good_of (by rw [O.z]; rfl) (Cs.Wf.join (by simp [bo.1, gV.1, gS.1])) n
  have s {x} (m) := Cs.Sub.of_join (l := _) (a := x) (b := r.quietC st G (.of G ms)) .rfl m
  have sa := s (.head _); have t {x} (m) := Cs.Sub.of_join (a := x) sa m; obtain ⟨A⟩ := bo.2 _ sa g; have sk := (t (.head _)).of_join (.tail _ (.head _))
  have sn := (t (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).of_join (.tail _ (.tail _ (.head _))); have s1 := t (.tail _ (.tail _ (.head _))); have s2 := t (.tail _ (.tail _ (.tail _ (.head _))))
  have own {f} : ConsentProgram.Lft (readK cf X st) (.of G ms) G (ConsentProgram.Cw _) f → SaltOwn (.of G ms) f := fun ⟨x, g, k, _, wi, _, _, _, _, y, _, _, _, _, e, _, _, _, q, a, z, b, _, co, c, d⟩ => ⟨x, g, k, wi, q, a, z, b, co, y, e, c, d⟩
  have y (tw : ¬Twice st (.of G ms)) := lawY r.fitH r.fitP i s1 s2 g fun x y e p b b' => Classical.byContradiction fun z => tw ⟨_, _, _, _, x, y, e, p, by rwa [built_act b, built_act b']⟩
  have pk := lawPk r.fitH r.fitP i s1 s2 g O sk
  have en : ConsentProgram.LawE (.of G ms) G := by
    cases st; exact ConsentProgram.LawE.full fun _ _ => rfl
    obtain ⟨Y⟩ := (gives_en r.toFit).2 G ms _ f (t (by simp)) g (uq_of u); exact Y.law rfl A.Λ (ConsentProgram.keysP A.Λ) f
  exact ⟨(ConsentProgram.twins_game A.Λ A.s (lawB cf X st) f a).1, ConsentProgram.picks_game A.Λ A.s A.o A.n pk en f a, fun tw => (ConsentProgram.play_fin a).elim (· ▸ fun _ => nofun) (ConsentProgram.shape_game A.Λ A.s A.o A.n (y tw) (lawB cf X st) (lawZ r.toFit) f),
    fun tm nj => ConsentProgram.quiet_dead A.Λ A.s A.o A.n (lawQ r.fitH r.fitP i s1 s2 g O r.off sk sn) (gV.2 G ms _ f (s (by simp)) g (fun c x => by have := ch_len c x; omega) tm) (ConsentProgram.LawG.quo A.g) (lawB cf X st) pk en nj f a, fun tm tw sl nj =>
    ConsentProgram.quiet_count A.Λ A.s A.o A.n (lawQ r.fitH r.fitP i s1 s2 g O r.off sk sn) (gV.2 G ms _ f (s (by simp)) g (fun c x => by have := ch_len c x; omega) tm) (ConsentProgram.LawG.quo A.g) (lawB cf X st) (y tw) (lawZ r.toFit)
      (fun x y => Classical.byContradiction fun z => sl ⟨fun k => z (k x y), fun p => z (gS.2 G ms _ f (s (by simp)) g p _ _ (own x) (own y))⟩) pk en nj f a⟩
omit r
/-- on the standard configuration -/
theorem quiet_B {R} (pin as) (p : Ports) (st) {G ms w} (f : G.wf) (l : ms.length + 2 < 2 ^ 32) (u : run (P := (linkK (cfB (13, 8, R) pin as) (xB (13, 8, R) pin as) st).prog) G ms = some w)
    (n : ¬(netW (cfB (13, 8, R) pin as) (xB (13, 8, R) pin as)).clash ((setB _ pin as p).quietC st G (.of G ms)).list) : Calm st G (.of G ms) w :=
  quiet_K (setB (13, 8, R) pin as p) st (fun _ => (by decide : 4 ≤ 8)) f (by omega) l u n
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.quiet_K
#print axioms WalletNet.PlanLaws.quiet_B
