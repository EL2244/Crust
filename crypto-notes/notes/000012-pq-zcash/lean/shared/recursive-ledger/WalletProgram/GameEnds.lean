import WalletProgram.LossOnNode
import WalletProgram.BuiltPlanLaw
import WalletProgram.HostKeys
import WalletProgram.NameLaw
import WalletProgram.TxidLaw
import WalletProgram.ShowTold
import WalletProgram.KeysGame
import WalletProgram.TestedAnswers
import WalletProgram.HushGame
import WalletProgram.ConsentGame
import WalletProgram.PlanOnceLaw
import WalletProgram.TextsSent
import PaymentPages.SentCardTie
import WalletProgram.OnceProperty
/-! The laws of the games, from one closed list; the ends. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe List
variable (cf : Conf) (X : Xt)
/-- more tests; ek: the KEM's keys have their length (opaque) -/
structure Set (pk h) : Prop extends Ready cf X pk h where
  (eo : cf.d.eo = false) (br2 : cf.d.nb (cf.d.sel false).P.branch = false)
  (time : ∀ c h, X.legal c h = true → h.time ≠ 0) (ek : ∀ V ∈ DefaultFormat.all cf.tb.tab, EkLen (setup cf X) V)
variable {cf X} {pk h} (r : Set cf X pk h) (st : Bool)
theorem row_two (n) : OnceLinks.row (setup cf X) n = (cf.d.hi n).toNat ∧ (cf.d.hi n).toNat ≤ cf.d.up.toList.length := by
  unfold OnceLinks.row Dial.hi; dsimp only; cases cf.d.up; exact ⟨rfl, Nat.le_refl _⟩; simp only [Option.toList_some, map_cons, map_nil, countP_cons, countP_nil, Option.any_some]; rename_i u; cases decide (u.1 ≤ n) <;> simp
include r
theorem Set.mem (n) : br (setup cf X) n ∈ cf.tb.rows := by have := row_two (cf := cf) (X := X) n; have := r.len; rw [br, getD_eq_getElem?_getD, getElem?_eq_getElem (show _ < cf.tb.rows.length by omega)]; exact getElem_mem _
theorem Set.nb (n) : cf.d.nb (cf.d.sel (cf.d.hi n)).P.branch = cf.d.hi n := by
  cases e : cf.d.hi n; exact r.br2; obtain ⟨u, a, -⟩ := (Option.any_eq_true ..).1 e; simp [Dial.nb, a]
theorem Set.at (l) : cf.tb.at? (cf.d.sel (cf.d.hi l)).P.branch = some (br (setup cf X) l) := by
  rw [Table.at?, r.tab]; cases e : cf.tb.rows.find? _ with
  | none => exact absurd (by rw [r.par]; exact beq_self_eq_true _) (find?_eq_none.1 e _ (r.mem l))
  | some z => obtain ⟨t, -, rfl⟩ := r.rows z (mem_of_find?_eq_some e); have := find?_some e; rw [r.par] at this; have := congrArg cf.d.nb (eq_of_beq this); rw [r.nb, r.nb] at this
              simp only [br, (row_two _).1, this]; rfl
theorem Set.par' (b) : ∃ B ∈ cf.tb.rows, parOf cf b = B.par := by
  unfold parOf; cases e : cf.d.nb b; exact ⟨_, mem_of_head? r.hd, r.b0.symm⟩; obtain ⟨u, a, -⟩ := (Option.any_eq_true ..).1 e
  exact ⟨_, r.mem u.1, by rw [r.par, show cf.d.hi u.1 = true by simp [Dial.hi, a]]⟩
theorem Set.fitH : FitH cf X r.F (spK cf) := ⟨r.toFit, r.quadSetup.tie, r.lane, r.br2⟩
/-- The list -/
def Set.allC (G : HushGames.Env (netW cf X)) (Y : Lst (linkK cf X st).prog) : Cs := let p := planC cf X st r.F (spK cf) Y; let k := callsK (specK r.off) r.F G Y
  .join [r.lossC st G Y, callsC cf X st G Y, heldC cf X st r.F (spK cf) Y, p, .join [k, strF cf X st r.off G Y], .join [p, k, nameC cf X st Y], planF cf X st r.F Y, .join [heldC cf X st r.F (spK cf) Y, p],
    .join [toldC cf X st r.F (spK cf) Y, .join [nodeC r.F (spK cf) Y, sentF (mix _ r.F (spK cf)) (specK r.off).occ (specK r.off).ask G Y, k]]]
abbrev Set.calls (G ms) := (r.allC st G (.of G ms)).list
structure All (G) (U : Univ (linkK cf X st).prog) where
  (Λ : ConsentProgram.Laws (linkK cf X st) (readK cf X st) U G) (s : ConsentProgram.LawS (readK cf X st) U G) (g : ConsentProgram.LawG (linkK cf X st) (readK cf X st) Λ.A) (n : LawN U G) (o : ConsentProgram.LawO (linkK cf X st) (readK cf X st) U G Λ.A)
  (t : ConsentProgram.LawT (readK cf X st) U G)
/-- on any longer list too -/
theorem Set.both {G ms w} (f : G.wf) (l : ms.length < 2 ^ 32) (u : run G ms = some w) : (r.allC st G (.of G ms)).Wf (setup cf X) ∧
    ∀ a, (r.allC st G (.of G ms)).Sub a → OnceLinks.Good (setup cf X) a → Nonempty (All st G (.of G ms)) := by
  have O := r.dok; have tg t := (r.quadSetup.tie.tg t).a; have i := of_in G ms
  have gL := r.lawL st; have gR := gives_read (st := st) r.toFit; have gH := held_gives (st := st) r.fitH; have gP := lawP_built (st := st) r.1.1 (dqs O r.dq none) (by rw [r.cap]; decide) r.key
  have gK := lawK_gives (st := st) O r.dq r.off r.pg.la r.ek tg r.at; have gN := lawN_gives (st := st) r.fitP O r.off; have gT := txid_gives (st := st) r.fitH r.fitP
  have gS := told_gives (st := st) r.fitH r.pg (sent_spec (specK r.off) r.quadSetup.tie r.pg O fun _ _ _ _ _ _ _ d e => (drew_pay d e r.off).elim fun _ x => x.2)
  refine ⟨Cs.Wf.join (by simp [gL.1, gR.1, gH.1 G, gP.1 G, gK.1, gN.1, planF_wf tg, gT.1 G, gS.1]), fun a t g => ?_⟩
  have s {x} (m) := Cs.Sub.of_join (l := _) (a := x) t m
  have R := gR.2 G ms _ f (s (by simp)) g; have H := gH.2 G ms _ f (s (by simp)) g; have sl := s (.head _); have sk := sl.of_join (.tail _ (.head _))
  exact ⟨⟨⟨fun _ => rfl, fun _ => rfl, rfl, fun a => law_aid (Nat.lt_trans (act_lt a) l), rfl, law_gap, rfl, law_work, fun a _ => law_hd r.toFit a, fun _ => R.read, R.kid, H.thin, H.held, H.sent, gT.2 G ms _ f (s (by simp)) g⟩,
      gP.2 G ms _ f (s (by simp)) g, gK.2 G ms _ f (s (by simp)) g, r.mkL st f sl g, ⟨lawX_blk, lawX_time r.time, fun _ _ a => by rwa [weight_len, weight_len], fun _ => rfl⟩, uq_of u⟩,
    ⟨by show cf.tb.cap ≠ 0; rw [r.cap]; decide, fun _ _ a b e => congrArg _ (law_ksi O r.dq r.off i g sk a b e)⟩,
    fun _ a b => (law_G O r.dq r.off i g sk r.eo r.par' (s (by simp)) a b).imp fun _ x => ⟨x.1, fun _ => x.2⟩, gN.2 G ms _ f (s (by simp)) g,
    lawO r.fitH r.fitP i (s (by simp)) (s (by simp)) g (dqs O r.dq none) r.key (fun j a => (congrArg _ (O.num j (by rw [r.cap] at a; omega))).trans (W4.toNat_ofNat (by rw [r.cap] at a; omega))) (sl.of_join (.head _))
      (fun a => ⟨hon_mem i a, (hon_ok O i g sk a).2⟩) _ ⟨rfl, rfl, rfl, rfl⟩, gS.2 G ms _ f (s (by simp)) g⟩
theorem Set.all {G ms w} (f : G.wf) (l : ms.length < 2 ^ 32) (u : run G ms = some w) (n : ¬(netW cf X).clash (r.calls st G ms)) : Nonempty (All st G (.of G ms)) :=
  have b := r.both st f l u; b.2 _ .rfl (good_of (by rw [r.dok.z]; rfl) b.1 n)
theorem Set.meets {g} (a : ∀ (G : HushGames.Env (netW cf X)) U w, All st G U → G.wf → Play U G w → g ∉ w.alarm) : Meets (linkK cf X st).prog (r.calls st) g :=
  meets_of (Law := fun G U => Nonempty (All st G U)) (fun G U w f ⟨A⟩ => a G U w A f) fun _ _ _ f l u _ => r.all st f l u
theorem loss_end : Meets (linkK cf X st).prog (r.calls st) .loss := r.meets st fun _ _ _ A => loss A.Λ.A
theorem show_end : Meets (linkK cf X st).prog (r.calls st) .show := r.meets st fun _ _ _ A => ConsentProgram.show A.Λ A.s
theorem keys_end : Meets (linkK cf X st).prog (r.calls st) .keys := r.meets st fun _ _ _ A => ConsentProgram.keys_game A.Λ
theorem consent_end : Meets (linkK cf X st).prog (r.calls st) .consent := r.meets st fun _ _ _ A => ConsentProgram.consent_game A.Λ (ConsentProgram.LawG.quo A.g) fun _ _ => rfl
theorem once_end : Meets (linkK cf X st).prog (r.calls st) .once := r.meets st fun _ _ _ A => ConsentProgram.once_game A.Λ A.s A.o A.n (ConsentProgram.LawG.quo A.g) fun _ _ => rfl
theorem told_end : Meets (linkK cf X st).prog (r.calls st) .told := r.meets st fun _ _ _ A => ConsentProgram.told A.Λ A.s A.t
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.told_end
#print axioms WalletNet.PlanLaws.once_end
#print axioms WalletNet.PlanLaws.consent_end
#print axioms WalletNet.PlanLaws.keys_end
#print axioms WalletNet.PlanLaws.loss_end
#print axioms WalletNet.PlanLaws.show_end
