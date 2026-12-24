import WalletProgram.OwnProverSigned
import WalletProgram.QuietInvariantPlug
import WalletProgram.OnceNewPlan
/-! QUIET, shared coins: every released form is the own prover's, for a plan built for an act. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI Book Pre Play Hon emit)
variable {N : Net} {E : Env} {L : Link N E} (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N) (C : E.I → Prop)
/-- f left a host of the run, as bytes of its prover that are a form of plan p -/
def Lft (f : N.Form) : Prop := (∃ t s, U.st t ∧ .send s f ∈ t.2.out) ∧ ∃ g k p wi fm sg fee an, U.host g k ∧ (∀ z ∈ S.ks k, Hon U G z) ∧ U.plan k p ∧ FndA L S U k p ∧
  (∃ i y ln lg v x g a ch ins pl co, U.act i (.pay y ln lg v) ∧ Is L k i y ln lg v.isSome x ∧ (L.fn g).build a k ch x ins pl co = some p) ∧
  f = L.form wi ∧ Prv L S U k p sg fee an fm ∧ E.is wi fm = true ∧ Wire L S U (fun _ => True) k (U.plan k) wi ∧ Sal L C k wi
structure LawW : Prop where
  coins : ∀ {f f'}, Lft S U G C f → Lft S U G C f' → N.txid (N.tx f) ≠ N.txid (N.tx f') → ∀ x ∈ N.coins f, x ∉ N.coins f'
  salt : ∀ {f f'}, Lft S U G C f → Lft S U G C f' → ∀ x ∈ N.salt f, ∀ y ∈ N.salt f', x.1 = y.1 → x.2 = y.2
variable {S U G C} (Λ : Laws L S U G) {A} {w : World L.prog}
theorem forms_emit {i co y} : ∀ a ∈ (emit G i co w y).forms, a ∈ w.forms ∨ ∃ s, y = .send s a.2 := by
  unfold emit; split; exact fun _ => .inl; cases y <;> dsimp only
  case send => unfold HushGames.onSend; simp only [World.at, HushGames.ring_def]; exact fun a m => (mem_cons.1 m).symm.imp_right fun e => by subst e; exact ⟨_, rfl⟩
  case ask => unfold HushGames.onAsk; dsimp only; split <;> simp only [World.at, HushGames.ring_def] <;> exact fun _ => .inl
  case say => exact fun _ => .inl
  case «show» => unfold HushGames.onShow; simp only [World.at, HushGames.ring_def]; exact fun _ => .inl
  all_goals simp only [World.at, HushGames.ring_def]; exact fun _ => .inl
include Λ
theorem left (p : Plug S U G) (kw : ∀ {w e V l}, p.K w e V l → KW S U G C w e l ∧ KO S U A w e l ∧ l ⊆ e.st.2.out) (f : G.wf = true) (a : Play U G w) : ∀ x ∈ w.forms, Lft S U G C x.2 :=
  Beside.play Λ (p := p) (B := True) (I := fun w => ∀ x ∈ w.forms, Lft S U G C x.2) ⟨nofun, fun _ e _ _ i => e ▸ i, fun _ e i => e ▸ i, fun {z w i co h V x y l} a _ _ _ _ _ k j t m => (forms_emit t m).elim (j t) fun ⟨s, e⟩ => by
    obtain ⟨k0, u, q, wi, fm, an, sg, fee, -, p1, p2, -, -, -, -, -, -, p3, -, p4, ⟨q', a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5⟩, p6⟩ := (kw k).1.out s t.2 (e ▸ mem_cons_self)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, c1, c2, c3, -⟩ := a.j.m.blt u p2; obtain ⟨c, ck, rfl⟩ := Option.map_eq_some_iff.1 u; obtain ⟨o, o1, o2⟩ := mem_map.1 p2
    refine ⟨⟨_, s, a.j.u, (kw k).2.2 (e ▸ mem_cons_self)⟩, _, _, q.plan, wi, fm, sg, fee, an, (a.j.m.key _ u).1, fun z t => ?_, ⟨_, _, a.j.u, ⟨c, ck, rfl⟩, ⟨o, o1, congrArg (·.2.2) o2⟩, _, _, _, _, _, _, _, c3⟩, (kw k).2.1.fa.2 _ u _ p2,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, (a.fin.ins.le a.le).act _ _ c1, c2, c3⟩, p1, p3, p4, ⟨q', a1, a2, a3, a4, a5, a6, b1, b2, b3, ⟨b4.1, b4.2.1, fun y m => ?_⟩, b5⟩, p6⟩
    · rw [(a.j.m.keys Λ a.wi a.j.own u).1] at t; obtain ⟨y, t', rfl⟩ := mem_map.1 t; exact a.wi.hon (OnceProperty.accs_sub a.j.own t')
    · obtain ⟨e, s, pf, rd, d, g, n, t, -, r⟩ := b4.2.2 y m; exact ⟨e, s, pf, rd, d, g, n, t, fun _ _ => trivial, r⟩⟩ f (fun _ _ => trivial) a fun _ => trivial
/-- QUIET: no shared coins -/
theorem coins (Z : LawW S U G C) (p : Plug S U G) (kw : ∀ {w e V l}, p.K w e V l → KW S U G C w e l ∧ KO S U A w e l ∧ l ⊆ e.st.2.out) (f : G.wf = true) (a : Play U G w) : HushGames.Coins w :=
  fun x m y n => ⟨Z.coins (left Λ p kw f a x m) (left Λ p kw f a y n), Z.salt (left Λ p kw f a x m) (left Λ p kw f a y n)⟩
/-- KW on top of any plug -/
def plugW (p : Plug S U G) : Plug S U G where
  Gl := p.Gl; F w f := p.F w f ∧ FW S U G (U.word <| L.up ·) w f; R w e V := p.R w e V ∧ KW S U G (U.word <| L.up ·) w e []; K w e V l := p.K w e V l ∧ KW S U G (U.word <| L.up ·) w e l ∧ l ⊆ e.st.2.out
  nil := p.nil; fle a := .imp (p.fle a) (.le a); rle a b c := .imp (p.rle a b c) (·.to a rfl fun _ => id)
  eqv a := ⟨(p.eqv a).1, .imp (p.eqv a).2 (.imp_left (·.to a.le rfl fun _ => id))⟩; soft := p.soft; answer := p.answer; mine := p.mine
  disk j r f u := ⟨p.disk j r.1 f u, r.2.disk f u⟩
  boot a1 a2 a3 n a5 a6 a7 a8 f o h x y := ⟨p.boot a1 a2 a3 n a5 a6 a7 a8 (fun g u => (f g u).1) o (h.imp_right fun ⟨s, V, a, b, c⟩ => ⟨s, V, a, b.1, c⟩) x y, KW.boot n (fun g u => (f g u).2) o x y, fun _ => id⟩
  step a1 a2 a3 a4 a5 r a7 a8 cx m := let ⟨V, a, b, c⟩ := p.step a1 a2 a3 a4 a5 r.1 a7 a8 cx m; ⟨V, a, b, fun x y => ⟨c x y, KW.step Λ cx.co r.2 cx m x y, fun _ => id⟩⟩
  emit a l f c g k := let ⟨x, y⟩ := p.emit a l f c g k.1; ⟨x, fun t u => ⟨y t u, k.2.1.emit a.at' t u, by
    obtain ⟨_, p, q, -⟩ := ((HushGames.emit_ef a.at' _).1.get a.at').1; cases p.symm.trans u; rw [show t.e.st = _ from (congrArg HE.st q :)]; exact subset_of_cons_subset k.2.2⟩⟩
  done := .imp p.done (·.1)
end LedgerRules.ConsentProgram
