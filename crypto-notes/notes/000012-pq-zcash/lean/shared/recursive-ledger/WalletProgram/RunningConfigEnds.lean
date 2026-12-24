import WalletProgram.StartTestEnds
import WalletProgram.StandardConfigEnds
/-! The conf of Instances on the standard dials: Ok, Real and the six games, from two tests on its arguments. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe List
variable {as bs : List String} {p b}
theorem one_run {pk} (h : startOk as bs p = true) (r : Set (confOf (dial as) bs p) (xOf (confOf (dial as) bs p) b) pk (hOf as)) (u : stdL as bs p = true) : OneRow (confOf (dial as) bs p) (xOf (confOf (dial as) bs p) b).b0 (hOf as false) (dial0 as).P.L (dial0 as).sp := by
  rw [startOk, Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨⟨r1, -, -, -, eo, cc, hasLane, -⟩, -⟩ := h
  rw [stdL, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at u; obtain ⟨q, up, ln, ev, he, st, lv, m, fin, z⟩ := u; obtain ⟨a1, a2, -, a4, a5, -⟩ := row_ok r1
  have e : dial as = dial0 as := if_pos (by simp [up]); rw [e] at r eo cc hasLane ⊢; simp only [Prod.mk.injEq, cons.injEq, and_true, true_and] at q; have lt : (dial0 as).P.L < 2 ^ (dial0 as).P.lgE := (r.ok false).L; rw [q.1.2.1] at lt; generalize eL : (dial0 as).P.L = L0 at lt ⊢
  have P : (dial0 as).P = .stdL L0 := by
    obtain ⟨⟨a, b, d, e, f, g, h, i⟩, ⟨j, k, l⟩, m⟩ := q
    show (⟨(dial0 as).P.C, (dial0 as).P.lgE, (dial0 as).P.L, (dial0 as).P.lag, (dial0 as).P.dI, (dial0 as).P.room, (dial0 as).P.dH, _, (dial0 as).P.maxN, (dial0 as).P.branch, (dial0 as).P.pid, _, (dial0 as).P.D, _, (dial0 as).P.own, (dial0 as).P.win, (dial0 as).P.vt, (dial0 as).P.off⟩ : Par) = _
    rw [a, b, eL, d, e, f, g, h, i, j, k, l, m, a1, a4]; rfl
  simp only [rowOk, Bool.and_eq_true, bne_iff_ne] at r1; obtain ⟨⟨⟨⟨⟨-, ts⟩, hd⟩, two⟩, -⟩, -⟩ := r1
  have H : (dial0 as).H = histQuad (dial0 as).o (dial0 as).P false true (kn as "hd") (kn as "m" (kn as "C" 3)) (kn as "K" 32) := (if_neg (by simpa using hd)).trans (by rw [beq_false_of_ne two]; exact congrArg (histQuad _ _ false · _ _ _) ts)
  have L : (dial0 as).lim = { two := true, ev := 2 ^ 21 } := by show ({ two := kn as "lanes" 1 == 2, ev := kn as "evmax" (2 ^ 21) } : Lim) = _; rw [ln, ev]; rfl
  have K : (dial0 as).builtLane = some FixedLane.start := by revert hasLane; unfold dial0; dsimp only; split; exact nofun; exact fun _ => rfl
  have n := r.len; have hd' := r.hd; have b0 := r.b0; obtain ⟨T, sT⟩ := Option.isSome_iff_exists.1 st
  refine ⟨⟨T, ?_⟩, ?_, r.tab, lv, r.cap, ?_, r.d, m, fin, ⟨hd, z⟩, lt⟩
  · show dial0 as = _; clear eL q; generalize dial0 as = d at *; cases d; dsimp only at P H L K sT a2 a5 he eo cc; subst P L K sT a5 he eo cc; subst a2; subst H; rfl
  · rw [show (confOf (dial0 as) bs p).d.up = none from a5] at n; generalize (confOf (dial0 as) bs p).tb.rows = R at n hd' ⊢; obtain _ | ⟨_, _ | _⟩ := R; cases n; exact congrArg ([·]) (Option.some.inj hd'); cases n
  · rw [b0]; show ((dial0 as).sel false).P = _; unfold Dial.sel; rw [a5]; exact P
/-- the recursive row (stdOk) and the spread row (stdA) -/
theorem std_run (h : startOk as bs p = true) (ek) (u : stdOk as bs p = true ∨ stdA as bs p = true) (c : ∀ y, FixedLane.br y = 1) (A st) : let cf := confOf (dial as) bs p; let X := xOf cf b
    (setup cf X).Ok ∧ (setup cf X).Real 1 (fun r => b3 ⟨r.toArray⟩) hh X.KG X.ask X.RX ∧ ∀ g ∈ [Game.loss, .show, .keys, .consent, .once, .told], Meets (linkK { cf with au := A } X st).prog (((set_start h ek).au A).calls st) g :=
  have o := one_run h (set_start h ek) (u.elim (Bool.and_eq_true_iff.1 · |>.1) (Bool.and_eq_true_iff.1 · |>.1)); ⟨setup_ok o c codH, setup_real' o c, ends_start h ek A st⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.std_run
