import WalletProgram.GameEnds
import WalletProgram.StartTest
import WalletProgram.KeyLength
/-! What passes the test at start meets Set: the ends speak of the conf of Instances. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe List
variable {as bs : List String} {p b}
def hOf (as : List String) (c : Bool) : Nat × Nat × Nat := let a := cond c (rowKeys as) as; (kn a "hd", kn a "m" (kn a "C" 3), kn a "K" 32)
theorem row_ok (h : rowOk as = true) : let d := dial0 as; d.P.off = (fun _ => false) ∧ d.o = opsQuadK 1 (d.P.chid 1) (d.P.chid 1) p12C ∧ d.H.hs = hQuad d.P false true (kn as "hd") (kn as "m" (kn as "C" 3)) (kn as "K" 32) ∧ d.P.vt = .empty ∧
    d.up = none ∧ ∀ T ∈ d.st, DefaultFormat.all T ⊆ [2, 3, 4, 5].map vsN := by
  simp only [rowOk, Bool.and_eq_true, bne_iff_ne, all_eq_true] at h; obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, e⟩, f⟩, g⟩ := h; unfold dial0; dsimp only
  refine ⟨if_pos a, if_pos b, by rw [if_neg (by simpa using c), b, beq_false_of_ne e]; rfl, if_pos f, rfl, fun T m V u => ?_⟩
  cases (Option.ite_none_right_eq_some.1 m).2; simp only [DefaultFormat.all, flatMap_singleton, map_map, mem_map] at u; obtain ⟨s, u, rfl⟩ := u; have := g s u
  show vsN (num s) ∈ [vsN 2, vsN 3, vsN 4, vsN 5]; generalize num s = n at this; rw [vsN.eq_def n]; split; exact .tail _ (.head _); exact absurd rfl this; exact .tail _ (.tail _ (.head _)); exact .tail _ (.tail _ (.tail _ (.head _))); exact .head _
theorem par_ok {P : Par} (o : P.off = fun _ => false) (h : parOk P = true) : P.Ok ∧ P.own = false := let ⟨a, b, c, d, e, f, g, i⟩ := of_decide_eq_true h; ⟨⟨fun _ => o ▸ rfl, a, b, c, d, e, f, g⟩, i⟩
attribute [local irreducible] dial0
theorem set_start (h : startOk as bs p = true) (ek : ∀ V ∈ [2, 3, 4, 5].map vsN, EkLen (setup (confOf (dial as) bs p) (xOf (confOf (dial as) bs p) b)) V) :
    Set (confOf (dial as) bs p) (xOf (confOf (dial as) bs p) b) ((dial0 as).P.chid 1) (hOf as) := by
  rw [startOk, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨⟨r1, r2, p1, p2, eo, cc, hasLane, dh, fz, st⟩, r, dq, ok, cap, nb⟩ := h; obtain ⟨a1, a2, a3, a4, a5, a6⟩ := row_ok r1; obtain ⟨b1, -, b3, b4, -, b6⟩ := row_ok r2
  have e : ((dial as).P = (dial0 as).P ∧ (dial as).H = (dial0 as).H ∧ (dial as).o = (dial0 as).o) ∧ (∀ u ∈ (dial as).up, 0 < u.1 ∧ u.2 = (((dial0 as).P, (dial0 as).H), (dial0 (rowKeys as)).P, (dial0 (rowKeys as)).H)) ∧
      ∀ T ∈ (dial as).st, DefaultFormat.all T ⊆ [2, 3, 4, 5].map vsN := by
    unfold dial; dsimp only; split; exact ⟨⟨rfl, rfl, rfl⟩, fun _ m => absurd (a5.symm.trans m) (Option.some_ne_none _).symm, a6⟩
    rename_i z; refine ⟨⟨rfl, rfl, rfl⟩, fun _ m => by cases m; exact ⟨Nat.pos_of_ne_zero (by simpa using z), rfl⟩, fun _ m => ?_⟩
    obtain ⟨T, u, rfl⟩ := Option.map_eq_some_iff.1 m; unfold DefaultFormat.all; rw [flatMap_append, flatMap_assoc]; exact append_subset.2 ⟨a6 T u, fun _ v => let ⟨y, s, t⟩ := mem_flatMap.1 v; b6 y (Option.mem_toList.1 s) t⟩
  generalize dial as = d at *; obtain ⟨⟨e1, e2, e3⟩, e4, e5⟩ := e; have of := e1 ▸ a1; have ok' c : (d.sel c).P.Ok ∧ (d.sel c).P.own = false := par_ok of (by cases c <;> assumption)
  have vs : DefaultFormat.all (confOf d bs p).tb.tab ⊆ [2, 3, 4, 5].map vsN := fun V m => by
    simp only [DefaultFormat.all, Table.tab, confOf, tabOf, mem_flatMap, mem_map] at m; obtain ⟨_, ⟨_, ⟨⟨y, i⟩, m, rfl⟩, rfl⟩, x, n, rfl⟩ := m; obtain ⟨c, -, rfl⟩ := mem_map.1 (fst_mem_of_mem_zipIdx m)
    simp only [apply_ite Branch.memo, ite_self] at n; have := DefaultFormat.row_all n; cases g : d.st <;> rw [g] at this; cases this; exact e5 _ g this
  have hd : (confOf d bs p).tb.rows.head? = some (xOf (confOf d bs p) b).b0 ∧ d.up.toList.length + 1 = (confOf d bs p).tb.rows.length ∧ (xOf (confOf d bs p) b).b0.d = kn bs "dq" 4 := by
    simp only [xOf, confOf, tabOf]; cases d.up <;> exact ⟨rfl, rfl, by show Branch.d (ite ..) = _; simp only [apply_ite Branch.d, ite_self]⟩
  refine ⟨⟨built_conf ⟨of, eo, cc, ?_, hasLane, fun c => (ok' c).1, e3.trans a2, ⟨by rw [e1, e2]; exact a3, dh⟩, fun u m => ?_, fun c => ?_⟩ r, ok, hd.1, hd.2.1, cap, hd.2.2 ▸ dq, hd.2.2.symm, fun c => (ok' c).2, vs, key_lt⟩,
    eo, nb, fun _ _ e => bne_iff_ne.1 (Bool.and_eq_true_iff.1 e).1, fun V m => ek V (vs m)⟩
  · unfold Dial.hi; cases g : d.up; rfl; have := (e4 _ g).1; simp; omega
  · obtain ⟨x, y⟩ := e4 u m; rw [y, e1, e2]; simp only [Prod.mk.injEq, cons.injEq, and_true, and_assoc] at fz; exact ⟨x, rfl, by unfold upP; rw [a1, ← b1, fz.1, fz.2.1, fz.2.2.1, fz.2.2.2.1, fz.2.2.2.2.1, fz.2.2.2.2.2.1, fz.2.2.2.2.2.2], b3, st.trans (congrArg (·.hs.start) e2)⟩
  · unfold Dial.sel; dsimp only; cases g : d.up; exact e1 ▸ a4; rw [Option.map_some, Option.getD_some, (e4 _ g).2]; cases c; exact a4; exact b4
theorem Set.au {cf X pk h} (r : Set cf X pk h) (A) : Set { cf with au := A } X pk h :=
  ⟨⟨⟨⟨r.builtLane, r.num, r.ok, r.par, r.b0⟩, r.o, r.one, r.two, r.vt, r.row⟩, r.tab, r.hd, r.len, r.cap, r.d, r.dq, r.own, r.vs, r.key⟩, r.eo, r.br2, r.time, r.ek⟩
/-- The ends for the conf of Instances: sc, spread or recursive rows, one or two; any one-time authority A, any lane branch function (no Ok, no Real) -/
theorem ends_start (h : startOk as bs p = true) (ek A st) : ∀ g ∈ [Game.loss, .show, .keys, .consent, .once, .told], Meets (linkK _ _ st).prog (((set_start (b := b) h ek).au A).calls st) g := by
  simp only [forall_mem_cons]; exact ⟨loss_end _ st, show_end _ st, keys_end _ st, consent_end _ st, once_end _ st, told_end _ st, nofun⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.ends_start
