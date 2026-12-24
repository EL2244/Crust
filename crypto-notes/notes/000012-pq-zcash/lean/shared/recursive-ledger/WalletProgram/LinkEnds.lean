import WalletProgram.NameLaw
import WalletProgram.PlanOnceLaw
/-! LawQ.ends on the recursive design. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe LedgerRules.ChainCircuits.TransparentLane List
attribute [local irreducible] FixedLane.prim TransparentLane.laneMsg Codec.toLE
variable {cf : Conf} {X : Xt} {st : Bool}
theorem read_till {S pg z r l} (h : OnceLinks.read S pg = some (.pay z r)) (a : ∀ y ∈ pg.1.lane, 1 + l ≤ y.1.exp)
    (b : pg.1.kind = 0 → ∃ g u, .inf .life g u ∈ pg.1.pages ∧ ∀ e x, u = [e, x] → (e = 0 ∨ l ≤ e.toNat) ∧ l ≤ S.Hs.exp x.toNat) : l ≤ z.till := by
  unfold OnceLinks.read at h; dsimp only at h; split at h
  case h_1 k p =>
    split at h; swap; cases h; rename_i e _ _; split at h <;> cases h; obtain ⟨g, u, m, b⟩ := b k; rw [p] at m
    have : (g, u) ∈ OnceLinks.page _ .life := mem_filterMap.2 ⟨_, (mem_cons.1 m).resolve_left nofun, by simp⟩; rw [e] at this; cases mem_singleton.1 this; have := b _ _ rfl
    revert a; dsimp only; cases pg.1.lane <;> split <;> simp [Nat.le_min] <;> omega
  case h_2 y => split at h <;> cases h; have := a _ y; dsimp only; omega
  all_goals first | cases h | (split at h <;> cases h) | (obtain ⟨_, _, ⟨⟩⟩ := Option.map_eq_some_iff.1 h)
theorem press_till {c s x co pg g z r l} (h : dPress c s x co = some (pg, g)) (e : OnceLinks.read (setup cf X) pg = some (.pay z r))
    (a : ∀ q ∈ x.q, (q.hd.till.toNat = 0 ∨ l ≤ q.hd.till.toNat) ∧ ∀ y ∈ q.cells, l ≤ cf.d.hs.exp y.x1.toNat) (b : ∀ y ∈ x.sec, l < y.exp) : l ≤ z.till := by
  simp only [dPress, Option.bind_eq_some_iff] at h; obtain ⟨⟨u, r⟩, ⟨⟨br, A⟩, i, d⟩, v⟩ := h; cases r <;> cases v; obtain ⟨-, n, k, -⟩ := ask_inv i; clear i; obtain ⟨B, -, d⟩ := Option.bind_eq_some_iff.1 (dev_inv d)
  have ex {b k en v m w t} {y : SingleDevice.Lq} (h : y.run FixedLane.prim c.d.o c.tb FixedLane.cz s.sn b k en v m w = some t) : t.1.exp = y.x.exp := by
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; replace h := (Option.filter_eq_some_iff.1 h).1
    simp only [devLane, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨_, -, _, -, _, -, rfl⟩ := h; rfl
  dsimp only at k n d; rcases k with ⟨ys, q, lq, eq, rfl⟩ | ⟨lq, eq, rfl⟩ <;> replace n : _ = Option.map _ _ := n <;>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, SingleDevice.Ask.lq] at d n
  · obtain ⟨-, -, r, p, t, ru, rfl, -⟩ := d; obtain ⟨-, _, -, -, p, -⟩ := Table.press_inv p; subst n
    refine read_till e (fun y m => ?_) fun _ => ⟨_, _, (DevicePress.shows p).1, fun _ v w => ?_⟩
    · generalize x.sec = sc at ru b; cases sc; cases ru; cases m
      simp only [Option.map_some, Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff] at ru; obtain ⟨_, ⟨_, j, rfl⟩, rfl⟩ := ru; cases m; have := b _ rfl; have := ex j; show 1 + l ≤ _; dsimp only at *; omega
    · obtain ⟨rfl, w'⟩ := cons.inj w; obtain ⟨y, m, rfl⟩ := mem_map.1 (min?_mem (Option.mem_toList.1 (w' ▸ mem_singleton_self v :))); exact ⟨(a q eq).1.imp_left (congrArg Nat.cast), (a q eq).2 y m⟩
  · obtain ⟨t, j, rfl, -⟩ := d; replace j := ex (Option.filter_eq_some_iff.1 j).1; obtain ⟨y, w, rfl⟩ := Option.map_eq_some_iff.1 n.symm
    exact read_till e (fun _ m => by cases m; have := b y w; show 1 + l ≤ _; dsimp only at *; omega) nofun
variable {F sp} (t : FitP cf X F sp) (O : DOk (S := setup cf X) F) (off : ∀ k, cf.d.P.off k = false) {G : HushGames.Env (netW cf X)} {U : Univ (linkK cf X st).prog} {Y} (i : U.In Y) {a : Cs}
  (s : (planC cf X st F sp Y).Sub a) (sb : (callsK (specK off) F G Y).Sub a) (sn : (nameC cf X st Y).Sub a) (g : OnceLinks.Good (setup cf X) a)
include t O i s sb sn g in
theorem law_ends {k p u q z y l} (h : U.plan k p) (d : Drew U G u q (.pay z 0) y) (e : (linkK cf X st).prog.about q = Pl.txid cf p) (v : ConsentProgram.Alive (E := env cf st) p l) : l ≤ z.till := by
  obtain ⟨x, f, b, -, -, -, -, r, w⟩ := drew_firm t O off i s sb sn g d; obtain ⟨c, q⟩ := q; cases w; obtain ⟨-, _, -, _, _, -, d, rd⟩ := d.1; obtain ⟨⟨_, _⟩, d', ⟨⟩⟩ := Option.map_eq_some_iff.1 d
  have se {p0} (f : Firm cf _ a.D p0) := same_end (clean t s g) f (firm t i s g h) fun y m => by
    obtain ⟨_, _, -, -, -, _, _, _, _, _, _, _, b⟩ := h; have := (build_firm (cf := cf.for _ _) b).2.1
    simp only [Pl.says, Option.mem_def.1 m, Option.any_eq_true, Bool.and_eq_true, all_eq_true, beq_iff_eq] at this; obtain ⟨_, -, -, _, -, _, -, w⟩ := this; exact w.2.2
  replace e := b.symm.trans e; obtain ⟨v1, v2⟩ := v; replace v2 : Pl.lives cf p l = true := v2; simp only [Pl.lives, Bool.and_eq_true, Option.all_eq_true, decide_eq_true_eq] at v2
  refine press_till d' rd (fun q m => ?_) fun y m => ?_
  · have m0 : (plOf x).plan = some _ := congrArg (Option.map _) m; have := (se f e).1; rw [m0] at this; obtain ⟨y, my, w⟩ := Option.map_eq_some_iff.1 this.symm
    refine ⟨by simpa only [Pl.till, my, show y.q.hd = q.hd from (Prod.mk.inj w).1] using v1, fun j n => ?_⟩; have o := f.pool _ m0
    have := (se (p0 := { plOf x with plan := (plOf x).plan.map ({ · with dr.x1 := j.x1 }) }) ⟨fun _ u => by rw [m0] at u; cases u; exact ⟨o.1, ⟨j, n, rfl⟩, o.2.2⟩, f.sec, by rw [m0]; nofun⟩ (by rw [← e]; simp only [Pl.txid, m0, Option.map])).1
    rw [m0, my] at this; exact (show j.x1 = y.dr.x1 from (Prod.mk.inj (Option.some.inj this)).2) ▸ v2.1.2 y my
  · have := (se f e).2; rw [show (plOf x).sec = some y from m] at this; obtain ⟨j, n, w⟩ := Option.map_eq_some_iff.1 this.symm; exact Nat.lt_of_lt_of_eq (v2.2 j n) w
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.law_ends
