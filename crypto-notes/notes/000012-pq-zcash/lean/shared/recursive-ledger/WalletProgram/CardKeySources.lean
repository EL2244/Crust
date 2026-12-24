import WalletProgram.OutputEffects
import WalletProgram.KeyPhaseMachine
import WalletProgram.KeyPhaseLaws
import WalletProgram.GroupKeys
import Std.Data.String.ToNat
/-! Where cards, keys and rosters come from. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames hiding Env Host In Out step
variable {N : Net} {E : ConsentProgram.Env} {L : Link N E} (U : Univ L.prog) (G : HushGames.Env N) (w : World L.prog)
def ApC (p : Nat) (d : E.Cd) : Prop := ∃ q s y, Ap w p q s (.card d, y)
structure K1 (o : Nat) (g : Cfg N) (s : KS (L.env g)) : Prop where
  (cfg : g.grp = none ∧ g.me = 0) (crd : ∀ x ∈ s.cards, x.1 = 0 ∧ ApC w o x.2 ∧ (L.fn g).cdAcct x.2 < E.accts) (nd : (s.cards.map fun x => (L.fn g).cdAcct x.2).Nodup)
  (cnt : s.key = none → s.cards.length < E.accts) (key : ∀ k ∈ s.key, ∃ l, Set1 L U G o g.born l ∧ (L.fn g).keys1 l = some k ∧ s.cards.map (·.2) ⊆ l)
structure KG (γ : Grp N) (g : Cfg N) (s : KS (L.env g)) : Prop where
  (cfg : g.grp = γ.gp) (ros : ∀ r ∈ s.en.file, s.en.ros = some r) (nd : s.en.seen.Nodup)
  seen : ∀ m ∈ s.en.seen, ∃ r ∈ s.en.ros, ∃ i < γ.mem.length, ∃ d, m = toString i ∧ (L.fn g).fit r d = true ∧ ∀ p, γ.mem[i]? = some (some p) → ApC w p d
  crd : ∀ x ∈ s.cards, ∃ r ∈ s.en.ros, ((L.fn g).fit r x.2 = true ∧ toString x.1 ∈ s.en.seen) ∧ ∀ p, γ.mem[x.1]? = some (some p) → ApC w p x.2
  booted : ∀ r ∈ s.en.file, γ.mem.length ≤ s.en.seen.length ∨ ∃ k ∈ γ.key w, N.avk k = N.avk (N.many (L.ro γ.gp r))
  key : ∀ k ∈ s.key, ∃ r ∈ s.en.file, k = (L.fn g).keysR r ∧ γ.key w = some (N.many (L.ro γ.gp r)) ∧ ∃ p d, ApC w p d ∧ (L.fn g).fit r d = true
  cnt : s.key = none → s.en.seen.length < if s.en.file.isNone then γ.mem.length else γ.t
structure KI (o : Nat) (j : Option Nat) (b : Nat) (sh : Bool) (x : L.prog.St) : Prop where
  (own : o < G.seeds.length) (born : x.1.born = b) (shn : sh → x.2.s.ks.key.isSome) (one : j = none → K1 U G w o x.1 x.2.s.ks)
  many : ∀ n ∈ j, ∃ γ, G.grps[n]? = some γ ∧ o ∈ γ.hon ∧ x.1.me = γ.mem.idxOf (some o) ∧ KG w γ x.1 x.2.s.ks
abbrev KH (h : HushGames.Host L.prog) := KI U G w h.own h.grp h.born h.shown.isSome h.st
def VOk (x : (Nat × Nat) × N.Ro) : Prop := ∃ γ, G.grps[x.1.2]? = some γ ∧ γ.key w = some (N.many x.2) ∧ Ft L γ x.2
structure KWq : Prop where (hs : ∀ h ∈ w.hosts ++ w.snaps, KH U G w h) (vault : ∀ x ∈ w.vault, VOk G w x) (recs : ∀ r ∈ w.recs, r.seen0 G)
variable (L) in
structure LawsQ where (S : Read (N := N) (E := E)) (A : LawL U G) (B : LawK L S U G) (Q : LawQk L U G) (J : Grp N → Nat → Prop) (M : ∀ γ ∈ G.grps, LawGr L U G (J γ) γ) (wf : G.wf = true)
variable {U G w} {v z : World L.prog} (Λ : LawsQ L U G) {g : Cfg N} {s : KS (L.env g)} {γ : Grp N} {o : Nat}
theorem le_ap (x : Le w v) {p q s y} : Ap w p q s y → Ap v p q s y := ap_up fun _ m n => let ⟨t, a, b⟩ := x.mem m; ⟨t, a, (congrArg Rec.ess (b.2 n) :)⟩
theorem ApC.le (x : Le w v) {p d} : ApC w p d → ApC v p d := fun ⟨q, s, y, a⟩ => ⟨q, s, y, le_ap x a⟩
theorem ApC.gave (i : WInv U G w) {p d} : ApC w p d → Gave L U G p d := fun ⟨q, s, y, a⟩ => ⟨q, s, y, (i.ap a).1⟩
theorem offer_eq {R} (e : En R) (r) : (e.offer r).file = e.file ∧ (e.offer r).seen = e.seen ∧ (e.offer r).ros = (e.ros <|> some r) := by unfold En.offer; cases x : e.ros <;> simp [x]
theorem card_cnt {R} {e e' : En R} {n t m f o} (h : e.card n t m f = some (e', o)) : ∀ r ∈ e.ros, (o.isSome ↔ e.seen.length + 1 = if e.file.isNone then n else t r) := by
  simp only [En.card, Option.map_eq_some_iff, Option.filter_eq_some_iff] at h; obtain ⟨r, ⟨a, -⟩, c⟩ := h; intro _ u; cases a.symm.trans u; split at c <;> split at c <;> cases c <;> simp [*]
theorem part_eq (s : KS E) (m b x) : let r := s.part m b x; r.1.key = s.key ∧ r.1.cards = s.cards ∧ r.1.en.file = s.en.file ∧ r.1.en.seen = s.en.seen ∧ (s.en.ros.isSome → r.1.en.ros = s.en.ros) ∧ ∀ y, .roster y ∉ r.2 := by
  unfold KS.part; split; simp; dsimp only; split <;> simp_all [offer_eq, toAll]
theorem grp_wf (f : G.wf = true) (m : γ ∈ G.grps) : γ.hon.Nodup ∧ γ.bad < γ.t ∧ γ.t ≤ γ.mem.length ∧ 2 ≤ γ.mem.length ∧ ∀ p ∈ γ.hon, p < G.seeds.length := by
  simp only [HushGames.Env.wf, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at f; have := f.2 γ m; grind
theorem KG.n (a : KG w γ g s) : (L.env g).n = γ.mem.length ∧ ∀ r, (L.env g).t r = γ.t := by simp [a.cfg, Grp.gp]
theorem seen_nat {Q : Nat → Prop} : ∀ {l : List String}, l.Nodup → (∀ m ∈ l, ∃ i, m = toString i ∧ Q i) → ∃ J : List Nat, J.Nodup ∧ l = J.map toString ∧ ∀ j ∈ J, Q j
  | [], _, _ => ⟨[], .nil, rfl, nofun⟩
  | _ :: _, n, h => by
    obtain ⟨J, a, rfl, c⟩ := seen_nat (nodup_cons.1 n).2 fun m u => h m (mem_cons_of_mem _ u); obtain ⟨j, rfl, d⟩ := h _ mem_cons_self
    exact ⟨j :: J, nodup_cons.2 ⟨fun u => (nodup_cons.1 n).1 (mem_map_of_mem u), a⟩, rfl, forall_mem_cons.2 ⟨d, c⟩⟩
theorem one_hon {J : List Nat} (nd : J.Nodup) (lt : ∀ m ∈ J, m < γ.mem.length) (c : γ.bad < J.length) : ∃ m ∈ J, ∃ p, γ.mem[m]? = some (some p) := Classical.byContradiction fun n => by
  have := nodup_le (b := (γ.mem.zipIdx.filter (·.1 == none)).map (·.2)) nd fun x u => mem_map.2 ⟨(none, x), mem_filter.2 ⟨mem_zipIdx_iff_getElem?.2 (by
    cases z : γ.mem[x]'(lt x u); simp [lt x u, z]; exact absurd ⟨x, u, _, List.getElem?_eq_some_iff.2 ⟨lt x u, z⟩⟩ n), rfl⟩, rfl⟩
  have b : γ.bad = countP (·.1 == none) γ.mem.zipIdx := by have := countP_map (p := (· == none)) (f := Prod.fst) (l := γ.mem.zipIdx); rw [zipIdx_map_fst] at this; exact this
  rw [length_map, ← countP_eq_length_filter] at this; omega
include Λ
theorem K1.tr {x r sd} (a : K1 U G w o g s) (i : WInv U G w) (t : Trq s x r) (e : G.seeds[o]? = some sd)
    (p : ∀ q d y, x = .rep 0 q (some (.card d, y)) → ApC w o d) : K1 U G w o g r.1 ∧ (s.key.isSome → r.1.key = s.key) ∧ ∀ y, .roster y ∉ r.2 := by
  cases t with
  | same => exact ⟨a, fun _ => rfl, nofun⟩
  | @part m _ c d => have e := part_eq s m c d; exact ⟨⟨a.cfg, e.2.1 ▸ a.crd, e.2.1 ▸ a.nd, e.1 ▸ e.2.1 ▸ a.cnt, e.1 ▸ e.2.1 ▸ a.key⟩, fun _ => e.1, e.2.2.2.2.2⟩
  | lost k u => exact ⟨⟨a.cfg, fun x m => a.crd x (u.subset m), a.nd.sublist (u.map _), fun e => by simp_all, fun k m => let ⟨l, x, y, z⟩ := a.key k m; ⟨l, x, y, (u.map _).subset.trans z⟩⟩, fun _ => rfl, nofun⟩
  | @card m _ d =>
    have n : (L.env g).n = 1 := by simp [a.cfg]
    unfold KS.card; split; exact ⟨a, fun _ => rfl, nofun⟩; try rw [if_pos n]
    split; exact ⟨a, fun _ => rfl, nofun⟩
    rename_i u c; obtain rfl : m = 0 := by omega
    simp only [not_or, Nat.not_le, any_eq_true, decide_eq_true_eq, Option.not_isSome_iff_eq_none] at c
    have c1 : ∀ x ∈ (0, d) :: s.cards, x.1 = 0 ∧ ApC w o x.2 ∧ (L.fn g).cdAcct x.2 < E.accts := forall_mem_cons.2 ⟨⟨rfl, p _ _ _ rfl, c.2.1⟩, a.crd⟩
    have c2 : (((0, d) :: s.cards).map fun x => (L.fn g).cdAcct x.2).Nodup := nodup_cons.2 ⟨fun u => c.2.2 (by simpa using u), a.nd⟩
    have st (z : s.cards.length + 1 = E.accts) : Set1 L U G o g.born (d :: s.cards.map (·.2)) := by
      have := a.cfg.1; obtain ⟨_, _, _, _⟩ := g; cases this
      exact ⟨fun y u => let ⟨x, u, e⟩ := mem_map.1 (show y ∈ ((0, d) :: s.cards).map (·.2) from u); e ▸ ⟨(c1 x u).2.1.gave i, (c1 x u).2.2⟩, by simpa [Function.comp_def] using c2, by simpa using z⟩
    refine ⟨⟨a.cfg, c1, c2, fun z => Nat.lt_of_le_of_ne (a.cnt c.1) fun y => ?_, fun k z => ?_⟩, by simp [c.1], nofun⟩
    · obtain ⟨k, t, -⟩ := Λ.Q.keys1 e (st y); rw [← a.cfg.1] at t; dsimp only at z; rw [show (L.fn g).keys1 _ = _ from t] at z; simp [show s.cards.length + 1 = E.accts from y] at z
    · have := Option.filter_eq_some_iff.1 z; exact ⟨_, st (of_decide_eq_true this.2), this.1, fun _ => id⟩
theorem KG.tr {x r} (a : KG w γ g s) (i : WInv U G w) (mg : γ ∈ G.grps) (t : Trq s x r) (u : ∀ y, r.1.key = some ((L.fn g).keysR y) → U.host g ((L.fn g).keysR y))
    (p : ∀ m q d y, x = .rep m q (some (.card d, y)) → ∀ p, γ.mem[m]? = some (some p) → ApC w p d) : KG w γ g r.1 ∧ (s.key.isSome → r.1.key = s.key) ∧ (∀ y, .roster y ∈ r.2 → γ.key w = some (N.many (L.ro γ.gp y)) ∧ Ft L γ (L.ro γ.gp y)) ∧
    (r.1.key.isSome → s.key.isSome ∨ ∃ y, .roster y ∈ r.2) := by
  cases t with
  | same => exact ⟨a, fun _ => rfl, nofun, .inl⟩
  | @part m _ c d =>
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := part_eq s m c d; have e7 : ∀ r ∈ s.en.ros, (s.part m c d).1.en.ros = some r := fun r u => (e5 (by rw [u]; rfl)).trans u
    exact ⟨⟨a.cfg, fun r u => e7 r (a.ros r (e3 ▸ u)), e4 ▸ a.nd, fun m u => let ⟨r, x, y⟩ := a.seen m (e4 ▸ u); ⟨r, e7 r x, y⟩, fun m u => let ⟨r, x, y⟩ := a.crd m (e2 ▸ u); ⟨r, e7 r x, e4 ▸ y⟩, e3 ▸ e4 ▸ a.booted, e3 ▸ e1 ▸ a.key, e1 ▸ e3 ▸ e4 ▸ a.cnt⟩,
      fun _ => e1, fun y u => absurd u (e6 y), fun u => .inl (e1 ▸ u)⟩
  | lost k sb => exact ⟨⟨a.cfg, a.ros, a.nd, a.seen, fun x m => a.crd x (sb.subset m), a.booted, a.key, a.cnt⟩, fun _ => rfl, nofun, .inl⟩
  | @card m _ d =>
    have n := a.n; have wf := grp_wf Λ.wf mg
    unfold KS.card at u ⊢; split; exact ⟨a, fun _ => rfl, nofun, .inl⟩; rw [if_neg ‹_›] at u; rw [if_neg (by omega)] at u ⊢; split; exact ⟨a, fun _ => rfl, nofun, .inl⟩
    rename_i lt _ en o c; simp only [c] at u; obtain ⟨r, r1, r2, r3, r4, r5, r6⟩ := En.card_file c; have ct := card_cnt c r r1; rw [n.1, n.2] at ct
    have sn : ∀ m ∈ en.seen, ∃ r ∈ en.ros, ∃ i < γ.mem.length, ∃ d, m = toString i ∧ (L.fn g).fit r d = true ∧ ∀ p, γ.mem[i]? = some (some p) → ApC w p d := by
      rw [r4, r5]; exact forall_mem_cons.2 ⟨⟨r, r1, m, by omega, d, rfl, r2, p _ _ _ _ rfl⟩, a.seen⟩
    have nd : en.seen.Nodup := r5 ▸ nodup_cons.2 ⟨r3, a.nd⟩
    have cr : ∀ x ∈ (m, d) :: s.cards, ∃ r ∈ en.ros, ((L.fn g).fit r x.2 = true ∧ toString x.1 ∈ en.seen) ∧ ∀ p, γ.mem[x.1]? = some (some p) → ApC w p x.2 := by
      rw [r4, r5]; exact forall_mem_cons.2 ⟨⟨r, r1, ⟨r2, mem_cons_self⟩, p _ _ _ _ rfl⟩, fun x u => let ⟨r, a, b, c⟩ := a.crd x u; ⟨r, a, b.imp_right (mem_cons_of_mem _), c⟩⟩
    have ln : en.seen.length = s.en.seen.length + 1 := by rw [r5]; rfl
    rcases r6 with ⟨rfl, f⟩ | ⟨rfl, f, -⟩
    · exact ⟨⟨a.cfg, fun y u => r4 ▸ a.ros y (f ▸ u), nd, sn, cr, fun y u => (a.booted y (f ▸ u)).imp_left (by dsimp only; omega), by simpa [f] using a.key, fun z => by have := a.cnt (by simpa using z); simp only [f, ln]; simp at ct this ⊢; omega⟩, by simp, nofun, by simp +contextual⟩
    · have ct := ct.1 rfl; have ek : (s.key <|> (some r).map (L.env g).keysR) = some ((L.fn g).keysR r) := by
        cases z : s.key; rfl; obtain ⟨y, z1, rfl, -⟩ := a.key _ z; cases (a.ros y z1).symm.trans r1; rfl
      have od : γ.mem.length ≤ en.seen.length ∨ γ.t ≤ en.seen.length ∧ ∃ k ∈ γ.key w, N.avk k = N.avk (N.many (L.ro γ.gp r)) := by
        cases z : s.en.file <;> simp only [z] at ct; exact .inl (by simp at ct; omega); cases (a.ros _ z).symm.trans r1; exact (a.booted _ z).imp (by omega) fun y => ⟨by simp at ct; omega, y⟩
      obtain ⟨J, j1, j2, j3⟩ := seen_nat (Q := fun i => i < γ.mem.length ∧ ∃ d, (L.fn g).fit r d = true ∧ ∀ p, γ.mem[i]? = some (some p) → ApC w p d) nd fun m u => by
        obtain ⟨y, z, i, z1, d, z2, z3⟩ := sn m u; cases (r4.trans r1).symm.trans z; exact ⟨i, z2, z1, d, z3⟩
      have ky : γ.key w = some (N.many (L.ro γ.gp r)) := key_of_cards Λ.A i mg j1 (fun j u => (j3 j u).1) (by simpa [j2] using od) fun j s p b => by
        obtain ⟨-, d, b1, b2⟩ := j3 j s; obtain ⟨_, _, _, b3⟩ := b2 p b; exact a.cfg ▸ card_joined Λ.B i a.cfg b1 b3 (u r ek)
      refine ⟨⟨a.cfg, fun y u => by cases f.symm.trans u; exact r4.trans r1, nd, sn, cr, fun y u => by cases f.symm.trans u; exact od.imp_right (·.2), fun k u => by cases ek.symm.trans u; obtain ⟨j, s, p, b⟩ := one_hon j1 (fun j u => (j3 j u).1) (by have := od.imp_right (·.1); simp [j2] at this; omega); obtain ⟨-, d, b1, b2⟩ := j3 j s; exact ⟨r, f, rfl, ky, p, d, b2 p b, b1⟩, fun z => nomatch ek.symm.trans z⟩,
        by cases s.key <;> simp, fun y u => ?_, fun _ => .inr ⟨_, mem_cons_self⟩⟩
      cases mem_singleton.1 u; replace r2 : (L.fn0 γ.gp g.born).fit r d = true := a.cfg ▸ r2
      exact ⟨ky, _, _, _, r2, rfl⟩
theorem KI.le {j b sh x} (a : KI U G w o j b sh x) (l : Le w v) (i : WInv U G w) (k : WInv U G v) : KI U G v o j b sh x :=
  ⟨a.own, a.born, a.shn, fun e => let c := a.one e; ⟨c.cfg, fun x m => (c.crd x m).imp_right (.imp_left (.le l)), c.nd, c.cnt, c.key⟩, fun n e => let ⟨γ, p, q, r, c⟩ := a.many n e; have km := @key_mono _ _ _ _ _ _ Λ.A i k (le_ap l) γ (mem_of_getElem? p)
    ⟨γ, p, q, r, c.cfg, c.ros, c.nd, fun m u => let ⟨r, x, j, y, d, z, t, s⟩ := c.seen m u; ⟨r, x, j, y, d, z, t, fun p u => (s p u).le l⟩, fun m u => let ⟨r, x, y, s⟩ := c.crd m u; ⟨r, x, y, fun p u => (s p u).le l⟩,
      fun r u => (c.booted r u).imp_right fun ⟨k, x, y⟩ => ⟨k, km x, y⟩, fun k u => let ⟨r, x, y, z, p, d, t⟩ := c.key k u; ⟨r, x, y, km z, p, d, t.imp_left (.le l)⟩, c.cnt⟩⟩
theorem VOk.le {x} (a : VOk G w x) (l : Le w v) (i : WInv U G w) (k : WInv U G v) : VOk G v x := let ⟨γ, p, q, r⟩ := a; ⟨γ, p, key_mono Λ.A i k (le_ap l) (mem_of_getElem? p) q, r⟩
omit Λ in
theorem Qs.mem {y r} (a : Qs s y r) {o} (k : GOut.ky o = true) : o ∈ y.2 ↔ ∃ t ∈ r.2, o ∈ kout L g t := by rw [← mem_flatMap, ← a.out, mem_filter]; simp [k]
omit Λ in
theorem Qs.keep {y r} (a : Qs s y r) {R} : .keep R ∈ y.2 ↔ ∃ t, .roster t ∈ r.2 ∧ R = L.ro g.grp t := by
  rw [a.mem rfl]; exact ⟨fun ⟨t, m, u⟩ => by cases t <;> simp [kout] at u; exact ⟨_, m, u⟩, fun ⟨t, m, u⟩ => ⟨_, m, by simp [kout, u]⟩⟩
omit Λ in
theorem who_grp {h : HushGames.Host L.prog} {n} (e : h.grp = some n) (a : G.grps[n]? = some γ) : h.g G = some γ ∧ ∀ m p, h.who G m = some p ↔ γ.mem[m]? = some (some p) := by simp [HushGames.Host.who, HushGames.Host.g, e, a, Option.join_eq_some_iff]
omit Λ in
theorem who_one {h : HushGames.Host L.prog} (e : h.grp = none) : h.g G = none ∧ ∀ m p, h.who G m = some p ↔ m = 0 ∧ h.own = p := by simp [HushGames.Host.who, HushGames.Host.g, e]
variable (U G) in
/-- one input, as the key phase sees it -/
structure Fq (i co x) (w v : World L.prog) (h h' : HushGames.Host L.prog) (g : Cfg N) (b b' : Host L g) (r : KS (L.env g) × List (Out (L.env g))) : Prop where
  (fed : Fed i co x w v h h') (st : h'.st = ⟨g, b'⟩) (ks : b'.s.ks = r.1) (tr : Trq b.s.ks x r) (qs : Qs b.s.ks (L.prog.step h.st w.now co x) r) (ki : KH U G w h') (key : b.s.ks.key.isSome → r.1.key = b.s.ks.key)
  (keep : ∀ y, .roster y ∈ r.2 → VOk G w ((h.own, h.grp.getD 0), L.ro g.grp y)) (new : h.grp.isSome → r.1.key.isSome → b.s.ks.key.isSome ∨ ∃ y, .roster y ∈ r.2)
theorem feed_ky {i co x h b} (a : w.hosts[i]? = some h) (e : h.st = ⟨g, b⟩) (p : ∀ m q a, x = .rep m q a → Pre G w h (.rep m q a)) (k : KH U G w h) (wi : WInv U G w) (l : Le (feed G i co w x) z) (f : HushGames.Fin U G z) : ∃ h' b' r, Fq U G i co x w (feed G i co w x) h h' g b b' r := by
  obtain ⟨h', d⟩ := feed_fed (E := G) (co := co) (x := x) a; obtain ⟨r, t, q⟩ := pstep_q (h := b) w.now co x; rw [← e] at q; obtain ⟨b', e1, e2⟩ := q.st; rw [← d.st] at e1
  have sn : h' ∈ z.snaps := l.snaps (by simp [d.snaps]); unfold KH at k; rw [e] at k
  have ap : ∀ m q d y, x = .rep m q (some (.card d, y)) → ∀ p, h.who G m = some p → ApC w p d := by
    rintro m q d y rfl o u; rcases p _ _ _ rfl with ⟨r, p1, rfl, p2, p3⟩ | p; rotate_left; simp [u] at p
    obtain ⟨_, s, p4, p5, -⟩ := wi.rc _ (mem_map_of_mem p1) _ p2; exact ⟨_, s, y, r.id, mem_map.2 ⟨r, p1, by simp only [Rec.ess, p2, p3, u, show r.scr = _ from p5]; rfl⟩⟩
  have sh (c : b.s.ks.key.isSome → r.1.key = b.s.ks.key) (u : h'.shown.isSome) : b'.s.ks.key.isSome := by
    rw [e2]; rcases d.shown with y | ⟨_, _, _, -, _, _, _, _, y⟩; (have := k.shn (y.1 ▸ u); rwa [c this]); exact q.shn _ _ _ _ _ y
  refine ⟨h', b', r, ?_⟩; cases j : h.grp with
  | none =>
    have sd := getElem?_eq_getElem k.own; obtain ⟨x1, x2, x3⟩ := (k.one j).tr Λ wi t sd fun _ _ _ u => ap _ _ _ _ u _ (((who_one j).2 ..).2 ⟨rfl, rfl⟩)
    exact ⟨d, e1, e2, t, q, by unfold KH; rw [e1, d.cfg.1, d.cfg.2.1, d.cfg.2.2.1, j]; exact ⟨k.own, k.born, sh x2, fun _ => e2 ▸ x1, nofun⟩, x2, fun y u => absurd u (x3 y), by simp [j]⟩
  | some n =>
    obtain ⟨γ, g1, g2, g3, c⟩ := k.many n j
    obtain ⟨x1, x2, x3, x4⟩ := c.tr Λ wi (mem_of_getElem? g1) t (fun y u => ⟨b', e1 ▸ (f.ins.st _ sn).1, Option.map_eq_some_iff.1 (show b'.s.ks.key = _ from e2 ▸ u), .inr ⟨y, rfl⟩⟩) fun _ _ _ _ u p o => ap _ _ _ _ u p (((who_grp j g1).2 ..).2 o)
    exact ⟨d, e1, e2, t, q, by unfold KH; rw [e1, d.cfg.1, d.cfg.2.1, d.cfg.2.2.1, j]; exact ⟨k.own, k.born, sh x2, nofun, fun _ u => by cases u; exact ⟨γ, g1, g2, g3, e2 ▸ x1⟩⟩, x2,
      fun y u => ⟨γ, by simpa [j] using g1, by rw [show g.grp = _ from c.cfg]; exact x3 y u⟩, fun _ => x4⟩
/-- a boot -/
theorem boot_k {i own grp born upto src adv ro on co} (m : move G w (.boot i own grp born upto src adv ro on co) = some v) (k : KWq U G w) : ∃ h old tok os g b f fd, i ≤ w.hosts.length ∧ v = close G (put w i h) i co h old tok os ∧
    h.st = ⟨g, b⟩ ∧ b.s.ks = ks0 (E := L.env g) f fd ∧ (h.passes = 0 ∧ h.beat = 0 ∧ h.armed = [] ∧ h.shown = none) ∧ KH U G w h ∧
    Qs b.s.ks (h.st, os) (b.s.ks, if (L.env g).n = 1 then [.ones] else if fd then toAll .leaf else f.toList.flatMap fun r => toAll (.enrol · r)) ∧ ((fd → f = none) ∧ (fd → g.grp.isSome)) ∧
    ∀ γ ∈ h.g G, (h.file = true → ∃ r ∈ f, γ.key w = some (N.many (L.ro γ.gp r)) ∧ Ft L γ (L.ro γ.gp r)) ∧ (h.file = false → h.on ≠ [] → fd) := by
  simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, grd, Bool.and_eq_true, decide_eq_true_eq] at m
  obtain ⟨_, ⟨⟨u1, u2⟩, u3⟩, rfl⟩ := m; generalize hr : HOrElse.hOrElse (_ : Option (N.Ro × Bool)) _ = r; generalize hc : Cfg.mk .. = cf; generalize Option.getD (α := List L.prog.File) _ _ = fs; generalize Option.getD (α := L.prog.Adv) _ _ = ad
  have gr : ∀ n ∈ grp, ∃ γ, G.grps[n]? = some γ ∧ own ∈ γ.hon := by rintro n rfl; simpa [Option.any_eq_true] using u3
  have q := boot_ky (L := L) (g := cf) fs ad r fun u => by
    subst hc; cases grp; cases u; obtain ⟨γ, x, -⟩ := gr _ rfl; have := grp_wf Λ.wf (mem_of_getElem? x); simp [x]; omega
  obtain ⟨b, e1, e2⟩ := q.st
  have ky : ∀ n ∈ grp, ∀ γ ∈ G.grps[n]?, ∀ y ∈ r, (∃ k ∈ γ.key w, N.avk k = N.avk (N.many y.1)) ∧ (y.2 = true → ((own, n), y.1) ∈ w.vault) := by
    rintro n rfl γ x y u; subst hr; simp only [Option.bind_some, Option.mem_def.1 x] at u; cases z : w.vault.lookup (own, n) <;> simp only [z] at u
    · obtain ⟨t, u1, rfl⟩ := Option.map_eq_some_iff.1 u; exact ⟨by simpa [Option.any_eq_true] using (Option.filter_eq_some_iff.1 u1).2, nofun⟩
    · cases u; obtain ⟨_, _, z, -⟩ := lookup_eq_some_iff.1 z; have z : (_, _) ∈ w.vault := z ▸ mem_append_right _ mem_cons_self
      obtain ⟨_, y1, y2, -⟩ := k.vault _ z; cases x.symm.trans y1; exact ⟨⟨_, y2, rfl⟩, fun _ => z⟩
  refine ⟨_, _, _, _, cf, b, _, _, u1, rfl, e1, e2, ⟨rfl, rfl, rfl, rfl⟩, ?_, e2 ▸ q, ⟨fun u => by simp at u; simp [u], fun u => (Bool.and_eq_true_iff.1 u).2⟩, fun γ x => ?_⟩
  · unfold KH; dsimp only; rw [e1]; refine ⟨u2, by subst hc; rfl, nofun, fun j => ?_, fun n j => ?_⟩ <;> dsimp only <;> rw [e2]
    · exact ⟨by subst hc j; exact ⟨rfl, rfl⟩, nofun, .nil, fun _ => Λ.Q.accts.1, nofun⟩
    · obtain ⟨γ, x, y⟩ := gr n j; have wf := grp_wf Λ.wf (mem_of_getElem? x); have cg : cf.grp = γ.gp := by subst hc; cases j; simp [x, Grp.gp]
      refine ⟨γ, x, y, by subst hc; cases j; simp [x], cg, fun _ => id, .nil, nofun, nofun, fun t u => .inr ?_, nofun, fun _ => by show 0 < _; generalize Option.isNone _ = e; cases e <;> simp <;> omega⟩
      obtain ⟨s, u1, rfl⟩ := Option.map_eq_some_iff.1 u; obtain ⟨u1, u2⟩ := Option.filter_eq_some_iff.1 u1; rw [← cg, of_decide_eq_true u2]; exact (ky n j γ x s u1).1
  · obtain ⟨n, j, x'⟩ := Option.bind_eq_some_iff.1 x; clear x; have x := x'; dsimp only at j ⊢; have cg : cf.grp = γ.gp := by subst hc; cases j; simp [x, Grp.gp]
    refine ⟨fun u => ?_, fun u o => by simp only [u] at o; cases r <;> simp_all [Grp.gp]⟩
    obtain ⟨y, u1, u⟩ := (Option.any_eq_true ..).1 u; obtain ⟨p, z⟩ : ∃ p, ((p, n), y.1) ∈ w.vault := by
      rcases Bool.or_eq_true_iff.1 u with u | u; exact ⟨_, (ky n j γ x y u1).2 u⟩; obtain ⟨⟨⟨p, _⟩, _⟩, z, u⟩ := any_eq_true.1 u; simp [j] at u; exact ⟨p, u.1 ▸ u.2 ▸ z⟩
    obtain ⟨_, y1, y2⟩ := k.vault _ z; cases x.symm.trans y1; have : L.ro γ.gp (L.unro y.1) = y.1 := by obtain ⟨_, _, _, -, y3⟩ := y2.2; rw [show y.1 = _ from y3, Λ.Q.rt]
    exact ⟨L.unro y.1, by simp [u1, cg, this, Option.filter], this.symm ▸ y2⟩
omit Λ in
theorem seen_e {r t : Rec L.prog} (e : r.e = t.e) (a : t.seen0 G) : r.seen0 G := by have : t.e.seen0 G := a; rw [← e] at this; exact this
theorem KWq.prim (k : KWq U G w) (wi : WInv U G w) (p : Prim U G w v) (l : Le v z) (f : HushGames.Fin U G z) : KWq U G v := by
  have vi := p.winv (f.ins.le l) wi; have le := p.le
  have he {h g : HushGames.Host L.prog} (e : g.e = h.e) (m : g ∈ w.hosts ++ w.snaps) : KH U G v h := by
    have := (k.hs g m).le Λ le wi vi; simp only [HushGames.Host.e, HE.mk.injEq] at e; unfold KH; simpa only [e] using this
  have sm (a : ∀ h ∈ v.hosts, ∃ g ∈ w.hosts ++ w.snaps, g.e = h.e) (b : v.snaps = w.snaps) (c : v.vault ⊆ w.vault) (d) : KWq U G v :=
    ⟨fun h m => (mem_append.1 m).elim (fun m => let ⟨_, x, y⟩ := a h m; he y x) fun m => he rfl (mem_append_right _ (b ▸ m)), fun x m => (k.vault x (c m)).le Λ le wi vi, d⟩
  have cl {u : World L.prog} {i h h' os} (o : ∀ j, j ≠ i → ∀ g ∈ v.hosts[j]?, g ∈ w.hosts) (n : v.hosts[i]? = some h') (s : v.snaps = w.snaps ++ [h']) (e : Emq G i u v h os) (x : u.vault = w.vault) (y : ∀ r ∈ u.recs, r.seen0 G)
      (a : KH U G w h') (b : ∀ R, .keep R ∈ os → VOk G w ((h.own, h.grp.getD 0), R)) : KWq U G v := by
    refine ⟨fun t m => ?_, fun t m => .le Λ (((e.vault t).1 m).elim (fun m => k.vault t (x ▸ m)) fun ⟨R, m, u⟩ => u ▸ b R m) le wi vi, fun r m => ?_⟩
    · rw [s, mem_append, mem_append, mem_singleton] at m; rcases m with m | m | rfl; rotate_left; exact he rfl (mem_append_right _ m); exact a.le Λ le wi vi
      obtain ⟨j, m⟩ := mem_iff_getElem?.1 m; by_cases c : j = i; (subst c; cases n.symm.trans m; exact a.le Λ le wi vi); exact he rfl (mem_append_left _ (o j c t m))
    · obtain ⟨l, e1, e2, -⟩ := e.recs; exact (mem_append.1 (e1 ▸ m)).elim (y r) fun m => (e2 r m).2.1
  cases p with
  | soft a =>
    refine sm a.hosts a.same.2.2.1 a.vault fun r m => ?_; obtain ⟨l, e, c⟩ := a.recs; rcases mem_append.1 (e ▸ mem_map_of_mem m) with m | m
    · obtain ⟨t, m, e⟩ := mem_map.1 m; exact seen_e e.symm (k.recs t m)
    · exact fun s u => nomatch (c _ m).2.2.2.symm.trans u
  | mine => have e := mine_e (E := G) (w := w) (c := ‹_›) (b := ‹_›); exact sm (hosts_e e.2) e.1.2.2.2.1 (by simp [e.1]) (e.1.2.2.2.2.2.2.2.2 ▸ k.recs)
  | @answer j co no =>
    have e := answer_eq (E := G) (w := w) (k := j) (co := co) (no := no); refine sm (hosts_e e.2.1) e.1.2.2.2.1 (by simp [e.1]) fun r m => ?_
    rcases answer_do (E := G) (w := w) (k := j) (co := co) (no := no) with ⟨x, -⟩ | ⟨t, p, -, x, -, ⟨_, _, y⟩, -⟩; exact k.recs r (x ▸ m)
    rcases mem_or_eq_of_mem_set (y ▸ m) with m | rfl; exact k.recs r m
    intro s u; obtain ⟨y, u1, rfl⟩ := Option.map_eq_some_iff.1 u; obtain ⟨sd, c, pg, d⟩ := devB_dev u1; exact ⟨p, x, sd, c, _, pg, _, d⟩
  | @feed i co x h a pr _ =>
    obtain ⟨h', b', r, q⟩ := feed_ky Λ (b := h.st.2) a rfl (fun _ _ _ e => e ▸ pr) (k.hs h (mem_append_left _ (mem_of_getElem? a))) wi l f; obtain ⟨_, e, -⟩ := feed_em (E := G) (co := co) (x := x) a
    exact cl (fun j n g m => mem_of_getElem? (q.fed.oth j n ▸ m)) q.fed.new q.fed.snaps e rfl k.recs q.ki fun R m => let ⟨t, m, u⟩ := q.qs.keep.1 m; u ▸ q.keep t m
  | @boot _ i _ _ _ _ _ _ _ _ co m =>
    obtain ⟨h, old, tok, os, g, b, fl, fd, li, rfl, e1, e2, e3, ki, q, -⟩ := boot_k Λ m k; have pa := put_at (E := G) (h := h) li; have lt := (List.getElem?_eq_some_iff.1 pa.1).1
    obtain ⟨h', c⟩ := close_cl (E := G) (co := co) (h := h) (old := old) (tok := tok) (os := os) lt; have lv := c.lv; simp only [Host.lv, Prod.mk.injEq] at lv
    refine cl (fun j n g m => ?_) c.new c.snaps (close_em lt) rfl (fun r m => let ⟨t, m, e⟩ := mem_map.1 (put_e ▸ mem_map_of_mem m); seen_e e.symm (k.recs t m)) ?_ fun R m => ?_
    · rw [c.oth j n] at m; simp only [put] at m; split at m; rw [getElem?_set_ne n.symm] at m; exact mem_of_getElem? m
      have := (List.getElem?_eq_some_iff.1 m).1; rw [getElem?_append_left (by simp at this; omega)] at m; exact mem_of_getElem? m
    · unfold KH; rw [lv.1.1, lv.1.2.1, lv.1.2.2.1, lv.2.1]; rcases c.shown with y | ⟨_, _, _, -, _, _, _, _, y⟩; (rw [y.1]; exact ki); have := q.shn _ _ _ _ _ y; rw [e2] at this; cases this
    · obtain ⟨t, m, -⟩ := q.keep.1 m; dsimp only at m; split at m; simp at m; split at m <;> simp [toAll] at m
omit Λ in
theorem kw0 : KWq U G {} := ⟨fun _ m => absurd m not_mem_nil, fun _ m => absurd m not_mem_nil, fun _ m => absurd m not_mem_nil⟩
theorem mid_kw (m : Mid U G z v) : KWq U G v ∧ WInv U G v := m.ind Λ.wf kw0 fun _ _ _ k => k.prim Λ
theorem play_kw (m : Play U G v) : KWq U G v := m.ind Λ.wf kw0 fun _ _ _ k => k.prim Λ
end LedgerRules.ConsentProgram
