import WalletProgram.CalmWindowLaws
/-! Win and its Law on a toy protocol: one note, two plan files, anchors on a grid of 8, a fee that doubles under full blocks. -/
namespace LedgerRules.ConsentProgram.PressSources.Small
open LedgerRules.HostCore List
abbrev Wd := List Nat
/-- the tag's length, then the words with their lengths: injective in the words -/
def hsh (t : String) (l : List Wd) : Wd := t.length :: l.flatMap fun x => x.length :: x
/-- a plan: txid, input -/
abbrev Pn := Nat × Nat
/-- a block: units, notes made, plans mined -/
abbrev Bl := Nat × List Nat × List Pn
/-- a form: txid, anchor, fee -/
abbrev Fo := Nat × Wd × Nat
def aim (l : Nat) : Option (Nat × Bool) → Nat | some (n, true) => n | _ => l / 8 * 8
def up (u f : Nat) : Bool := 100 ≤ u && 0 < f && f ≤ 4
@[reducible] def env : Env where
  I := Wd; B := Bl; K := Unit; N := Nat; P := Pn; A := Array Wd; F := Fo; Act := Pn
  G := Nat; Wi := Fo; Hx := Wd × Wd × Wd × Nat; Raw := Bl; Ro := Unit; Cd := Nat; Pt := Unit; Rq := Pn; Sh := Unit; J := Unit; X := Unit; Rd := Unit
  gen := []; hash := hsh; num := List.sum; saltOf _ c := c
  tag _ := []; scan _ b := b.2.1; nid n := [n]; hit _ b n := b.2.2.any (·.2 == n); txids b := b.2.2.map ([·.1])
  ins p := [[p.2]]; txid p := [p.1]; till _ := 48; lives _ l := l ≤ 48; may _ f l n := n ≤ l && f.all (· == n)
  hd := id; work _ _ := true; read _ b _ := some b; units := (·.1); known _ := true; stream := false; thin _ _ b := b
  ok _ _ _ _ := true; fits _ _ l := l.length ≤ 1; count _ := 1; aid x := [x.1]; again _ := false; deleg _ := false; key _ _ _ _ := none
  ready _ _ _ _ _ := true; parked _ _ _ _ _ := false
  build _ _ _ x ins _ _ := ins.head?.map (x.1, ·); same _ x := x; redo _ _ := none
  prove a _ _ p sg fee n := if sg = [(0, p.1)] then a[n - 1]?.map (p.1, ·, fee) else none
  anc f := f.2.1; is w f := w == f; job _ _ _ _ := ()
  fee0 _ _ _ _ _ := 1; retry _ f us l s _ := if l < s + 4 then .wait else if up (us.headD 0) f then .bump (2 * f) else .resend
  aim l _ := aim l; leave l _ v n := n == aim l v
  due t n z := max t n + z % 90000; via n _ := n; fin := 100; wait := 4; slack := 7500; gap := 600000
  n := 1; accts := 1; me := 0; ros1 _ := none; ros2 r _ := r; t _ := 1; fit _ _ := false; keysR _ := (); keys1 _ := some ()
  place _ := 0; acct _ := 0; src _ := 0; cdAcct := id; need _ _ := 1; quorum _ := none; rounds _ := false; round _ _ _ _ := ()
  req _ _ p _ _ := p; good _ _ p _ _ g := g == p.1; addr _ _ _ _ _ := none
  x0 := (); side _ _ _ _ _ _ _ _ := ((), []); lend _ := false; eqv p x := p.1 == x.1; kin _ _ := false
/-- file 5 of plan 7, which spends note 1, signed -/
def q0 : env.Q := { rid := [5], aid := [7], plan := (7, 1), sigs := [(0, 7)], sent := 8, deleg := false }
def vw (v : View env.sys) : Bool := v.due q0 && 8 ≤ v.chain.length && v.ids.size == v.chain.length && v.ancs.size == v.chain.length
theorem vw_le {v} (h : vw v = true) : v.due q0 = true ∧ 8 ≤ v.chain.length ∧ v.chain.length ≤ 48 ∧ v.ids.size = v.chain.length ∧ v.ancs.size = v.chain.length := by
  simp only [vw, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h; refine ⟨a, b, ?_, c, d⟩
  simp only [View.due, View.void, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at a; exact a.2.2
def win : Win env where
  K := (); r := [5]; aid := [7]; p := (7, 1); l0 := 8; d := 0
  Vw v := vw v = true; Ora a v := a = v.ancs; Rid _ := True; J j x := ∃ s t, j = hsh "job" [s, x, t]; Tx w := w.1 = 7
  inj := by
    rintro _ x ⟨s, t, rfl⟩ ⟨s', t', e⟩; simp only [hsh, flatMap_cons, cons_append, cons.injEq, true_and] at e
    have e := (append_inj e.2 e.1).2; simp only [cons.injEq] at e; exact (append_inj e.2 e.1).1.symm
  oth := by
    intro a k ch y sg fee an f w p i t; have i : w = f := eq_of_beq i; subst i; simp only at p; split at p
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 p; exact congrArg ([·]) t
    · cases p
  due := by rintro v ⟨⟩ h ⟨⟩; exact ⟨(vw_le h).1, (vw_le h).2.1, (vw_le h).2.2.1⟩
/-- nothing sent, or a form at fee t on anchor n of this chain -/
def Lst (t : Nat) (v : View env.sys) (x : Option Nat × Option (Fo × Nat × Wd) × Nat) : Prop := t = 0 ∧ x = (none, none, 0) ∨
  t ≠ 0 ∧ ∃ n w i, n ≠ 0 ∧ n ≤ v.chain.length ∧ x = (some n, some (w, n, i), t) ∧ v.ids[n - 1]? = some i
theorem Lst.up {t a b x} (h : Lst t a x) (e : Ext a b) : Lst t b x := h.imp_right (.imp_right fun ⟨n, w, i, p, q, r, s⟩ => ⟨n, w, i, p, Nat.le_trans q e.1.length_le, r, (e.2 _ (by omega)).1.trans s⟩)
theorem Lst.prev {t} {k : St env.sys} {q : env.Q} (h : Lst t k.v q.his) : t = 0 ∧ q.first = none ∧ prev k q = none ∧ q.fee = 0 ∨
    t ≠ 0 ∧ q.fee = t ∧ ∃ n, n ≠ 0 ∧ n ≤ k.v.chain.length ∧ q.first = some n ∧ prev k q = some (n, true) := by
  rcases h with ⟨z, e⟩ | ⟨z, n, w, i, a, b, e, s⟩ <;> simp only [Prod.mk.injEq] at e
  · exact .inl ⟨z, e.1, by simp [ConsentProgram.prev, e], e.2.2⟩
  · exact .inr ⟨z, e.2.2, n, a, b, e.1, by simp [ConsentProgram.prev, e, s]⟩
theorem try_eq {t} {k : St env.sys} {q : env.Q} (h : Lst t k.v q.his) : try' k q = if k.v.chain.length < q.sent + 4 then .wait else
    if up (((k.v.chain.take (k.v.chain.length - q.sent)).map (·.1)).foldl max 0) q.fee then .bump (2 * q.fee) else .resend := by
  unfold try'; dsimp only; rw [if_neg (by rcases h.prev with b | ⟨-, -, _, -, -, -, b⟩ <;> simp [b])]; rfl
def law : win.Law where
  Ext := Ext; Sg l := l = [(0, 7)]; Fee f := f ≠ 0; Lst := Lst; rk t l := if t = 0 then 6 - l / 8 else 0
  Slack v f := (∀ y ∈ v.chain.head?, y.1 < 100) ∨ 4 < f; Mk _ w := w.1 = 7
  refl _ := ⟨suffix_rfl, fun _ _ => ⟨rfl, rfl⟩⟩; trans := Ext.trans; len e := e.1.length_le; up a b _ := a.up b
  anti l := by split <;> omega
  one := ⟨rfl, rfl, fun _ => rfl, trivial, rfl⟩
  time := ⟨fun t n z => by dsimp only; split <;> omega, by decide, by decide⟩
  fee := ⟨fun _ _ _ => Nat.one_ne_zero, (· rfl), by rintro t v _ (⟨z, rfl⟩ | ⟨z, _, _, _, _, _, rfl, _⟩); exact ⟨.inl ⟨rfl, rfl⟩, (absurd z ·)⟩; exact ⟨.inr z, fun _ => ⟨rfl, rfl⟩⟩⟩
  form := fun {t a fee k q} u o h _ s f => by
    obtain ⟨-, u1, u2, -, u3⟩ := vw_le u; cases o
    have n : aim k.v.chain.length (prev k q) ≠ 0 ∧ aim k.v.chain.length (prev k q) ≤ k.v.chain.length := by
      rcases h.prev with b | ⟨-, -, _, b1, b2, -, b⟩; rw [b.2.2.1, aim]; omega; nofun; rw [b]; exact ⟨b1, b2⟩
    have e := Array.getElem?_eq_getElem (xs := k.v.ancs) (i := aim k.v.chain.length (prev k q) - 1) (by omega)
    exact ⟨n.1, _, (if_pos s).trans (congrArg (Option.map _) e), e⟩
  stay := fun {t j k q} u v e h r => by
    obtain ⟨-, u1, u2, -⟩ := vw_le u; obtain ⟨-, v1, v2, -⟩ := vw_le v; have l := e.1.length_le
    rcases h.prev with ⟨rfl, a, b, -⟩ | ⟨z, -, n, a, b, c, d⟩ <;> rcases (h.up e).prev with ⟨y, -, f, -⟩ | ⟨y, -, m, -, -, f, g⟩ <;> try contradiction
    · simp only [ite_true] at r; simp only [a, b, f, aim]; exact ⟨by simp; omega, by simp; omega, (e.2 _ (by omega)).2⟩
    · cases c.symm.trans f; simp only [c, d, g, aim]; exact ⟨by simp, by simp; omega, (e.2 _ (by omega)).2⟩
  retry := fun {t k q} u h e => by
    have T := try_eq h; split at T; rw [T]; assumption; split at T <;> rw [T] <;> rename_i n z <;> simp only [up, Bool.and_eq_true, decide_eq_true_eq] at z
    · refine ⟨by omega, by omega, by omega, fun j v x => ?_⟩
      have ln := x.1.length_le; rw [try_eq (h.up x), if_neg (by omega), if_pos]; simp only [up, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨Nat.le_trans z.1.1 (mx_le.2 fun y m => mx_le.1 (Nat.le_refl _) y ?_), z.1.2⟩, z.2⟩
      obtain ⟨s, x⟩ := x.1; rw [← x, length_append, Nat.add_sub_assoc (by omega), take_length_add_append, map_append]; exact mem_append_right _ m
    · refine fun i => ⟨by omega, ?_⟩; have f := (h.prev.resolve_left (i ·.1)).2.1; refine (Nat.lt_or_ge 4 t).symm.imp_left fun g y m => Nat.lt_of_not_le fun w => z ⟨⟨Nat.le_trans w (mx_le.1 (Nat.le_refl _) _ (mem_map_of_mem ?_)), by omega⟩, by omega⟩
      obtain ⟨s, x⟩ := head?_eq_some_iff.1 m; rw [x] at n ⊢; rw [show (y :: s).length - q.sent = s.length - q.sent + 1 by simp at n ⊢; omega]; exact mem_cons_self
  sent := fun {t n fee w k q} u h lv my z f => by
    obtain ⟨-, -, -, u, -⟩ := vw_le u; simp only [Bool.and_eq_true, decide_eq_true_eq] at my
    exact .inr ⟨f, n, w, k.v.ids.getD (n - 1) [], z, my.1, by have := my.2; cases e : q.first <;> simp_all, by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl⟩
/-- twelve full blocks; note 1 comes in the first -/
def core : Option (St env.sys) := ((boot (S := env.sys) () none).adopt 0 ((range 12).map fun i => (⟨[i + 1], if i = 0 then [] else [i], [100 + i], 900 + i⟩, fun _ => some (100, if i = 0 then [1] else [], []))) 1000).map (·.act (hsh "rid" [[5], [7]]))
def ctx : Ctx env := ⟨1000000, 1000000, [3], ((range 12).map ([100 + ·])).toArray⟩
/-- another file, of plan 8 -/
def q2 : env.Q := { q0 with rid := [6], aid := [8], plan := (8, 2), sigs := [] }
def st (q : env.Q) : State env := { load := fun _ => none, en := .start none, cards := [(0, 0)], core, pend := [q2, q], x := () }
/-- the file after a release at length 8, on anchor 8, at fee 1 -/
def q1 : env.Q := { q0 with fee := 1, first := some 8, last := some ((7, [107], 1), 8, [8]) }
theorem on : ∃ k, core = some k ∧ (∀ q, (st q).on ctx = some k) ∧ vw k.v = true ∧ ctx.a = k.v.ancs ∧ k.v.chain.length = 12 ∧ k.v.ids[7]? = some [8] ∧ Armed win k := by
  have : core.any (fun k => (k.fresh 1000 && vw k.v) && (ctx.a == k.v.ancs && k.v.chain.length == 12 && k.v.ids[7]? == some [8]) && (@lookup _ _ instBEqOfDecidableEq (hsh "rid" [[5], [7]]) k.armed).any (8 ≤ ·)) = true := by decide +kernel
  obtain ⟨k, e, h⟩ := (Option.any_eq_true ..).1 this; simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩, f⟩, g⟩ := h
  exact ⟨k, e, fun _ => Option.filter_eq_some_iff.2 ⟨e, Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨a, rfl⟩, rfl⟩⟩, b, c, d, f, rfl, g⟩
/-- the hypotheses of care_me hold together, before the first release (top 0) and after it (top 1) -/
theorem tracked : ∀ x ∈ [(0, q0), (1, q1)], ∃ k φ, Trk win (st x.2) x.2 none ∧ Amb win ctx (st x.2) ∧ (st x.2).on ctx = some k ∧ ctx.arr = ctx.now ∧ ctx.now = 1000 * 1000 ∧
    Sh law (· = [(0, 7)]) x.1 k.v ctx.now x.2 none φ := by
  obtain ⟨k, e, o, v, a, l, i, r⟩ := on
  have m q : Amb win ctx (st q) := fun j u => by cases (o q).symm.trans u; exact ⟨v, a, fun _ _ => ⟨_, _, rfl⟩⟩
  simp only [forall_mem_cons]
  exact ⟨⟨k, _, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, forall_mem_cons.2 ⟨fun _ => nofun, forall_mem_singleton.2 (absurd rfl ·)⟩, nofun, ⟨k, e, r⟩, rfl⟩, m _, o _, rfl, rfl,
      .idle (n := 12) ⟨v, .inl ⟨rfl, rfl⟩, nofun, rfl, rfl, nofun⟩ rfl (by omega) (.inl rfl)⟩,
    ⟨k, _, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, forall_mem_cons.2 ⟨fun _ => nofun, forall_mem_singleton.2 (absurd rfl ·)⟩, nofun, ⟨k, e, r⟩, rfl⟩, m _, o _, rfl, rfl,
      .idle (n := 12) ⟨v, .inr ⟨nofun, 8, _, _, nofun, by omega, rfl, i⟩, nofun, rfl, rfl, by rintro _ ⟨⟩; rfl⟩ rfl (by omega) (.inr (Nat.le_refl _))⟩, nofun⟩
/-- the program then asks for a proof on anchor 8: at fee 1, and at fee 2 after four full blocks -/
theorem makes : ∀ x ∈ [(1, q0), (2, q1)], (care ctx x.2 (st x.2)).2.any (fun | .make _ _ n f .. => n == 8 && f == (7, [107], x.1) | _ => false) = true := by decide +kernel
end LedgerRules.ConsentProgram.PressSources.Small
#print axioms LedgerRules.ConsentProgram.PressSources.Small.tracked
#print axioms LedgerRules.ConsentProgram.PressSources.Small.makes
