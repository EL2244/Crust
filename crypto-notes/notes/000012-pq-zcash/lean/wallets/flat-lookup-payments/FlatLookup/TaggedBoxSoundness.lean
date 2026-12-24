import FlatLookup.FlatModel
import LedgerRules.DefaultMemoEnds
/-! FL by itself: the tagged box, round trips, what the check gives, soundness, kind 0. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.FL
open List Safe PS
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : FL W} {kd : Nat} {au vr ik k : W} {b : Body W} {h : Hd W} {g : Got W} {ys : List (Payee W)} {q : SReq W}
  {y : Payee W} {n : Note W} {p a : Nat} {prs : List (W × W)} {e : List W}
variable (o) in
/-- PS.Law without g > 0 -/
structure Lw (X : PS W) : Prop where
  xor : ∀ a k, X.xor (X.xor a k) k = a
  un : ∀ n : Nat, n < 2 ^ 256 → X.un (o.num n) = n
  ver : X.ver < 128
theorem Lw.law {X : PS W} (L : Lw o X) : PS.Law o { X with g := 1 } := ⟨L.xor, L.un, Nat.one_pos, L.ver⟩
theorem Lw.mm {X : PS W} (L : Lw o X) {r ks l} : X.mask o r ks (X.mask o r ks l) = l := mask_mask L.law
theorem Lw.up {X : PS W} (L : Lw o X) {v j p} (a : j < 2 ^ 128) (b : p < 2 ^ 64) : X.unpack (pack o v j p) = (v, j, p) := unpack_pack L.law a b
theorem Lw.lt {X : PS W} (L : Lw o X) {es} (h : Ln o P X au vr es y n p) : y.a.j < 2 ^ 128 := by
  have := L.ver; have := h.j; split at this <;> simp only [has, inner, beq_iff_eq] at this <;> omega
theorem Lw.opn {X : PS W} (L : Lw o X) {es who} (h : Ln o P X au vr es y n p) (pl : p < 2 ^ 64) (pr : prs[p]? = some (n.cm o, n.psi))
    (w : who y.a.j (n.cm o) = some (y.a.pk, hr o y.a.ek y.a.pk)) : X.opn o P prs y.r (X.entry o k y n p) who = some ⟨n, y.a.j, X.fp o y.a, y.text⟩ := by
  have e : ((X.entry o k y n p).drop 5).take (1 + X.t) = X.mask o 3 [y.r, o.H DomainTagNumber.sc (X.ct (X.entry o k y n p))] (pack o n.v y.a.j p :: y.text) := by
    rw [ct_entry h.t]; simp only [PS.entry, drop_succ_cons, append_assoc]
    rw [drop_left' (by rfl), take_left' (by simp [mask_len, h.t]; omega)]
  have f : note o y.a.pk n.psi y.r (X.fpOf o y.a.j y.a.pk (hr o y.a.ek y.a.pk)) n.v y.text (hr o y.a.ek y.a.pk) = n := h.nt.symm
  simp only [PS.opn, e, L.mm, L.up (L.lt h) pl, pr, w, f, Option.bind_eq_bind, Option.bind_some, beq_self_eq_true, Bool.or_true, guard, ite_true]; rfl
theorem ents_pos (z : kd ≠ 0) : F.ents o P kd h = F.ents o P 1 h := by rw [ents, beq_eq_false_iff_ne.2 z]; rfl
theorem ents_sub {i} (l : kd ≤ i) : F.ents o P i h ⊆ F.ents o P kd h := fun _ m => (Nat.eq_zero_or_pos kd).elim (fun z => z ▸ mem_filter.2 ⟨(mem_filter.1 m).1, rfl⟩)
  fun z => by rwa [ents_pos (by omega)] at m ⊢
theorem tg_lt {f} : F.tg o f k h a < 2 ^ 64 := Nat.mod_lt _ (by decide)
theorem pt_lt : F.pt o P vr h a < 2 ^ 64 := Nat.mod_lt _ (by decide)
theorem ite_lt {c : Prop} [Decidable c] {f i} : (if c then F.pt o P vr h a else F.tg o f k h i) < 2 ^ 64 := by split; exact pt_lt; exact tg_lt
theorem ct_set {w} : F.X.ct (e.set 5 w) = F.X.ct e := drop_set_of_lt (by omega)
theorem un_setB (L : Lw o F.X) {x t} (l : 5 < e.length) (u : t < 2 ^ 64) : F.X.un ((setB o e x t).getD 5 (zero o)) = x % 2 ^ 192 + 2 ^ 192 * t := by
  rw [setB, getD_eq_getElem?_getD, getElem?_set_self l, Option.getD_some, L.un _ (by omega)]
theorem top_setB (L : Lw o F.X) {x t} (l : 5 < e.length) (u : t < 2 ^ 64) : F.top o (setB o e x t) = t := by rw [top, un_setB L l u]; omega
theorem five : 5 < (F.X.entry o k y n p).length := by simp [PS.entry, mid, mask]
theorem issue_ok (l : kd < 8) {z} : F.X.has (F.issue o kd ik z) = true ∧ kind (F.issue o kd ik z) = kd := by simp only [has, issue, kind, beq_iff_eq]; omega
theorem cks_nil : cks P [] = true := rfl
variable (o P F) in
/-- what a line of the check tested -/
structure Lf (kd : Nat) (au vr : W) (h : Hd W) (y : Payee W) (n : Note W) (p : Nat) : Prop where
  ln : Ln o P F.X au vr [F.X.entry o (F.X.key o vr 1 0) y n p] y n p
  mem : ∃ a, (F.entry o P vr h y n p a, a) ∈ F.ents o P (kd + if y.own then 0 else kind y.a.j) h
  w : n.v.toNat < 2 ^ 51 ∧ p < 2 ^ 13
  kn : y.own = true ∨ kind y.a.j < F.kn h.branch
theorem unbox_entry (L : Lw o F.X) (t : Lf o P F kd au vr h y n p) : F.unbox o y.r (F.entry o P vr h y n p a) = F.X.entry o (F.ovk o vr) y n p := by
  have := L.lt t.ln; have := t.w
  simp only [unbox, entry, un_setB L five ite_lt]
  simp only [setB, bp, ct_set, set_set]
  rw [Nat.xor_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_mod, ← Nat.xor_mod_two_pow, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.mod_eq_of_lt (b := 2 ^ 192) (by omega),
    show (n.v.toNat + 2 ^ 51 * p + 2 ^ 64 * y.a.j) % 2 ^ 51 = n.v.toNat by omega, show (n.v.toNat + 2 ^ 51 * p + 2 ^ 64 * y.a.j) / 2 ^ 64 = y.a.j by omega,
    show (n.v.toNat + 2 ^ 51 * p + 2 ^ 64 * y.a.j) / 2 ^ 51 % 2 ^ 13 = p by omega, UInt64.ofNat_toNat, ct_entry t.ln.t]
  simp only [PS.entry, mid, mask, mapIdx_cons, cons_append, nil_append, set_cons_succ, set_cons_zero]
theorem pl_entry (L : Lw o F.X) (t : y.text.length = F.X.t) (j : y.a.j < 2 ^ 128) (l : p < 2 ^ 128) : F.pl o vr (F.entry o P vr h y n p a) = p := by
  rw [pl, show F.X.ct (F.entry o P vr h y n p a) = _ from ct_set.trans (ct_entry t)]
  exact (congrArg (F.X.plc o · _) (L.xor ..)).trans ((congrArg _ (halves L.law (half_lt j) (half_lt l)).2).trans half_half)
variable (on : ∀ c, P.off c = false)
include on
theorem cks_cons {c v l} : cks P ((c, v) :: l) = true ↔ v = true ∧ cks P l = true := by simp [cks, on]
theorem shw_spec {A d sd c en j r} (e : F.shw o P kd A d sd c en j = some r) : F.X.has j = true ∧ kind j = kd ∧ r.1 = F.adr o P kd (c.avk o d sd) (c.view o sd) j ∧
    r.2 = F.X.fp o r.1 ∧ c.ok o P d sd en = true ∧ kd < F.kn P.branch ∧ DefaultFormat.lim o P A c = true := by
  obtain ⟨u, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
  simp only [Bool.and_eq_true, cks_cons on, beq_iff_eq] at u
  exact ⟨u.1.2.1, u.1.2.2.1, rfl, rfl, u.1.1, of_decide_eq_true u.1.2.2.2.1, u.2⟩
theorem line_iff {x l} : F.line o P kd au vr ys h x = some l ↔ ∃ y, ys.find? (F.X.fits o x.1) = some y ∧ Lf o P F kd au vr h y x.1 x.2 ∧ l = face o F.X y := by
  simp only [line, on, cks_cons on, cks_nil, pays, Bool.false_or, and_true, Bool.and_eq_true, beq_iff_eq, any_eq_true, Option.bind_eq_bind, decide_eq_true_eq,
    Option.bind_eq_some_iff, gd, Option.pure_def, Option.some.injEq, Bool.or_eq_true, Bool.not_eq_true']
  exact exists_congr fun y => and_congr_right fun e => ⟨fun ⟨_, ⟨⟨⟨a, b⟩, c⟩, d, ⟨u, f, f'⟩, g, v, w⟩, h⟩ =>
      ⟨⟨⟨a, b, ⟨c, d⟩, beq_iff_eq.1 (show F.X.fits o x.1 y = true from find?_some e), .head _, fun k => g.resolve_left (by simp [k])⟩, ⟨u.2, f' ▸ f⟩, v, w⟩, h.symm⟩,
    fun ⟨⟨⟨a, b, ⟨c, d⟩, _, _, g⟩, ⟨_, f⟩, v, w⟩, h⟩ => ⟨(), ⟨⟨⟨a, b⟩, c⟩, d, ⟨_, f, rfl⟩, by cases k : y.own; exact .inl rfl; exact .inr (g k), v, w⟩, h.symm⟩⟩
theorem chk_iff {ls} : F.chk o P kd ys au vr q = some ls ↔ ∃ l, (q.plain = true ∧ kd < F.kn q.hd.branch) ∧ (∀ n, q.chg o P = some n → ∃ y, F.X.mine o P au vr (F.sH o q.hd) = some y ∧ y.2.1 = n) ∧
    (F.ents o P kd q.hd ≠ [] ∧ (kd = 0 ∨ (q.chg o P).isSome = true) ∧ (q.chg o P = none ∨ F.mark o q.hd = F.mk0 o P kd vr q.hd ∧ F.tagsOk o P au vr ys q = true)) ∧
      l.length = (q.outsAt P).length ∧
    (∀ x ∈ (q.outsAt P).zip l, if F.X.isMine o P au vr (F.sH o q.hd) x.1.1 then x.2 = kept o else if Vs.void o P x.1.1 then x.2 = Vs.blank o else
      F.line o P kd au vr ys q.hd x.1 = some x.2) ∧ ls = l ++ (q.chg o P).toList.map fun _ => kept o := by
  simp only [chk, cks_cons on, cks_nil, pays, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, mapM_zip, Option.pure_def, Option.some.injEq, and_true, Option.all_eq_true,
    Option.any_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, all_eq_true, any_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true', isEmpty_eq_false_iff, ← or_and_left,
    decide_eq_true_eq, Option.isNone_eq_false_iff]
  have k {a b : Prop} [Decidable a] [Decidable b] {s t u : ChainCircuits.Shown W} {w} : (if a then some s else if b then some t else w) = some u ↔
      if a then u = s else if b then u = t else w = some u := by
    split; exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩; split; exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩; rfl
  exact ⟨fun ⟨_, ⟨⟨b, c, m⟩, n⟩, l, ⟨d, e⟩, g⟩ => ⟨l, ⟨b, n⟩, c, m, d, fun x u => k.1 (e x u), g.symm⟩, fun ⟨l, b, c, m, d, e, g⟩ => ⟨(), ⟨⟨b.1, c, m⟩, b.2⟩, l,
    ⟨d, fun x u => k.2 (e x u)⟩, g.symm⟩⟩
section
variable (L : Lw o F.X) (t : Lf o P F kd au vr h y n p) (pr : prs[p]? = some (n.cm o, n.psi))
include L t pr
theorem both : let e := F.entry o P vr h y n p a; let c := F.X.enc y.a.ek.tail (o.H DomainTagNumber.sm [F.ovk o vr, F.X.fp o y.a, n.cm o, o.num p])
    F.out o P (F.ovk o vr) prs e = some ⟨n, y.a.j, F.X.fp o y.a, y.text⟩ ∧ ∀ ik pkOf ek, y.a.ek = F.X.tau o ik y.a.j y.a.pk :: ek → pkOf y.a.j y.a.pk = some y.a.pk →
      F.fin o P ik pkOf prs e (pad o 5 0 [c.2, o.H DomainTagNumber.se y.a.ek.tail, o.H DomainTagNumber.sc c.1]) ek y.a.j = some ⟨n, y.a.j, F.X.fp o y.a, y.text⟩ := by
  intro e c
  have pl : p < 2 ^ 64 := by have := t.w; omega
  have f {who} (w : who y.a.j (n.cm o) = some (y.a.pk, hr o y.a.ek y.a.pk)) : F.opn o P prs y.r e who = some ⟨n, y.a.j, F.X.fp o y.a, y.text⟩ := by
    rw [opn, unbox_entry L t]; exact L.opn t.ln pl pr w
  have ec : F.X.ct e = c.1 := ct_set.trans (ct_entry t.ln.t)
  generalize hk : pad o 5 0 [c.2, o.H DomainTagNumber.se y.a.ek.tail, o.H DomainTagNumber.sc c.1] = k
  have a0 : F.X.plc o k e = p := by subst hk; exact (congrArg _ (halves L.law (half_lt (L.lt t.ln)) (half_lt (by omega))).2).trans half_half
  have a1 : F.X.rOf o k (n.cm o) e = y.r := by subst hk; exact L.xor ..
  have a3 : F.X.pkIn o k (n.cm o) e = y.a.pk := by subst hk; exact L.xor ..
  have a2 : e.getD 2 (F.ovk o vr) = F.X.xor k (pad o 1 0 [F.ovk o vr, o.H DomainTagNumber.sc c.1]) := by subst hk; rfl
  have a4 : e.getD 4 (F.ovk o vr) = F.X.xor (hr o y.a.ek y.a.pk) (pad o 2 0 [F.ovk o vr, o.H DomainTagNumber.sc c.1, n.cm o]) := rfl
  refine ⟨?_, fun ik pkOf ek u v => ?_⟩
  · simp only [out, told, ec, a2, a4, L.xor, a0, pr, a1, a3, Option.bind_eq_bind, Option.bind_some]; exact f (by simp)
  · simp only [fin, a0, pr, a3, v, Option.filter_some, beq_self_eq_true, Bool.or_true, ite_true, ← u, a1, Option.bind_eq_bind, Option.bind_some]; exact f (by simp)
end
/-- the payee's reader opens the entry that the check recomputed, unless decapsulation under the scope's key fails -/
theorem recv_entry (L : Lw o F.X) (t : Lf o P F kd au vr b.toHd y n p) (pr : b.pairs[p]? = some (n.cm o, n.psi)) {pkOf} (hj : F.X.has y.a.j = true)
    (ek : y.a.ek = F.X.tau o ik y.a.j y.a.pk :: F.X.ek (F.X.dk o ik (F.scope o (kind y.a.j) ik y.a.j))) (pk : pkOf y.a.j y.a.pk = some y.a.pk) :
    F.recv o P (kind y.a.j) ik pkOf b (F.entry o P vr b.toHd y n p a, a) (F.scope o (kind y.a.j) ik y.a.j) = some ⟨n, y.a.j, F.X.fp o y.a, y.text⟩ ∨
    F.X.Fails (F.X.dk o ik (F.scope o (kind y.a.j) ik y.a.j)) (o.H DomainTagNumber.sm [F.ovk o vr, F.X.fp o y.a, n.cm o, o.num p]) := by
  refine (Decidable.em _).imp_left fun c => ?_
  have e1 : F.X.ek (F.X.dk o ik (F.scope o (kind y.a.j) ik y.a.j)) = y.a.ek.tail := by rw [ek]; rfl
  rw [e1] at c
  have f := (both (a := a) on L t pr).2 ik pkOf _ ek pk
  have ec : F.X.ct (F.entry o P vr b.toHd y n p a) = _ := ct_set.trans (ct_entry t.ln.t)
  have a0 {z} : F.X.un ((F.entry o P vr b.toHd y n p a).headD z) % 2 ^ 128 = _ := (halves L.law (half_lt (L.lt t.ln)) (half_lt (by have := t.w; omega))).1
  have ow : y.own = false := Bool.eq_false_iff.2 fun w => by have := t.ln.j; rw [w, ite_eq_left rfl, has_out hj] at this; cases this
  have tp : (kind y.a.j == 0 || F.top o (F.entry o P vr b.toHd y n p a) == F.tg o false (F.tk o y.a.ek.tail) b.toHd a) = true := by
    rw [entry, top_setB L five ite_lt, ow]; cases kind y.a.j == 0; exact beq_self_eq_true _; rfl
  simp only [recv, on, e1, ec, tp, c.1, c.2, a0, half_half, hj, Option.bind_eq_bind, Option.bind_some, beq_self_eq_true, Bool.or_true, Bool.or_false, Bool.and_self, guard,
    ite_true, Option.pure_def] at f ⊢
  exact f
theorem fin_set {pkOf ek j} (u : F.fin o P ik pkOf prs e k ek j = some g) : ∃ w, F.X.fin o P ik pkOf prs (e.set 5 w) k ek j = some g := by
  obtain ⟨x, a, u⟩ := Option.bind_eq_some_iff.1 u
  obtain ⟨pk, c, u⟩ := Option.bind_eq_some_iff.1 u
  have s (w i z) (l : 5 ≠ i) : (e.set 5 w).getD i z = e.getD i z := by simp only [getD_eq_getElem?_getD, getElem?_set_ne l]
  obtain ⟨w, ew⟩ : ∃ w, F.unbox o (F.X.rOf o k x.1 e) e = e.set 5 w := ⟨_, rfl⟩
  refine ⟨w, Option.bind_eq_some_iff.2 ⟨x, by cases e <;> exact a, Option.bind_eq_some_iff.2 ⟨pk, ?_, ?_⟩⟩⟩
  · rw [pkIn, s _ _ _ (by decide)]; exact c
  · dsimp only; rw [rOf, s _ _ _ (by decide), ← ew]; exact u
theorem recv_some {pkOf e i} (u : F.recv o P kd ik pkOf b e i = some g) : (kd ≠ 0 → F.top o e.1 = F.tg o false (F.tk o (F.X.ek (F.X.dk o ik i))) b.toHd e.2) ∧
    F.scope o kd ik g.j = i ∧ (F.X.has g.j = true ∧ kind g.j = kd) ∧ (∃ u, pkOf g.j u = some g.nt.pk) ∧
    (∃ r, Opens o F.X b.pairs g r (hr o (F.X.tau o ik g.j g.nt.pk :: F.X.ek (F.X.dk o ik i)) g.nt.pk)) ∧ (F.q kd = F.X.g → ∃ w, F.X.recv o P ik pkOf b.pairs (e.1.set 5 w) i = some g) := by
  simp only [recv, PS.recv, ct_set, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.false_or, Bool.or_false, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true] at u ⊢
  obtain ⟨_, t, _, c, u⟩ := u
  obtain ⟨w, u⟩ := fin_set on u
  obtain ⟨v, a, d⟩ := fin_some on u
  refine ⟨t.resolve_left, v ▸ c.1.1.1, v ▸ ⟨c.1.1.2, c.2⟩, a, ⟨_, d⟩, fun z => ⟨w, (), ?_⟩⟩
  rw [PS.scope, ← z]; obtain ⟨_ | _, _⟩ := e <;> exact ⟨c.1, u⟩
/-- a receipt names one address of the account in full, kind and key included (one reading: PS.one_reading) -/
theorem reads_sound {e} (u : g ∈ F.reads o P kd (F.ik o vr) (pkJ o P au vr) b e) : (F.X.has g.j = true ∧ kind g.j = kd) ∧ g.nt.pk = (pakV o au vr g.j).pk o P ∧
    g.fp = F.X.fp o (F.adr o P kd au vr g.j) ∧ ∃ r, Opens o F.X b.pairs g r (hr o (F.adr o P kd au vr g.j).ek g.nt.pk) := by
  obtain ⟨i, _, u⟩ := mem_filterMap.1 u
  obtain ⟨_, rfl, a, ⟨_, v⟩, ⟨r, c⟩, _⟩ := recv_some on u
  have v := (Option.some.inj v).symm
  exact ⟨a, v, c.2.1.trans (by rw [v]; rfl), r, by simp only [adr, ← v]; exact c⟩
theorem mem_scan : g ∈ F.scan o P kd au vr b ↔ g ∈ F.incoming o P kd (F.ik o vr) (pkJ o P au vr) b ∨ (kd ≠ 0 → F.marked o P au vr b = true) ∧ g ∈ F.own o P kd au vr b := by
  simp only [scan, on, mem_eraseDups, mem_append, mem_ite_nil_right, Bool.or_false, Bool.or_eq_true, beq_iff_eq, Decidable.or_iff_not_imp_left (a := kd = 0)]
/-- Scan gives only notes of the account that the body files -/
theorem scan_sound (u : g ∈ F.scan o P kd au vr b) : g.nt.pk = (pakV o au vr g.j).pk o P ∧ g.nt.cm o ∈ b.leaves := by
  have f {r s} (c : Opens o F.X b.pairs g r s) : g.nt.cm o ∈ b.leaves := mem_append_left _ (mem_map.2 ⟨_, c.2.2.2, rfl⟩)
  obtain u | ⟨_, u⟩ := (mem_scan on).1 u
  · obtain ⟨_, _, u⟩ := mem_flatMap.1 u
    exact let ⟨_, a, _, _, c⟩ := reads_sound on u; ⟨a, f c⟩
  obtain u | u := mem_append.1 u
  · obtain ⟨u, v⟩ := mem_filter.1 u
    obtain ⟨_, _, u⟩ := mem_filterMap.1 u
    obtain ⟨_, _, u⟩ := Option.bind_eq_some_iff.1 u
    simp only [on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at v
    exact let ⟨_, _, c⟩ := opn_some on u; ⟨v.2, f c⟩
  · exact PS.scan_sound (b := F.sB o b) on (PS.mem_scan.2 (.inr (.inr u)))
end LedgerRules.ChainCircuits.FL
#print axioms LedgerRules.ChainCircuits.FL.recv_entry
#print axioms LedgerRules.ChainCircuits.FL.scan_sound
