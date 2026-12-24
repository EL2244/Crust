import FeeChannel.TagReader
import FeeChannel.PayerSide
/-! On bytes. First: tau' = F_ck(nu_1) fills the first 8 bytes of the idle thin slot (0 B more); if f >= 1 is filed or the slot's text has 512 B, the parser shows
    those bytes as one more, empty entry. Second: not thin and no fat payee means 512 B of filler text. Thin with id != 0 keeps the own entry. The proofs follow runs_strict and lead_one. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 400
namespace LedgerRules.ChainCircuits
open List
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Au : Auth)
namespace PS
variable (Y : PS W)
def virt (r : Nat) : Fat W := ⟨r, 0, 0, 0, zero o, zero o, [], (0, []), []⟩
def parseO (h : Hd W) : Option (Memo W) := (Y.parseF o h).map fun m => { m with fat := m.fat ++ if m.fat = [] ∧ m.bx.2.length ≠ 16 then [] else [virt o (m.p + 2 ^ 16 * (m.bx.1 % 2 ^ 48))] }
end PS
namespace FeePay
open PS (pad)
variable (X : FeePay W)
def tagged : FeePay W := { X with prs := X.parseO o }
def evs (ys : List (PyF W)) : List (W × W × Ev W) := ys.filterMap fun y => y.how.getRight?.map (y.pk, y.dg, ·)
def fil (vr : W) (q : SReq W) (l : List (GoF W × Nat × (AdF W ⊕ Ev W))) : List (Fat W) := let k := X.ck o vr; let z := zero o; let s := X.order o k l
  if l.any (·.2.2.isRight) ∧ q.hd.coin ≠ 0 then
    [⟨X.tag o k (X.cut 8 (N o q.hd (s.length + 1))), 0, 0, 0, z, z, [z, z], (0, .replicate ((s.head?.map (·.1.1.bx.2.length)).getD 0) z), .replicate X.len z⟩] else []
def wantT (t : Nat) (tl : List (Fat W)) (au vr : W) (q : SReq W) (w : U) (c : Note W × Nat) (l : List (GoF W × Nat × (AdF W ⊕ Ev W))) : Memo W :=
  let k := X.ck o vr; let A := q.hd.A o
  let es := ((X.order o k l).zipIdx 1).map fun y => X.fatE o (X.ovk o vr) (N o q.hd y.2) y.1.2 y.1.1.1 y.1.1.2.1
  let th := ((l.find? (·.2.2.isRight)).map fun y => (X.hide o 2 7 y.1.l.K A y.2.1, X.box o y.1)).getD (t % 2 ^ 16, t / 2 ^ 16 + 2 ^ 48 * X.cut 4 (pad o 7 3 [k, A]),
    if es = [] ∧ P.off (.slot 143) = false then (List.range 16).map (pad o 8 · [k, A]) else [])
  ⟨th.1, th.2, X.hide o 16 7 k A (w.toNat + 2 ^ 56 * c.1.v.toNat + 2 ^ 112 * c.2), X.xor (rest o P au q) (pad o 7 1 [k, A]), es ++ tl⟩
def wantO (au vr : W) (q : SReq W) (w : U) (c : Note W × Nat) (l : List (GoF W × Nat × (AdF W ⊕ Ev W))) : Memo W :=
  X.wantT o P (X.tag o (X.ck o vr) (X.cut 8 (N o q.hd 1))) (X.fil o vr q l) au vr q w c l
def chkO (ys : List (PyF W)) (au vr : W) (q : SReq W) : Option (List (ChainCircuits.Shown W)) := do
  let n ← q.chg o P; let c ← (q.outsAt P).find? (X.isChg o P au vr ·.1); let ls ← X.lines o P ys au vr q c
  let l := X.gs o au vr ls; let m := X.wantO o P au vr q n.v c l
  guard (q.plain && (n.v.toNat < 2 ^ 56 && c.1.v.toNat < 2 ^ 56) && X.fitsF q.hd.n.toNat m && q.hd.memo == X.putF o m && l.all (fun y => X.how o P au q y.1 y.2.2) &&
    (l.filter fun y => y.2.2.isRight || y.1.x != 0).length ≤ 1 &&
    (l.find? (·.1.x != 0)).elim (n == X.innN o P au vr c.1.psi 10 (q.hd.A o) n.v) fun y =>
      n == bat o y.1.l (X.cm o y.1) y.1.x (q.hd.A o) n.v && n.v.toNat == (q.display o P).cap)
  pure (ls.map (fun l => X.face o (l.2.map (X.go o au vr · l.1.1.psi))) ++
    [⟨zero o, zero o, false, ls.any fun l => l.2.isNone && n == X.innN o P au vr l.1.1.psi 10 (q.hd.A o) n.v⟩])
def memoO (au vr : W) (ys : List (PyF W)) (p : Plan W) : Option (Plan W) := do
  let n ← p.q.chg o P; let c ← (p.q.outsAt P).find? (X.isChg o P au vr ·.1)
  pure (p.withMemo (X.putF o (X.wantO o P au vr p.q n.v c (X.gs o au vr (← X.lines o P ys au vr p.q c)))))
def buildO (low : W → U) (live : W → Bool) (au vr : W) (x : Nat) (r : Ask W) : Option (Plan W) :=
  ((X.plan o P Au low live au vr x r).bind (X.memoO o P au vr r.2)).filter fun p => (X.chkO o P r.2 au vr p.q).isSome
end FeePay
end
namespace FeePay
open PS Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {X : FeePay W} (L : Wd o X.toPS) (hp : X.prs = X.parseO o) (on : ∀ c, P.off c = false)
include L hp on
theorem chkO_inv {ys au vr q r} (h : X.chkO o P ys au vr q = some r) : ∃ n, q.chg o P = some n ∧ ∃ c, (q.outsAt P).find? (X.isChg o P au vr ·.1) = some c ∧
    ∃ ls, X.lines o P ys au vr q c = some ls ∧ q.plain = true ∧ n.v.toNat < 2 ^ 56 ∧ c.1.v.toNat < 2 ^ 56 ∧ (∀ y ∈ X.gs o au vr ls, X.how o P au q y.1 y.2.2 = true) ∧
    ((X.gs o au vr ls).filter fun y => y.2.2.isRight || y.1.x != 0).length ≤ 1 ∧ (((X.gs o au vr ls).find? (·.1.x != 0)).elim (n == X.innN o P au vr c.1.psi 10 (q.hd.A o) n.v) fun y =>
      n == bat o y.1.l (X.cm o y.1) y.1.x (q.hd.A o) n.v && n.v.toNat == (q.display o P).cap) = true ∧
    ls.map (fun l => X.face o (l.2.map (X.go o au vr · l.1.1.psi))) ++ [⟨zero o, zero o, false, ls.any fun l => l.2.isNone && n == X.innN o P au vr l.1.1.psi 10 (q.hd.A o) n.v⟩] = r ∧
    ∃ t tl, X.prs q.hd = some (X.wantT o P t tl au vr q n.v c (X.gs o au vr ls)) ∧
      (X.marked o (X.ck o vr) q.hd = true ∨ q.hd.coin = 0 ∧ (evs ys).any (X.atZero o P au vr q) = true) := by
  simp only [chkO, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Option.pure_def, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, all_eq_true] at h
  obtain ⟨n, en, c, ec, ls, el, _, ⟨⟨⟨⟨⟨⟨pl, w1, w2⟩, ft⟩, em⟩, hw⟩, ld⟩, fe⟩, er⟩ := h
  have pm := congrFun hp q.hd
  rw [parseO, parse_putF L ft em, Option.map_some] at pm
  refine ⟨n, en, c, ec, ls, el, pl, w1, w2, hw, ld, fe, er, _, _, pm.trans (congrArg (fun l => some (⟨_, _, _, _, l⟩ : Memo W)) (append_assoc ..)), ?_⟩
  have mk {e r} u (v : e.tau = X.tag o (X.ck o vr) (X.cut 8 (N o q.hd (e.nix r)))) : X.marked o (X.ck o vr) q.hd = true :=
    any_eq_true.2 ⟨_, mem_flatMap.2 ⟨_, Option.mem_toList.2 pm, mem_map.2 ⟨(e, r), u, rfl⟩⟩, beq_iff_eq.2 v⟩
  by_cases th : (X.gs o au vr ls).any (·.2.2.isRight) = true
  · refine (Classical.em (q.hd.coin = 0)).symm.imp (fun z => mk (by
      simp only [wantO, wantT, fil, th, z, ne_eq, not_false_eq_true, and_self, ite_true, zipIdx_append, length_map, length_zipIdx, Nat.add_comm 1]; exact mem_append_left _ (mem_append_right _ (.head _))) rfl) (⟨·, ?_⟩)
    obtain ⟨g, mg, t⟩ := any_eq_true.1 th
    have a := hw g mg
    obtain ⟨⟨x, y⟩, u, e⟩ := mem_filterMap.1 mg
    obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, _, e⟩ := ((LightReaderBox.Sys.mapM_mem el).2 _).1 u
    split at e; cases e
    obtain ⟨_, fy, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨v, ey⟩ : ∃ v, y.how = .inr v := by cases s : y.how; simp [s] at t; exact ⟨_, rfl⟩
    simp only [ey, how, Bool.and_eq_true] at a
    refine any_eq_true.2 ⟨(y.pk, y.dg, v), mem_filterMap.2 ⟨y, mem_of_find?_eq_some fy, by rw [ey]; rfl⟩, ?_⟩
    simp only [atZero, cks, on, all_cons, all_nil, Bool.false_or, Bool.and_true, a.1.1.2, a.1.2, Bool.true_and]; exact a.2
  · have f0 := find?_eq_none.2 (by simpa using th : ∀ y ∈ X.gs o au vr ls, ¬ y.2.2.isRight = true)
    have z : ¬ ((X.wantO o P au vr q n.v c (X.gs o au vr ls)).fat = [] ∧ (X.wantO o P au vr q n.v c (X.gs o au vr ls)).bx.2.length ≠ 16) := by
      simp only [wantO, wantT, f0, on, and_true, append_eq_nil_iff, Option.map_none, Option.getD_none]; exact fun ⟨a, b⟩ => by simp [a.1] at b
    refine .inl (mk (r := _ + 1) (by rw [ite_eq_right z, zipIdx_append, Nat.add_comm 1]; exact mem_append_right _ (.head _)) ?_)
    have : ∀ k u, X.tag o k u < 2 ^ 64 := fun _ _ => Nat.mod_lt _ (by decide)
    simp only [virt, wantO, wantT, Fat.nix, isEmpty_nil, ite_true, f0, Option.map_none, Option.getD_none]
    generalize hk : X.tag o _ _ = k; have := hk ▸ this _ _; omega
/-- tagd holds, with the evidence of the thin line -/
theorem tagd_tag {ys au vr q r} (h : X.chkO o P ys au vr q = some r) : X.tagd o P au vr (evs ys) q = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t⟩ := chkO_inv L hp on h
  simp only [tagd, Bool.or_eq_true]; exact t.imp .inr (·.2)
theorem runs_tag (ys) : Runs o P X ys (X.chkO o P ys) := fun au vr q r h => by
  obtain ⟨n, en, c, ec, ls, el, pl, w1, w2, hw, ld, fe, er, t, tl, pm, mk⟩ := chkO_inv L hp on h
  generalize hm : X.wantT o P t tl au vr q n.v c (X.gs o au vr ls) = m at pm
  subst er
  have mi : (X.mine o vr q.hd m).1 = n.v ∧ (X.mine o vr q.hd m).2.1 = c.1.v ∧ (X.mine o vr q.hd m).2.2.1 = c.2 := by
    simp only [← hm, mine, wantT, hide_hide, ← UInt64.toNat_inj, UInt64.toNat_ofNat']; omega
  obtain ⟨eo, lk⟩ := mapM_fst (fun x y e => by
    split at e; cases e; rfl; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl) el
  have mg {x y} (u : (x, some y) ∈ ls) : (X.go o au vr y x.1.psi, x.2, y.how) ∈ X.gs o au vr ls := mem_filterMap.2 ⟨_, u, rfl⟩
  have ent {e r} (u : (e, r) ∈ m.fat.zipIdx 1) : (e, N o q.hd (e.nix r)) ∈ X.ents o q.hd := mem_flatMap.2 ⟨m, Option.mem_toList.2 pm, mem_map.2 ⟨_, u, rfl⟩⟩
  have ln : ∀ l ∈ ls, X.line o P ys au vr q m l.1 = some (l.2.map (X.go o au vr · l.1.1.psi)) := fun ⟨x, y⟩ u => by
    have e := lk _ u
    simp only [line, mi.2.1, mi.2.2, on, Bool.false_or]
    split at e
    · next t => cases e; exact ite_eq_left t
    · next t =>
      obtain ⟨y, fy, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
      refine (ite_eq_right t).trans (Option.map_eq_some_iff.2 ⟨y, Option.filter_eq_some_iff.2 ⟨fy, ?_⟩, rfl⟩)
      have a := hw _ (mg u); have b := mg u
      generalize y.how = v at a b
      cases v with
      | inl v =>
        obtain ⟨r, k⟩ := mem_idx (fun z : ((GoF W × Nat × (AdF W ⊕ Ev W)) × AdF W) × Nat => X.fatE o (X.ovk o vr) (N o q.hd z.2) z.1.2 z.1.1.1 z.1.1.2.1) 1
          ((order_perm (o := o) (X := X) (k := X.ck o vr)).symm.subset (mem_filterMap.2 ⟨_, b, rfl⟩))
        simp only [how, Bool.and_eq_true] at a
        simp only [entry, cks_cons on, cks_nil, a, Bool.and_self, true_and, and_true, any_eq_true, beq_iff_eq]
        exact ⟨_, ent (by rw [← hm]; simp only [wantT, zipIdx_append]; exact mem_append_left _ k), rfl⟩
      | inr v =>
        obtain ⟨z, fz⟩ := Option.isSome_iff_exists.1 (find?_isSome (p := fun y : GoF W × Nat × (AdF W ⊕ Ev W) => y.2.2.isRight).2 ⟨_, b, rfl⟩)
        cases one_of ld (mem_filter.2 ⟨mem_of_find?_eq_some fz, by simp [find?_some fz]⟩) (mem_filter.2 ⟨b, rfl⟩)
        simp only [how, Bool.and_eq_true] at a
        simp only [entry, cks, on, all_cons, all_nil, Bool.false_or, Bool.and_true, a, ← hm, wantT, fz, Option.map_some, Option.getD_some, beq_self_eq_true, Bool.and_self,
          Bool.false_eq_true, ite_false]
  have zp : (q.outsAt P).zip (ls.map fun l => l.2.map (X.go o au vr · l.1.1.psi)) = ls.map fun l => (l.1, l.2.map (X.go o au vr · l.1.1.psi)) := by
    rw [eo, zip_map']
  have mm : (q.outsAt P).mapM (X.line o P ys au vr q m) = some (ls.map fun l => l.2.map (X.go o au vr · l.1.1.psi)) :=
    mapM_zip.2 ⟨by simp [eo], by rw [zp]; exact forall_mem_map.2 ln⟩
  simp only [chk, pm, mm, en, zp, mi.1, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, gd, pl, cks_cons on, cks_nil, Option.pure_def, Option.some.injEq,
    Option.all_some, Bool.true_and, and_true, any_map, map_map, Option.toList_some, map_cons, map_nil, exists_const]
  refine ⟨⟨any_eq_true.2 ?_, ?_⟩, ?_⟩
  · cases fx : (X.gs o au vr ls).find? (·.1.x != 0) with
    | none =>
      obtain ⟨⟨_, y⟩, u, rfl⟩ := mem_map.1 (eo ▸ mem_of_find?_eq_some ec)
      cases (ite_eq_left (Bool.and_eq_true_iff.2 ⟨beq_self_eq_true _, (find?_some ec :)⟩)).symm.trans (lk _ u)
      rw [fx] at fe; exact ⟨_, u, fe⟩
    | some z =>
      obtain ⟨⟨x, y⟩, u, e⟩ := mem_filterMap.1 (mem_of_find?_eq_some fx)
      obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [fx] at fe; exact ⟨_, u, by simpa [fee, cks, on] using fe⟩
  · exact Bool.or_eq_true_iff.2 (mk.symm.imp_left fun z => beq_iff_eq.2 z.1)
  · congr 4; funext ⟨x, y⟩; cases y <;> rfl
theorem lead_tag {ys au vr q r} (h : X.chkO o P ys au vr q = some r) : Lead o P X 1 ys au vr q := fun m' n' pm' en' => by
  obtain ⟨_, l, p, b, f, _⟩ := chk_some on (runs_tag L hp on ys _ _ _ _ h)
  cases p.symm.trans pm'
  obtain ⟨n, en, c, ec, ls, el, _, w1, w2, _, ld, fe, _, t, tl, pm, _⟩ := chkO_inv L hp on h
  cases en.symm.trans en'
  have hm := Option.some.inj (pm.symm.trans p)
  have mi : (X.mine o vr q.hd m').1 = n'.v ∧ (X.mine o vr q.hd m').2.1 = c.1.v ∧ (X.mine o vr q.hd m').2.2.1 = c.2 := by
    simp only [← hm, mine, wantT, hide_hide, ← UInt64.toNat_inj, UInt64.toNat_ofNat']; omega
  obtain ⟨eo, lk⟩ := mapM_fst (fun x y e => by split at e; cases e; rfl; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl) el
  rw [mi.1]
  cases fx : (X.gs o au vr ls).find? (·.1.x != 0) with
  | none =>
    rw [fx] at fe
    exact ⟨c, mem_of_find?_eq_some ec, none, by
      simp only [line, mi.2.1, mi.2.2]; exact ite_eq_left (Bool.and_eq_true_iff.2 ⟨beq_self_eq_true _, (find?_some ec :)⟩), fe, nofun⟩
  | some z =>
    have mz := mem_of_find?_eq_some fx
    obtain ⟨⟨x, y⟩, u, e⟩ := mem_filterMap.1 mz
    obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
    have mx : x ∈ q.outsAt P := eo ▸ mem_map_of_mem u
    obtain ⟨i, li, ei⟩ := getElem_of_mem mx
    have t := f (x, l[i]'(b ▸ li)) (mem_of_getElem? (getElem?_zip_eq_some.2 ⟨ei ▸ getElem?_eq_getElem li, getElem?_eq_getElem _⟩))
    have t' := t
    have e := lk _ u
    simp only [line, mi.2.1, mi.2.2, on, Bool.false_or] at t'
    split at e; cases e
    obtain ⟨y', fy, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
    rw [ite_eq_right ‹_›, fy] at t'
    obtain ⟨_, t1, t2⟩ := Option.map_eq_some_iff.1 t'
    cases (Option.filter_eq_some_iff.1 t1).1
    rw [fx] at fe
    refine ⟨x, mx, _, t2 ▸ t, by simpa [fee, cks, on] using fe, ?_⟩
    rintro _ ⟨⟩ ft
    obtain ⟨a, ey⟩ : ∃ a, y.how = .inl a := by cases u : y.how; exact ⟨_, rfl⟩; simp [go, u] at ft
    have x0 := find?_some fx
    obtain ⟨v, s, es⟩ := exists_cons_of_ne_nil (ne_nil_of_mem ((mem_filter (p := fun y : (GoF W × Nat × (AdF W ⊕ Ev W)) × AdF W => y.1.1.x != 0)).2
      ⟨(srt_perm o (fun y : (GoF W × Nat × (AdF W ⊕ Ev W)) × AdF W => F o (X.ck o vr) 13 [X.cm o y.1.1]) _).symm.subset
        (mem_filterMap (f := fun y : GoF W × Nat × (AdF W ⊕ Ev W) => y.2.2.getLeft?.map (y, ·)).2 ⟨_, mz, by rw [ey]; rfl⟩), x0⟩))
    obtain ⟨v1, v2⟩ := mem_filter.1 (es ▸ mem_cons_self (a := v) (l := s))
    obtain ⟨w, w1, w2⟩ := mem_filterMap.1 ((srt_perm ..).subset v1)
    obtain ⟨a', _, rfl⟩ := Option.map_eq_some_iff.1 w2
    cases one_of ld (mem_filter.2 ⟨w1, Bool.or_eq_true_iff.2 (.inr v2)⟩) (mem_filter.2 ⟨mz, Bool.or_eq_true_iff.2 (.inr x0)⟩)
    refine ⟨(X.fatE o (X.ovk o vr) (N o q.hd 1) a' (X.go o au vr y x.1.psi) x.2, N o q.hd 1), ?_, a', rfl⟩
    simp only [ents, p, Option.toList_some, flatMap_singleton, ← hm, wantT, order, es, cons_append, zipIdx_cons, map_cons, take_succ_cons, take_zero, mem_singleton, Fat.nix, ite_self]
end FeePay
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.FeePay.runs_tag
#print axioms LedgerRules.ChainCircuits.FeePay.lead_tag
#print axioms LedgerRules.ChainCircuits.FeePay.tagd_tag
