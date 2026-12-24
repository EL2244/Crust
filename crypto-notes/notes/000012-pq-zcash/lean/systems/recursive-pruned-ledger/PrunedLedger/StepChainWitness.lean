import PrunedLedger.StepAbsence
import PrunedLedger.LiftsAnchors
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {S : Scheme Nat} {G : Tokens} {dc : Nat} {r : Row} {D : List Call}
  {ds : List Step} {a W : Nat} {ch : Chain} {d : DChain}
local notation "TR" => Tru T H S G r D ds
theorem env (hT : T.Ok) (C : Clean H D) (s : anCalls T H ch ⊆ D) : Env T H D ch :=
  ⟨C, fun ℓ hl => sub_flat' s (List.mem_range.2 (Nat.lt_succ_of_le hl)) (.head _),
    fun l ℓ c => lift_sound (C.mono (List.append_subset.2 ⟨c, s⟩)),
    fun q ℓ _ _ c hl z o => (read_sound hT (C.mono (List.append_subset.2 ⟨c, s⟩)) hl z o).2⟩
theorem Tru.tree (C : Clean H D) : ∀ {n l}, treeCalls H .jn n l ⊆ D → l.length ≤ 2 ^ n → TR a (tree (H .jn) n l) →
    ∀ x ∈ l, TR a x
  | _, [], _, _, _ => nofun
  | 0, [_], _, _, t => List.forall_mem_singleton.2 t
  | 0, _ :: _ :: _, _, h, _ => by simp at h
  | n + 1, x :: l, s, h, t => by
    have k := Tru.inv C (s (.head _)) t
    have s := List.append_subset.1 (List.cons_subset.1 s).2
    rw [← List.take_append_drop (2 ^ n) (x :: l)]
    exact List.forall_mem_append.2 ⟨Tru.tree C s.1 (by simp) k.1, Tru.tree C s.2 (by rw [List.length_drop]; omega) k.2⟩
theorem Tru.chain (C : Clean H D) : ∀ {l W}, chainCalls H W l ⊆ D → TR a (chain H W l) → TR a W ∧ ∀ x ∈ l, TR a x
  | [], _, _, t => ⟨t, nofun⟩
  | _ :: _, _, s, t => have i := Tru.chain C (List.cons_subset.1 s).2 t; have k := Tru.inv C (s (.head _)) i.1
    ⟨k.1, List.forall_mem_cons.2 ⟨k.2, i.2⟩⟩
theorem Tru.top (C : Clean H D) {l} (s : chainCalls H 0 l ⊆ D) (t : TR a (top H l)) : ∀ x ∈ l, TR a x := by
  unfold M.top at t; split at t
  exacts [List.forall_mem_singleton.2 t, (t.chain C s).2]
theorem items_len (Y : Form) : (items T H r Y).length = 2 * Y.eff.c := by
  simp [items, itemCalls, List.length_flatMap, Nat.mul_comm]
theorem Stamp.der {s : Stamp} (c : s.calls T H dc ch ⊆ D) : derCalls T H dc (T.row s.h) s.ds ⊆ D :=
  (List.append_subset.1 c).2
theorem Stamp.wc {s : Stamp} (c : s.calls T H dc ch ⊆ D) {Y} (m : Y ∈ s.forms) : wordCalls T H (T.row s.h) Y ⊆ D :=
  sub_flat' (List.append_subset.1 (List.append_subset.1 c).1).2 m
theorem Stamp.items (C : Clean H D) {s : Stamp} (k : s.Ok T H S G dc ch) (c : s.calls T H dc ch ⊆ D) {Y}
    (m : Y ∈ s.forms) : let r := T.row s.h; let a := an T H ch s.ℓ
    ∀ x ∈ itemCalls T H r Y ++ drCalls H r Y, Clause T H S G r D s.ds a (Tru T H S G r D s.ds a) x := by
  intro r a x mx
  have t := (root_true C k.2.2.1 (s.der c) (c (.head _)) k.2.2.2).top C
    fun _ q => c (List.mem_append_left _ (List.mem_append_left _ (.tail _ q)))
  have w := s.wc c m
  simp only [wordCalls, List.cons_append, List.cons_subset, List.append_subset] at w
  obtain ⟨-, ⟨⟨w1, w2⟩, w3⟩, -⟩ := w
  rcases List.mem_append.1 mx with q | q
  · exact Tru.inv C (w1 q) ((t _ (List.mem_flatMap.2 ⟨Y, m, .head _⟩)).tree C w3
      (items_len Y ▸ Nat.le_pow_clog (by decide) _) _ (List.mem_map_of_mem q))
  · exact Tru.inv C (w2 q) (t _ (List.mem_flatMap.2 ⟨Y, m, .tail _ (List.mem_map_of_mem q)⟩))
theorem body_inj {x y : Inst} (a : x.an = y.an) (b : x.body = y.body) : x = y := by
  obtain ⟨_, _, _, _, _, _, f, l⟩ := x; obtain ⟨_, _, _, _, _, _, f', l'⟩ := y
  simp only [Inst.body, List.cons_append, List.nil_append, List.cons.injEq] at b
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := b
  simp only [Inst.mk.injEq]
  refine ⟨a, b1, b2, b3, b4, flat_inj b11, ?_, ?_⟩
  · cases f <;> cases f' <;> simp at b5 b6 b7 ⊢; omega
  · cases l <;> cases l' <;> simp at b8 b9 b10 ⊢; exact Prod.ext b9 b10
theorem DChain.sc (c : d.calls T H dc ⊆ D) {s} (m : s ∈ d.st) : s.calls T H dc d.ch ⊆ D :=
  sub_flat' (List.append_subset.1 c).2 m
theorem Stamp.pays (E : Env T H D ch) {s : Stamp} (ks : s.Ok T H S G dc ch) (c : s.calls T H dc ch ⊆ D) {Y j}
    (m : Y ∈ s.forms) (hj : j < Y.eff.c) : s.Pays T H ch Y j := by
  obtain ⟨x, w, sp, o, ls, mp, e, l1, l2⟩ := s.items E.c ks c m _
    (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, .head _⟩))
  obtain ⟨ℓ, hl, q⟩ := (E.lifts (ks.1.trans ks.2.1) l2 l1).resolve_left (ks.2.2.1.pay E.c (s.der c) mp)
  exact ⟨ℓ, hl.trans ks.1, w, sp, o, body_inj (y := Y.inst (T.at s.h) (an T H ch ℓ) j) q e ▸ mp⟩
theorem DChain.paid (hT : T.Ok) (C : Clean H D) (k : d.Ok T H S G dc) (c : d.calls T H dc ⊆ D) : d.Paid T H S G dc :=
  ⟨k.1, k.2.1, fun s m => ⟨(k.2.2.1 s m).2.1, (k.2.2.1 s m).2.2.1⟩, fun x m => (k.2.2.2 x m).imp_right
    fun ⟨a, _, s, ms, e, q⟩ => ⟨a, fun _ hj => ⟨s, ms, e,
      s.pays (env hT C (List.append_subset.1 c).1) (k.2.2.1 s ms) (d.sc c ms) q hj⟩⟩⟩
theorem DChain.cell {s Y j} (ms : s ∈ d.st) (p : s.Pays T H d.ch Y j) : ∃ s' ∈ d.st, s'.h = s.h ∧ ∃ ℓ ≤ s.h, ∃ sp o,
    .pay (Y.inst (T.at s.h) (an T H d.ch ℓ) j) (d.find T H s.h (Y.inst (T.at s.h) 0 j).body) sp o ∈ s'.ds := by
  obtain ⟨ℓ, hl, w, sp, o, mp⟩ := p
  unfold DChain.find
  generalize g : List.findSome? _ _ = z
  cases z with
  | none =>
    have := List.findSome?_eq_none_iff.1 g _ (List.mem_flatMap.2 ⟨s, by simpa using ms, mp⟩)
    simp only [ite_eq_right_iff, reduceCtorEq, ancs_eq] at this
    exact (this ⟨rfl, List.mem_map.2 ⟨ℓ, List.mem_range.2 (by omega), rfl⟩⟩).elim
  | some w' =>
    obtain ⟨y, my, g⟩ := List.exists_of_findSome?_eq_some g
    obtain ⟨s', ms', my⟩ := List.mem_flatMap.1 my
    rw [List.mem_filter, decide_eq_true_eq] at ms'
    cases y <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq, ancs_eq, List.mem_map,
      List.mem_range] at g
    obtain ⟨⟨b, ℓ', lt, q⟩, rfl⟩ := g
    exact ⟨s', ms'.1, ms'.2, ℓ', by omega, _, _, body_inj (y := Y.inst (T.at s.h) (an T H d.ch ℓ') j) q.symm b ▸ my⟩
theorem pairs_nz (C : Clean H D) {P x w} (s : (Wit.calls P H x w).tail ⊆ D) :
    ∀ p ∈ w.acts.map (·.pair H w.ρ x.e), p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  refine List.forall_mem_map.2 fun b m => ?_
  have : b.calls H w.ρ [x.e, x.e + 1] ⊆ D := fun _ q => s (.tail _ (.tail _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨b, m, q⟩)))))
  cases b <;> exact ⟨nz C (this (by simp [Act.calls, Full.calls, Tri.calls, Act.tri])),
    nz C (this (by simp [Act.calls, Full.calls]))⟩
theorem DChain.F_ne (hT : T.Ok) (E : Env T H D d.ch) (k : d.Paid T H S G dc) (c : d.calls T H dc ⊆ D) (f) :
    0 ∉ F T.P d.ch f := fun m => by
  obtain ⟨x, hx, m⟩ := F_shows m
  obtain ⟨p, hp, z⟩ := mem_shows.1 m
  rcases k.2.2.2 x hx with ⟨κ, -, -, e⟩ | ⟨n, m⟩
  · rw [e] at hp; cases hp
  rw [← chunks_eq (n.1.le_cC (hT.at _))] at hp
  obtain ⟨j, hj, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨s', ms', e, ℓ, -, w, sp, o, mp⟩ := m j (List.mem_range.1 hj)
  obtain ⟨_, -, -, ok⟩ := (k.2.2.1 s' ms').2.mem _ mp
  have := pairs_nz E.c (fun _ q => sub_flat' (s'.der (d.sc c ms')) mp
    (.tail _ (.tail _ (.tail _ (List.mem_append_left _ q))))) p ((show _ = _ from ok.vRest.2.2.2.2.2.1) ▸ (show p ∈ (x.2.inst (T.at s'.h) _ j).pairs from e ▸ hp))
  exact z.elim this.1 this.2
theorem DChain.form_pub (h Y) : (d.form T H h Y).toForm = Y := by
  unfold DChain.form; split
  · exact (of_decide_eq_true (List.find?_some (p := fun κ => decide (IsMint H Y κ)) ‹_›)).2.symm
  · rfl
theorem DChain.wit_pub : (d.wit T H).pub = d.ch := by
  simp [DChain.wit, WChain.pub, Function.comp_def, DChain.form_pub]
theorem DChain.mem_wit {x} (m : x ∈ forms (d.wit T H)) : ∃ Y, (x.1, Y) ∈ forms d.ch ∧ x.2 = d.form T H x.1 Y := by
  obtain ⟨b, a, m⟩ := mem_forms.1 m
  simp only [DChain.wit, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at a
  obtain ⟨b, a, rfl⟩ := a
  obtain ⟨Y, q, e⟩ := List.mem_map.1 m
  exact ⟨Y, mem_forms.2 ⟨b, a, q⟩, by simpa using e.symm⟩
theorem DChain.wd' (hT : T.Ok) (C : Clean H D) (k : d.Paid T H S G dc) (c : d.calls T H dc ⊆ D) : Wd T H (d.wit T H) := by
  have E := env hT C (List.append_subset.1 c).1
  rw [Wd, d.wit_pub]
  refine ⟨k.1, k.2.1, fun x hx => ?_⟩
  obtain ⟨Y, m, e⟩ := d.mem_wit hx
  rw [e]; unfold DChain.form; split <;> rename_i g
  · exact .inl ⟨_, _, (of_decide_eq_true (List.find?_some (p := fun κ => decide (IsMint H Y κ)) g)).1, rfl⟩
  rcases k.2.2.2 _ m with ⟨κ, a, b⟩ | ⟨n, my⟩
  · exact absurd (decide_eq_true b) (List.find?_eq_none.1 g κ a)
  refine .inr ⟨n, fun j (hj : j < Y.eff.c) => ?_⟩
  obtain ⟨s, ms, e, my⟩ := my j hj
  obtain ⟨s', ms', e', ℓ, hl, sp, o, mp⟩ := d.cell ms my
  have k' := (k.2.2.1 s' ms').2; have c' := s'.der (d.sc c ms')
  have le := hl.trans (k.2.2.1 s ms).1
  obtain ⟨_, -, -, ok⟩ := k'.mem _ mp
  have v := ok.vRest
  have := k'.absent E (d.F_ne hT E k c) c' mp le rfl
  obtain ⟨-, -, rfl⟩ := E.open le (sub_flat' c' mp (.tail _ (.tail _ (.head _)))) v.1.symm
  rw [e', show s.h = x.1 from e] at v; rw [show s.h = x.1 from e] at this hl
  simp only [WForm.v, List.getD, List.getElem?_map, List.getElem?_range hj]
  exact ⟨ℓ, hl, v, this⟩
theorem DChain.wd (hT : T.Ok) (C : Clean H D) (k : d.Ok T H S G dc) (c : d.calls T H dc ⊆ D) : Wd T H (d.wit T H) :=
  d.wd' hT C (d.paid hT C k c) c
theorem take_calls (s : derCalls T H dc r ds ⊆ D) {t} (m : t ∈ ds.flatMap (·.takes)) : t.calls H r ⊆ D := by
  obtain ⟨x, mx, m'⟩ := List.mem_flatMap.1 m
  cases x with
  | node => exact fun _ q => sub_flat' s mx (.tail _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, m', q⟩)))
  | _ => cases m'
theorem Stamp.backed (C : Clean H D) {s : Stamp} (k : s.Ok T H S G dc ch) (c : s.calls T H dc ch ⊆ D) {Y}
    (m : Y ∈ s.forms) (memo : (T.row s.h).file = .Eo → Y.eff.c ≤ Y.eff.memo.length) :
    ∃ e, Backed T H S G (T.row s.h) D s.ds Y.eff e := by
  have I := s.items C k c m; have w := s.wc c m; have dc := s.der c
  generalize T.row s.h = r at *
  have key : ∀ j, ∃ z : Au × Tok, j < Y.eff.c → ∀ e : Ev, e.a j = z.1 → e.t j = z.2 →
      CellOk (T.par r) H S G r.file r.lam Y.eff e j ∧ (z.1.calls H r j ++ if r.file = .Eo then
        (.is, [Y.eff.a j, Y.eff.tx H, j, Y.eff.prev j]) :: z.1.callsL H j ++ z.2.calls (Y.eff.s H j) (Y.eff.cc j)
        else [(.msg, [Y.eff.tx H, z.1.lo, z.1.hi])]) ⊆ D ∧ z.1.slots ⊆ slotsOf s.ds ∧
      (r.file = .Eo → .dr (Y.eff.s H j) (Y.eff.cc j) z.2 ∈ s.ds.flatMap (·.takes)) := by
    intro j
    by_cases hj : j < Y.eff.c
    swap; exact ⟨default, fun h => absurd h hj⟩
    have i := I _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, .tail _ (.head _)⟩))
    by_cases f : r.file = .Eo
    · rw [if_pos f] at i
      obtain ⟨A, j', Ap, a, g, ma, l⟩ := i
      obtain ⟨t, mt, ok⟩ := I (.dr, [Y.eff.s H j, Y.eff.cc j]) (List.mem_append_right _ (by
        rw [drCalls, if_pos f]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
      have ca := take_calls dc ma; have ct := take_calls dc mt
      have w := (List.append_subset.1 w).2; rw [if_pos f] at w
      have w := sub_flat' w (List.mem_range.2 hj)
      cases (inj C (w (.head _)) (ca (.tail _ (.head _))) g).2
      simp only [Take.calls, List.cons_append, List.cons_subset, List.append_subset] at ca ct w
      refine ⟨(a, t), fun _ e e1 e2 => ⟨?_, ?_, sub_flat' (f := Take.slots) (fun _ a => a) ma, fun _ => mt⟩⟩
      · simp only [CellOk, f, e1, e2]; exact ⟨memo f, l, ok⟩
      · simp only [f, if_true, List.cons_append, List.cons_subset, List.append_subset]
        exact ⟨ca.2.2.1, w.2.1, ca.2.2.2, ct.2⟩
    · rw [if_neg f] at i
      obtain ⟨a, p, ca, sl⟩ := i
      refine ⟨(a, default), fun _ e e1 e2 => ⟨?_, ?_, sl, fun q => absurd q f⟩⟩
      · rcases p with ⟨g, p⟩ | ⟨g, p⟩ | ⟨g, p⟩ <;> simp only [CellOk, g, e1] <;> exact p
      · simp only [f, if_false, List.cons_subset, List.append_subset] at ca ⊢
        exact ⟨ca.2, ca.1, nofun⟩
  choose z hz using key
  let e : Ev := ⟨(List.range Y.eff.c).map (z · |>.1), (List.range Y.eff.c).map (z · |>.2)⟩
  have e1 : ∀ j < Y.eff.c, e.a j = (z j).1 ∧ e.t j = (z j).2 := fun j hj => by simp [e, Ev.a, Ev.t, List.getD, hj]
  have hz := fun j hj => hz j hj e (e1 j hj).1 (e1 j hj).2
  refine ⟨e, fun j hj => (hz j hj).1, List.cons_subset.2 ⟨w (.head _), flat_sub' fun j q => ?_⟩, fun j hj => ?_⟩
  · have q := List.mem_range.1 q; rw [(e1 j q).1, (e1 j q).2]; exact (hz j q).2.1
  · rw [(e1 j hj).1, (e1 j hj).2]; exact (hz j hj).2.2
end PrunedLedger.M
