import Ledger.EarlyMovesGame
import Ledger.TermCode
import Ledger.AdmittedAdversaries
/-! The key discipline for play', for notes used at any address -/
namespace PrunedLedger.UnstoppedGame
open Hide KeyedHops Classical
variable {U : Nat} {P : Params} {S : Scheme Nat} {rs : List Nat} {ω : K Tag Nat → Nat}
  {G G1 G0 G' : Entry U T → Prop} {L : List (T × Nat)} {σ : SFixed} {B : Box}
local notation "ET" => envT (U := U) S rs
local notation "tt" => tm P (envT (U := U) S rs)
def InOk (P : Params) (S : Scheme Nat) (rs : List Nat) (G : Entry U T → Prop)
    (N : Note T) : Prop := NoteT P S rs G N ∧ PkT (U := U) P S rs N.pk
theorem InOk.mono {N} (h : InOk P S rs G N) (g : ∀ e, G e → G' e) : InOk P S rs G' N :=
  ⟨h.1.imp_right fun ⟨e, i, a, b⟩ => ⟨e, i, g e a, b⟩, h.2⟩
theorem InOk.us {N} (h : InOk P S rs G0 N) : Us P S rs G G1 G0 L N.pk ∧ Us P S rs G G1 G0 L (cmT N) ∧
    ∀ a k f, Us P S rs G G1 G0 L ((((ET).K a).full .h k N).nf .h f) := by
  refine ⟨.pk h.2, ?_, fun a k f => .inr ⟨.nf a k _ _ f h.1.mk, rfl⟩⟩
  rcases h.1 with ⟨a, b, c⟩ | ⟨e, i, g, s, a, b⟩
  · exact .inl (.h _ _ (by
      simp only [List.forall_mem_cons]
      exact ⟨.h _ _ (by simp only [List.forall_mem_cons]; exact ⟨.isW b, .isW a, nofun⟩), .isW c, .w _, nofun⟩))
  · obtain ⟨y, v, p, r⟩ := N; dsimp only at a b; subst a b; rw [cm_tm]; exact .inr ⟨.cm e i y v g s nofun, rfl⟩
theorem acceptFixed (hP : P.Ok) {a k N ch} (h : InOk P S rs G0 N) :
    OkFixed (ZFixed P S rs ω G G1 G0) ω L (acceptT' P ((ET).K a) ch k N) tru :=
  (OkFixed.eqT hP h.us.1 (.pk (.inr ⟨a, k, rfl⟩))).seq fun _ => (OkFixed.memW hP _ h.us.2.1).seq fun _ =>
    (OkFixed.each' _ fun _ _ => .eqT hP (.w _) (h.us.2.2 _ _ _)).seq fun _ => .done
structure Lk (P : Params) (S : Scheme Nat) (rs : List Nat) (g : Past U) (h : Hon U T) (L : List (T × Nat)) : Prop where
  len : h.plans.length = g.plans.length
  ent : ∀ (p : Nat) x e, g.plans[p]? = some x → h.plans[p]? = some e → e.z = .atom (2 * x.2 + 1) ∧
    e.q.outs = x.1.outs.map (fun y => (y.1.get (envT S rs), y.2)) ∧ e.q.pks = x.1.pks.get (envT S rs)
  ins : ∀ e ∈ h.plans, 1 ≤ e.q.n ∧ ∀ x ∈ e.q.ins, InOk P S rs (· ∈ h.plans) x.2
  pks : ∀ y ∈ g.pks, Kw L (y.get (envT S rs))
  opd : ∀ x ∈ g.opened, ∃ e, h.plans[x.1]? = some e ∧ In L (tm P (envT S rs) (rcId e x.2))
variable {g : Past U} {h : Hon U T}
theorem Lk.mono (l : Lk P S rs g h L) {L' b} (s : L ⊆ L') : Lk P S rs { g with just := b } h L' :=
  ⟨l.len, l.ent, l.ins,
    fun y m => (l.pks y m).mono s, fun x m => (l.opd x m).imp fun _ a => ⟨a.1, a.2.mono s⟩⟩
theorem Lk.name (hP : P.Ok) (l : Lk P S rs g h L) {N y} (q : g.payee N = some y) : ∃ p e i v, N.at = some (p, i) ∧
    h.plans[p]? = some e ∧ Src e i (y.get ET) v ∧ N.get P ET h = ⟨y.get ET, v, tt (psId P e i), tt (rcId e i)⟩ := by
  have ex : ∀ {p : Nat} {x}, g.plans[p]? = some x → ∃ e, h.plans[p]? = some e := fun m =>
    ⟨_, List.getElem?_eq_getElem (l.len ▸ (List.getElem?_eq_some_iff.1 m).1)⟩
  cases N with
  | plain => cases q
  | out p i =>
    obtain ⟨x, hx, q⟩ := Option.bind_eq_some_iff.1 q
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 q
    obtain ⟨e, m⟩ := ex hx
    have d : e.q.outs[i]? = some (u.1.get ET, u.2) := by simp [(l.ent p x e hx m).2.1, hu]
    exact ⟨p, e, some i, _, rfl, m, d, by simp only [NoteName.get, m, Option.bind_some, Entry.out, d]; rfl⟩
  | change p fee =>
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 q
    obtain ⟨e, m⟩ := ex hx
    have c : 0 < e.q.c P := Nat.div_pos (by have := (l.ins e (List.mem_of_getElem? m)).1; omega) hP.C
    refine ⟨p, e, none, e.q.w - fee, rfl, m, (l.ent p x e hx m).2.2.symm, ?_⟩
    simp only [NoteName.get, m, Option.map_some, Option.getD_some, Entry.change,
      eff_a e (show e.q.c P - 1 < e.q.c P by omega), (l.ent p x e hx m).2.2]; rfl
theorem Lk.fits (hP : P.Ok) (l : Lk P S rs g h L) {N} (f : g.Valid N) :
    InOk P S rs (· ∈ h.plans) (N.get P ET h) := by
  rcases f with f | f
  · obtain ⟨y, f⟩ := Option.isSome_iff_exists.1 f
    obtain ⟨p, e, i, v, -, m, s, q⟩ := l.name hP f
    rw [q]; exact ⟨.inr ⟨e, i, List.mem_of_getElem? m, s, rfl, rfl⟩, pkT_get y⟩
  · exact ⟨.inl (plain_w f), .inl (plain_w f).1⟩
def JFixed (P : Params) (S : Scheme Nat) (rs : List Nat) (ω : K Tag Nat → Nat) (g : Past U) (h : Hon U T) (σ : SFixed) : Prop :=
  Lk P S rs g h σ.L ∧ ∃ G0, ZFixed P S rs ω (· ∈ h.plans) (· ∈ h.plans) G0 σ ∧
    (g.just → ∀ e, h.plans[g.plans.length - 1]? = some e → ¬ G0 e) ∧
    ∀ e i, e ∈ h.plans → In σ.L (tm P (envT S rs) (rcId e i)) → Opn P S rs σ.L e i
theorem JFixed.settle (j : JFixed P S rs ω g h σ) : ZFixed P S rs ω (· ∈ h.plans) (· ∈ h.plans) (· ∈ h.plans) σ :=
  let ⟨_, z, _, o⟩ := j.2
  z.re (fun e a => ⟨e, a, rfl⟩) (fun _ a => a) z.st.s0 (fun _ a => a) (fun _ a => a)
    (fun e a => (z.st.ok e a).mono z.st.s0) z.st.inj z.st.zs o
theorem opnFixed (hP : P.Ok) (j : JFixed P S rs ω g h σ) {N} (ok : g.Ok (.opn N)) {K : Reply × Hon U T × Box → Play Tag}
    (c : ∀ r σ', JFixed P S rs ω (g.after (.opn N) r.1) r.2.1 σ' → σ'.DB ω (K r)) :
    σ.DB ω (moveT P S rs h B (.opn N) K) ∧ σ.DB ω (.dec (N.get P ET h).rcm fun _ => moveT P S rs h B (.opn N) K) := by
  have l := j.1
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ok.1
  obtain ⟨p, e, i, v, a, m, sr, q⟩ := l.name hP hy
  obtain ⟨G0, z, ju, op⟩ := j.2
  have ge := List.mem_of_getElem? m
  have rc : ∀ L, σ.L ⊆ L → Us P S rs (· ∈ h.plans) (· ∈ h.plans) G0 L (tt (rcId e i)) ∨
      ∃ e' i', tt (rcId e i) = tt (rcId e' i') ∧ e' ∈ h.plans ∧ ¬ G0 e' := fun L s => by
    rcases ok.2 _ a with o | ⟨o1, o2⟩
    · obtain ⟨e', m', o⟩ := l.opd _ o; cases m.symm.trans m'; exact .inl (.inl (.mem (o.mono s)))
    · exact .inr ⟨e, i, rfl, ge, ju o1 e (by rw [← o2]; exact m)⟩
  have key : ∀ σ0, ZFixed P S rs ω (· ∈ h.plans) (· ∈ h.plans) G0 σ0 → σ.L ⊆ σ0.L →
      (∀ x, In σ0.L x → In σ.L x ∨ x = tt (rcId e i)) → σ0.DB ω (moveT P S rs h B (.opn N) K) := by
    intro σ0 z0 s0 n0
    simp only [moveT, Move.shows, q]
    refine z0.shw hP (.inl (.pk (pkT_get y))) fun _ σ1 z1 s1 n1 p1 => z1.shw hP (.inl (.w v)) fun _ σ2 z2 s2 n2 _ =>
      z2.shw hP (.inl (.ps ge)) fun _ σ3 z3 s3 n3 p3 => z3.shw hP (rc _ fun _ a => s3 (s2 (s1 (s0 a))))
      fun _ σ4 z4 s4 n4 p4 => c (_, h, B) σ4 ?_
    have p1 : Kw σ4.L (y.get ET) := .mono ((pkT_get (P := P) y).elim .isW fun ⟨a, k, e⟩ =>
      .mem (p1 _ e trivial ⟨nofun, nofun⟩)) fun _ a => s4 (s3 (s2 a))
    have s : σ.L ⊆ σ4.L := fun _ a => s4 (s3 (s2 (s1 (s0 a))))
    refine ⟨?_, G0, z4, ju, fun e' i' g' b => ?_⟩
    · have l4 := l.mono (b := g.just) s
      simp only [Past.after, hy, a]
      exact ⟨l4.len, l4.ent, l4.ins, List.forall_mem_cons.2 ⟨p1, l4.pks⟩,
        List.forall_mem_cons.2 ⟨⟨e, m, p4 _ rfl (rc_wf ge).1 (by simp [(rc_wf (G := (· ∈ h.plans)) ge).2])⟩, l4.opd⟩⟩
    by_cases t : tt (rcId e' i') = tt (rcId e i)
    · obtain ⟨rfl, rfl⟩ := rc_lit z.st.inj g' ge t
      refine ⟨(p3 _ rfl (by cases i' <;> exact ge) (by cases i' <;> exact ⟨nofun, nofun⟩)).mono s4, fun y' v' s => ?_⟩
      obtain rfl : y' = y.get ET := by
        cases i'; exacts [s.trans sr.symm, (Prod.mk.inj (Option.some.inj (s.symm.trans sr))).1]
      exact p1
    have k : ∀ x, kindT x = 0 → tt (rcId e' i') ≠ x := fun x k e => by rw [← e, kind_rc] at k; cases k
    exact (op e' i' g' ((n0 _ ((n1 _ ((n2 _ ((n3 _ ((n4 _ b).resolve_right t)).resolve_right
      (k _ (by cases i <;> rfl)))).resolve_right (k _ rfl))).resolve_right (k _ (by cases y <;> rfl)))).resolve_right t)).mono s
  refine ⟨key σ z (fun _ a => a) fun _ => .inl, ?_⟩
  rw [q]; exact z.shw hP (rc _ fun _ a => a) fun _ σ0 z0 s0 n0 _ => key σ0 z0 s0 n0
theorem allEqInv (hP : P.Ok) : ∀ l l', (∀ x ∈ l, Us P S rs G G1 G0 L x) → OkFixed (ZFixed P S rs ω G G1 G0) ω L (allEq l l') tru
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => .done
  | x :: l, v :: l', h => (OkFixed.eqT hP (h x (.head _)) (.w v)).seq fun b => by
      split; exacts [allEqInv hP l l' fun y m => h y (.tail _ m), .done]
theorem moveFixed (hP : P.Ok) (j : JFixed P S rs ω g h σ) {m} (ok : g.Admitted m) {K : Reply × Hon U T × Box → Play Tag}
    (c : ∀ r σ', JFixed P S rs ω (g.after m r.1) r.2.1 σ' → σ'.DB ω (K r)) : σ.DB ω (moveT' P S rs h B m K) := by
  have z := j.settle; have l := j.1
  have fin : ∀ {σ'} {g' : Past U}, ZFixed P S rs ω (· ∈ h.plans) (· ∈ h.plans) (· ∈ h.plans) σ' →
      Lk P S rs { g' with just := false } h σ'.L → JFixed P S rs ω { g' with just := false } h σ' :=
    fun z l => ⟨l, _, z, nofun, z.op⟩
  cases m with
  | address a k =>
    exact OkFixed.shwPk hP (pkT_get (.addr a k)) _ σ z (fun _ a => a) fun v σ' z' s p => c (_, h, B) σ'
      (fin (g' := { g with pks := .addr a k :: g.pks }) z' { l.mono (b := false) s with
        pks := List.forall_mem_cons.2 ⟨p, (l.mono (b := false) s).pks⟩ })
  | list a k N f =>
    have : Mk P S rs (· ∈ h.plans) (N.get P ET h).rcm (N.get P ET h).ψ := by
      rcases ok with o | o
      · obtain ⟨y, o⟩ := Option.isSome_iff_exists.1 o
        obtain ⟨p, e, i, v, -, m, -, q⟩ := l.name hP o
        rw [q]; exact .inr ⟨e, i, List.mem_of_getElem? m, rfl, rfl⟩
      · exact .inl (plain_w o).2
    exact OkFixed.shw' hP (.w f) _ σ z (fun _ a => a) fun _ σ1 z1 s1 _ =>
      OkFixed.shw' hP (.inr ⟨.nf a k _ _ f this, rfl⟩) _ σ1 z1 (fun _ a => a) fun _ σ2 z2 s2 _ =>
        c (_, h, B) σ2 (fin z2 (l.mono fun _ a => s2 (s1 a)))
  | walk p Y =>
    refine (?_ : OkFixed _ ω σ.L (walkT P ET h p Y) tru) _ σ z (fun _ a => a) fun _ σ' z' s _ => c (_, h, B) σ' (fin z' (l.mono s))
    unfold walkT; split
    · exact .done
    split; swap
    · exact .done
    rename_i e m _
    have ge := List.mem_of_getElem? m
    obtain ⟨n1, hi⟩ := l.ins e ge
    have cp : 0 < e.q.c P := Nat.div_pos (by omega) hP.C
    rw [terms_eq hP e (by omega)]
    refine allEqInv hP _ _ (List.forall_mem_map.2 fun κ a => ?_)
    obtain ⟨ok, na⟩ := (mem_tkeys (P := P)).1 a
    cases κ with
    | A j => exact absurd rfl (na j)
    | cms => exact .inr ⟨.cm e none _ _ ge rfl nofun, rfl⟩
    | tg q b =>
      rcases ord_cases (E := ET) e ok with ⟨i, x, a, c⟩ | ⟨i, y, a, c⟩
      · rw [rid_in c]; exact .inr ⟨.nf _ _ _ _ _ (hi x (List.mem_of_getElem? a)).1.mk, rfl⟩
      · rw [rid_out c]; split; exacts [.inr ⟨.pad e i ge, rfl⟩, .inr ⟨.cm e (some i) _ _ ge a nofun, rfl⟩]
  | credit a k N ch =>
    exact acceptFixed hP (l.fits hP ok) _ σ z (fun _ a => a) fun _ σ' z' s _ => c (_, h, B) σ' (fin z' (l.mono s))
  | opn N => cases N; exacts [(opnFixed hP j ok c).1, (opnFixed hP j ok c).2, (opnFixed hP j ok c).1]
  | release p ch ℓ fee =>
    rcases m : h.plans[p]? with _ | e <;> simp only [moveT', m]
    · exact c (_, h, B) σ (fin z (l.mono fun _ a => a))
    have ge := List.mem_of_getElem? m
    obtain ⟨n1, hi⟩ := l.ins e ge
    refine OkFixed.seq (q := fun r _ => r.2.1 = h) (p := tru) ?_ (fun r => ?_) K σ z (fun _ a => a)
      fun r σ' z' s q => c r σ' (q ▸ fin z' (l.mono s))
    · refine (OkFixed.each' _ fun x a => acceptFixed hP (hi x a)).seq fun _ => OkFixed.seq (.each' _ fun c' a =>
        .each' _ fun N b => ?_) fun _ => .done
      obtain ⟨x, a, rfl⟩ := ((cell_ins hP e).1 c' a).2 N b
      have : Us P S rs (· ∈ h.plans) (· ∈ h.plans) (· ∈ h.plans) σ.L (cmIn ET e (((ET).K e.a).full .h x.1 x.2)) := by
        unfold cmIn; split
        · exact (hi _ (List.mem_of_find?_eq_some ‹_›)).us.2.1
        · exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 ‹_› x a)
      exact (OkFixed.each' _ fun _ _ => .memW hP _ this).seq fun _ =>
        (OkFixed.each' _ fun _ _ => .memW hP _ ((hi x a).us.2.2 _ _ _)).seq fun _ => .done
    unfold relT; split
    swap; exact .pure fun _ _ => rfl
    have us : ∀ L', ∀ q < e.q.n, ∀ b, Us P S rs (· ∈ h.plans) (· ∈ h.plans) (· ∈ h.plans) L'
        (tt (rid ET e (ep P ℓ) fee (.tg q b))) := fun L' q lt b => by
      rcases ord_cases (E := ET) e lt with ⟨i, x, a, c⟩ | ⟨i, y, a, c⟩
      · rw [rid_in c]; exact .inr ⟨.nf _ _ _ _ _ (hi x (List.mem_of_getElem? a)).1.mk, rfl⟩
      · rw [rid_out c]; split; exacts [.inr ⟨.pad e i ge, rfl⟩, .inr ⟨.cm e (some i) _ _ ge a nofun, rfl⟩]
    have cp : 0 < e.q.c P := Nat.div_pos (by omega) hP.C
    refine OkFixed.bind (OkFixed.each (p := fun x L => In L x) (fun _ _ _ s a => a.mono s) _ fun x a => ?_) fun A L' s a =>
      OkFixed.seq (p := tru) (.each' _ fun x b => ?_) fun _ => OkFixed.seq (OkFixed.shw' hP ?_) fun _ =>
      OkFixed.seq (OkFixed.shw' hP (.inl (kw_anchor _))) fun _ => OkFixed.seq (OkFixed.shw' hP (.inl (.h _ _ fun x b => ?_)))
        fun _ => .pure fun _ _ => rfl
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 a
      exact fun k σ z s c => OkFixed.shw hP (.inr ⟨.A e j ge, rfl⟩) k σ z s fun v σ' z' s' p =>
        c v σ' z' s' (p (.A e j) rfl ge ⟨nofun, nofun⟩)
    · rw [pairs_eq hP e _ fee] at b
      obtain ⟨q, lt, rfl⟩ := List.mem_map.1 b
      exact (OkFixed.shw' hP (us _ q (List.mem_range.1 lt) _)).seq fun _ =>
        (OkFixed.shw' hP (us _ q (List.mem_range.1 lt) _)).seq fun _ => .done
    · simp only [Entry.change, eff_a e (show e.q.c P - 1 < e.q.c P by omega)]
      exact .inr ⟨.cm e none _ _ ge rfl nofun, rfl⟩
    · simp only [Eff.args, nats, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at b
      rcases b with (((rfl | rfl | rfl | rfl) | rfl | ⟨_, -, rfl⟩) | rfl | ⟨_, -, rfl⟩) | b <;> try exact .w _
      exact .mem (a x b)
  | plan a q zn =>
    obtain ⟨⟨i, rfl, ni⟩, fit⟩ := ok
    have hi : ∀ x ∈ (q.get P ET h).ins, InOk P S rs (· ∈ h.plans) x.2 :=
      List.forall_mem_map.2 fun y m => l.fits hP (fit y m)
    have o : OkFixed (ZFixed P S rs ω (· ∈ h.plans) (· ∈ h.plans) (· ∈ h.plans)) ω σ.L (okT P ((ET).K a) (q.get P ET h))
        fun r _ => r = true → 1 ≤ (q.get P ET h).n :=
      (OkFixed.nodupT hP _ (List.forall_mem_map.2 fun x m => (hi x m).us.2.1)).seq fun _ =>
        (OkFixed.each' _ fun x m => .eqT hP (hi x m).us.1 (.pk (.inr ⟨a, x.1, rfl⟩))).seq fun _ =>
          .pure fun _ _ r => (of_decide_eq_true r).1
    refine o _ σ z (fun _ a => a) fun r σ1 z1 s1 n1 => ?_
    dsimp only; split
    swap; exact c (_, h, B) σ1 (fin z1 (l.mono s1))
    have n1 := n1 (And.right ‹_›)
    let e : (T → Nat) → Entry U T := fun d => ⟨a, q.get P ET h, .atom (2 * i + 1), d⟩
    have nz : ∀ e' ∈ h.plans, e'.z ≠ .atom (2 * i + 1) := fun e' m t => by
      obtain ⟨p, m⟩ := List.mem_iff_getElem?.1 m
      have hx := List.getElem?_eq_getElem (l.len ▸ (List.getElem?_eq_some_iff.1 m).1 : p < g.plans.length)
      have := (l.ent p _ e' hx m).1.symm.trans t
      exact ni (List.mem_map.2 ⟨_, List.mem_of_getElem? hx, by simpa using this⟩)
    have eo : ∀ d e', (e' ∈ h.plans ∨ e' = e d) → EOkFixed P S rs (· ∈ h.plans) e' := by
      rintro d e' (m | rfl)
      exacts [z.st.ok e' m, ⟨⟨i, rfl⟩, pkT_get _, List.forall_mem_map.2 fun _ _ => pkT_get _, fun x m => (hi x m).1⟩]
    have inj : ∀ d e1 e2, (e1 ∈ h.plans ∨ e1 = e d) → (e2 ∈ h.plans ∨ e2 = e d) → e1.z = e2.z → e1 = e2 := by
      rintro d e1 e2 (a | rfl) (b | rfl) t
      exacts [z.st.inj _ _ a b t, absurd t (nz _ a), absurd t.symm (nz _ b), rfl]
    refine z1.draw (G' := fun e' => e' ∈ h.plans ∨ e' = e fun _ => 0) hP (.mask (e _) (.inr rfl)) (fun _ => .inl)
      (eo _) (inj _) (fun e' a => a.imp_right fun t => by subst t; rfl) (.inl ((kind_co (e fun _ => 0) 7 0).trans (by simp)))
      (fun v t => absurd (isW_iff.2 ⟨v, t⟩) (z1.co_sec (e := e fun _ => 0) rfl nz)) fun mask σ2 z2 s2 =>
      each_co hP (e := e fun _ => 0) (.inr rfl) _ _ σ2 z2 (fun _ a => a) fun ord σ3 z3 s3 _ => c (_, _, B) σ3 ?_
    have s : σ.L ⊆ σ3.L := fun _ a => s3 (s2 ▸ .tail _ (s1 a))
    have l3 := l.mono (b := true) s
    have mem : ∀ e', e' ∈ h.plans ++ [e (decT mask ord)] ↔ e' ∈ h.plans ∨ e' = e (decT mask ord) := by simp
    refine ⟨⟨by simp [Hon.add, Past.after, l.len], fun p x e' a b => ?_, fun e' m => ?_, l3.pks, fun x m => ?_⟩, _,
      z3.re (G0' := (· ∈ h.plans)) ?_ (fun _ a => (mem _).2 (.inl a)) (fun _ a => a) (fun _ a => (mem _).2 (.inl a))
        (fun _ a => a) (fun e' a => eo _ e' ((mem _).1 a)) (fun _ _ a b => inj _ _ _ ((mem _).1 a) ((mem _).1 b))
        (fun e' a => ?_) z3.op, And.symm ⟨fun e' k a b => ?_, fun _ e' a b => ?_⟩⟩
    · simp only [Hon.add, Past.after, List.getElem?_append, l.len] at a b
      split at a
      · rw [if_pos ‹_›] at b; exact l.ent p x e' a b
      · rw [if_neg ‹_›] at b
        cases List.mem_singleton.1 (List.mem_of_getElem? a); cases List.mem_singleton.1 (List.mem_of_getElem? b)
        exact ⟨rfl, rfl, rfl⟩
    · rcases (mem _).1 m with m | rfl
      · exact ⟨(l3.ins _ m).1, fun x a => ((l3.ins _ m).2 x a).mono fun _ a => (mem _).2 (.inl a)⟩
      · exact ⟨n1, fun x a => (hi x a).mono fun _ a => (mem _).2 (.inl a)⟩
    · obtain ⟨e', a, b⟩ := l3.opd x m
      exact ⟨e', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1).trans a, b⟩
    · rintro e' (a | rfl); exacts [⟨e', (mem _).2 (.inl a), rfl⟩, ⟨_, (mem _).2 (.inr rfl), rfl⟩]
    · rcases (mem _).1 a with a | rfl; exacts [z3.st.zs _ (.inl a), z3.st.zs (e fun _ => 0) (.inr rfl)]
    · rcases (mem _).1 a with a | rfl
      · exact z3.op _ _ a b
      · obtain ⟨e', _, a, t⟩ := (z3.dr _ b.choose_spec).1.k11 (kind_rc ..)
        exact absurd (rc_z t).symm (nz _ a)
    · simp [Hon.add, Past.after, ← l.len] at a
      exact nz _ b (a ▸ rfl)
  | _ => exact ok.elim
theorem JFixed.hear (j : JFixed P S rs ω g h σ) {v} (F : Fix ω σ.L (v :: σ.ans) σ.n) :
    JFixed P S rs ω g h { σ with ans := v :: σ.ans } :=
  let ⟨_, z, a⟩ := j.2; ⟨j.1, _, ⟨z.st, F, z.dr, z.vl, z.op⟩, a⟩
theorem asksFixed (D : List Call) : OkFixed (JFixed P S rs ω g h) ω L (askAll D) tru :=
  OkFixed.seq (OkFixed.each' _ fun _ _ _ σ j _ c v F =>
    c v { σ with ans := v :: σ.ans } (j.hear F) (fun _ a => a) trivial) fun _ => .done
theorem gameFixed (hP : P.Ok) : ∀ (A : Adv U) {g h B σ}, A.EarlyOpen g → JFixed P S rs ω g h σ → σ.DB ω (gameT' P S rs A h B)
  | .out _, _, _, _, _, _, _ => trivial
  | .ask _ A, _, _, _, _, e, j => fun v F => gameFixed hP (A v) (e v) (j.hear F)
  | .look A, _, _, B, _, e, j => gameFixed hP (A B) (e B) j
  | .boxV _ _ D A, _, _, _, σ, e, j => asksFixed D _ σ j (fun _ a => a) fun _ _ j _ _ => gameFixed hP A e j
  | .boxS _ _ D A, _, _, _, σ, e, j => asksFixed D _ σ j (fun _ a => a) fun _ _ j _ _ => gameFixed hP A e j
  | .move _ A, _, _, _, _, e, j => moveFixed hP j e.1 fun r _ j => gameFixed hP (A r.1) (e.2 _) j
theorem early_db (hP : P.Ok) (A : Adv U) (e : A.EarlyOpen ⟨[], [], [], false⟩) {n} (F : Fix ω [] [] n) :
    DB ω (play' P S A) [] [] n [] [] [] [] := by
  let Z : SFixed → Prop := fun σ => σ.D = [] ∧ σ.W = [] ∧ Fix ω σ.L σ.ans σ.n ∧ (∀ y ∈ σ.L, ∃ a, y.1 = sigKey .h (.atom (2 * a))) ∧
    σ.V = σ.L.map (·.1)
  have z : ∀ rs σ, Z σ → ZFixed (U := U) P S rs ω (· ∈ []) (· ∈ []) (· ∈ []) σ := by
    rintro rs ⟨L, ans, n, D, V, W, C⟩ ⟨rfl, rfl, F, r, q⟩
    dsimp only at q; subst q
    refine ⟨⟨nofun, nofun, nofun, nofun, nofun, ?_, ?_, nofun, nofun, nofun⟩, F, fun y m => ?_, ?_, nofun⟩
    · simp only [List.append_nil, List.forall_mem_map]; intro y m; obtain ⟨a, e⟩ := r y m; exact e ▸ .r a
    · simp only [List.forall_mem_map]; intro y m; obtain ⟨a, e⟩ := r y m; exact .inl (e ▸ rfl)
    · obtain ⟨a, e⟩ := r y m; exact e ▸ ⟨.r a, _, _, rfl⟩
    · simp only [List.forall_mem_map]; intro y m; obtain ⟨a, e⟩ := r y m; exact ⟨[], nofun, y, m, e ▸ rfl⟩
  refine OkFixed.each' (Z := Z) (ω := ω) (L := []) (List.range U) (fun a _ k σ s _ c => ?_) _ ⟨[], [], n, [], [], [], []⟩
    ⟨rfl, rfl, F, nofun, rfl⟩ nofun fun rs σ s _ _ => gameFixed hP A e ⟨⟨rfl, nofun, nofun, nofun, nofun⟩, _, z rs σ s, nofun, nofun⟩
  have y := z [] σ s
  exact ⟨fun v _ => c v σ s (fun _ a => a) trivial, fun q => ⟨(Top.r (V := []) (M := fun _ _ => True) (G := (· ∈ []))
    (G1 := (· ∈ [])) (G0 := (· ∈ [])) (U := U) (P := P) (S := S) (rs := []) a).unif.resolve_left id, y.notV q,
    (y.st.addV (.r a) (.inl rfl)).good hP, fun v n' F => c v ⟨_, _, n', _, _, _, _⟩
      ⟨s.1, s.2.1, F, List.forall_mem_cons.2 ⟨⟨a, rfl⟩, s.2.2.2.1⟩, congrArg (_ :: ·) s.2.2.2.2⟩ (fun _ => .tail _) trivial⟩⟩
end PrunedLedger.UnstoppedGame
