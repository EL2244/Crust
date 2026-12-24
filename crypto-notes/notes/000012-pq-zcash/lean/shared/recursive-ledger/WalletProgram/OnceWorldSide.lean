import WalletProgram.KeysGame
import WalletProgram.OutputNotes
/-! ONCE, the world's side, for any program: requests in their order; the clause at mine. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v : World P}
/-- y was asked for before record j -/
def pre (w : World P) (j : Nat) (y : Nat × N.I) : Prop := ∃ i < j, ∃ u, w.recs[i]? = some u ∧ u.use = true ∧ u.id = y.1 ∧ P.about u.q = y.2
abbrev Rec.k (r : Rec P) := (r.use, r.id, r.q, r.who, r.know, r.seen)
theorem Rec.le.k {r s : Rec P} (a : r.le s) : s.k = r.k := (congrArg Rec.k a.1 :)
theorem Le.back (x : Le w v) {j s} (a : v.recs[j]? = some s) (l : j < w.recs.length) : ∃ r, w.recs[j]? = some r ∧ s.k = r.k := by
  obtain ⟨t, b, c⟩ := x.recs j _ (getElem?_eq_getElem l); cases a.symm.trans b; exact ⟨_, getElem?_eq_getElem l, c.k⟩
theorem Le.pre (x : Le w v) {j} (l : j ≤ w.recs.length) : pre v j = pre w j := funext fun y => propext ⟨fun ⟨i, a, u, b, c⟩ => by
    obtain ⟨r, d, e⟩ := x.back b (by omega); simp only [Prod.mk.injEq] at e; exact ⟨i, a, r, d, by simpa only [e] using c⟩, fun ⟨i, a, u, b, c⟩ => by
    obtain ⟨r, d, e⟩ := x.recs i u b; have e := e.k; simp only [Prod.mk.injEq] at e; exact ⟨i, a, r, d, by simpa only [e] using c⟩⟩
theorem pre_asked {y} : pre w w.recs.length y ↔ w.asked y.1 y.2 = true := by
  simp only [World.asked, any_eq_true, Bool.and_eq_true, beq_iff_eq, mem_iff_getElem?, and_assoc]
  exact ⟨fun ⟨i, _, u, b, c⟩ => ⟨u, ⟨i, b⟩, c⟩, fun ⟨u, ⟨i, b⟩, c⟩ => ⟨i, (List.getElem?_eq_some_iff.1 b).1, u, b, c⟩⟩
/-- H of each request for a payment, given what was asked before it -/
def UR (H : World P → (Nat × N.I → Prop) → Nat × P.Req × Option Nat × List (Nat × N.I) × Chain N → Prop) (w : World P) : Prop := ∀ j r, w.recs[j]? = some r → r.use = true → H w (pre w j) r.k.2
theorem UR.le {H} (h : UR H w) (x : Le w v) (m : ∀ p y, H w p y → H v p y) (n : ∀ j r, w.recs.length ≤ j → v.recs[j]? = some r → r.use = true → H v (pre v j) r.k.2) : UR H v := fun j r a u => by
  by_cases l : j < w.recs.length; rotate_left; exact n j r (by omega) a u
  obtain ⟨s, b, e⟩ := x.back a l; rw [x.pre (Nat.le_of_lt l), e]; exact m _ _ (h j s b ((congrArg (·.1) e).symm.trans u))
theorem UR.same {H} (h : UR H w) (x : Le w v) (m : ∀ p y, H w p y → H v p y) (n : v.recs.length = w.recs.length) : UR H v :=
  h.le x m fun j r l a => absurd (List.getElem?_eq_some_iff.1 a).1 (by omega)
theorem UR.soft {H} (h : UR H w) (x : Soft U E w v) (m : ∀ p y, H w p y → H v p y) : UR H v := h.le x.le m fun j r l a u => by
  obtain ⟨t, e, p⟩ := x.recs; have := congrArg (·[j]?) e; simp only [getElem?_map, a, Option.map_some] at this; rw [getElem?_append_right (by simpa using l)] at this
  exact nomatch (p _ (mem_of_getElem? this.symm)).2.1.symm.trans u
theorem answer_len {k co no} : (answer E w k co no).recs.length = w.recs.length := by rcases (answer_eq (E := E) (w := w) (k := k) (co := co) (no := no)).2.2.2 with ⟨b, -⟩ | ⟨_, _, _, _, _, -, -, b⟩ <;> simp [b]
theorem find_first {p : Rec P → Bool} {y} (h : w.recs.zipIdx.find? (fun r => p r.1) = some y) : w.recs[y.2]? = some y.1 ∧ p y.1 = true ∧ ∀ i < y.2, ∀ u, w.recs[i]? = some u → p u = false := by
  obtain ⟨a, i, l, b, c⟩ := find?_eq_some_iff_getElem.1 h; simp only [getElem_zipIdx, Nat.zero_add, length_zipIdx] at b c l; subst b
  exact ⟨getElem?_eq_getElem l, a, fun j n u e => by obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 e; simpa using c j n⟩
variable (U E) in
/-- screens were drawn; blocks passed the box -/
structure SB (w : World P) : Prop where
  scr : ∀ r ∈ w.recs, ∀ s ∈ r.scr, ∃ p ∈ r.who, ∃ y, Drew U E p r.q s y
  box : ∀ b c, b :: c ∈ w.chains → ∃ t s, U.blk c b t ∧ N.ok c b t = some s ∧ sigOk E w s = true
theorem SB.to (h : SB U E w) (x : Le w v) (c : ∀ d ∈ v.chains, d ∈ w.chains ∨ ∀ b c, d = b :: c → ∃ t s, U.blk c b t ∧ N.ok c b t = some s ∧ sigOk E w s = true)
    (r : ∀ r ∈ v.recs, r.e ∈ w.recs.map (·.e) ∨ ∀ s ∈ r.scr, ∃ p ∈ r.who, ∃ y, Drew U E p r.q s y) : SB U E v :=
  ⟨fun t m => (r t m).elim (fun u => by obtain ⟨s, a, e⟩ := mem_map.1 u; have := h.scr s a; rwa [show s.scr = t.scr from congrArg (·.scr) e, show s.who = t.who from congrArg (·.who) e, show s.q = t.q from congrArg (·.q) e] at this) id,
    fun b d m => let ⟨t, s, p, q, o⟩ := (c _ m).elim (h.box b d) (· b d rfl); ⟨t, s, p, q, x.sig o⟩⟩
theorem SB.answer (h : SB U E w) (i : WInv U E w) (rq : RQ U w) {k co no} (c : U.word co) : SB U E (answer E w k co no) := h.to answer_le (fun d m => .inl (answer_eq.1.2.1 ▸ m)) <| by
  unfold HushGames.answer; split; exact fun _ m => .inl (mem_map_of_mem m); split; exact fun _ m => .inl (mem_map_of_mem m)
  rename_i r a _ p b; simp only [ring_def]; intro t m; refine (mem_or_eq_of_mem_set m).imp mem_map_of_mem ?_; rintro rfl s u
  obtain ⟨y, d, rfl⟩ := Option.map_eq_some_iff.1 u; have o := (Option.filter_eq_some_iff.1 b).1; exact ⟨p, o, _, (i.drew (rq _ (mem_map_of_mem (mem_of_getElem? a)) p o) c d).1⟩
theorem le_till {l : List Nat} {a} (h : a ∈ l) : a ≤ l.foldr max 0 := by induction l with | nil => cases h | cons b l i => rcases mem_cons.1 h with rfl | h; simp; omega; have := i h; simp; omega
theorem till_mem : ∀ {l : List Nat}, l.foldr max 0 ≠ 0 → l.foldr max 0 ∈ l
  | a :: l, h => by rw [foldr_cons] at *; by_cases e : l.foldr max 0 ≤ a; simp [Nat.max_eq_left e]; rw [Nat.max_eq_right (by omega)] at *; exact mem_cons_of_mem _ (till_mem h)
theorem mined_at {x} : ∀ {d a : Chain N}, a <:+ d → x ∈ mined d → x ∉ mined a → ∃ b c, b :: c <:+ d ∧ a.length ≤ c.length ∧ ∃ t ∈ N.txs b, N.txid t = x
  | [], _, _, m, _ => nomatch m
  | b :: c, a, s, m, n => by
    rcases suffix_cons_iff.1 s with rfl | s; exact absurd m n
    rcases mem_append.1 (show x ∈ _ ++ mined c from m) with m | m; exact ⟨b, c, suffix_rfl, s.length_le, mem_map.1 m⟩
    exact let ⟨b', c', p, q⟩ := mined_at s m n; ⟨b', c', p.trans (suffix_cons ..), q⟩
/-- a quorum under the box: the pages of a press bound the height -/
theorem till_of (L : LawL U E) (i : WInv U E w) (ua : ∀ i, ∀ a ∈ w.acts[i]?, U.act i a) {b c s t k} {J : List Nat} (ch : U.ch (b :: c)) (g : sigOk E w s = true) (m : k ∈ accs E w) (mt : t ∈ N.txs b) (c1 : (mined (b :: c)).count (N.txid t) = 1)
    (n : J.Nodup) (l : L.t k.1 ≤ J.length) (a : ∀ j ∈ J, j < L.n k.1 ∧ ∃ vk m, (vk, m) ∈ s ∧ L.At k.1 j vk ∧ L.Msg k.1 m (N.txid t)) : c.length ≤ w.till (N.txid t) := by
  have q := i.quo L i.wf m n l fun j v => (a j v).imp_right fun ⟨vk, x, q, r⟩ => ⟨vk, x, by simpa [sigOk] using all_eq_true.1 g _ q, r⟩
  obtain ⟨_, -, q⟩ := countP_pos_iff.1 (Nat.lt_of_lt_of_le (i.acc L i.wf m).2.2.1 q); obtain ⟨z, mz, -⟩ := any_eq_true.1 q
  obtain ⟨r, mr, e⟩ := mem_filterMap.1 mz; rw [Option.ite_none_right_eq_some] at e; obtain ⟨e, e'⟩ := e; obtain ⟨x, px, rfl⟩ := Option.map_eq_some_iff.1 e'
  simp only [Rec.yes, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, Option.isSome_iff_exists] at e; obtain ⟨⟨⟨_, an, a, rfl⟩, v, pv⟩, ab⟩ := e
  obtain ⟨p', sc, -, o', d, q⟩ := i.pay L mr an; have tl : r.till = v.till := by simp [Rec.till, pv]
  rw [Rec.pay, o'] at pv; split at pv <;> cases pv; rename_i e; cases e; obtain ⟨rfl, x', px', ft⟩ := q _ _ rfl; cases px.symm.trans px'
  unfold World.pay at px; split at px <;> cases px; rename_i ac; obtain ⟨k0, h0, e0⟩ := (i.ac _ (mem_of_getElem? ac)).1 _ rfl
  have ft' := ft; simp only [Pay.fits, Bool.and_eq_true, beq_iff_eq] at ft'
  obtain ⟨y, my, rfl⟩ : ∃ y ∈ walk k.1 0 c b, y.1 = t := mem_map.1 (by rw [walk, map_fst_zip (by simp)]; exact mt)
  have a3 := (L.page (ua _ _ ac) ft ((i.ac _ (mem_of_getElem? ac)).2 _ _ _ _ rfl) ch (i.hon m) h0 my d (ft'.1.1.1.1.1.trans e0.symm) ab c1).2.2.1
  exact Nat.le_trans (tl ▸ a3) (le_till (mem_map_of_mem (mem_filter.2 ⟨mr, beq_iff_eq.2 ab⟩)))
variable (U) in
/-- what the first request for (act, txid) knows of the act's earlier txids -/
def Fst (p : Nat × N.I → Prop) (id : Nat) (y : N.I) (kn : List (Nat × N.I)) (c : Chain N) : Prop := ∀ x, p (id, x) → x ∉ mined c ∧ ((id, x) ∈ kn → ∀ d, U.ch d → c.drop N.fin <:+ d → x ∈ mined d → y ∉ mined d)
theorem once_ok {H} (h : UR H w) (f : ∀ p r, H w p r → r.2.2.2.2 ∈ w.chains ∧ (¬p (r.1, P.about r.2.1) → Fst U p r.1 (P.about r.2.1) r.2.2.2.1 r.2.2.2.2)) (l : LawN U E) (i : WInv U E w) (r : RN w) {d} (ch : U.ch d)
    (dp : ∀ e ∈ w.chains, e.drop N.fin <:+ d) (tl : ∀ id x, w.asked id x = true → ∀ b c, b :: c <:+ d → ∀ t ∈ N.txs b, N.txid t = x → c.length ≤ w.till x) {x y} (a : x ∈ mined d) (b : y ∈ mined d) : onceOk w x y = true := by
  by_cases n : x = y; simp [onceOk, n]
  simp only [onceOk, Bool.or_eq_true, Bool.and_eq_true]; refine .inr ⟨once_round l i r ch a b n, all_eq_true.2 fun id _ => ?_⟩
  cases ax : w.asked id x; simp; cases ay : w.asked id y; simp
  have ex {m} (z : w.asked id m = true) : ∃ u, w.recs.zipIdx.find? (fun r => r.1.use && r.1.id == id && P.about r.1.q == m) = some u := by
    obtain ⟨s, p, q⟩ := any_eq_true.1 z; obtain ⟨j, p⟩ := mem_iff_getElem?.1 p; exact Option.isSome_iff_exists.1 (find?_isSome.2 ⟨(s, j), mem_zipIdx_iff_getElem?.2 p, q⟩)
  obtain ⟨u, eu⟩ := ex ax; obtain ⟨s, es⟩ := ex ay; simp only [eu, es, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]; refine Decidable.or_iff_not_imp_left.2 fun o => ?_
  obtain ⟨u1, u2, -⟩ := find_first (p := fun r => r.use && r.id == id && P.about r.q == x) eu; obtain ⟨s1, s2, s3⟩ := find_first (p := fun r => r.use && r.id == id && P.about r.q == y) es
  simp only [Bool.and_eq_true, beq_iff_eq] at u2 s2; obtain ⟨⟨s4, rfl⟩, rfl⟩ := s2
  have lt : u.2 < s.2 := Nat.lt_of_le_of_ne (by omega) fun e => n (by rw [e, s1] at u1; rw [← u2.2, ← Option.some.inj u1])
  obtain ⟨m, g⟩ := f _ _ (h _ _ s1 s4); obtain ⟨g1, g2⟩ := g (fun ⟨j, p, t, q, z⟩ => by simpa [z] using s3 j p t q) x ⟨_, lt, _, u1, u2.1.1, u2.1.2, u2.2⟩
  obtain ⟨b', c, p, q, t, z, e⟩ := mined_at (dp _ m) a (mt (mined_sfx (drop_suffix ..) ·) g1); have := tl _ x ax b' c p t z e
  simp only [Bool.and_eq_true, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq, length_drop] at q ⊢
  exact ⟨⟨fun k => g2 k d ch (dp _ m) a b, g1⟩, by omega⟩
theorem RN.of (i : RN w) (h : ∀ r ∈ v.recs, r.yes = true → r.e ∈ w.recs.map (·.e)) : RN v := fun a m b n x y => by
  obtain ⟨r, m, e⟩ := mem_map.1 (h a m x); obtain ⟨s, n, f⟩ := mem_map.1 (h b n y); have := i r m s n ((congrArg Rec.yes e :).trans x) ((congrArg Rec.yes f :).trans y)
  rwa [show r.id = a.id from congrArg (·.id) e, show s.id = b.id from congrArg (·.id) f, show r.round = a.round from congrArg (·.round) e, show s.round = b.round from congrArg (·.round) f,
    show r.pay = a.pay from (congrArg Rec.pay e :), show s.pay = b.pay from (congrArg Rec.pay f :)] at this
theorem mine_once {c b} (h : .once ∈ (mine E w c b).alarm) : .once ∈ w.alarm ∨ ¬∀ x ∈ mined (b :: c), ∀ y ∈ mined (b :: c), onceOk w x y = true := by
  simp only [mine, ring_al, reduceCtorEq, false_and, or_false, true_and] at h; refine h.imp_right fun h n => ?_
  rw [all_eq_true.2 fun x m => all_eq_true.2 fun y u => have m : x ∈ mined (b :: c) := mem_append_left _ (by simpa [mined] using m); Bool.and_eq_true_iff.2 ⟨n x m y u, n y u x m⟩] at h; cases h
variable {h : Host P} {i m id : Nat} {q : P.Req} {c : Chain N} {co : N.I}
theorem ask_once (a : w.hosts[i]? = some h) : let v := onAsk E w i h c co m id q; let u : Bool := actOf E w h m id q matches some (.pay ..)
    (.once ∈ v.alarm → .once ∈ w.alarm ∨ (id, P.about q) ∉ h.ln.know ∧ h.ln.mix = false ∧ (∃ r ∈ h.armed.find? (·.id == id), r.again = true) ∧ ∃ x a b d, actOf E w h m id q = some (.pay x a b d) ∧
      ∃ y ∈ h.ln.know, loose E w h c x.src y = true ∧ ∃ r ∈ w.first y.2, ∀ j ∈ P.ins r.1.q, j ∉ P.ins q) ∧
    (∃ r, v.recs = w.recs ++ [r] ∧ r.k = (u, id, q, h.who E m, h.ln.know, c) ∧ r.scr = scr E w h m q ∧ r.ans = none) ∧
    ∀ t ∈ v.hosts[i]?, h.ln.know ⊆ t.ln.know ∧ (u = true → (id, P.about q) ∈ t.ln.know) := by
  unfold onAsk; extract_lets who s arm x ks a new key w1 w2 w3 w4 w0 w5 owe w6 v u
  have e5 : w5.recs = w.recs ∧ w5.hosts = w.hosts.modify i (·.arms fun r => if r.id == id then { r with ms := m :: r.ms } else r) := by simp only [w5, w0, w4, w3, w2, w1, ring_def, World.at, and_self]
  refine ⟨fun z => ?_, ⟨_, congrArg (· ++ _) ?_, rfl, rfl, rfl⟩, ?_⟩
  · have : .once ∈ w5.alarm := by
      simp only [v, w6] at z; generalize w5 = t at z ⊢; generalize a = b at z; rcases b with _ | _ | _ | _ <;> first | exact z | (simp only [at_al, ring_al] at z; grind)
    have f1 : loose E w3 = loose E w ∧ w3.first = w.first := by simp only [w3, w2, w1, ring_def]; exact ⟨rfl, rfl⟩
    simp only [w5, w0, w4, ring_al, f1, reduceCtorEq, false_and, or_false, true_and] at this; refine this.imp (by simp [w3, w2, w1, ring_al]) ?_
    rw [show actOf E w h m id q = a from rfl]; generalize a = b; intro t
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', all_eq_false, Bool.not_eq_true] at t; obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, y, t5, t6, t7⟩ := t; split at t4; rotate_left; cases t4
    refine ⟨by simpa [new] using t1, t2, (Option.any_eq_true ..).1 t3, _, _, _, _, rfl, y, t5, t6, ?_⟩; cases e : w.first y.2 <;> rw [e] at t7; cases t7; exact ⟨_, rfl, by simpa using t7⟩
  · unfold w6; generalize w5 = t at e5 ⊢; generalize a = b; rcases b with _ | _ | _ | _ <;> simp only [World.at, ring_def, e5]
  · have ua : u = (a matches some (.pay ..)) := rfl
    rw [ua]; simp only [v, w6]; generalize w5 = t at e5 ⊢; generalize a = b; clear ua; rcases b with _ | _ | _ | _ <;> simp only [World.at, ring_def, e5, getElem?_modify_eq, ‹w.hosts[i]? = _›] <;> rintro _ ⟨⟩ <;>
      simp [Host.arms, new, x] <;> split <;> simp [*]
theorem emit_once {o} (a : w.hosts[i]? = some h) (n : ∀ m j q, o ≠ .ask m j q) : let v := emit E i co w o; (.once ∈ v.alarm → .once ∈ w.alarm) ∧ v.recs = w.recs ∧ ∀ t ∈ v.hosts[i]?, t.ln.know = h.ln.know := by
  unfold emit; rw [a]; cases o <;> first | exact absurd rfl (n _ _ _) | skip
  all_goals refine ⟨by simp [onSend, onShow, ring_al], ?_⟩; simp only [onSend, onShow, World.at, ring_def, getElem?_modify_eq, a, true_and]; intro t u; cases u; first | rfl | (dsimp only; split <;> rfl)
theorem loose_inv {a y} (l : loose E w h c a y = true) : ∃ r ∈ w.first y.2, ∃ u ∈ w.recs, u.use = true ∧ P.about u.q = y.2 ∧ ∃ z n, u.scr = some (.pay z n) ∧
    (z.till < c.length ∨ (∀ a ∈ h.e.armed, a.1 ≠ y.1) ∨ sub (P.ins r.1.q) (held E w h a c) = false ∨ N.row r.1.seen.length ≠ N.row c.length ∧ ∃ x b d, w.acts[y.1]? = some (.pay x false b d)) ∧ (∀ m ∈ mined c, (y.1, m) ∉ h.ln.know) ∧
    ∃ k ≤ N.fin, c.length - k ≤ z.till ∧ N.row r.1.seen.length = N.row (c.length - k) ∧ sub (P.ins r.1.q) (held E w h a (c.drop k)) = true := by
  obtain ⟨r, f, l⟩ := (Option.any_eq_true ..).1 l; dsimp only at l; generalize e : foldr max 0 _ = t at l
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true', any_eq_false, any_eq_true, mem_range, beq_iff_eq, all_eq_true, contains_iff_mem] at l
  obtain ⟨⟨⟨l1, l2⟩, l3⟩, k, l4, l5⟩ := l; obtain ⟨u, m, t1⟩ := mem_map.1 (till_mem (e ▸ l2)); obtain ⟨m, m'⟩ := mem_filter.1 m; simp only [Bool.and_eq_true, beq_iff_eq] at m'; rw [e] at t1; subst t1
  simp only [Rec.till, Rec.pay] at l1 l2 l5; split at l2; rotate_left; exact absurd rfl l2
  rename_i z n s; simp only [s] at l1 l5; refine ⟨r, f, u, m, m'.1, m'.2, z, n, s, ?_, l3, k, by omega, l5.1.1, l5.1.2, l5.2⟩
  rcases l1 with ((p | p) | p) | p; exact .inl p; exact .inr (.inl fun a m => by obtain ⟨a, m', rfl⟩ := mem_map.1 m; exact p.2 a m'); exact .inr (.inr (.inl p))
  refine .inr (.inr (.inr ⟨p.1, ?_⟩)); have := p.2; split at this; exact ⟨_, _, _, ‹_›⟩; cases this
theorem sub_permO {α} [BEq α] [LawfulBEq α] {a a' b : List α} (p : a.Perm a') : sub a b = sub a' b := by unfold sub; rw [p.all_eq]; simp only [p.count_eq]
theorem sub_mem {α} [BEq α] [LawfulBEq α] {a b : List α} (s : sub a b = true) : a ⊆ b := fun x m => count_pos_iff.1 (Nat.lt_of_lt_of_le (count_pos_iff.2 m) (of_decide_eq_true (all_eq_true.1 s x m)))
end LedgerRules.HushGames
