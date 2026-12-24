import UnprovedHeights.Proofs.LedgerWitnesses
import UnprovedHeights.Proofs.AcceptingRun
import UnprovedHeights.Proofs.SameState
import Authority.AuthorityProofs.Plain
/-! Held is met by any witnesses, fails on a loss, and a lax that is lax on the last block only fails Other. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator.HeldLaxTests
/-- P needs finitely many strings. -/
def Cp (P : (Str → Prop) → Prop) : Prop := ∃ l : List Str, ∀ S : Str → Prop, (∀ s ∈ l, S s) → P S
variable {P Q : (Str → Prop) → Prop} {α : Type}
theorem Cp.in (l : List Str) : Cp fun S => ∀ s ∈ l, S s := ⟨l, fun _ => id⟩
theorem Cp.one (s) : Cp (· s) := ⟨[s], fun _ h => h _ (.head _)⟩
theorem Cp.to (a : Cp P) (h : ∀ S, P S → Q S) : Cp Q := a.imp fun _ x S y => h S (x S y)
theorem Cp.and : Cp P → Cp Q → Cp fun S => P S ∧ Q S := fun ⟨a, x⟩ ⟨b, y⟩ => ⟨a ++ b, fun S h => (List.forall_mem_append.1 h).imp (x S) (y S)⟩
theorem Cp.if {p : Prop} (h : p → Cp P) : Cp fun S => p → P S := if x : p then (h x).to fun _ y _ => y else ⟨[], fun _ _ => (absurd · x)⟩
theorem Cp.mem {P : α → (Str → Prop) → Prop} : ∀ {l : List α}, (∀ a ∈ l, Cp (P a)) → Cp fun S => ∀ a ∈ l, P a S
  | [], _ => ⟨[], fun _ _ => nofun⟩
  | _ :: _, h => ((h _ (.head _)).and (mem fun a m => h a (.tail _ m))).to fun S => (List.forall_mem_cons (p := (P · S))).2
theorem Cp.lt {P : ℕ → (Str → Prop) → Prop} {n} (h : ∀ j < n, Cp (P j)) : Cp fun S => ∀ j < n, P j S :=
  (mem fun j m => h j (List.mem_range.1 m)).to fun _ x j l => x j (List.mem_range.2 l)
variable {T : Str → Prop} {c : Cfg} {ch : Chain}
theorem climbs {t y} : ∀ {n r}, Climbs T t y n r → Cp (Climbs · t y n r)
  | 0, _, h => ⟨[], fun _ _ => h⟩
  | _ + 1, _, ⟨a, b, u, v, _, e, .inl h⟩ => ((Cp.one _).and (climbs h)).to fun _ x => ⟨a, b, u, v, x.1, e, .inl x.2⟩
  | _ + 1, _, ⟨a, b, u, v, _, e, .inr h⟩ => ((Cp.one _).and (climbs h)).to fun _ x => ⟨a, b, u, v, x.1, e, .inr x.2⟩
theorem climbsAt {p y} : ∀ {n r}, ClimbsAt T p y n r → Cp (ClimbsAt · p y n r)
  | 0, _, h => ⟨[], fun _ _ => h⟩
  | _ + 1, _, ⟨a, b, u, v, _, e, h⟩ => ((Cp.one _).and (climbsAt h)).to fun _ x => ⟨a, b, u, v, x.1, e, x.2⟩
theorem tie {x q} (t : Tie T x q) : Cp (Tie · x q) := (((Cp.lt fun j _ => .one (two 12 0 (q.y0 j) [])).and (Cp.lt fun j _ => .one (two 12 0 (q.y1 j) []))).and ((Cp.one _).and (.one _))).to
  fun _ h => ⟨fun j l => ⟨h.1.1 j l, (t.1 j l).2⟩, fun p j l => ⟨h.1.2 j l, (t.2 p j l).2⟩, ⟨h.2.1, t.3.2⟩, h.2.2, t.4.2⟩
theorem rel {x q w} (r : Rel c T x q w) : Cp (Rel c · x q w) :=
  ((Cp.lt fun j l => (Cp.if fun u => ((Cp.in _).and (climbs (r.real j l u).2.2.2.1)).and (.lt (P := fun f S => (w.ins j).b ≤ f → Absent S (x.recs.getD f []) ((w.ins j).o.nf c f))
      fun f m => .if fun n => let ⟨k, a, b, _, t, d, e⟩ := (r.real j l u).2.2.2.2 f n m; ((Cp.one _).and (climbs e)).to fun _ y => ⟨k, a, b, y.1, t, d, y.2⟩)).and
      ((Cp.one ((w.ins j).yc c x.e)).and ((Cp.one ((w.ins j).yc c (x.e + 1))).and (.one (w.out c x j))))).and (.in _)).to fun _ h =>
    ⟨fun j l u => let y := (h.1 j l).1 u; let z := r.real j l u; ⟨z.1, y.1.1, z.2.2.1, y.1.2, fun f a b => y.2 f b a⟩, r.dummy, fun j l => ⟨(h.1 j l).2.1, (r.y0 j l).2⟩,
      fun p j l => ⟨(h.1 j l).2.2.1, (r.y1 p j l).2⟩, fun j l => (r.outs j l).imp_right (.imp_right (.imp_left fun _ => (h.1 j l).2.2.2)), r.bal, r.len, h.2, r.B.2⟩
theorem rel2 {L x q pc w s} (r : RelSeat c T L x q pc w s) : Cp (RelSeat c · L x q pc w s) :=
  (((rel r.1).and (.lt fun j _ => .one (two 3 0 (s.bl j) w.kd))).and (((Cp.one _).and ((Cp.one _).and (.one _))).and (((Cp.one _).and (.one _)).and
      (.if fun t => climbsAt (r.on t).2.2.2.2.2.1)))).to fun _ h => ⟨h.1.1, fun j l t => ⟨(r.ak j l t).1, h.1.2 j l, (r.ak j l t).2.2⟩, ⟨h.2.1.1, r.fe.2⟩, r.nums, r.u,
    ⟨r.Dp.1, h.2.1.2.1, r.Dp.2.2⟩, ⟨r.po.1, r.po.2.1, h.2.1.2.2, r.po.2.2.2⟩, r.close, r.acc, r.rem,
    fun t => let ⟨a, b, d, f, ⟨g, i, _⟩, _, m⟩ := r.on t; ⟨a, b, d, f, ⟨g, i, h.2.2.1⟩, h.2.2.2 t, m⟩⟩
/-- Witnesses for V's own statements (as RelFull.rel gives), seated on pressed words only, can be named. -/
theorem held_of {ys} {A : ℕ → Bool} {C : Str → Str → Prop} (v : Valid c ch ys) (h : ∀ y ∈ ys, A y.f.t → ∀ x ∈ y.st, ∃ q w s, Tie T x q ∧ RelSeat c T (fun _ Y _ => ¬ C Y x.m) x q [] w s) (N : Claims) :
    ∃ l, Claims.Held c {N with strs := l} ch A C := Exists.imp (fun _ x z m => x _ (fun _ => id) z m) <| Cp.mem (P := fun z S => A z.1.t → ∀ g < (z.1.n + 1) / 2, ∃ x i q w s,
      Derived c x ch ⟨z.1, i, []⟩ g ∧ (x.id = z.2.id ∧ x.l = z.1.l) ∧ Tie S x q ∧ RelSeat c S (fun _ Y _ => ¬ C Y z.2.m) x q [] w s) fun z m => .if fun n => .lt fun g l => by
  obtain ⟨-, y, u, e, k⟩ := v.signs.2 z m
  obtain ⟨x, a, d⟩ := v.st y u g (e ▸ l)
  obtain ⟨q, w, s, t, r⟩ := h y u (e ▸ n) x (List.mem_of_getElem? a)
  have k := k x (List.mem_of_getElem? a)
  exact ((tie t).and (rel2 r)).to fun _ o => ⟨x, y.ids, q, w, s, e ▸ ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8⟩, k.2, o.1, k.1 ▸ o.2⟩
/-- With no proof tested: on a loss, Held fails, or the names hold a pair. -/
theorem held_fails {net g bs s ks} {N : Claims} {C} (t : ledgerV c net g bs = some (s, ks)) (p : parse c bs = some ch) (f : N.Fits) (h : N.Held c ch (fun _ => true) C)
    (x : (ch.Sup c N.notes ∨ ch.Dbl c N.notes ∨ N.Dev c ch) ∨ N.Thf c ch C) : Pair (·.take 62) (N.Pub c ch) ∨ Pair nmf (N.Pub c ch) := by_contra fun n => by
  obtain ⟨⟨_, q, o, v⟩, -⟩ := ledgerV_ok _ _ _ _ _ _ t
  cases p.symm.trans q
  obtain ⟨a, b⟩ := mixed (App := fun _ _ => False) (lk := fun _ _ => []) o v f (by simp) (fun _ y => ⟨y, y⟩) (mt .inl n) (mt .inr n) h
  exact x.elim a fun y => let ⟨_, _, _, _, _, z⟩ := b y; z
theorem bare {net g} : ∀ {bs s z}, LS.run c net g s bs = some z → ∀ b ∈ bs, ∀ u ∈ cols b, u[8]? = some [] → u.getD 1 [] = []
  | b :: _, s, _, h, _, .head _, u, x, e => by
    obtain ⟨⟨_, k⟩, h, -⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨p, q⟩, -⟩ := TakenAlike.step_log (b' := []) (u' := []) h
    have B := @Option.bind_eq_some_iff.{0, 0}
    obtain ⟨_, d, h⟩ := B.1 h
    iterate 4 obtain ⟨_, -, h⟩ := B.1 h
    obtain ⟨ys, m, h⟩ := B.1 h
    iterate 9 obtain ⟨_, -, h⟩ := B.1 h
    cases h; cases d.symm.trans x
    replace p := p _ fun _ _ => rfl
    rcases ys with _ | ⟨y, _⟩
    · by_contra n
      obtain ⟨i, w⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.eq_nil_of_length_eq_zero n)
      rw [LaxLedger.at', w] at p
      obtain ⟨_, p⟩ := TakenAlike.run_inv p
      obtain ⟨_, _, -, p⟩ := LaxLedger.bind_inv ((if_neg n).symm.trans p); obtain ⟨_, _, -, ⟨⟩⟩ := LaxLedger.bind_inv p
    · have := List.length_pos_iff.2 (LaxLedger.mines_st m y (.head _)).1.1.2
      have := (TakenAlike.mines_n m y (.head _)).1
      simp only [LaxLedger.at', List.getD_eq_getElem?_getD, e, List.map_cons, List.sum_cons, Form.stubs, Option.getD_some, List.length_nil] at q
      omega
  | _ :: _, _, _, h, b, .tail _ m, u, x, e => let ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; let ⟨_, h, _⟩ := Option.map_eq_some_iff.1 h; bare h b m u x e
/-- A lax that accepts only where theN takes all but the last block fails Other, given one taken chain with a form below its last block. -/
theorem last_fails {lax} (l : ∀ c x r g bs, lax c x r g bs ≠ none → theN.run c x.2 r g bs.dropLast ≠ none) {f r g bs b u} (t : theN.run c f r g bs ≠ none)
    (p : ∀ z ∈ bs, cols z ≠ none) (m : b ∈ bs.dropLast) (x : cols b = some u) (n : u.getD 1 [] ≠ []) : ¬ Other theN lax := fun ⟨o, _⟩ => by
  obtain ⟨bs', e, k⟩ := ((o c (fun _ => true) f r g bs).2 ((o c _ f r g bs).1 t)).1 (bs.zipIdx.map fun z => ((cols z.1).getD []).set 8 [])
    (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun z y => by
      obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 (p _ (List.fst_mem_of_mem_zipIdx y))
      refine ⟨w, e, List.forall₂_of_length_eq_of_get (by simp [e]) fun i _ _ => ?_, fun j => or_iff_not_imp_left.2 fun h => ?_⟩
      · simp only [e, Option.getD_some, List.get_eq_getElem, List.getElem_set]; split <;> simp
      · rw [e, Option.getD_some, List.getElem?_set_ne (by rintro rfl; simp at h)]))
  obtain ⟨_, k⟩ := Option.ne_none_iff_exists'.1 (l _ _ _ _ _ k)
  obtain ⟨_, _, -, k, -⟩ := run_in k
  obtain ⟨-, _, _, k, -⟩ := run_ok k
  obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.1 k
  rw [show (fun z : Str × ℕ => ((cols z.1).getD []).set 8 []) = (fun z => ((cols z).getD []).set 8 []) ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst, List.map_map] at e
  obtain ⟨b', m', y⟩ := List.mem_map.1 (show _ ∈ bs'.dropLast.map cols by rw [List.map_dropLast, e, ← List.map_dropLast]; exact List.mem_map_of_mem m)
  have := bare k b' m' _ y (List.getElem?_set_self (by rw [x, Option.getD_some, (TakenAlike.col_ok x).2.1]; decide))
  beta_reduce at this
  rw [x, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by decide), ← List.getD_eq_getElem?_getD] at this
  exact n this
end ByteValidator.HeldLaxTests
#print axioms ByteValidator.HeldLaxTests.held_of
#print axioms ByteValidator.HeldLaxTests.held_fails
#print axioms ByteValidator.HeldLaxTests.last_fails
