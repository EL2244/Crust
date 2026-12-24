import Vrf.Hash.OneInput.Proof.Program
/-! What the ideal game shows of its draw. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Common.Ahead Vrf.Core Vrf.View Function
variable {Msg X : Type} {s : Shape Msg} {e : s.Pt ↪ X} {n : ℕ} {salt : Fin n → Half}
  {l l' : History s e n} {w w' : Draw s X n} {k : Cell s n} {m : Msg}

def Opens (l : History s e n) (a : Entry s n) : Prop := Proved l a.cell a.2.2 ∨ Void l a.cell
def Asked (l : History s e n) (k : Cell s n) (m : Msg) : Prop := ∃ b, (.prove k.1 (k.2, m) (), b) ∈ l
/-- The bits in the history are those of the draw. -/
def Right (l : History s e n) (w : Draw s X n) : Prop := ∀ (k : Cell s n) m b, (.prove k.1 (k.2, m) (), b) ∈ l → b = (w.choice k m).isSome
def Known (l : History s e n) (w : Draw s X n) (k : Cell s n) : Part s → Prop
  | .seed => Corrupt l k.1
  | .rand => Void l k ∨ ∃ m, Proved l k m
  | .chain i j => Void l k ∨ ∃ m, Proved l k m ∧ ∃ z ∈ w.choice k m, z.2 i ≤ j
  | .leaf => True
  | .digest m _ => Void l k ∨ (∃ m, Proved l k m) ∨ Asked l k m
def look (l : History s e n) (w : Draw s X n) (k : Cell s n) : Part s → Node
  | .digest m t => if Asked l k m then w.val k (.digest m t) else w.seen k l (.digest m t)
  | p => w.val k p
structure Agree (l : History s e n) (w' w : Draw s X n) : Prop where
  table : w'.1 = w.1
  seeds : ∀ u, Corrupt l u → w'.2.1 u = w.2.1 u
  vals : ∀ k p, Known l w k p → look l w' k p = look l w k p
  shifts : ∀ k m t, Void l k → w'.2.2.2 (k, m, t) = w.2.2.2 (k, m, t)

theorem Void.mono (h : Void l k) (sub : l ⊆ l') : Void l' k :=
  h.imp (@sub _) fun ⟨m, m', a, b, c⟩ => ⟨m, m', a, sub b, sub c⟩
theorem Known.mono {p} (h : Known l w k p) (sub : l ⊆ l') : Known l' w k p := by
  cases p with
  | seed => exact sub h
  | rand => exact h.imp (·.mono sub) fun ⟨m, a⟩ => ⟨m, sub a⟩
  | chain => exact h.imp (·.mono sub) fun ⟨m, a, b⟩ => ⟨m, sub a, b⟩
  | leaf => trivial
  | digest => exact h.imp (·.mono sub) (.imp (fun ⟨m, a⟩ => ⟨m, sub a⟩) fun ⟨b, a⟩ => ⟨b, sub a⟩)
theorem Proved.asked (h : Proved l k m) : Asked l k m := ⟨_, h⟩
theorem Proved.one {m'} (h : Proved l k m) (h' : Proved l k m') (v : ¬ Void l k) : m = m' := by_contra fun n => v (.inr ⟨m, m', n, h, h'⟩)
theorem Right.some (r : Right l w) (h : Proved l k m) : ∃ z, w.choice k m = some z := Option.isSome_iff_exists.1 (r k m _ h).symm
theorem seen_unmarked {t} (h : ¬ w.Marked k l m t) : w.seen k l (.digest m t) = w.val k (.digest m t) := if_neg h
theorem unmarked (ok : s.Ok) (r : Right l' w) (sub : l ⊆ l') (v : ¬ Void l' k) (a : Asked l' k m) (t) : ¬ w.Marked k l m t := by
  rintro ⟨-, m₀, ne, p, z, hz, d⟩
  obtain ⟨_ | _, a⟩ := a
  · exact ((choose_none s).1 (Option.isSome_eq_false_iff.1 (r k m _ a).symm |> Option.isNone_iff_eq_none.1)).1 t
      (d ▸ choose_valid ok hz)
  · exact ne (Proved.one (sub p) a v)
namespace Agree
variable (h : Agree l w' w)
include h
theorem row (a : Asked l k m ∨ Void l k) (t) : w'.val k (.digest m t) = w.val k (.digest m t) := by
  have := h.vals k (.digest m t) (a.elim (.inr ∘ .inr) .inl)
  by_cases b : Asked l k m
  · simpa only [look, if_pos b] using this
  · rwa [look, look, if_neg b, if_neg b, seen_unmarked fun u => u.1 (a.resolve_left b), seen_unmarked fun u => u.1 (a.resolve_left b)] at this
theorem choice (a : Asked l k m ∨ Void l k) : w'.choice k m = w.choice k m :=
  congrArg (chooseI s · m) (funext (h.row a))
theorem known {p} : Known l w' k p ↔ Known l w k p := by
  cases p <;> try rfl
  exact or_congr_right (exists_congr fun m => and_congr_right fun a => by rw [h.choice (.inl a.asked)])
theorem shown {p} : w'.Shown k l p ↔ w.Shown k l p := by
  cases p <;> try rfl
  exact or_congr_right (and_congr_right fun _ => or_congr_right (exists_congr fun m => and_congr_right fun a => by
    rw [h.choice (.inl a.asked)]))
theorem marked {l₀ t} (sub : l₀ ⊆ l) (v : w'.val k (.digest m t) = w.val k (.digest m t)) : w'.Marked k l₀ m t ↔ w.Marked k l₀ m t :=
  and_congr_right fun _ => exists_congr fun m₀ => and_congr_right fun _ => and_congr_right fun a => by
    rw [h.choice (.inl (Proved.asked (sub a))), v]
theorem leaf (u) : w'.leaf u = w.leaf u := funext fun _ => h.vals _ .leaf trivial
theorem pk (u) : w'.pk e salt u = w.pk e salt u := by rw [Draw.pk, h.table, h.leaf]; rfl
theorem r (a : Void l k ∨ ∃ m, Proved l k m) : w'.r k = w.r k := congrArg (cut s.n · s.short) (h.vals k .rand a)
theorem chain {i j} (a : Known l w k (.chain i j)) : w'.val k (.chain i j) = w.val k (.chain i j) := h.vals k _ a
theorem seen (ok : s.Ok) (r : Right l w) {p} (a : w.Shown k l p) : w'.seen k l p = w.seen k l p := by
  cases p with
  | seed => exact h.vals k .seed a
  | rand => exact h.vals k .rand (.inl (.inl a))
  | chain i j => exact h.chain (a.elim (.inl ∘ .inl) fun a => a.2.imp_right fun ⟨m, b, z, c, d⟩ => ⟨m, b, z, c, d.le⟩)
  | leaf => exact h.vals k .leaf trivial
  | digest m t =>
    by_cases b : Asked l k m
    · have u : ¬ w.Marked k l m t := fun u => unmarked ok r (List.Subset.refl _) u.1 b t u
      rw [seen_unmarked u, seen_unmarked fun x => u ((h.marked (List.Subset.refl _) (h.row (.inl b) t)).1 x), h.row (.inl b)]
    · simpa only [look, if_neg b] using h.vals k (.digest m t) (a.imp_right .inl)
theorem point (r : Right l w) {p} (a : w.Shown k l p) : w'.point e salt k p = w.point e salt k p := by
  cases p with
  | seed => exact congrArg (Point.slot · _) (h.seeds _ a)
  | rand => exact congrArg Point.rand (h.vals k .seed a)
  | chain i j =>
    cases j using Fin.cases with
    | zero => exact congrArg (Point.start · _) (h.vals k .seed (a.resolve_right fun b => b.1 rfl))
    | succ j => exact congrArg (Point.step _ _ _) (h.chain (a.elim (.inl ∘ .inl) fun a =>
        a.2.imp_right fun ⟨m, b, z, c, d⟩ => ⟨m, b, z, c, Fin.le_castSucc_iff.2 d⟩))
  | leaf =>
    have this (i : Fin s.v) : w'.val k (.chain i (.last _)) = w.val k (.chain i (.last _)) :=
      h.chain (a.imp_right fun ⟨m, b⟩ => let ⟨z, c⟩ := r.some b; ⟨m, b, z, c, Fin.le_last _⟩)
    simp only [Draw.point, h.r a, this]
  | digest => simp only [Draw.point, h.r a, h.pk]
theorem tip (r : Right l w) {a : Entry s n} (o : Opens l a) : tipOf e salt w' a = tipOf e salt w a := by
  have this (i : Fin s.v) : Known l w a.cell (.chain i (((w.choice a.cell a.2.2).getD (s.tries, 0)).2 i)) :=
    o.symm.imp_right fun b => let ⟨z, c⟩ := r.some b; ⟨_, b, z, c, by rw [c]; rfl⟩
  simp only [Draw.tip, h.pk, h.r (o.symm.imp_right fun b => ⟨_, b⟩), h.choice (o.imp_left Proved.asked), fun i => h.chain (this i)]
theorem back (ok : s.Ok) {l₀} (r : Right l w) (sub : l₀ ⊆ l) : Agree l₀ w' w := by
  refine ⟨h.table, fun u a => h.seeds u (sub a), fun k p a => ?_, fun k m t a => h.shifts k m t (a.mono sub)⟩
  have a' := h.vals k p (a.mono sub)
  cases p <;> try exact a'
  rename_i m t
  by_cases b : Asked l k m ∨ Void l k
  · have v := h.row b t
    simp only [look, Draw.seen, v, h.marked sub v]
    by_cases u : w.Marked k l₀ m t
    · rw [h.shifts k m t (by_contra fun c => unmarked ok r sub c (b.resolve_right c) t u)]
    · simp only [u, if_false]
  · rw [not_or] at b
    have na : ¬ Asked l₀ k m := fun ⟨c, d⟩ => b.1 ⟨c, sub d⟩
    obtain ⟨m₁, p₁⟩ := (a.resolve_left fun c => b.2 (c.mono sub)).resolve_right na
    have (u : Draw s X n) : u.Marked k l m t ↔ u.Marked k l₀ m t :=
      ⟨fun ⟨_, m₀, x, y, z⟩ => ⟨fun c => b.2 (c.mono sub), m₀, x, Proved.one (sub p₁) y b.2 ▸ p₁, z⟩,
        fun ⟨_, m₀, x, y, z⟩ => ⟨b.2, m₀, x, sub y, z⟩⟩
    simpa only [look, Draw.seen, if_neg na, if_neg b.1, this] using a'
theorem right (r : Right l w) : Right l w' := fun k m b a => by rw [h.choice (.inl ⟨b, a⟩)]; exact r k m b a
end Agree

variable (e salt) (χ : PMF (Fin n → Half)) (corrupt : Bool)
local notation "S" => system s e χ corrupt
/-- The oracle of the ideal game. -/
def ideal (l : History s e n) (ω : Full s X n) (x : X) : Node := pickOr (fun a => Opens l a ∧ e (tipOf e salt ω.1 a) = x) ω.2
  (pickOr (fun a : Cell s n × Part s => ω.1.Shown a.1 l a.2 ∧ e (ω.1.point e salt a.1 a.2) = x) (fun a => ω.1.seen a.1 l a.2) (ω.1.1 x))
def ans (ω : Full s X n) : (c : (S).Ask) → (S).Reply c
  | .output a => some (ω.2 a)
  | .act a => ω.1.answer e corrupt a
  | .peek p => p.elim
def twin (b : Bool) (ω : Full s X n) :=
  host e χ corrupt (fun L => if b then whole e salt ω else ideal e salt (System.acts L) ω) (ans e χ corrupt ω)
def opt {α : Type} (P : Prop) (a : α) : Option α := if P then some a else none
theorem opt_eq {α : Type} {P P' : Prop} {a a' : α} : opt P a = opt P' a' ↔ (P ↔ P') ∧ (P' → a = a') := by
  by_cases h : P <;> by_cases h' : P' <;> simp [opt, h, h']
def view (L : (S).Log) (ω : Full s X n) := let l : History s e n := System.acts L
  (ω.1.1, fun u => opt (Corrupt l u) (ω.1.2.1 u), fun a : Cell s n × Part s => opt (Known l ω.1 a.1 a.2) (look l ω.1 a.1 a.2),
    fun a : Cell s n × Msg × Fin s.tries => opt (Void l a.1) (ω.1.2.2.2 a), fun a => opt (¬ System.Fresh L a) (ω.2 a))
variable {e χ corrupt} {L : (system s e χ corrupt).Log} {ω ω' : Full s X n}
theorem view_iff : view e χ corrupt L ω' = view e χ corrupt L ω ↔
    Agree (System.acts L) ω'.1 ω.1 ∧ ∀ a, ¬ System.Fresh L a → ω'.2 a = ω.2 a := by
  simp only [view, Prod.mk.injEq]
  exact ⟨fun ⟨a, b, c, d, f⟩ => ⟨⟨a, fun u => (opt_eq.1 (congrFun b u)).2, fun k p => (opt_eq.1 (congrFun c (k, p))).2,
      fun k m t => (opt_eq.1 (congrFun d (k, m, t))).2⟩, fun u => (opt_eq.1 (congrFun f u)).2⟩,
    fun ⟨h, f⟩ => ⟨h.table, funext fun u => opt_eq.2 ⟨.rfl, h.seeds u⟩, funext fun a => opt_eq.2 ⟨h.known, h.vals _ _⟩,
      funext fun a => opt_eq.2 ⟨.rfl, h.shifts _ _ _⟩, funext fun a => opt_eq.2 ⟨.rfl, f a⟩⟩⟩
theorem opened_iff {l : History s e n} {a} : @System.Opened _ _ (S) l a ↔ Opens l a :=
  ⟨fun ⟨_, b, c⟩ => c.imp (fun x => b.subset x) (·.mono b.subset), fun h => ⟨l, List.suffix_rfl, h⟩⟩
theorem acts_sub (c : (c : (S).Ask) × (S).Reply c) : System.acts L ⊆ System.acts (c :: L) := (List.Sublist.filterMap _ (List.sublist_cons_self ..)).subset
theorem views (ok : s.Ok) : Views (twin e salt χ corrupt false) (view e χ corrupt) fun L ω => Right (System.acts L) ω.1 := by
  have keeps (ω : Full s X n) (x L) (r : Right (System.acts L) ω.1) : Right (System.acts (twin e salt χ corrupt false ω x L).2) ω.1 := by
    rcases x with x | a | a | p
    · exact r
    · exact r
    · intro k m b h
      rcases List.mem_cons.1 h with h | h
      · cases h; simp [ans, Draw.answer]
      · exact r k m b h
    · exact p.elim
  refine ⟨keeps, fun L ω ω' r v => (view_iff.1 v).1.right r, fun ω ω' x L r v => ?_⟩
  obtain ⟨h, y⟩ := view_iff.1 v
  rcases x with x | c
  · refine ⟨congrArg (·, L) (pickOr_congr (fun a => and_congr_right fun o => by rw [h.tip r o]) (fun a o => y a fun f => f.1 (opened_iff.2 o.1))
      (pickOr_congr (fun a => (and_congr_left' h.shown).trans (and_congr_right fun o => by rw [h.point r o]))
        (fun a o => h.seen ok r (h.shown.1 o.1)) (congrFun h.table x))), v⟩
  have same : ans e χ corrupt ω' c = ans e χ corrupt ω c := by
    rcases c with a | (⟨u, ⟨c, m⟩, _⟩ | u) | p
    · exact congrArg some (y a fun f => f.2 _ List.mem_cons_self)
    · have a : Asked (System.acts (twin e salt χ corrupt false ω (.inr (.act (.prove u (c, m) ()))) L).2) (u, c) m := ⟨_, List.mem_cons_self⟩
      refine congrArg (·, ()) ?_
      rw [h.choice (.inl a)]
      refine Option.map_congr fun z hz => ?_
      have p : Proved (System.acts (twin e salt χ corrupt false ω (.inr (.act (.prove u (c, m) ()))) L).2) (u, c) m := by
        obtain ⟨b, a⟩ := a; have := keeps ω _ L r _ _ _ a; rw [hz] at this; cases this; exact a
      rw [h.r (.inr ⟨_, p⟩), h.table, h.leaf]
      simp only [fun i => h.chain (i := i) (.inr ⟨m, p, z, hz, le_rfl⟩)]
    · cases corrupt
      · rfl
      · exact congrArg some (h.seeds u List.mem_cons_self)
    · exact p.elim
  exact ⟨by simp only [twin, host, same], view_iff.2 ⟨h.back ok (keeps ω _ L r) (acts_sub _), fun a f => y a fun g =>
    f ⟨fun o => g.1 (opened_iff.2 ((opened_iff.1 o).imp (fun x => acts_sub _ x) (·.mono (acts_sub _)))),
      fun r o => g.2 r (List.mem_cons_of_mem _ o)⟩⟩⟩
end Vrf.Hash.OneInput
