import Ledger.LeakTableDefs
/-! Fix in general, and what each event lists. -/
namespace Hide
variable {τ : Type} [DecidableEq τ] {ω : K τ Nat → Nat} {L ans} {n : Tm τ → Tm τ}
set_option linter.unusedSectionVars false
theorem isW_iff {x : Tm τ} : x.IsW ↔ ∃ v, x = .w v := by cases x <;> simp [Tm.IsW]
theorem Same.symm' {x y : Tm τ} (h : Same n x y) : Same n y x := by
  cases x <;> cases y <;> simp_all [Same]
theorem Same.trans' {x y z : Tm τ} (h : Same n x y) (g : Same n y z) : Same n x z := by
  cases x <;> cases y <;> cases z <;> simp_all [Same]
theorem Same.rfl' {x : Tm τ} (h : ¬ x.IsW) : Same n x x := by cases x <;> simp_all [Same, Tm.IsW]
theorem opened_iff {t a} : Opened n (.h t a) ↔ ∀ y ∈ a.map n, y.IsW := by simp [Opened]
theorem Same.opened {x y : Tm τ} (h : Same n x y) (o : Opened n x) : Opened n y := by
  cases x <;> cases y <;> simp only [Same, opened_iff] at h o ⊢ <;> first | exact h.2 ▸ o | exact o
theorem words : ∀ {l : List (Tm τ)}, (∀ y ∈ l, y.IsW) → ∃ vs : List Nat, l = vs.map .w
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨v, rfl⟩ := isW_iff.1 (h x (by simp))
    obtain ⟨vs, rfl⟩ := words (l := l) fun y hy => h y (by simp [hy])
    exact ⟨v :: vs, rfl⟩
variable (F : Fix ω L ans n)
include F
theorem Fix.kw (v) : (n (.w v)).IsW := by rw [F.w]; trivial
theorem Fix.kw' {x} (h : x.IsW) : (n x).IsW := by obtain ⟨v, rfl⟩ := isW_iff.1 h; exact F.kw v
theorem Fix.known {x} (o : Opened n x) : (n x).IsW := by
  by_cases h : ∃ e ∈ L, Same n x e.1
  · obtain ⟨e, m, s⟩ := h; rw [F.hit e m x s]; trivial
  · cases x with
    | h t a => obtain ⟨vs, e⟩ := words (opened_iff.1 o); rw [F.opn t a vs (fun e m s => h ⟨e, m, s⟩) e]; trivial
    | _ => exact o.elim
theorem Fix.handle {x} (w : ¬ x.IsW) (o : ¬ Opened n x) (k : (n x).IsW) : ∃ e ∈ L, Same n x e.1 := by
  by_contra h
  cases x with
  | w => exact w trivial
  | atom i => rw [F.atom i fun e m s => h ⟨e, m, s⟩] at k; exact k
  | h t a => rw [F.sec t a (fun e m s => h ⟨e, m, s⟩) o] at k; exact k
theorem Fix.congr {x y} (s : Same n x y) : n x = n y := by
  by_cases h : ∃ e ∈ L, Same n x e.1
  · obtain ⟨e, m, g⟩ := h; rw [F.hit e m x g, F.hit e m y (s.symm'.trans' g)]
  · have h1 : ∀ e ∈ L, ¬ Same n x e.1 := fun e m g => h ⟨e, m, g⟩
    have h2 : ∀ e ∈ L, ¬ Same n y e.1 := fun e m g => h ⟨e, m, s.trans' g⟩
    cases x <;> cases y <;> try exact s.elim
    · rw [show _ = _ from s]
    · rename_i t a t' a'
      by_cases o : Opened n (.h t a)
      · obtain ⟨vs, e⟩ := words (opened_iff.1 o)
        rw [F.opn t a vs h1 e, F.opn t' a' vs h2 (s.2 ▸ e), s.1]
      · rw [F.sec t a h1 o, F.sec t' a' h2 fun g => o (s.symm'.opened g), s.1, s.2]
theorem Fix.secret {x} (k : ¬ (n x).IsW) : (∃ i, x = .atom i ∧ n x = x) ∨ ∃ t a, x = .h t a ∧ n x = .h t (a.map n) := by
  have h : ∀ e ∈ L, ¬ Same n x e.1 := fun e m s => k (by rw [F.hit e m x s]; trivial)
  cases x with
  | w v => exact (k (F.kw v)).elim
  | atom i => exact .inl ⟨i, rfl, F.atom i h⟩
  | h t a => exact .inr ⟨t, a, rfl, F.sec t a h fun o => k (F.known o)⟩
/-- a secret node equals only itself -/
theorem Fix.inj' {x y} (k : ¬ (n x).IsW) (e : n x = n y) : Same n x y := by
  rcases F.secret k with ⟨i, rfl, a⟩ | ⟨t, l, rfl, a⟩ <;>
    rcases F.secret (e ▸ k : ¬ (n y).IsW) with ⟨j, rfl, b⟩ | ⟨t', l', rfl, b⟩ <;>
    rw [a, b] at e <;> simpa [Same] using e
/-- nodes that are not open have one word only if they are one node -/
theorem Fix.inj {x y} (wx : ¬ x.IsW) (wy : ¬ y.IsW) (ox : ¬ Opened n x) (oy : ¬ Opened n y) (e : n x = n y) :
    Same n x y := by
  by_cases k : (n x).IsW
  · obtain ⟨a, ma, sa⟩ := F.handle wx ox k
    obtain ⟨b, mb, sb⟩ := F.handle wy oy (e ▸ k)
    rw [F.hit a ma x sa, F.hit b mb y sb] at e
    have := List.inj_on_of_nodup_map (List.nodup_cons.1 F.nodup).2 ma mb (Tm.w.inj e)
    exact sa.trans' (this ▸ sb.symm')
  · exact F.inj' k e
/-- a handle is no answer of H -/
theorem Fix.not_ans {x v} (w : ¬ x.IsW) (o : ¬ Opened n x) (e : n x = .w v) : v ∉ ans := fun m => by
  obtain ⟨a, ma, sa⟩ := F.handle w o (by rw [e]; trivial)
  rw [F.hit a ma x sa] at e
  exact o (sa.symm'.opened (F.ans a ma (Tm.w.inj e ▸ m)))
end Hide

namespace PrunedLedger
open Hide
variable {P : Params} {U : Nat} {S : Scheme Nat} {rs : List Nat} {ps : List (Entry U T)}
local notation "E" => envT (U := U) S rs
/-- nodes that an event lists but that are open when it ends -/
inductive Extra (P : Params) (E' : Env U T) : Ev U → T → Prop
  | prev e j : Extra P E' (.job e j) ((e.op P E' (e.pred P j)).desc .h)
  | A e j : Extra P E' (.job e j) ((e.op P E' j).desc .h)
  | pad e j x i : (.inr x, i) ∈ e.at P E' j → Extra P E' (.job e j) (e.pad E' i)
  | cm e j x i : (.inr x, i) ∈ e.at P E' j → Extra P E' (.job e j) (((e.note E' i x).tri .h).cm .h)
  | u e j : Extra P E' (.job e j) (.h .pub [.w e.q.id])
  | g e j k N i : (.inl (k, N), i) ∈ e.at P E' j → Extra P E' (.job e j) ((N.tri .h).cm .h)
  | AS e j : Extra P E' (.jobS e j) ((e.op P E' j).desc .h)
  | msg e j : Extra P E' (.jobS e j) ((e.plan P E').run.msg .h)
  | an e ch ep fee : Extra P E' (.release e ch ep fee) (anchorT P ch)
  | tx e ch ep fee : Extra P E' (.release e ch ep fee) ((e.eff P E').tx .h)
  | r a : Extra P E' (.corrupt a) (sigKey .h (E'.sk a))

theorem chunk_map' {α β} (f : α → β) (l : List α) (j) : chunk P (l.map f) j = (chunk P l j).map f := by simp [chunk]
theorem at_acts {e : Entry U T} {j x} (h : x ∈ e.at P E j) : e.q.acts[x.2]? = some x.1 :=
  mem_order.1 (List.mem_of_mem_drop (List.mem_of_mem_take h))
theorem at_ins {e : Entry U T} {j y i} (h : (.inl y, i) ∈ e.at P E j) : y ∈ e.q.ins := by
  simpa using List.mem_of_getElem? (at_acts h)
def actOf (e : Entry U T) (E' : Env U T) : ((Nat × Note T) ⊕ (T × Nat)) × Nat → Act T
  | (.inl y, i) => .spend ((E'.K e.a).full .h y.1 y.2) (e.co E' 1 i)
  | (.inr x, i) => .out (akOf E' e.a (e.co E' 4 i)) x.2 (e.co E' 1 i) ((e.note E' i x).tri .h).κ (e.co E' 2 i)
def βOf (e : Entry U T) (E' : Env U T) : ((Nat × Note T) ⊕ (T × Nat)) × Nat → T
  | (.inl y, _) => (E'.K e.a).β y.1 | (.inr _, i) => e.co E' 4 i
def αOf (e : Entry U T) (E' : Env U T) : ((Nat × Note T) ⊕ (T × Nat)) × Nat → T
  | (.inl y, i) => .h .sp [e.co E' 1 i, (y.2.tri .h).cm .h]
  | (.inr x, i) => .h .out [e.co E' 1 i, ((e.note E' i x).tri .h).cm .h]
theorem cell_acts (e : Entry U T) (j) : (e.cell P E j).acts = (e.at P E j).map (actOf e E) := by
  simp only [Entry.cell, pcell, items, chunk_map', List.map_map]
  apply List.map_congr_left; rintro ⟨x | x, i⟩ _ <;> rfl
theorem βs_eq (e : Entry U T) (j) : e.βs P E j = (e.at P E j).map (βOf e E) ++
    (List.range (P.C - (e.at P E j).length)).map (e.co E 5) := by
  simp only [Entry.βs, dcell, vacantβ, items, chunk_map', List.map_map, List.length_map]
  congr 1; apply List.map_congr_left; rintro ⟨x | x, i⟩ _ <;> rfl
theorem cell_vacant (e : Entry U T) (j) : (e.cell P E j).vacant =
    ((List.range (P.C - (e.at P E j).length)).map (e.co E 5)).map (akOf E e.a) := by
  simp only [Entry.cell, pcell, vacantβ, items, chunk_map', List.length_map]; rfl
theorem B_eq (e : Entry U T) (j) : (e.op P E j).B = .h .acts (bArgs P ((e.at P E j).map (αOf e E))
    (if j + 1 = e.q.c P then .h .fee [((e.chg P E 0).tri .h).κ, .w e.q.w, .w e.q.cap] else .w 0)) := by
  simp only [Entry.op, popen, Run.opening, DCell.bArgs, dcell, items, chunk_map', List.map_map]
  show Tm.h _ _ = _
  congr 2
  · apply List.map_congr_left; rintro ⟨x | x, i⟩ _ <;> rfl
  · by_cases l : j + 1 = e.q.c P <;> simp only [l, if_true, if_false] <;> rfl
theorem rk_eq (e : Entry U T) (j) : (e.op P E j).rk = .h .rk (e.γ P E j :: (e.βs P E j).map (akOf E e.a)) := rfl
theorem eff_A (e : Entry U T) : (e.eff P E).A = (List.range (e.q.c P)).map fun j => (e.op P E j).desc .h := rfl
theorem eff_a (e : Entry U T) {j} (h : j < e.q.c P) : (e.eff P E).a j = (e.op P E j).desc .h := by
  simp [Eff.a, eff_A, List.getD, h]
theorem c_pos (hP : P.Ok) {e : Entry U T} (h : 1 ≤ e.q.n) : 0 < e.q.c P := Nat.div_pos (by omega) hP.C
theorem change_eq (hP : P.Ok) {e : Entry U T} (h : 1 ≤ e.q.n) (fee) : e.change P E fee = e.chg P E fee := by
  have := c_pos hP h; rw [Entry.change, eff_a e (by omega)]; rfl
theorem at_ne (hP : P.Ok) {e : Entry U T} {j} (h : j < e.q.c P) : ∃ x l, e.at P E j = x :: l := by
  apply List.exists_cons_of_length_pos
  have := (Nat.le_div_iff_mul_le hP.C).1 h
  have := hP.C
  simp [Entry.at, chunk, order, Nat.succ_mul, Req.n] at *; omega
theorem at_unique {e : Entry U T} {j j' x y i} (h : (x, i) ∈ e.at P E j) (g : (y, i) ∈ e.at P E j') : j = j' := by
  have xy : x = y := by have a := at_acts h; have b := at_acts g; exact Option.some.inj (a.symm.trans b)
  subst xy
  have nd : (order (E).H ((E).K e.a) e.q e.z e.dec).Nodup :=
    (List.perm_insertionSort _ _).nodup_iff.2 (List.Nodup.of_map Prod.snd (by simp [List.nodup_range']))
  obtain ⟨a, ha, ea⟩ := List.mem_iff_getElem.1 h
  obtain ⟨b, hb, eb⟩ := List.mem_iff_getElem.1 g
  simp only [Entry.at, chunk, List.getElem_take, List.getElem_drop, List.length_take, List.length_drop] at ha hb ea eb
  have := nd.getElem_inj_iff.1 (ea.trans eb.symm)
  have q := congrArg (· / P.C) this
  have hC : 0 < P.C := by omega
  simp only [Nat.mul_comm _ P.C, Nat.mul_add_div hC] at q
  rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at q; exact q
theorem first_left' {α β γ} {y} : ∀ l : List ((α ⊕ β) × γ), l.findSome? (·.1.getLeft?) = some y →
    ∃ i, l[l.findIdx (·.1.isLeft)]? = some (.inl y, i)
  | [], h => by simp at h
  | (.inl y, i) :: l, h => by cases h; exact ⟨i, by simp [List.findIdx_cons]⟩
  | (.inr y, i) :: l, h => by simpa [List.findIdx_cons] using first_left' l h
theorem ground_cases (hP : P.Ok) (e : Entry U T) : let g := ground (E).H ((E).K e.a) e.q e.z e.dec
    g = .w 0 ∨ g = .h .pub [.w e.q.id] ∨ ∃ k N i, (.inl (k, N), i) ∈
      e.at P E (clearAt P (E).H ((E).K e.a) e.q e.z e.dec) ∧ g = (N.tri .h).cm .h := by
  simp only [ground, clearAt]; split
  · exact .inr (.inl rfl)
  · split
    · rename_i y h
      obtain ⟨i, h⟩ := first_left' _ h
      refine .inr (.inr ⟨y.1, y.2, i, ?_, rfl⟩)
      generalize List.findIdx _ _ = m at h
      have a := Nat.div_add_mod m P.C; have b := Nat.mod_lt m hP.C
      rw [Nat.mul_comm] at a
      apply List.mem_of_getElem? (i := m % P.C)
      simp [Entry.at, chunk, List.getElem?_take, b, a, h]
    · exact .inl rfl
theorem told {ev N} (ok : NoteOk P E ps N) (t : Tells P E ev N) :
    (N.ψ.IsW ∨ Row P E ps ev N.ψ) ∧ (N.rcm.IsW ∨ Row P E ps ev N.rcm) := by
  rcases ok.2 with h | ⟨e, m, ⟨i, x, a, rfl⟩ | ⟨fee, rfl⟩⟩
  · exact ⟨.inl h.1, .inl h.2⟩
  · exact ⟨.inr (.ψ _ e i x m t), .inr (.rcm _ e i x m a t)⟩
  · exact ⟨.inr (.ψC _ e fee m t), .inr (.rcmC _ e fee m t)⟩
theorem mem_job {e : Entry U T} {j x} (hj : j < e.q.c P) : x ∈ e.job P E j ↔
    x ∈ [.w e.q.id, .w (decide (j + 1 = e.q.c P)).toNat, .w (if j = 0 then e.q.vb else 0).toNat,
      .w (-(if j = 0 then e.q.vb else 0)).toNat, .w (e.cell P E j).acts.length, .w e.q.eb,
      .w (e.cell P E j).new.toNat, .w (e.cell P E j).clear.toNat, .w (e.cell P E j).w, .w (e.cell P E j).cap,
      .w (e.op P E (e.pred P j)).σ, .w (e.op P E (e.pred P j)).o,
      (e.op P E (e.pred P j)).rk, (e.op P E (e.pred P j)).B, e.ρ E, e.γ P E j, (e.cell P E j).τ, (e.cell P E j).g,
      (e.cell P E j).κs, (e.op P E (e.pred P j)).desc .h, (e.op P E j).desc .h] ∨
    (∃ y ∈ e.at P E j, x ∈ (actOf e E y).ser) ∨ x ∈ (e.cell P E j).vacant ∨
    ∃ y i, (.inr y, i) ∈ e.at P E j ∧ (x = e.pad E i ∨ x = ((e.note E i y).tri .h).cm .h) := by
  have o : (x ∈ ((e.cell P E j).outs (E).H).flatMap fun t => [t.ψ, t.cm (E).H]) ↔
      ∃ y i, (.inr y, i) ∈ e.at P E j ∧ (x = e.pad E i ∨ x = ((e.note E i y).tri .h).cm .h) := by
    simp only [Cell.outs, cell_acts, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨_, ⟨⟨⟨y | y, i⟩, m, rfl⟩, s⟩, rfl⟩, h⟩
      · cases s
      · exact ⟨y, i, m, h⟩
    · rintro ⟨y, i, m, h⟩; exact ⟨_, ⟨_, ⟨⟨_, m, rfl⟩, rfl⟩, rfl⟩, h⟩
  have a : x ∈ (e.cell P E j).acts.flatMap Act.ser ↔ ∃ y ∈ e.at P E j, x ∈ (actOf e E y).ser := by
    rw [cell_acts, List.flatMap_map, List.mem_flatMap]
  have p : (e.cell P E j).prev.ser = [(e.op P E (e.pred P j)).rk, (e.op P E (e.pred P j)).B, e.ρ E,
    .w (e.op P E (e.pred P j)).σ, .w (e.op P E (e.pred P j)).o, .w e.q.eb] := rfl
  simp only [Entry.job, Cell.ser, List.mem_append, o, a, p, eff_a e hj, eff_a e (Nat.mod_lt _ (by omega : 0 < e.q.c P)),
    List.mem_cons, List.not_mem_nil, or_false]
  simp only [show ∀ v : Nat, (v : T) = .w v from fun _ => rfl, show (e.cell P E j).eb = e.q.eb from rfl,
    show (e.cell P E j).ρ = e.ρ E from rfl, Entry.γ, Entry.pred, or_assoc]
  grind
theorem listed_row (hP : P.Ok) {ev : Ev U} (ok : ev.Ok P E ps)
    (hi : ∀ e ∈ ps, 1 ≤ e.q.n ∧ ∀ x ∈ e.q.ins, NoteOk P E ps x.2) {x} (m : x ∈ ev.terms P E) :
    x.IsW ∨ Row P E ps ev x ∨ Extra P E ev x := by
  cases ev with
  | init => obtain ⟨a, _, rfl⟩ := List.mem_map.1 m; exact .inr (.inl (.decR a))
  | address a k => rw [List.mem_singleton.1 m]; exact .inr (.inl (.pk a k))
  | opn N =>
    have t := told ok (.inl rfl)
    simp only [Ev.terms, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · rcases ok.1 with h | ⟨a, k, h⟩
      · exact .inl h
      · exact .inr (.inl (h ▸ .pkO N a k h))
    · exact .inl trivial
    · exact t.1.imp_right .inl
    · exact t.2.imp_right .inl
  | list a k N f =>
    simp only [Ev.terms, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl; exacts [.inl trivial, .inr (.inl (.nf a k N f))]
  | plan e =>
    rcases List.mem_cons.1 m with rfl | m; · exact .inr (.inl (.mask e))
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 m; exact .inr (.inl (.ord e i))
  | corrupt a =>
    simp only [Ev.terms, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl; exacts [.inr (.inr (.r a)), .inr (.inl (.sk a))]
  | release e ch ep fee =>
    simp only [Ev.terms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, change_eq hP (hi e ok).1,
      List.mem_flatMap] at m
    rcases m with (m | ⟨p, m, h⟩) | rfl | rfl | rfl
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m; exact .inr (.inl (.A e ch ep fee j (List.mem_range.1 hj)))
    · obtain ⟨c, hc, m⟩ := List.mem_flatMap.1 m
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
      obtain ⟨⟨y | y, i⟩, hy, rfl⟩ := List.mem_map.1 (cell_acts e j ▸ ha : a ∈ (e.at P E j).map (actOf e E))
      · rcases h with rfl | rfl
        · exact .inr (.inl (.nfR e ch ep fee _ _ _ (at_ins hy) (.inl rfl)))
        · exact .inr (.inl (.nfR e ch ep fee _ _ _ (at_ins hy) (.inr rfl)))
      · rcases h with rfl | rfl
        · exact .inr (.inl (.cm e ch ep fee i y (at_acts hy)))
        · exact .inr (.inl (.pad e ch ep fee i y (at_acts hy)))
    · exact .inr (.inl (.cmC ..))
    · exact .inr (.inr (.an ..))
    · exact .inr (.inr (.tx ..))
  | jobS e j =>
    simp only [Ev.terms, Entry.jobS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, eff_a e ok.2] at m
    rcases m with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | m) | rfl | rfl) | rfl
    · exact .inr (.inl (.r e j))
    iterate 4 exact .inl trivial
    · exact .inr (.inl (.γS e j))
    · exact .inr (.inl (.rest e j))
    · have m' : x ∈ e.βs P E j := m
      rcases List.mem_append.1 (βs_eq e j ▸ m') with g | g
      · obtain ⟨⟨y | y, i⟩, hy, rfl⟩ := List.mem_map.1 g
        exacts [.inr (.inl (.β e j _ _ i hy)), .inr (.inl (.β4 e j y i hy))]
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 g; exact .inr (.inl (.β5 e j i m'))
    · exact .inr (.inr (.AS e j))
    · exact .inr (.inl (.tx e j))
    · exact .inr (.inr (.msg e j))
  | job e j =>
    rcases (mem_job ok.2).1 m with m | ⟨⟨y | y, i⟩, hy, m⟩ | m | ⟨y, i, hy, rfl | rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      iterate 12 exact .inl trivial
      · exact .inr (.inl (.rk e j))
      · exact .inr (.inl (.B e j))
      · exact .inr (.inl (.ρ e j))
      · exact .inr (.inl (.γ e j))
      · simp only [Entry.cell, pcell]; split
        · subst j; exact .inr (.inl (.τ e))
        · exact .inl trivial
      · simp only [Entry.cell, pcell]; split
        · subst j
          rcases ground_cases (S := S) (rs := rs) hP e with h | h | ⟨k, N, i, g, h⟩ <;> rw [h]
          exacts [.inl trivial, .inr (.inr (.u ..)), .inr (.inr (.g _ _ k N i g))]
        · exact .inl trivial
      · simp only [Entry.cell, pcell]; split
        · exact .inr (.inl (.κC e j ‹_›))
        · exact .inl trivial
      · exact .inr (.inr (.prev e j))
      · exact .inr (.inr (.A e j))
    · have t := told ((hi e ok.1).2 _ (at_ins hy)) (.inr ⟨e, j, _, i, rfl, hy⟩)
      simp only [actOf, Act.ser, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      iterate 2 exact .inl trivial
      · exact .inr (.inl (.θ e j _ i hy))
      · exact .inr (.inl (.ak e j _ (βs_eq e j ▸ List.mem_append_left _ (List.mem_map.2 ⟨_, hy, rfl⟩))))
      · exact .inr (.inl (.nk e j _ _ i hy))
      · exact t.1.imp_right .inl
      · exact t.2.imp_right .inl
    · simp only [actOf, Act.ser, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl
      iterate 2 exact .inl trivial
      · exact .inr (.inl (.θ e j _ i hy))
      · exact .inr (.inl (.ak e j _ (βs_eq e j ▸ List.mem_append_left _ (List.mem_map.2 ⟨_, hy, rfl⟩))))
      · exact .inr (.inl (.κ e j y i hy))
      · exact .inr (.inl (.s e j y i hy))
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (cell_vacant e j ▸ m)
      exact .inr (.inl (.ak e j b (βs_eq e j ▸ List.mem_append_right _ hb)))
    · exact .inr (.inr (.pad e j y i hy))
    · exact .inr (.inr (.cm e j y i hy))
end PrunedLedger
