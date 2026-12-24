import ChainedChange.LineTheorems
import ChainedChange.KeyedDeviceRule
import ChainedChange.KeyedLineWalk
/-! Local part of Ok.trueX: what the roots of a pool stand for, under clean calls; logs along a walk. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.LineRules List
variable {W : Type} [DecidableEq W] (o : Ops W) (D : List (Call W))
inductive Rep : W → List (Lg W) → Prop
  | leaf {l : Lg W} : (tl, l.1 :: l.2) ∈ D → Rep (l.w o) [l]
  | node {a b l r} : (tj, [a, b]) ∈ D → Rep a l → Rep b r → Rep (o.H tj [a, b]) (l ++ r)
def RepS (rs : List W) (ls : List (Lg W)) : Prop := ∃ T : List (W × List (Lg W)), (∀ t ∈ T, Rep o D t.1 t.2) ∧ T.map (·.1) = rs ∧ T.flatMap (·.2) = ls
def Lab (w : W) (ls : List (Lg W)) : Prop := ∃ sh rs, (tset, sh :: rs) ∈ D ∧ w = o.H tset (sh :: rs) ∧ RepS o D rs ls
open Classical in
/-- the leaves under a label -/
noncomputable def occ (w : W) : List (Lg W) := if h : ∃ ls, Lab o D w ls then h.choose else []
def upTC (y : W) : List (Bool × W) → List (Call W) | [] => [] | s :: r => (tj, if s.1 then [s.2, upT o y r] else [upT o y r, s.2]) :: upTC y r
def jC (rs : List W) : J → List (Call W) | .at _ => [] | .nd l r => (tj, [l.w o rs, r.w o rs]) :: (jC rs l ++ jC rs r)
def rollIC (base : W) : List (It W) → List (Call W) | [] => [] | y :: r => (tl, rollI o base r :: y) :: rollIC base r
def moC (m : Mo W) : List (Call W) := (tl, m.1.1 :: m.1.2) :: (tl, m.2.1.1 :: m.2.1.2) :: (upTC o (m.1.w o) m.2.2.path ++ upTC o (m.2.1.w o) m.2.2.path ++
  rollIC o (m.1.w o) m.2.2.add ++ rollIC o m.2.2.base m.2.2.past)
variable {o D} {P : Par}
theorem rep_at {β} {r : W} {T : List (W × β)} (m : r ∈ T.map (·.1)) : ∃ A l B, T = A ++ (r, l) :: B ∧ ∀ ns, rep r ns (T.map (·.1)) = A.map (·.1) ++ ns ++ B.map (·.1) := by
  induction T with
  | nil => cases m
  | cons t T ih =>
    by_cases e : t.1 = r
    · exact ⟨[], t.2, T, by simp [← e], fun ns => by simp [rep, e]⟩
    · obtain ⟨A, l, B, rfl, h⟩ := ih ((mem_cons.1 m).resolve_left (Ne.symm e))
      exact ⟨t :: A, l, B, rfl, fun ns => by rw [map_cons, rep, if_neg e, h]; rfl⟩
theorem RepS.app {a b l r} (x : RepS o D a l) (y : RepS o D b r) : RepS o D (a ++ b) (l ++ r) := by
  obtain ⟨T, g, rfl, rfl⟩ := x; obtain ⟨T', g', rfl, rfl⟩ := y; exact ⟨T ++ T', forall_mem_append.2 ⟨g, g'⟩, by simp, by simp⟩
theorem RepS.one {a l} (x : Rep o D a l) : RepS o D [a] l := ⟨[(a, l)], by simpa using x, rfl, by simp⟩
theorem RepS.flat {α} {f : α → List W} {g} {L : List α} (h : ∀ a ∈ L, RepS o D (f a) (g a)) : RepS o D (L.flatMap f) (L.flatMap g) := by
  induction L with
  | nil => exact ⟨[], nofun, rfl, rfl⟩
  | cons a L ih => exact (h a (.head _)).app (ih fun b m => h b (.tail _ m))
theorem RepS.at {rs ls r} (h : RepS o D rs ls) (m : r ∈ rs) : ∃ a l b, ls = a ++ l ++ b ∧ Rep o D r l ∧ ∀ ns l', RepS o D ns l' → RepS o D (rep r ns rs) (a ++ l' ++ b) := by
  obtain ⟨T, g, rfl, rfl⟩ := h; obtain ⟨A, l, B, rfl, e⟩ := rep_at m
  simp only [forall_mem_append, forall_mem_cons] at g
  exact ⟨_, l, _, by simp, g.2.1, fun ns l' h => e ns ▸ (RepS.app ⟨A, g.1, rfl, rfl⟩ h).app ⟨B, g.2.2, rfl, rfl⟩⟩
theorem RepS.join {rs ls} (h : RepS o D rs ls) : ∃ f : Nat → List (Lg W), ls = (range rs.length).flatMap f ∧
    ∀ j : J, (∀ i ∈ j.idx, i < rs.length) → jC o rs j ⊆ D → Rep o D (j.w o rs) (j.idx.flatMap f) := by
  obtain ⟨T, g, rfl, rfl⟩ := h
  refine ⟨fun i => (T[i]?.map (·.2)).getD [], by rw [length_map, range_eq_range']; exact flat_idx fun i x e => by simp [e], fun j => ?_⟩
  induction j with
  | «at» i => intro l _; have l : i < T.length := by simpa [J.idx] using l
              simpa [J.idx, J.w, l] using g _ (getElem_mem l)
  | nd a b u v =>
    intro l k; simp only [J.idx, forall_mem_append, jC, cons_subset, append_subset] at l k
    rw [J.idx, flatMap_append]; exact .node k.1 (u l.1 k.2.1) (v l.2 k.2.2)
theorem roll_app (b : W) (a I) : rollI o b (a ++ I) = rollI o (rollI o b I) a ∧ rollIC o b (a ++ I) = rollIC o (rollI o b I) a ++ rollIC o b I := by
  induction a with
  | nil => exact ⟨rfl, rfl⟩
  | cons y a ih => exact ⟨congrArg (fun u => o.H tl (u :: y)) ih.1, by simp only [cons_append, rollIC, ih.1, ih.2]⟩
theorem Walk.mono {ℓ ε} {μ : ℓ → Nat} {A : List (ℓ × ℓ × ε)} : ∀ {s m B e}, Walk s (A ++ m :: B) e → (∀ n ∈ B, μ n.1 ≤ μ n.2.1) → ∀ n ∈ m :: B, μ m.2.1 ≤ μ n.2.1 := by
  induction A with
  | cons _ _ ih => exact fun w => ih w.2
  | nil =>
    intro s m B e w h; induction B generalizing s m with
    | nil => simp
    | cons b B ih => exact forall_mem_cons.2 ⟨Nat.le_refl _, fun n mn => Nat.le_trans (w.2.1 ▸ h b (.head _)) (ih w.2 (fun n m => h n (.tail _ m)) n mn)⟩
variable (c : Cx o P D)
include c
theorem Cx.rollI {base} (p : List (It W)) : ∀ {ls}, rollIC o base p ⊆ D → rollIC o (zero o) ls ⊆ D → rollI o base p = rollI o (zero o) ls → p <+: ls := by
  induction p with
  | nil => exact fun _ _ _ => nil_prefix
  | cons y p ih =>
    intro ls a b e
    cases ls with
    | nil => exact (c.nc.ne (a (.head _)) e).elim
    | cons x ls => obtain ⟨u, rfl⟩ := cons.inj (c.nc.args (a (.head _)) (b (.head _)) e).2; exact prefix_cons_inj _ |>.2 (ih (cons_subset.1 a).2 (cons_subset.1 b).2 u)
theorem Rep.nd {a b ls} (k : (tj, [a, b]) ∈ D) (h : Rep o D (o.H tj [a, b]) ls) : ∃ l r, ls = l ++ r ∧ Rep o D a l ∧ Rep o D b r := by
  generalize e : o.H tj [a, b] = w at h
  cases h with
  | leaf m => cases (c.nc.args k m e).1
  | node m u v => obtain ⟨rfl, rfl⟩ := c.two k m e; exact ⟨_, _, rfl, u, v⟩
theorem Rep.lf {l : Lg W} {ls} (k : (tl, l.1 :: l.2) ∈ D) (h : Rep o D (l.w o) ls) : ls = [l] := by
  generalize e : l.w o = w at h
  cases h with
  | leaf m => have := cons.inj (c.nc.args k m e).2; rw [Prod.ext this.1 this.2]
  | node m => cases (c.nc.args k m e).1
theorem Rep.fn {w l} (h : Rep o D w l) : ∀ {l'}, Rep o D w l' → l = l' := by
  induction h with
  | leaf m => exact fun g => (g.lf c m).symm
  | node m _ _ u v => intro _ g; obtain ⟨_, _, rfl, a, b⟩ := g.nd c m; rw [u a, v b]
theorem Lab.occ {w ls} (h : Lab o D w ls) : occ o D w = ls ∧ ∀ sh rs, (tset, sh :: rs) ∈ D → w = o.H tset (sh :: rs) → RepS o D rs ls := by
  have f : ∀ {ls}, Lab o D w ls → ∀ sh rs, (tset, sh :: rs) ∈ D → w = o.H tset (sh :: rs) → RepS o D rs ls := fun ⟨_, _, m, e, r⟩ _ _ m' e' =>
    (cons.inj (c.nc.args m m' (e.symm.trans e')).2).2 ▸ r
  refine ⟨?_, f h⟩
  have g : ∃ ls, Lab o D w ls := ⟨_, h⟩
  obtain ⟨sh, rs, m, e, T, a, rfl, rfl⟩ := h; obtain ⟨T', a', u, v⟩ := f g.choose_spec sh _ m e
  rw [Safe.occ, dif_pos g, ← v, flatMap_def, flatMap_def, map_snd_eq (R := Rep o D) (fun x y => x.fn c y) a' a u]
theorem Rep.climb {y y' : Lg W} (k : (tl, y.1 :: y.2) ∈ D) (k' : (tl, y'.1 :: y'.2) ∈ D) (s) : ∀ {ls}, Rep o D (upT o (y.w o) s) ls → upTC o (y.w o) s ⊆ D →
    upTC o (y'.w o) s ⊆ D → ∃ a b, ls = a ++ y :: b ∧ Rep o D (upT o (y'.w o) s) (a ++ y' :: b) := by
  induction s with
  | nil => exact fun h _ _ => ⟨[], [], h.lf c k, .leaf k'⟩
  | cons t s ih =>
    obtain ⟨i, w⟩ := t; intro ls h u v
    cases i <;> simp only [upT, upTC, cons_subset, Bool.false_eq_true, ite_true, ite_false] at h u v ⊢ <;> obtain ⟨l, r, rfl, p, q⟩ := h.nd c u.1
    · obtain ⟨a, b, rfl, g⟩ := ih p u.2 v.2; exact ⟨a, b ++ r, by simp, by simpa using Rep.node v.1 g q⟩
    · obtain ⟨a, b, rfl, g⟩ := ih q u.2 v.2; exact ⟨l ++ a, b, by simp, by simpa using Rep.node v.1 p g⟩
theorem RepS.steps (ms : List (Mo W)) : ∀ {rs ls}, RepS o D rs ls → (reps rs (ms.map (Mo.rp o no))).1 = true → (∀ m ∈ ms, moC o m ⊆ D) →
    ∃ mid, Steps ls ms mid ∧ RepS o D (reps rs (ms.map (Mo.rp o no))).2 mid := by
  induction ms with
  | nil => exact fun h _ _ => ⟨_, .nil, h⟩
  | cons m ms ih =>
    intro rs ls h k x
    simp only [map_cons, reps, Bool.and_eq_true, contains_iff_mem] at k
    have y := x m (.head _); simp only [moC, cons_subset, append_subset] at y
    obtain ⟨a, l, b, rfl, p, q⟩ := h.at k.1
    obtain ⟨u, v, rfl, g⟩ := p.climb c y.1 y.2.1 _ y.2.2.1.1.1 y.2.2.1.1.2
    obtain ⟨mid, s, t⟩ := ih (q _ _ (.one g)) k.2 fun n mn => x n (.tail _ mn)
    refine ⟨mid, ?_, t⟩
    have := Steps.cons (a := a ++ u) (b := v ++ b) (y := m.1) (w := m.2.2) (by simpa using s)
    simpa using this
theorem RepS.opens (os : List (W × W)) : ∀ {rs ls}, RepS o D rs ls → (reps rs (os.map fun y => (o.H tj [y.1, y.2], [y.1, y.2]))).1 = true →
    (∀ y ∈ os, (tj, [y.1, y.2]) ∈ D) → RepS o D (reps rs (os.map fun y => (o.H tj [y.1, y.2], [y.1, y.2]))).2 ls := by
  induction os with
  | nil => exact fun h _ _ => h
  | cons m ms ih =>
    intro rs ls h k x
    simp only [map_cons, reps, Bool.and_eq_true, contains_iff_mem] at k
    obtain ⟨a, l, b, rfl, p, q⟩ := h.at k.1
    obtain ⟨u, v, rfl, g, g'⟩ := p.nd c (x m (.head _))
    exact ih (q _ _ ((RepS.one g).app (.one g'))) k.2 fun n mn => x n (.tail _ mn)
omit c in
variable (o D) in
/-- what the rule says of one move -/
def MoOk (dt : It W → Nat) (m : Mo W) : Prop := moC o m ⊆ D ∧ m.2.1.1 = rollI o (m.1.w o) m.2.2.add ∧ m.1.w o = rollI o m.2.2.base m.2.2.past ∧
  ∃ d, dt m.1.2 ≤ d ∧ ∀ y ∈ m.items, dt y = d
/-- along a walk the window of each move is a prefix of the items appended before it, whose dates never fall -/
theorem Walk.log {dt} (A : List (Mo W)) : ∀ {s : Lg W} {I m B e}, Walk s (A ++ m :: B) e → (∀ n ∈ A ++ m :: B, MoOk o D dt n) → s.1 = rollI o (zero o) I →
    rollIC o (zero o) (s.2 :: I) ⊆ D → (s.2 :: I).Pairwise (fun a b => dt b ≤ dt a) →
    m.2.2.past <+: A.reverse.flatMap Mo.items ++ s.2 :: I ∧ (A.reverse.flatMap Mo.items ++ s.2 :: I).Pairwise (fun a b => dt b ≤ dt a) ∧
      (m.2.2.base = zero o → A.reverse.flatMap Mo.items ++ s.2 :: I <+: m.2.2.past) := by
  induction A with
  | nil =>
    intro s I m B e w k a b d
    obtain ⟨y, _, u, _⟩ := k m (.head _); simp only [moC, cons_subset, append_subset] at y
    have e : rollI o m.2.2.base m.2.2.past = rollI o (zero o) (s.2 :: I) := by rw [← u, ← w.1, Lg.w, a]; rfl
    exact ⟨c.rollI _ y.2.2.2 b e, d, fun z => c.rollI _ b (z ▸ y.2.2.2) (z ▸ e).symm⟩
  | cons n A ih =>
    intro s I m B e w k a b d
    obtain ⟨y, v, _, t, t1, t2⟩ := k n (.head _); simp only [moC, cons_subset, append_subset] at y
    have sw : n.1.w o = rollI o (zero o) (s.2 :: I) := by rw [← w.1, Lg.w, a]; rfl
    have r := roll_app (o := o) (zero o) n.2.2.add (s.2 :: I)
    have := ih (I := n.2.2.add ++ s.2 :: I) w.2 (fun x h => k x (.tail _ h)) (by rw [r.1, ← sw, v])
      (cons_subset.2 ⟨by rw [r.1, ← sw, ← v]; exact y.2.1, by rw [r.2, ← sw]; exact append_subset.2 ⟨y.2.2.1.2, b⟩⟩)
      (pairwise_append (l₁ := n.items).2 ⟨pairwise_of_forall_mem_list fun p hp q hq => by rw [t2 p hp, t2 q hq]; exact Nat.le_refl _, d, fun p hp q hq => by
        rw [t2 p hp]; rw [← w.1] at t1
        exact (mem_cons.1 hq).elim (· ▸ t1) fun g => Nat.le_trans ((pairwise_cons.1 d).1 q g) t1⟩)
    simpa [Mo.items] using this
end LedgerRules.Safe
