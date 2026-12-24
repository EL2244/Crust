import WalletProgram.PlanLaws
import HostLayer.ShellParts
/-! The pick covers an act that some j candidates cover. -/
variable [WalletNet.Prims]
namespace LedgerRules.HostCore
open List
variable {α : Type} {k : α → Nat}
theorem mrg_ok : ∀ n x y, x.length + y.length ≤ n → x.Pairwise (k · ≤ k ·) → y.Pairwise (k · ≤ k ·) → mrg k n x y ~ x ++ y ∧ (mrg k n x y).Pairwise (k · ≤ k ·)
  | _, [], _, _, _, q => by unfold mrg; split <;> simp_all
  | _, _ :: _, [], _, p, _ => by unfold mrg; split <;> simp_all
  | 0, _ :: _, _ :: _, h, _, _ => by simp at h
  | n + 1, a :: x, b :: y, h, p, q => by
    have p' := pairwise_cons.1 p; have q' := pairwise_cons.1 q; rw [mrg]; split
    · have i := mrg_ok n x (b :: y) (by simp at h ⊢; omega) p'.2 q
      exact ⟨i.1.cons a, pairwise_cons.2 ⟨fun z m => (mem_append.1 (i.1.subset m)).elim (p'.1 z) fun m => (mem_cons.1 m).elim (· ▸ ‹_›) fun m => Nat.le_trans ‹_› (q'.1 z m), i.2⟩⟩
    · have i := mrg_ok n (a :: x) y (by simp at h ⊢; omega) p q'.2
      exact ⟨(i.1.cons b).trans perm_middle.symm, pairwise_cons.2 ⟨fun z m => (mem_append.1 (i.1.subset m)).elim (fun m => (mem_cons.1 m).elim (by rintro rfl; omega) fun m => by have := p'.1 z m; omega) (q'.1 z), i.2⟩⟩
theorem srt_ok : ∀ n l, l.length ≤ n + 1 → srt k n l ~ l ∧ (srt k n l).Pairwise (k · ≤ k ·)
  | n, [], _ => by cases n <;> simp [srt]
  | n, [_], _ => by cases n <;> simp [srt]
  | 0, _ :: _ :: _, h => by simp at h
  | n + 1, a :: b :: l, h => by
    rw [srt]; have u : 2 ≤ (a :: b :: l).length := by simp
    generalize a :: b :: l = l at *; have x := srt_ok n (l.take (l.length / 2)) (by simp; omega); have y := srt_ok n (l.drop (l.length / 2)) (by simp; omega)
    have z := mrg_ok l.length _ _ (by rw [x.1.length_eq, y.1.length_eq]; simp; omega) x.2 y.2; exact ⟨z.1.trans ((x.1.append y.1).trans (by simp)), z.2⟩
theorem top_sum {t l : List Nat} (s : t <+ l) (p : l.Pairwise (· ≥ ·)) : t.sum ≤ (l.take t.length).sum := by
  have sh : ∀ (l : List Nat) a n, (a :: l).Pairwise (· ≥ ·) → (l.take n).sum ≤ ((a :: l).take n).sum := fun l => by
    induction l with
    | nil => simp
    | cons b l i => intro a n p; cases n; simp; have p := pairwise_cons.1 p; have := i b ‹_› p.2; have := p.1 b (.head _); simp only [take_succ_cons, sum_cons] at *; omega
  induction s with
  | slnil => simp
  | cons a _ i => exact Nat.le_trans (i (pairwise_cons.1 p).2) (sh _ _ _ p)
  | cons_cons a _ i => have := i (pairwise_cons.1 p).2; simp only [length_cons, take_succ_cons, sum_cons]; omega
variable (cov : Nat → Nat → Bool) (c : Nat → Nat) (cap : Nat)
/-- count and sum, one more value -/
def gs (s : Nat × Nat) (v : Nat) : Nat × Nat := if s.1 < 64 && ((s.1 == 0 || !cov s.2 (c s.1) || c (s.1 + 1) == c s.1 && v ≤ cap) && c (s.1 + 1) ≤ 22) then (s.1 + 1, s.2 + v) else s
def Done (s : Nat × Nat) : Prop := s.1 ≠ 0 ∧ cov s.2 (c s.1) = true
variable {cov c cap} (up : ∀ {a b n}, a ≤ b → cov a n = true → cov b n = true) (mo : ∀ {a b}, a ≤ b → c a ≤ c b)
include up
theorem gs_done : ∀ (l : List Nat) {s}, Done cov c s → Done cov c (l.foldl (gs cov c cap) s) ∧ c (l.foldl (gs cov c cap) s).1 = c s.1
  | [], _, h => ⟨h, rfl⟩ | v :: l, s, h => by
    rw [foldl_cons, gs]; split; rotate_left; exact gs_done l h; rename_i u; simp [h.1, h.2] at u; exact u.2.1.1 ▸ gs_done l ⟨nofun, u.2.1.1 ▸ up (Nat.le_add_right ..) h.2⟩
include mo
theorem gs_top : ∀ (l : List Nat) j {s}, j ≤ l.length → s.1 + j ≤ 64 → c (s.1 + j) ≤ 22 → Done cov c (s.1 + j, s.2 + (l.take j).sum) → Done cov c (l.foldl (gs cov c cap) s) ∧ c (l.foldl (gs cov c cap) s).1 ≤ c (s.1 + j)
  | l, 0, _, _, _, _, h => (gs_done (cov := cov) (c := c) @up l h).imp_right Nat.le_of_eq
  | v :: l, j + 1, s, a, b, d, h => by
    by_cases e : Done cov c s; exact (gs_done (cov := cov) (c := c) @up _ e).imp_right fun h => Nat.le_trans (Nat.le_of_eq h) (mo (Nat.le_add_right ..))
    have : gs cov c cap s v = (s.1 + 1, s.2 + v) := if_pos (by have := mo (show s.1 + 1 ≤ s.1 + (j + 1) by omega); simp [Done] at e ⊢; exact ⟨by omega, .inl (Decidable.or_iff_not_imp_left.2 e), by omega⟩)
    rw [foldl_cons, this, Nat.add_comm j, ← Nat.add_assoc]; exact gs_top l j (by simpa using a) (by simp; omega) (by simpa [Nat.add_assoc, Nat.add_comm 1] using d) (by simpa [Nat.add_assoc, Nat.add_comm 1] using h)
omit up mo
theorem fold_gs {v : α → Nat} {f : List α → α → Bool} {A : List α} (h : ∀ s e, e :: s <+~ A → f s e = (gs cov c cap (s.length, (s.map v).sum) (v e) != (s.length, (s.map v).sum))) : ∀ (l s : List α), s ++ l <+~ A →
    let r := l.foldl (fun s e => if f s e then s ++ [e] else s) s; (r.length, (r.map v).sum) = (l.map v).foldl (gs cov c cap) (s.length, (s.map v).sum) ∧ r <+~ A
  | [], _, u => ⟨rfl, by simpa using u⟩
  | e :: l, s, u => by
    have w := h s e (((sublist_append_left s l).cons_cons e).subperm.trans (perm_middle.symm.subperm.trans u)); simp only [foldl_cons, map_cons, w]; rw [gs]; split
    · simpa using fold_gs h l (s ++ [e]) (by simpa using u)
    · simpa using fold_gs h l s (((sublist_cons_self e l).append_left s).subperm.trans u)
theorem gs_le : ∀ (l : List Nat) {s}, s.1 ≤ 64 ∧ (s.1 ≠ 0 → c s.1 ≤ 22) → (l.foldl (gs cov c cap) s).1 ≤ 64 ∧ ((l.foldl (gs cov c cap) s).1 ≠ 0 → c (l.foldl (gs cov c cap) s).1 ≤ 22)
  | [], _, h => h | _ :: l, _, h => gs_le l (by unfold gs; split; rotate_left; exact h; rename_i u; simp at u; exact ⟨u.1, fun _ => u.2.2⟩)
end LedgerRules.HostCore
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore List
variable {cf : Conf} {x : Act} {l : Nat}
abbrev cel (cf : Conf) (x : Act) (l i : Nat) := Vs.cells (cf.at l).P i (x.to.length + x.own.length)
theorem cov_step (p : x.coins = false) (q : x.all = false) {a b n m} (h : a + 4 * cf.m ≤ b) (c : m ≤ n + 1) : x.covered cf a n = true → x.covered cf b m = true := by
  have := Nat.mul_le_mul_left (4 * cf.m) (show max m (max x.outs.length cf.th) ≤ max n (max x.outs.length cf.th) + 1 by omega); rw [Nat.mul_succ] at this
  unfold Act.covered; simp only [q, Act.coins] at p ⊢; generalize 4 * cf.m * max m _ = u at *; generalize 4 * cf.m * max n _ = v at *; cases e : x.kind <;> simp [e] at p ⊢ <;> omega
theorem pick_covers {α : Type} {pr : α → Nt × Nat} {A t : List α} {g : List α → α → Bool} {k} (p : x.coins = false ∧ x.all = false ∧ x.only = [] ∧ x.oldest = false ∧ x.most = 64) (nd : (A.map fun e => (pr e).1.id cf.d).Nodup) (lt : ∀ e ∈ A, (pr e).1.v < 2 ^ 64)
    (fh : ∀ s, s <+~ A.map pr → s.length ≤ 64 → (netK cf.d).fitsH (s.map (·.2)) l = true) (hg : ∀ s e, e :: s <+~ A → g s e = (decide (s.length < 64) && x.fits cf l ((e :: s).map pr))) (hk : ∀ e, k e = 1 + (x.key cf l (A.map pr) (pr e)).getD 0)
    (u : t <+~ A) (n : t ≠ [] ∧ t.length < 64 ∧ cel cf x l t.length ≤ 22) (cv : x.covered cf (t.map fun e => (pr e).1.v).sum (cel cf x l t.length) = true) :
    let r := (srt k A.length A).foldl (fun s e => if g s e then s ++ [e] else s) []; r <+~ A ∧ r ≠ [] ∧ r.length ≤ 64 ∧ (cel cf x l r.length ≤ 22 ∧ cel cf x l r.length ≤ cel cf x l t.length + 1) ∧ x.covered cf (r.map fun e => (pr e).1.v).sum (cel cf x l r.length) = true := by
  have ft s e (m : e :: s <+~ A.map pr) : (decide (s.length < 64) && x.fits cf l (e :: s)) = (gs (x.covered cf · ·) (cel cf x l) x.cap (s.length, (s.map (·.1.v)).sum) e.1.v != (s.length, (s.map (·.1.v)).sum)) := by
    rw [gs, Bool.eq_iff_iff]; by_cases h : s.length < 64; have := fh _ m h; rw [map_cons] at this; simp [Act.fits, p, this, cel]; simp [h]
  have up {a b n} (h : a ≤ b) : x.covered cf a n = true → x.covered cf b n = true := by
    have := p.1; unfold Act.covered; simp only [p.2.1, Act.coins] at this ⊢; cases e : x.kind <;> simp [e] at this ⊢ <;> omega
  have mo {a b} (h : a ≤ b) : cel cf x l a ≤ cel cf x l b := by have := Nat.div_le_div_right (c := (cf.at l).P.C) (show a + (x.to.length + x.own.length) + 1 + (cf.at l).P.C - 1 ≤ b + (x.to.length + x.own.length) + 1 + (cf.at l).P.C - 1 by omega); unfold cel Vs.cells Par.cells; omega
  have sc : cel cf x l (t.length + 1) ≤ cel cf x l t.length + 1 := by
    have := @Nat.succ_div (t.length + (x.to.length + x.own.length) + (cf.at l).P.C) (cf.at l).P.C; unfold cel Vs.cells Par.cells; simp only [Nat.add_right_comm _ 1, Nat.add_sub_cancel]; split at this <;> omega
  obtain ⟨o1, o2⟩ := srt_ok (k := k) A.length A (Nat.le_succ _); generalize srt k _ A = o at o1 o2; intro r
  obtain ⟨f1, f2⟩ := fold_gs (cov := (x.covered cf · ·)) (c := cel cf x l) (cap := x.cap) (v := fun e => (pr e).1.v) (f := g) (A := A) (fun s e m => by
    have := ft (s.map pr) (pr e) (let ⟨_, a, b⟩ := m; ⟨_, a.map pr, b.map pr⟩); rw [length_map, map_map] at this; exact (hg s e m).trans this) o [] o1.subperm
  have le := gs_le (cov := (x.covered cf · ·)) (c := cel cf x l) (cap := x.cap) (o.map fun e => (pr e).1.v) (s := (0, 0)) (by simp); replace f1 : (r.length, _) = foldl _ (0, 0) _ := f1
  suffices let z := (o.map fun e => (pr e).1.v).foldl (gs (x.covered cf · ·) (cel cf x l) x.cap) (0, 0); Done (x.covered cf · ·) (cel cf x l) z ∧ (cel cf x l (t.length + 1) ≤ 22 → cel cf x l z.1 ≤ cel cf x l (t.length + 1)) by
    rw [← f1] at this le; obtain ⟨a, b⟩ := this; have c := le.2 a.1; exact ⟨f2, fun e => a.1 (by simp [e]), le.1, ⟨c, by dsimp only at b c; omega⟩, a.2⟩
  have srtd {o : List α} (s : o ⊆ A) (h : o.Pairwise (k · ≤ k ·)) (z : ∀ e ∈ o, k e ≠ 1) : (o.map fun e => (pr e).1.v).Pairwise (· ≥ ·) := pairwise_map.2 (h.imp_of_mem fun {a b} ma mb h => by
    have := z a ma; have := z b mb; have := lt a (s ma); have := lt b (s mb); simp only [hk, Act.key, p, Option.getD_some, Bool.false_eq_true, ite_false] at *; grind)
  by_cases z : ∀ e ∈ o, k e ≠ 1
  · obtain ⟨w, w1, w2⟩ := u.trans o1.symm.subperm; have := top_sum (w2.map fun e => (pr e).1.v) (srtd o1.subset o2 z); rw [length_map, w1.length_eq, (w1.map _).sum_nat] at this
    exact (gs_top @up @mo _ t.length (by simpa [w1.length_eq] using w2.length_le) (by simp; omega) (by simpa using n.2.2) ⟨by simpa using n.1, by simpa using up this cv⟩).imp_right fun h _ => Nat.le_trans h (mo (by simp))
  have k1 e (m : e ∈ A) (h : k e = 1) : (((A.map pr).find? (4 * cf.m < ·.1.v)).any fun y => y.1.id cf.d == (pr e).1.id cf.d) = true ∧ 4 * cf.m < (pr e).1.v ∧ x.lead cf l (A.map pr) (pr e) = true := by
    have := lt e m; simp only [hk, Act.key, p, Option.getD_some, Bool.false_eq_true, ite_false] at h; split at h; rotate_left; omega
    rename_i v; simp only [Bool.and_eq_true, Option.any_eq_true] at v ⊢; exact ⟨v.1.2.imp fun _ y => ⟨y.1, y.2.2⟩, let ⟨_, a, b⟩ := v.1.2; beq_iff_eq.1 b.1.2 ▸ of_decide_eq_true (find?_some a :), v.2⟩
  obtain _ | ⟨a, o⟩ := o; exact absurd nofun z
  have o3 := pairwise_cons.1 o2; have n1 := nodup_cons.1 ((o1.map _).nodup_iff.2 nd); have ka : k a = 1 := Classical.byContradiction fun h => z (forall_mem_cons.2 ⟨h, fun e m q => by have := o3.1 e m; have := hk a; omega⟩)
  have ma := o1.subset (.head _); obtain ⟨q1, q0, q2⟩ := k1 a ma ka; have ne e (m : e ∈ o) : (pr e).1.id cf.d ≠ (pr a).1.id cf.d := fun h => n1.1 (mem_map.2 ⟨e, m, h⟩)
  have so := srtd (fun _ m => o1.subset (.tail _ m)) o3.2 fun e m h => by
    have := (k1 e (o1.subset (.tail _ m)) h).1; revert this q1; cases find? _ _ <;> simp; exact fun a b => ne e m (b.symm.trans a)
  simp only [Act.lead, Bool.and_eq_true, p, Bool.false_eq_true, ite_false] at q2; (try replace q2 := And.intro q2.1.1 q2.2); generalize eM : mergeSort _ _ = M at q2; have M1 : M ~ pr a :: o.map pr := eM ▸ (mergeSort_perm ..).trans (o1.map pr).symm
  have M2 : (M.map (·.1.v)).Pairwise (· ≥ ·) := pairwise_map.2 (eM ▸ (pairwise_mergeSort (by simp; omega) (by simp; omega) _).imp (by simp))
  have M3 : M.filter (·.1.id cf.d != (pr a).1.id cf.d) ~ o.map pr := (M1.filter _).trans (by rw [filter_cons_of_neg (by simp), filter_eq_self.2 (by simpa using ne)])
  obtain ⟨g1, -⟩ := fold_gs (v := (·.1.v)) ft _ [pr a] ((M3.cons _).trans (o1.map pr)).subperm
  rw [(M3.map _).eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm b a) (M2.sublist (filter_sublist.map _)) (by rwa [map_map]), foldl_filter, map_map] at g1
  have g0 := ft [] (pr a) (singleton_subperm_iff.2 (mem_map_of_mem ma)); rw [q2.1, gs] at g0; rw [map_cons, foldl_cons, gs]; split at g0; rotate_left; simp at g0
  rw [if_pos ‹_›]; refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
  · generalize map _ o = j; suffices ∀ s : Nat × Nat, s.1 ≠ 0 → (j.foldl (gs (x.covered cf · ·) (cel cf x l) x.cap) s).1 ≠ 0 from this _ nofun
    induction j with | nil => exact fun _ => id | cons _ _ i => exact fun s h => i _ (by unfold gs; split; nofun; exact h)
  · simp only [length_singleton, map_cons, map_nil, sum_cons, sum_nil, Nat.add_zero, Function.comp_def] at g1; rw [Nat.zero_add, Nat.zero_add, ← g1]
    refine Eq.trans ?_ q2.2; dsimp only [cel]; congr <;> funext _ _ <;> simp <;> grind
  obtain ⟨w, w1, w2⟩ := u.trans o1.symm.subperm; rw [← (w1.map _).sum_nat] at cv; rw [← w1.length_eq] at cv h n sc ⊢; cases w2 with
  | cons _ w2 =>
    have := top_sum (w2.map fun e => (pr e).1.v) so; rw [length_map] at this; rw [Nat.add_comm w.length] at h ⊢
    exact (gs_top (s := (1, 0 + (pr a).1.v)) @up @mo _ w.length (by simpa using w2.length_le) (by simp; omega) h ⟨by simp, cov_step p.1 p.2.1 (by dsimp only; omega) (by dsimp only; rw [Nat.add_comm]; exact sc) cv⟩).2
  | cons_cons _ w2 =>
    have := top_sum (w2.map fun e => (pr e).1.v) so; rw [length_map] at this; rw [length_cons, Nat.add_comm] at n cv
    exact Nat.le_trans (gs_top (s := (1, 0 + (pr a).1.v)) @up @mo _ _ (by rw [length_map]; exact w2.length_le) (Nat.le_of_lt n.2.1) n.2.2 ⟨by simp, up (by rw [map_cons, sum_cons]; dsimp only; omega) cv⟩).2 (mo (by rw [length_cons]; dsimp only; omega))
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.pick_covers
