import TowerProofs.KeccakReference
/-! The schedule conditions give RK.OK.st. -/
open Finset
namespace TowerProofs.ReferenceVerifier.Vk
open IP IndexMaps
variable (k : Vk)
def PullOk (l : ℕ) : List ℕ → List ℕ → Prop
  | _, [] => True
  | dn, i :: r => (i ∈ k.ord ∧ ¬ k.Pl l i ∧ i ∉ dn) ∧ (∃ c ls ps, k.P.w[i]? = some (.sum c ls ps) ∧ (∀ t ∈ ls, t.2 ∈ k.ord ∧ ¬ k.Pl l t.2 ∧ t.2 ∉ i :: dn) ∧
      ∀ v : ℕ → Q, (ps.map fun p => v p.1 * v p.2).sum = k.rem v l i) ∧ PullOk l (i :: dn) r
def half (ln : List ℕ) (hi : ℕ → Bool) (b : Bool) : List ℕ := ln.zipIdx.filterMap fun x => if x.1 ≠ 2 ^ 32 - 1 ∧ hi x.2 = b then some x.1 else none
def Lanes (ln : List ℕ) (hi : ℕ → Bool) (a b : List ℕ) : Prop := a.Perm (half ln hi false) ∧ b.Perm (half ln hi true) ∧ ∀ l ∈ ln, l ≠ 2 ^ 32 - 1 → l < 50 * (64 * k.f.nU)
structure Sched : Prop where
  refs : ∀ (i : ℕ) c ls ps, k.P.w[i]? = some (.sum c ls ps) → (∀ t ∈ ls, t.2 < i) ∧ ∀ p ∈ ps, p.1 < i ∧ p.2 < i
  pull : ∀ l ≤ k.DM, k.PullOk l [] (k.cov l 0).toList
  trm : ∀ l < k.DM, (0 < (k.cov (l + 1) 1).size ∧ (k.cov (l + 1) 1).size ≤ 2 ^ 40) ∧ ∀ e < (k.cov (l + 1) 1).size, ((k.cov (l + 1) 1)[e]! ∈ k.ord ∧ ¬ k.Pl l (k.cov (l + 1) 1)[e]!) ∧
    ∀ q ∈ k.terms (l + 1) e, (q.1 ∈ k.ord ∧ ¬ k.Pl l q.1) ∧ q.2 ∈ k.ord ∧ k.Pl l q.2
  ord : k.ord.Nodup ∧ ∀ i ∈ k.ord, ∃ x, k.P.w[i]? = some x ∧ match x with
    | .sum .. => (k.Pl 0 i ∨ i ∈ (k.cov 0 0).toList) ∧ k.key[i]! = [] | .pub t => k.key[i]! = [] ∧ t < 4 * k.ni | .view m a b => ∃ m' ln, k.key[i]! = m' :: ln ∧ (ln.length = 4 ∧ k.P.mp[m']! = k.P.mp[m]!) ∧ k.Lanes ln (2 ≤ ·) a b
  az : (∀ i ∈ k.P.az, i ∈ k.ord) ∧ k.P.az.length + k.P.fx.length ≤ 2 ^ k.NRB ∧ k.fx.size = k.P.fx.length ∧ k.f.nU ≤ 2 ^ k.LC
  fx : ∀ (i : ℕ) r, k.P.fx[i]? = some r → k.Lanes k.fx[i]! (fun j => j = 2 ∨ j = 3 ∨ j = 5) r.1 r.2.1
  id : ∀ z < 64, (k.P.mp[0]!)[z]! = Q.of (2 ^ z) ∧ Q.of (2 ^ 64) * Q.of (2 ^ z) = Q.of (2 ^ (64 + z))
theorem dotV_eq (c : Q) : ∀ l, SlotProgramsModel.dotV c l = c + (l.map fun p => p.1 * p.2).sum
  | [] => by simp [SlotProgramsModel.dotV]
  | p :: l => by rw [SlotProgramsModel.dotV, dotV_eq c l]; simp; ring
theorem ls_dot {α} (n) (x : ℕ → Q) (i : α → ℕ) (a : α → Q) : ∀ l : List α, (∀ t ∈ l, i t < n) → TowerProofs.dot n (fun s => (l.map fun t => if i t = s then a t else 0).sum) x = (l.map fun t => a t * x (i t)).sum
  | [], _ => by simp [TowerProofs.dot]
  | t :: l, h => by
    have := ls_dot n x i a l fun t m => h t (by simp [m])
    simp only [TowerProofs.dot, List.map_cons, List.sum_cons, add_mul, sum_add_distrib] at this ⊢; rw [this]; simp [h t (by simp)]
theorem ent_sum : ∀ (n e) (G : ℕ → Q), 0 < e → e ≤ 2 ^ n → ∑ y ∈ range (2 ^ (halves n e).length), (ent (halves n e) y).elim 0 G = ∑ i ∈ range e, G i
  | 0, e, G, a, b => by obtain rfl : e = 1 := by omega
                        simp [halves, ent]
  | n + 1, e, G, a, b => by
    rw [halves]; split_ifs with h
    · have q : ∀ i, (2 * i + 1) / 2 = i := fun i => by omega
      rw [List.length_cons, sum_pow, sum_congr rfl (g := fun y => (ent (halves n ((e + 1) / 2)) y).elim 0 fun i => G i + if i < e / 2 then G ((e + 1) / 2 + i) else 0) fun y _ => by
        simp only [ent, q, Nat.mul_div_cancel_left _ two_pos]; cases ent (halves n ((e + 1) / 2)) y <;> simp; split_ifs <;> rfl,
        ent_sum n _ _ (by omega) (by omega), sum_add_distrib, ← sum_filter, show (range ((e + 1) / 2)).filter (· < e / 2) = range (e / 2) by ext; simp; omega, ← sum_range_add]
      congr 2; omega
    · obtain rfl : e = 1 := by omega
      simp [ent]
variable {k} (h : k.Sched) (ln pub : ℕ → TowerField.K)
include h
theorem lt_size {i} (m : i ∈ k.ord) : i < k.P.w.size := let ⟨_, e, _⟩ := h.ord.2 i m; (Array.getElem?_eq_some_iff.mp e).1
theorem wval_eq {i x} (e : k.P.w[i]? = some x) : k.wval ln pub i = KeccakPrograms.wv k.P ln pub (k.wval ln pub) x := by
  rw [wval, e, Option.elim_some]
  cases x with
  | sum c ls ps =>
    have := h.refs i c ls ps e
    simp only [KeccakPrograms.wv]; congr 1
    · congr 1; exact List.map_congr_left fun t m => by rw [dif_pos (this.1 t m)]
    · exact List.map_congr_left fun t m => by simp only [Prod.map, dif_pos (this.2 t m).1, dif_pos (this.2 t m).2]
  | _ => rfl
omit h in
/-- the tables while level l is pulled -/
def tb (k : Vk) (l : ℕ) (dn : List ℕ) (t : ℕ) : Q := if t ∈ dn then k.rem (k.wval ln pub) l t else k.tabl ln pub l t
theorem tabl_val {l t} (a : t ∈ k.ord) (b : ¬ k.Pl l t) : k.tabl ln pub l t = k.wval ln pub t := by rw [tabl, if_pos (lt_size h a), if_pos a, if_neg b]
theorem pull_dot {l nf} : ∀ r dn a, k.PullOk l dn r → (k.pullQ r a).1 + TowerProofs.dot (k.P.w.size + nf) (k.pullQ r a).2 (tb ln pub k l (r.reverse ++ dn)) = a.1 + TowerProofs.dot (k.P.w.size + nf) a.2 (tb ln pub k l dn) ∧
    (∀ t ∈ r, t ∈ k.ord ∧ ∃ c ls ps, k.P.w[t]? = some (.sum c ls ps)) ∧ ∀ t, t ∉ k.ord → (k.pullQ r a).2 t = a.2 t
  | [], _, _, _ => ⟨rfl, by simp, fun _ _ => rfl⟩
  | i :: r, dn, a, ⟨⟨o, p, d⟩, ⟨c, ls, ps, e, t, s⟩, z⟩ => by
    have ih := pull_dot (nf := nf) r (i :: dn) (a.1 + c * a.2 i, fun s => a.2 s + (ls.map fun t => if t.2 = s then t.1 * a.2 i else 0).sum) z
    simp only [pullQ, List.foldl_cons, e, List.reverse_cons, List.append_assoc, List.singleton_append] at ih ⊢
    refine ⟨ih.1.trans ?_, List.forall_mem_cons.mpr ⟨⟨o, c, ls, ps, e⟩, ih.2.1⟩, fun u n => (ih.2.2 u n).trans (by
      rw [List.sum_eq_zero fun x m => by obtain ⟨y, b, rfl⟩ := List.mem_map.mp m; exact if_neg fun q : y.2 = u => n (q ▸ (t y b).1), add_zero])⟩
    have a1 := ls_dot (k.P.w.size + nf) (tb ln pub k l (i :: dn)) (·.2) (fun t : Q × ℕ => t.1 * a.2 i) ls fun y m => (lt_size h (t y m).1).trans_le (Nat.le_add_right _ _)
    rw [List.map_congr_left (g := fun y => a.2 i * (y.1 * k.wval ln pub y.2)) fun y m => by rw [tb, if_neg (t y m).2.2, tabl_val h _ _ (t y m).1 (t y m).2.1]; ring, List.sum_map_mul_left] at a1
    have a2 : TowerProofs.dot (k.P.w.size + nf) a.2 (tb ln pub k l dn) = TowerProofs.dot (k.P.w.size + nf) a.2 (tb ln pub k l (i :: dn)) + a.2 i * (k.wval ln pub i - k.rem (k.wval ln pub) l i) := by
      rw [show a.2 i * _ = ∑ s ∈ range (k.P.w.size + nf), if s = i then a.2 i * (k.wval ln pub i - k.rem (k.wval ln pub) l i) else 0 by simp [(lt_size h o).trans_le (Nat.le_add_right _ _)], TowerProofs.dot, TowerProofs.dot, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by by_cases q : u = i <;> simp [tb, q, d, tabl_val h _ _ o p, mul_sub]
    rw [a2, ← s, wval_eq h _ _ e]; simp only [TowerProofs.dot, add_mul, sum_add_distrib, KeccakPrograms.wv, dotV_eq, List.map_map, Function.comp_def, Prod.map] at a1 ⊢; rw [a1]; ring
theorem stg_ok {l nf} (m : l < k.DM) (w) : (k.stg (l + 1)).Ok (k.P.w.size + nf) w (k.tabl ln pub (l + 1)) (k.tabl ln pub l) := by
  obtain ⟨a, b, -⟩ := pull_dot h ln pub (nf := nf) _ [] (0, w) (h.pull _ m)
  obtain ⟨s, t⟩ := h.trm l m
  have lt := fun {i} (o : i ∈ k.ord) => (lt_size h o).trans_le (Nat.le_add_right _ nf)
  simp only [Stage.Ok, stg, zero_add, List.append_nil] at a ⊢
  refine Eq.trans a.symm (congrArg _ ?_)
  generalize (k.pullQ _ _).2 = p
  rw [sum_congr rfl (g := fun y => (ent _ y).elim 0 fun e => TowerProofs.dot (k.P.w.size + nf) (fun t => if (k.cov (l + 1) 1)[e]! = t then 1 else 0) (k.tabl ln pub l) *
    TowerProofs.dot (k.P.w.size + nf) (fun s => ((k.terms (l + 1) e).map fun q => if q.1 = s then p q.2 else 0).sum) (k.tabl ln pub l)) fun y _ => by cases ent _ y <;> simp [TowerProofs.dot], ent_sum _ _ _ s.1 s.2,
    sum_congr rfl (g := fun e => TowerProofs.dot (k.P.w.size + nf) (fun s => ((k.terms (l + 1) e).map fun q => if q.2 = s then k.wval ln pub (k.cov (l + 1) 1)[e]! * k.wval ln pub q.1 else 0).sum) p) fun e o => by
      have t := t e (mem_range.mp o)
      rw [ls_dot _ _ _ _ _ fun q m => lt (t.2 q m).1.1, ls_dot _ _ _ _ _ fun q m => lt (t.2 q m).2.1, ← List.sum_map_mul_left]
      exact congrArg _ (List.map_congr_left fun q m => by simp [TowerProofs.dot, lt t.1.1, tabl_val h _ _ t.1.1 t.1.2, tabl_val h _ _ (t.2 q m).1.1 (t.2 q m).1.2]; ring)]
  simp only [TowerProofs.dot]; rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_mul, mul_comm _ (p u), ← mul_add]; congr 1
  have pl : k.Pl l u ↔ u ∈ (k.cov (l + 1) 0).toList ∨ k.Pl (l + 1) u := ⟨fun ⟨j, x, y⟩ => if e : j = l + 1 then .inl (e ▸ y) else .inr ⟨j, by simp at x ⊢; omega, y⟩,
    fun x => x.elim (fun y => ⟨_, by simp; omega, y⟩) fun ⟨j, x, y⟩ => ⟨j, by simp at x ⊢; omega, y⟩⟩
  by_cases q : u ∈ k.ord ∧ k.Pl l u
  · rw [tabl.eq_1 _ _ _ l, if_pos (lt_size h q.1), if_pos q.1, if_pos q.2, rem, ← sum_Ioc_succ_top (Nat.zero_le l), ← rem, tb, tabl, if_pos (lt_size h q.1), if_pos q.1]
    split_ifs with x y; exacts [rfl, rfl, absurd (pl.mp q.2) (by simp_all)]
  · rw [sum_eq_zero fun e o => List.sum_eq_zero fun x m => by obtain ⟨y, b, rfl⟩ := List.mem_map.mp m; exact if_neg fun z : y.2 = u => q (z ▸ ((t e (mem_range.mp o)).2 y b).2), add_zero, tb,
      if_neg fun x => have x := List.mem_reverse.mp x; q ⟨(b u x).1, pl.mpr (.inl x)⟩, tabl, tabl]
    by_cases y : u ∈ k.ord
    · rw [if_neg (c := k.Pl l u) fun z => q ⟨y, z⟩, if_neg (c := k.Pl l.succ u) fun z => q ⟨y, pl.mpr (.inr z)⟩]
    · simp only [if_neg y]
theorem st_ok {nf E} (e : ∀ w, E w) : ∀ n ≤ k.DM, ∀ w, StOk (k.P.w.size + nf) (k.tabl ln pub) E ((R n).map fun i => k.stg (n - i)) w
  | 0, _, w => e w
  | n + 1, m, w => by
    rw [R, List.range_succ_eq_map, List.map_cons, List.map_map, show (fun i => k.stg (n + 1 - i)) ∘ Nat.succ = fun i => k.stg (n - i) by funext; simp]
    exact ⟨by simpa using stg_ok h ln pub m w, fun _ _ _ => st_ok e n (by omega) _⟩
omit h in
theorem lanes_sum {M l hi a b} (x : k.Lanes l hi a b) (m : 50 * (64 * k.f.nU) ≤ M) (G : Bool → ℕ → Q) : ∑ L ∈ range M, ∑ z ∈ range 64, lsum l L (fun u => G (hi u) z) * toK ((ln L).getLsbD z) =
    ∑ z ∈ range 64, G false z * toK ((KeccakPrograms.xs ln a).getLsbD z) + ∑ z ∈ range 64, G true z * toK ((KeccakPrograms.xs ln b).getLsbD z) := by
  have xs : ∀ z (l : List ℕ), (toK ((KeccakPrograms.xs ln l).getLsbD z) : Q) = (l.map fun L => toK ((ln L).getLsbD z)).sum := fun z l => by
    induction l with
    | nil => simp [KeccakPrograms.xs, toK]
    | cons a l ih => rw [KeccakPrograms.xs, BitVec.getLsbD_xor, List.map_cons, List.sum_cons, ← ih]; exact toK_add _ _
  rw [sum_comm, ← sum_add_distrib]; refine sum_congr rfl fun z _ => ?_
  rw [xs, xs, (x.1.map _).sum_eq, (x.2.1.map _).sum_eq]
  have : ∀ y ∈ l.zipIdx, y.1 ≠ 2 ^ 32 - 1 → y.1 < M := fun y o n => (x.2.2 _ (List.fst_mem_of_mem_zipIdx o) n).trans_le m
  unfold lsum half; generalize l.zipIdx = u, 2 ^ 32 - 1 = no at this
  induction u with
  | nil => simp
  | cons y u ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ih fun y o => this y (by simp [o]), List.filterMap_cons]
    by_cases n : y.1 = no
    · simp [n]
    · cases hi y.2 <;> simp [n, this y (by simp) n] <;> ring
end TowerProofs.ReferenceVerifier.Vk
