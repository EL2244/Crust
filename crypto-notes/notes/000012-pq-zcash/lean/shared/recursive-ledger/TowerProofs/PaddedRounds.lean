import TowerProofs.MaskedSealProgram
/-! Padded rounds: with the true pads d the value ev d obeys the unmasked rules. -/
open Finset
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP IndexMaps VP
attribute [local irreducible] instFintypeQ
namespace PX
variable (d : ℕ → Q) (v : PX)
def ev : Q := v.c + (v.l.map fun y => y.2 * d y.1).sum
theorem ev_ad (x) : (v.ad x).ev d = v.ev d + x := add_right_comm ..
theorem ev_sc (x) : (v.sc x).ev d = x * v.ev d := by simp [ev, sc, mul_add, Function.comp_def, mul_assoc, List.sum_map_mul_left]
theorem ev_tk (a m) : (v.tk a m).ev d = v.ev d + a * (m + d v.j) := by simp [ev, tk]; ring
theorem ev_on (i a) : (v.on i a).ev d = v.ev d + a * d i := by simp [ev, on]; ring
theorem ev_qd (x a m) : (v.qd x a m).ev d = x * v.ev d + (m 0 + d v.j) + (a + x * x) * (m 1 + d (v.j + 1)) := by rw [qd, ev_tk, ev_tk, ev_sc, one_mul]; rfl
theorem ev_quad (x m) : (v.qd x x m).ev d = quad (v.ev d) (m 0 + d v.j) (m 1 + d (v.j + 1)) x := by rw [ev_qd, quad, Cx.tw, zero_mul, sub_zero, CharTwo.sub_eq_add]; ring
end PX
namespace VP
theorem adda_dot {n} (F : ℕ → Q) (l : List (ℕ × Q)) (h : ∀ x ∈ l, x.1 < n) : ∀ a : Array Q, a.size = n → ∑ i ∈ range n, gd (adda a l) i * F i = ∑ i ∈ range n, gd a i * F i + (l.map fun x => x.2 * F x.1).sum := by
    unfold adda
    induction l with
    | nil => simp
    | cons x l ih =>
      intro a e
      rw [List.foldl_cons, ih (fun y m => h y (.tail _ m)) _ (by simpa), List.map_cons, List.sum_cons, ← add_assoc,
        sum_congr rfl (g := fun i => gd a i * F i + if x.1 = i then x.2 * F i else 0) fun i m => by have := mem_range.mp m; simp only [gd, Array.getD_eq_getD_getElem?, Array.getElem?_modify]; split <;> simp [*, add_mul], sum_add_distrib]
      simp [h x (.head _)]
theorem adda_sz : ∀ l a, (adda a l).size = a.size | [], _ => rfl | _ :: l, _ => (adda_sz l _).trans (Array.size_modify ..)
theorem gd_out {a : Array Q} {i} (h : a.size ≤ i) : gd a i = 0 := by simp [gd, h]
theorem adda_gd {a l} (h : ∀ x ∈ l, x.1 < a.size) (s) : gd (adda a l) s = gd a s + (l.map fun x => if x.1 = s then x.2 else 0).sum := by
  by_cases u : s < a.size
  · simpa [u] using adda_dot (fun i => if i = s then 1 else 0) l h a rfl
  · rw [gd_out (by rw [adda_sz]; omega), gd_out (by omega), List.sum_eq_zero (List.forall_mem_map.2 fun x m => if_neg (by have := h x m; omega)), add_zero]
theorem monA_ok : ∀ r : List Q, (monA r).size = 2 ^ r.length ∧ ∀ i < 2 ^ r.length, gd (monA r) i = ten (mon r) i
  | [] => ⟨rfl, fun i l => by obtain rfl : i = 0 := by simpa using l
                              rfl⟩
  | x :: r => by
    have ⟨a, b⟩ := monA_ok r; simp only [monA, List.length_cons, pow_succ', gd_mk, a]
    exact ⟨by simp [tb], fun i l => by rw [if_pos l, b _ (by omega)]; simp only [mon, List.map_cons, ten]; split <;> simp⟩
theorem le_lg (e) : e + 1 ≤ 2 ^ lg (e + 1) := by unfold lg; split; omega; exact Nat.lt_log2_self
variable {Msg Cell : Type} [Fintype Cell] (dK : Msg → ℕ → Q) (d : ℕ → Q) {s : Src Q Cell} {ε : ℝ} (hs : s.OK ε)
include hs
theorem crM_safe {ι} {c : List Q} {F : (ι → Q) → Q} {t} (hF : ∀ f : ι → Q → Q, (∀ m, Deg 1 (f m)) → Deg 2 fun x => F fun m => f m x) : ∀ l rs (v : PX), c.drop rs.length = l → rs.length ≤ c.length → v.ev d ≠ eqv c F t l.length rs →
    Safe ε (fun o => o.1.length = c.length ∧ o.2.ev d ≠ F fun m => mle o.1 (t m)) (ip dK s (crM l rs v))
  | [], rs, v, e, u, n => have l := u.antisymm (List.drop_eq_nil_iff.mp e); ⟨l, eqv_end F t l ▸ n⟩
  | a :: l, rs, v, e, _, n => fun m => by
    have u : rs.length < c.length := by by_contra x; rw [List.drop_eq_nil_of_le (not_lt.mp x)] at e; cases e
    rw [TowerProofs.Lv.drop_cons u] at e; cases e
    generalize h0 : dK m 0 + d v.j = a, h1 : dK m 1 + d (v.j + 1) = b
    exact safe_chal (hs.d 1 (a := (2 : ℕ))) _ (eq_step (h := fun x => v.ev d + c.getD rs.length 0 * (a + b) + x * (a + x * b)) hF u ((Deg.const _).add (Deg.id.mul (Deg.lin _ _))) (by linear_combination (c.getD rs.length 0 * (a + b)) * two0 (K := Q)) n)
      fun x y => crM_safe hF _ _ _ (by simp) (by simpa) fun z => y (Eq.trans (by rw [PX.ev_tk, PX.ev_tk, ← h0, ← h1]; simp only [PX.tk, Nat.ofNat_pos, Nat.one_lt_ofNat, if_true]; ring) z)
theorem qrM_safe {ι : Type} (T : Finset ι) (A B : ι → ℕ → Q) : ∀ n rs (v : PX), v.ev d ≠ ∑ k ∈ T, TowerProofs.ip n (folds rs (A k)) (folds rs (B k)) →
    Safe ε (fun o => o.1.length = rs.length + n ∧ o.2.ev d ≠ ∑ k ∈ T, mle o.1 (A k) * mle o.1 (B k)) (ip dK s (qrM n rs v))
  | 0, _, _, h => ⟨rfl, by simpa [TowerProofs.ip, mle] using h⟩
  | n + 1, rs, v, h => fun m => safe_chal (hs.d 1) _ (quad_pr (t := fun x => ∑ k ∈ T, TowerProofs.ip n (fold x (folds rs (A k))) (fold x (folds rs (B k)))) (v := v.ev d) (Deg.sum _ fun _ _ => ip_deg _ _ _)
      (by simpa only [ip_succ n, sum_add_distrib] using h) _ _) fun x y => (qrM_safe T A B n _ _ (by simpa only [PX.ev_quad, folds_snoc] using y)).mono fun o z => ⟨by have := z.1; simp at this; omega, z.2⟩
theorem haM_safe {g} (hg : g ≤ 8) : ∀ n e (v : PX) (a b : ℕ → Q) L, 0 < e → e ≤ 2 ^ n → v.ev d ≠ ∑ i ∈ range e, a i * b i + L →
    Safe ε (fun o => o.1.ev d ≠ ∑ i ∈ range e, gd o.2.2.1 i * a i + ∑ i ∈ range e, gd o.2.2.2 i * b i + o.2.1 * L) (ip dK s (haM g n e v))
  | 0, e, v, a, b, L, p, q, h => fun m => by
    obtain rfl : e = 1 := by omega
    refine safe_chal (hs.d g hg (one_le_pow₀ one_le_two)) _ (pow_ne (n := 2) (a := ([v.ev d, dK m 0].getD · 0)) (b := ([dK m 0 * b 0 + L, a 0].getD · 0)) (m := 1) ?_ (by norm_num)) fun r n e => n ?_
    · by_contra n; push Not at n
      exact h (by rw [sum_range_one]; exact (n 0 (by norm_num)).trans (congrArg (· * _ + _) (n 1 (by norm_num))))
    · simp [gd, sum_range_succ, PX.ev_ad] at e ⊢; linear_combination e
  | n + 1, e, v, a, b, L, p, q, h => fun m => by
    have sp : ∀ G : ℕ → Q, ∑ i ∈ range e, G i = ∑ i ∈ range ((e + 1) / 2), (G i + if (e + 1) / 2 + i < e then G ((e + 1) / 2 + i) else 0) := fun G => by
      rw [sum_add_distrib, ← sum_filter, show (range ((e + 1) / 2)).filter (fun i => (e + 1) / 2 + i < e) = range (e / 2) by ext; simp; omega, ← sum_range_add]; congr 2; omega
    dsimp only; generalize hh : (e + 1) / 2 = u at sp ⊢
    refine safe_chal (hs.d 1) _ (pow_ne (n := 3) (a := ([dK m 0 + d v.j, v.ev d, dK m 1 + d (v.j + 1)].getD · 0)) (b := ([∑ i ∈ range u, a i * if u + i < e then b (u + i) else 0, ∑ i ∈ range e, a i * b i + L,
      ∑ i ∈ range u, (if u + i < e then a (u + i) else 0) * b i].getD · 0)) (m := 2) ⟨1, by norm_num, h⟩ (by norm_num)) fun x y =>
      sb dK (haM_safe hg n u _ (fun i => a i + x * if u + i < e then a (u + i) else 0) (fun i => (if u + i < e then b (u + i) else 0) + x * b i) (x * L) (by omega) (by omega) fun z => y ?_) fun o z t => z (t.trans ?_)
    · simp only [sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, List.getD_cons_succ, List.getD_cons_zero, Nat.ofNat_pos, Nat.one_lt_ofNat, if_true, PX.ev_qd] at z ⊢
      rw [sp]; rw [sum_congr rfl (g := fun i => a i * (if u + i < e then b (u + i) else 0) + x * (a i * b i + if u + i < e then a (u + i) * b (u + i) else 0) + x ^ 2 * ((if u + i < e then a (u + i) else 0) * b i)) fun i _ => by split <;> ring,
        sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at z
      linear_combination z
    · simp only [gd_mk, mul_assoc o.2.1]; rw [sp, sp]
      congr 2 <;> exact sum_congr rfl fun i m => by have := mem_range.mp m; rw [if_pos (show i < e by omega), if_pos this]; split <;> simp <;> ring
theorem idle_safe {g} (hg : g ≤ 8) (e) (v : PX) (a b : ℕ → Q) (L) (h : v.ev d ≠ ∑ i ∈ range e, a i * b i + L) :
    Safe ε (fun o => o.1.ev d ≠ ∑ i ∈ range e, gd o.2.2.1 i * a i + ∑ i ∈ range e, gd o.2.2.2 i * b i + o.2.1 * L) (ip dK s (idle g e v)) := by
  have c : ∀ (G : ℕ → Q → Q → Q) x, ∑ i ∈ range e, G i (if i < e then a i else x) (if i < e then b i else 0) = ∑ i ∈ range e, G i (a i) (b i) := fun G x => sum_congr rfl fun i m => by simp only [mem_range.mp m, if_true]
  refine sb dK (haM_safe dK d hs hg _ _ _ (fun i => if i < e then a i else d v.j) (fun i => if i < e then b i else 0) L e.succ_pos (le_lg e) fun z => h ?_) fun o z t => z ?_
  · rwa [sum_range_succ, c fun _ x y => x * y, if_neg (lt_irrefl e), if_neg (lt_irrefl e), mul_zero, add_zero] at z
  · rw [sum_range_succ, sum_range_succ, c fun i x _ => gd o.2.2.1 i * x, c (fun i _ y => gd o.2.2.2 i * y) 0, if_neg (lt_irrefl e), if_neg (lt_irrefl e)]; rw [PX.ev_on] at t
    linear_combination t - gd o.2.2.1 e * d v.j * two0 (K := Q)
theorem layM_safe {pre n} {X : ℕ → ℕ → ℕ → Q} {lv : ℕ → Q} (hp : ∀ c, c.length = n → pre c = mle c lv) : ∀ l, (∀ k < l, ∀ I, ∀ x < 1600, let B := fun x => ((src x).map (X k I)).sum
      X (k + 1) I x = B x + (B (nb 1 x) + 1) * B (nb 2 x) + if x < 64 ∧ (KeccakPerm.RC.getD k 0).testBit x then lv I else 0) → ∀ c U (v : PX), c.length = n → v.ev d ≠ mle c (fun I => ∑ x ∈ range 1600, gd U x * X l I x) →
    Safe ε (fun o => o.1.length = n ∧ o.2.2.ev d ≠ mle o.1 fun I => ∑ x ∈ range 1600, gd o.2.1 x * X 0 I x) (ip dK s (layM pre l c U v))
  | 0, _, _, _, _, e, h => ⟨e, h⟩
  | l + 1, hX, c, U, v, e, h => by
    have cv : ∀ x < 1600, (cE x < 960 ∧ cR x < 1600 ∧ nb 2 x < 1600 ∧ (x < 960 → cL x < 1600) ∧ (cL (cE x) = nb 1 x ∧ cR x = nb 2 x ∨ cL (cE x) = nb 2 x ∧ cR x = nb 1 x)) ∧ ∀ y ∈ src x, y < 1600 := by decide +kernel
    refine sb dK (crM_safe dK d hs (c := c) (F := fun f => ∑ x ∈ range 1600, gd U x * (f x + (f (nb 1 x) + 1) * f (nb 2 x))) (t := fun x I => ((src x).map (X l I)).sum)
      (fun f a => Deg.sum _ fun x _ => Deg.cmul _ (((a _).le one_le_two).add (((a _).add (Deg.const _)).mul (a _)))) c [] _ rfl (Nat.zero_le _) fun z => h ?_) fun p y => ?_
    · rw [mle_congr (g := fun I => 1 * (∑ x ∈ range 1600, gd U x * (((src x).map (X l I)).sum + (((src (nb 1 x)).map (X l I)).sum + 1) * ((src (nb 2 x)).map (X l I)).sum)) +
        (sm 64 fun z => if (KeccakPerm.RC.getD l 0).testBit z then gd U z else 0) * lv I) fun I _ => by
          rw [sum_congr rfl fun x m => by rw [hX l l.lt_succ_self I x (mem_range.mp m), mul_add], sum_add_distrib, one_mul, sm_eq, sum_mul]
          exact congrArg _ ((sum_subset (range_mono (show 64 ≤ 1600 by omega)) fun x _ m => by rw [if_neg fun c => m (mem_range.mpr c.1), mul_zero]).symm.trans (sum_congr rfl fun x m => by simp only [mem_range.mp m, true_and, mul_ite, ite_mul, mul_zero, zero_mul])), mle_lin, ← hp c e, mle_eq]
      simp only [eqv, List.length_nil, List.drop_zero, folds_nil, PX.ev_ad] at z
      rw [TowerProofs.ip, ← z]; linear_combination -(sm 64 _ * pre c) * two0 (K := Q)
    have y2 := y.2
    have bt : ∀ x, mle p.1 (fun I => ((src x).map (X l I)).sum) = ((src x).map fun y => mle p.1 (X l · y)).sum := fun x => Vk.mle_ls p.1 (fun y I => X l I y) _
    generalize hb : (fun x => mle p.1 fun I => ((src x).map (X l I)).sum) = b at y2
    have fb : ∀ G : ℕ → Q, ∑ i ∈ range 960, G i * ∑ x ∈ range 1600, (if cE x = i then gd U x * b (cR x) else 0) = ∑ x ∈ range 1600, G (cE x) * (gd U x * b (cR x)) := fun G => by
      simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun x m => by simp [(cv x (mem_range.mp m)).1.1]
    refine sb dK (idle_safe dK d hs (Nat.zero_le _) 960 _ (fun i => b (cL i)) (fun i => ∑ x ∈ range 1600, if cE x = i then gd U x * b (cR x) else 0) (∑ x ∈ range 1600, gd U x * (b x + b (nb 2 x))) fun z => y2 (z.trans ?_))
      fun o z => layM_safe hp l (fun k m => hX k (by omega)) _ _ _ (y.1.trans e) fun t => z (t.trans ?_)
    · rw [fb, ← sum_add_distrib]; exact sum_congr rfl fun x m => by rcases (cv x (mem_range.mp m)).1.2.2.2.2 with u | u <;> rw [u.1, u.2] <;> ring
    · rw [mle_sum, back1, acc_dot _ _ (by simp only [List.forall_mem_flatMap, List.forall_mem_map, List.mem_range]; exact fun x m => (cv x m).2), List.map_flatMap, ReferenceVerifier.WeightExact.sum_fm]
      simp only [List.map_map, Function.comp_def, List.sum_map_mul_left, ← bt, show ∀ x, (mle p.1 fun I => ((src x).map (X l I)).sum) = b x from congrFun hb]
      refine (Cx.sum_R 1600 _).trans ?_
      rw [acc_dot _ _ (by
        simp only [List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range, R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨fun x m => (cv x (by omega)).1.2.2.2.1 m, fun x m => ⟨(cv x m).1.2.1, m, (cv x m).1.2.2.1⟩⟩), List.map_append, List.sum_append, List.map_flatMap, ReferenceVerifier.WeightExact.sum_fm, fb, mul_sum, add_assoc, ← sum_add_distrib, List.map_map]
      exact congrArg₂ _ rfl ((Cx.sum_R 1600 _).trans (sum_congr rfl fun x _ => by simp; ring))
end VP
namespace Vk
variable {k : Vk} (h : k.Sched)
include h
theorem pullA_ok : ∀ l (a : Q × Array Q), k.P.w.size ≤ a.2.size → (k.pullA l a).2.size = a.2.size ∧ ((k.pullA l a).1, gd (k.pullA l a).2) = k.pullQ l (a.1, gd a.2)
  | [], _, _ => ⟨rfl, rfl⟩
  | i :: l, (x, w), n => by
    unfold pullA pullQ; simp only [List.foldl_cons]; rcases e : k.P.w[i]? with _ | _ | ⟨c, ls, ps⟩ | _ <;> try exact pullA_ok l _ n
    have := pullA_ok l (x + c * gd w i, adda w (ls.map fun t => (t.2, if t.1 = 1 then gd w i else t.1 * gd w i))) (by rwa [adda_sz])
    refine ⟨this.1.trans (adda_sz ..), this.2.trans (congrArg (k.pullQ l) (Prod.ext rfl (funext fun s => (adda_gd (List.forall_mem_map.2 fun t m => ?_) s).trans ?_)))⟩
    · have := (h.refs i c ls ps e).1 t m; have := (Array.getElem?_eq_some_iff.mp e).1; dsimp only at *; omega
    · rw [List.map_map]; exact congrArg (_ + List.sum ·) (List.map_congr_left fun t _ => by dsimp only [Function.comp]; split_ifs <;> simp [*])
variable {Msg Cell : Type} [Fintype Cell] (dK : Msg → ℕ → Q) (d : ℕ → Q) {s : Src Q Cell} {ε : ℝ} (hs : s.OK ε)
include hs
theorem stM_safe {n nf} {ln pub : ℕ → ℕ → TowerField.K} {pre} {lv : ℕ → Q} (hl : ∀ j, lv j = 0 ∨ lv j = 1) (hp : ∀ c, c.length = n → pre c = mle c lv) : ∀ l ≤ k.DM, ∀ c w (v : PX), c.length = n → w.size = k.P.w.size + nf → v.ev d ≠ mle c (fun j => TowerProofs.dot (k.P.w.size + nf) (gd w) fun t => lv j * k.tabl (ln j) (pub j) l t) →
    Safe ε (fun o => o.1.length = n ∧ o.2.1.size = k.P.w.size + nf ∧ o.2.2.ev d ≠ mle o.1 fun j => TowerProofs.dot (k.P.w.size + nf) (gd o.2.1) fun t => lv j * k.tabl (ln j) (pub j) 0 t) (VP.ip dK s (k.stM pre l c w v))
  | 0, _, _, _, _, a, b, z => ⟨a, b, z⟩
  | l + 1, m, c, w, v, a, b, z => by
    obtain ⟨p1, p2⟩ := pullA_ok h (k.cov (l + 1) 0).toList (0, w) (by simp [b])
    have t := h.trm l m
    have o := fun j => stg_ok h (ln j) (pub j) (nf := nf) m (gd w)
    simp only [Stage.Ok, stg, ← p2] at o; unfold stM; dsimp only
    generalize k.pullA _ _ = p at *; generalize hn : k.P.w.size + nf = nt at *
    let A := fun e t : ℕ => if (k.cov (l + 1) 1)[e]! = t then (1 : Q) else 0
    let B := fun e s => ((k.terms (l + 1) e).map fun q => if q.1 = s then gd p.2 q.2 else 0).sum
    refine sb dK (crM_safe dK d hs (c := c) (F := fun f : (ℕ → Q) → Q => f (gd p.2) + ∑ e ∈ range (k.cov (l + 1) 1).size, f (A e) * f (B e)) (t := fun F j => TowerProofs.dot nt F fun t => lv j * k.tabl (ln j) (pub j) l t)
      (fun f a => ((a _).le one_le_two).add (Deg.sum _ fun e _ => (a _).mul (a _))) c [] _ rfl (Nat.zero_le _) fun y => z ?_) fun y u => ?_
    · rw [mle_congr (g := fun j => p.1 * lv j + 1 * (TowerProofs.dot nt (gd p.2) (fun t => lv j * k.tabl (ln j) (pub j) l t) + ∑ e ∈ range (k.cov (l + 1) 1).size, TowerProofs.dot nt (A e) (fun t => lv j * k.tabl (ln j) (pub j) l t) * TowerProofs.dot nt (B e) fun t => lv j * k.tabl (ln j) (pub j) l t)) fun j _ => by
        rcases hl j with e | e; simp [e, TowerProofs.dot]
        simp only [e, one_mul, mul_one]
        rw [o j, ← ent_sum 40 _ _ t.1.1 t.1.2]; exact congrArg _ (congrArg _ (sum_congr rfl fun y _ => by cases ent _ y <;> simp [TowerProofs.dot, A, B])), mle_lin, ← hp c a, mle_eq]
      simp only [eqv, List.length_nil, List.drop_zero, folds_nil, PX.ev_ad] at y
      rw [TowerProofs.ip, ← y]; linear_combination -(p.1 * pre c) * two0 (K := Q)
    have dm : ∀ F, mle y.1 (fun j => TowerProofs.dot nt F fun t => lv j * k.tabl (ln j) (pub j) l t) = TowerProofs.dot nt F fun t => mle y.1 fun j => lv j * k.tabl (ln j) (pub j) l t := fun F => mle_sum ..
    have u2 := u.2; simp only [dm] at u2
    generalize (fun t => mle y.1 fun j => lv j * k.tabl (ln j) (pub j) l t) = ρ at u2 dm
    have lt : ∀ {i}, i ∈ k.ord → i < nt := fun m => (lt_size h m).trans_le (by omega)
    refine sb dK (idle_safe dK d hs (by omega) _ _ (fun e => TowerProofs.dot nt (A e) ρ) (fun e => TowerProofs.dot nt (B e) ρ) _ fun e => u2 (e.trans (add_comm ..))) fun o x => ?_
    split; trivial
    next s0 =>
    subst hn; refine stM_safe hl hp l (by omega) _ _ _ (u.1.trans a) ((adda_sz ..).trans (p1.trans b)) fun e => x ?_
    rw [dm, TowerProofs.dot, adda_dot _ _ (List.forall_mem_flatMap.2 fun e m => have q := t.2 e (List.mem_range.1 m); List.forall_mem_cons.2 ⟨lt q.1.1, List.forall_mem_map.2 fun y m => lt (q.2 y m).1.1⟩) _ (p1.trans b), PX.ev_sc, List.map_flatMap, ReferenceVerifier.WeightExact.sum_fm,
      inv_mul_eq_iff_eq_mul₀ s0, mul_add, add_comm] at e
    rw [e, ← sum_add_distrib]; refine congrArg (· + _) ((congrArg _ (Cx.sum_R _ _)).trans ((mul_sum ..).trans (sum_congr rfl fun i m => ?_)))
    have q := t.2 i (mem_range.1 m)
    rw [ls_dot _ _ _ _ _ fun y m => lt (q.2 y m).1.1]
    simp only [A, TowerProofs.dot, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, lt q.1.1, if_true, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, mul_assoc, List.sum_map_mul_left]
    field_simp
#print axioms stM_safe
end Vk
end TowerProofs.ReferenceVerifier
