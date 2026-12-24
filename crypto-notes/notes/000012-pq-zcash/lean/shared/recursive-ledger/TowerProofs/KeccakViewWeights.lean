import TowerProofs.KeccakRoundSound
import TowerProofs.KeccakStages
/-! Values of the grouped view weights, the monomial weights and the two block weights. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier.Vk
open IP IndexMaps Cx
theorem ls_comm {α} (T : Finset ℕ) (F : ℕ → α → Q) (l : List α) : ∑ t ∈ T, (l.map (F t)).sum = (l.map fun x => ∑ t ∈ T, F t x).sum := by induction l <;> simp [sum_add_distrib, *]
theorem grp_sum {α} (F : List ℕ → α → Q) (l : List (List ℕ × α)) : ((grp l).map fun q => (q.2.map (F q.1)).sum).sum = (l.map fun x => F x.1 x.2).sum := by
  have a : ∀ (l : List (List ℕ × α)) (m : Std.HashMap (List ℕ) (List α)), let n := l.foldl (fun (m : Std.HashMap (List ℕ) (List α)) x => m.insert x.1 (x.2 :: m.getD x.1 [])) m
      (∀ k, ((n.getD k []).map (F k)).sum = ((m.getD k []).map (F k)).sum + (l.map fun x => if x.1 = k then F x.1 x.2 else 0).sum) ∧ ∀ k, k ∈ m ∨ k ∈ l.map (·.1) → k ∈ n := fun l => by
    induction l with
    | nil => simp
    | cons x l ih =>
      intro m; have := ih (m.insert x.1 (x.2 :: m.getD x.1 []))
      refine ⟨fun k => (this.1 k).trans ?_, fun k h => this.2 k (by simp only [Std.HashMap.mem_insert, List.map_cons, List.mem_cons, beq_iff_eq] at h ⊢; tauto)⟩
      rw [Std.HashMap.getD_insert]; by_cases e : x.1 = k <;> simp [e]; ring
  obtain ⟨a, b⟩ := a l {}
  rw [grp, ((List.mergeSort_perm _ _).map _).sum_eq, List.map_map]
  generalize List.foldl _ _ l = n at a b
  rw [List.map_congr_left (g := (fun k => (l.map fun x => if x.1 = k then F x.1 x.2 else 0).sum) ∘ Prod.fst) fun q m => by
    have := a q.1; rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.mem_toList_iff_getElem?_eq_some.mp m] at this; simpa using this,
    ← List.map_map, Std.HashMap.map_fst_toList_eq_keys, ← List.sum_toFinset _ Std.HashMap.nodup_keys]
  have : ∀ x ∈ l, x.1 ∈ n.keys.toFinset := fun x m => by simpa using b _ (.inr (List.mem_map_of_mem m))
  generalize n.keys.toFinset = T at this; clear a b
  induction l with
  | nil => simp
  | cons x l ih => simp [sum_add_distrib, this x (by simp), ih fun y m => this y (by simp [m])]
theorem nodup_ed : ∀ n (l : List ℕ), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | n + 1, a :: l, h => by rw [List.eraseDups_cons]; exact List.nodup_cons.mpr ⟨by simp, nodup_ed n _ ((List.length_filter_le _ _).trans (by simpa using h))⟩
theorem slot_sum {ln : List ℕ} {L} (l : L < 50) (E G : ℕ → Q) {T : Finset ℕ} (h : ∀ x ∈ ln, x ≠ 2 ^ 32 - 1 → x / 50 ∈ T) :
    ∑ t ∈ T, E t * lsum ln (50 * t + L) G = (ln.zipIdx.map fun x => if x.1 = 2 ^ 32 - 1 then 0 else if x.1 % 50 = L then E (x.1 / 50) * G x.2 else 0).sum := by
  simp only [lsum, ← List.sum_map_mul_left, ls_comm]
  refine congrArg _ (List.map_congr_left fun x m => ?_)
  split_ifs with a b
  · simp [a]
  · rw [sum_eq_single (x.1 / 50) (fun t _ n => by rw [if_neg (by omega), mul_zero]) fun n => absurd (h _ (List.fst_mem_of_mem_zipIdx m) a) n, if_pos ⟨a, by omega⟩]
  · exact sum_eq_zero fun t _ => by rw [if_neg (by omega), mul_zero]
theorem fm_ls {α β} (p : α → Prop) [DecidablePred p] (f : α → β) (F : β → Q) (l : List α) : ((l.filterMap fun x => if p x then none else some (f x)).map F).sum = (l.map fun x => if p x then 0 else F (f x)).sum ∧
    ((l.filterMap fun x => if p x then some (f x) else none).map F).sum = (l.map fun x => if p x then F (f x) else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases e : p x <;> simp [e, ih]
variable (k : Vk)
def lwT (nu : Array Tm) := grp (k.fx.toList.zipIdx.flatMap fun (x, i) => x.zipIdx.filterMap fun (l, j) => if l = 2 ^ 32 - 1 then none else
  some ([l], if j = 2 ∨ j = 3 ∨ j = 5 then Tm.sc (Q.of (2 ^ 64)) nu[k.P.az.length + i]! else nu[k.P.az.length + i]!))
def grK (s : St) (e nu : Array Tm) := grp ((k.ord.flatMap fun i => match k.key[i]! with
  | m :: ln => let o := (fin s i).1; ((ln.filter (· ≠ 2 ^ 32 - 1)).map (· / 50)).eraseDups.map fun t => (m :: ln.map fun l => if l ≠ 2 ^ 32 - 1 ∧ l / 50 = t then l % 50 else 2 ^ 32 - 1, (o, e[t]!))
  | _ => []) ++ (k.lwT nu).map fun q => ([0, q.1.head! % 50, 2 ^ 32 - 1, 2 ^ 32 - 1, 2 ^ 32 - 1], (sum q.2, e[q.1.head! / 50]!)))
def lanesT (s : St) (e nu : Array Tm) (io : ℕ) (wz : LV) : LV := (R 25).map fun l => dot ((grp ((k.grK s e nu).flatMap fun q => let x := dot q.2
  q.1.tail.zipIdx.filterMap fun (l, u) => if l = 2 ^ 32 - 1 then none else some ([l, q.1.head!, u / 2], x))).filterMap fun q =>
    if q.1.head! = 2 * l + io then some (sum q.2, cm (sum (wz.zipIdx.map fun (w, z) => .sc (k.P.mp[q.1[1]!]!)[64 * q.1[2]! + z]! w))) else none)
variable {k} {Msg Cell γ : Type} [Fintype Cell] {C : Cx Msg Cell}
theorem lanes_D (h : k.Sched) {s e nu io l} {wz : LV} {w E : ℕ → Q} (a : ∀ i ∈ k.ord, C.D (fin s i).1 = (k.fw w).2 i) (b : ∀ i < k.fx.size, C.D nu[k.P.az.length + i]! = w (k.P.w.size + i))
    (c : ∀ t < 64 * k.f.nU, C.D e[t]! = E t) (d : wz.length = 64 ∧ l < 25 ∧ io < 2) :
    C.D (g (k.lanesT s e nu io wz) l) = ∑ z ∈ range 64, (∑ t ∈ range (2 ^ (k.LC + 6)), E t * k.vw w (50 * t + (2 * l + io)) z) * C.D (g wz z) := by
  generalize hL : 2 * l + io = L
  have lL : L < 50 := by omega
  have M : ∀ {x}, x < 50 * (64 * k.f.nU) → x / 50 ∈ range (2 ^ (k.LC + 6)) := fun x => by have := h.az.2.2.2; rw [mem_range, pow_add]; omega
  let Φ := fun (m u : ℕ) => ∑ z ∈ range 64, (k.P.mp[m]!)[64 * u + z]! * C.D (g wz z)
  have e1 : ∀ m u : ℕ, C.D (cm (sum (wz.zipIdx.map fun (w, z) => .sc (k.P.mp[m]!)[64 * u + z]! w))) = Φ m u := fun m u => by
    have := WeightExact.zi_sum 0 (fun w z => (k.P.mp[m]!)[64 * u + z]! * C.D w) wz 0
    simp only [d.1, zero_add] at this; rw [cm, D_dot, List.map_nil, List.sum_nil, zero_add, D_sum, List.map_map]; exact this
  rw [lanesT, R, g_map _ d.2.1, hL, D_dot, D_0, add_zero, (fm_ls _ _ _ _).2, List.map_congr_left (g := fun q => (q.2.map fun x => if q.1.head! = L then C.D x * Φ q.1[1]! q.1[2]! else 0).sum) fun q _ => by
      simp only [e1, D_sum]; split_ifs <;> simp [List.sum_map_mul_right], grp_sum fun q x => if q.head! = L then C.D x * Φ q[1]! q[2]! else 0, List.map_flatMap, WeightExact.sum_fm,
    List.map_congr_left (g := fun q => (q.2.map fun x => C.D x.1 * C.D x.2 * lsum q.1.tail L fun u => Φ q.1.head! (u / 2)).sum) fun q _ => by
      rw [(fm_ls (fun x : ℕ × ℕ => x.1 = 2 ^ 32 - 1) _ _ _).1, List.sum_map_mul_right, lsum, ← List.sum_map_mul_left]
      exact congrArg _ (List.map_congr_left fun x _ => by by_cases y : x.1 = 2 ^ 32 - 1 <;> simp only [y, if_true, if_false, ne_eq, not_true, not_false_iff, false_and, true_and, mul_zero]; simp),
    grK, grp_sum fun q (x : Tm × Tm) => C.D x.1 * C.D x.2 * lsum q.tail L fun u => Φ q.head! (u / 2), List.map_append, List.sum_append, List.map_flatMap, WeightExact.sum_fm, List.map_map]
  have mv : ∀ (ln : List ℕ) (G : ℕ → ℕ → Q) (x : Q), ∑ z ∈ range 64, ∑ t ∈ range (2 ^ (k.LC + 6)), E t * (x * lsum ln (50 * t + L) fun u => G u z) * C.D (g wz z) =
      x * ∑ t ∈ range (2 ^ (k.LC + 6)), E t * lsum ln (50 * t + L) fun u => ∑ z ∈ range 64, G u z * C.D (g wz z) := fun ln G x => by
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun t _ => ?_
    simp only [mul_assoc, ← mul_sum, mul_left_comm x, lsum, ← List.sum_map_mul_right, ls_comm]; congr 3
    exact List.map_congr_left fun y _ => by split_ifs <;> simp
  simp only [vw, mul_add, add_mul, sum_add_distrib, ← List.sum_map_mul_left, ← List.sum_map_mul_right, ls_comm, sum_mul, mul_sum (range k.fx.size)]
  refine congrArg₂ _ (congrArg _ (List.map_congr_left fun i m => ?_)) ?_
  · obtain ⟨y, -, u⟩ := h.ord.2 i m
    rcases e2 : k.key[i]! with _ | ⟨v, ln⟩
    · simp
    have bd : ∀ x ∈ ln, x ≠ 2 ^ 32 - 1 → x < 50 * (64 * k.f.nU) := by cases y <;> simp only [e2] at u; exacts [by obtain ⟨_, _, ⟨⟩, _, u⟩ := u; exact u.2.2, by simp at u, by simp at u]
    simp only [mv, List.map_map]
    rw [← List.sum_toFinset _ (nodup_ed _ _ le_rfl), slot_sum lL _ _ fun x m n => M (bd x m n), ← slot_sum lL E (fun u => ∑ z ∈ range 64, (k.P.mp[v]!)[64 * (u / 2) + z]! * C.D (g wz z)) (T := ((ln.filter (· ≠ 2 ^ 32 - 1)).map (· / 50)).eraseDups.toFinset) fun x m n => by
      rw [List.mem_toFinset, List.mem_eraseDups]; exact List.mem_map_of_mem (List.mem_filter.mpr ⟨m, decide_eq_true n⟩), mul_sum]
    refine sum_congr rfl fun t o => ?_
    obtain ⟨x, o', rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp (List.mem_toFinset.mp o))
    have o2 := List.mem_filter.mp o'
    have := bd x o2.1 (of_decide_eq_true o2.2)
    simp only [Function.comp, a i m, c _ (show x / 50 < _ by omega), List.tail_cons, List.head!_cons, mul_assoc, lsum, List.zipIdx_map, List.map_map]; congr 3
    exact List.map_congr_left fun y _ => if_congr (by simp only [Prod.map]; split_ifs <;> omega) rfl rfl
  · rw [sum_congr rfl fun _ _ => sum_comm, sum_comm, List.map_congr_left (g := fun q => (q.2.map fun x => C.D x * (C.D e[q.1.head! / 50]! * if q.1.head! % 50 = L then Φ 0 0 else 0)).sum) fun q _ => by
      rw [List.sum_map_mul_right]; simp [lsum, mul_assoc, show q.1.head! % 50 ≠ 4294967295 by omega], lwT, grp_sum fun q x => C.D x * (C.D e[q.head! / 50]! * if q.head! % 50 = L then Φ 0 0 else 0), List.map_flatMap, WeightExact.sum_fm]
    refine (WeightExact.zi_sum [] (fun x i => ((x.zipIdx.filterMap fun y : ℕ × ℕ => if y.1 = 2 ^ 32 - 1 then none else some ([y.1], if y.2 = 2 ∨ y.2 = 3 ∨ y.2 = 5 then Tm.sc (Q.of (2 ^ 64)) nu[k.P.az.length + i]! else
      nu[k.P.az.length + i]!)).map fun x => C.D x.2 * (C.D e[x.1.head! / 50]! * if x.1.head! % 50 = L then Φ 0 0 else 0)).sum) _ 0).trans (sum_congr rfl fun i m => ?_)
    have m : i < k.fx.size := mem_range.mp m
    have bd := (h.fx i _ (List.getElem?_eq_getElem (h.az.2.2.1 ▸ m))).2.2
    rw [mv, slot_sum lL _ _ fun x m n => M (bd x m n), (fm_ls _ _ _ _).1, ← List.sum_map_mul_left, show k.fx.toList.getD i [] = k.fx[i]! by simp [m]]
    refine congrArg _ (List.map_congr_left fun y o => ?_)
    by_cases n : y.1 = 2 ^ 32 - 1
    · simp only [n, if_true, mul_zero]
    · have := bd _ (List.fst_mem_of_mem_zipIdx o) n
      simp only [if_neg n, List.head!_cons, c _ (show y.1 / 50 < _ by omega), zero_add, ← b i m, mul_assoc, ← mul_sum, Φ, mul_zero]; split_ifs <;> simp <;> ring
theorem ten_top : ∀ (b) (l : List Q) (i), b < l.length → i < 2 ^ b → ten (mon l) (i + 2 ^ b) = ten (mon l) i * l.getD b 0
  | 0, x :: l, i, _, h => by obtain rfl : i = 0 := by omega
                             simp [mon, ten, mul_comm]
  | b + 1, x :: l, i, a, h => by
    have := ten_top b l (i / 2) (by simpa using a) (by omega)
    simp only [mon, List.map_cons, ten, List.getD_cons_succ] at this ⊢
    rw [show (i + 2 ^ (b + 1)) / 2 = i / 2 + 2 ^ b by omega, show (i + 2 ^ (b + 1)) % 2 = i % 2 by omega, this, mul_assoc]
theorem nu_D {rc : LV} {o} : ∀ m, m < 2 ^ (rc.length - o) → let a := (List.range' 1 m).foldl (fun (n : Array Tm) i => n.push (n[i - 2 ^ i.log2]! * g rc (o + i.log2))) #[1]
    a.size = m + 1 ∧ ∀ i ≤ m, C.D a[i]! = ten (mon ((C.dl rc).drop o)) i
  | 0, _ => ⟨rfl, fun i h => by obtain rfl : i = 0 := by omega
                                show 1 = _; generalize (C.dl rc).drop o = l; induction l with | nil => rfl | cons _ _ ih => exact ih.trans (one_mul _).symm⟩
  | m + 1, h => by
    obtain ⟨a, b⟩ := nu_D (rc := rc) (o := o) m (by omega)
    rw [List.range'_concat, List.foldl_concat]; generalize List.foldl _ _ _ = A at a b ⊢
    refine ⟨by simp [a], fun i l => ?_⟩
    rcases l.lt_or_eq with l | rfl
    · rw [← b i (by omega)]; simp [Array.getElem_push, a, l, show i < m + 1 + 1 by omega]
    · have l1 := Nat.log2_self_le (n := m + 1) (by omega); have l2 := Nat.lt_log2_self (n := m + 1); have p := Nat.two_pow_pos (m + 1).log2
      have := ten_top (m + 1).log2 ((C.dl rc).drop o) (m + 1 - 2 ^ (m + 1).log2) (by simpa [dl_len] using (Nat.log2_lt (by omega)).mpr h) (by omega)
      rw [Nat.sub_add_cancel l1, ← b (m + 1 - 2 ^ (m + 1).log2) (by omega)] at this
      rw [this, one_mul, add_comm 1 m, ← a]; simp [dl]
/-- a weight on instances, read at the block coins p; n tiles are placed -/
theorem fo_blk {c : Coin Cell} {dK : Msg → ℕ → Q} {n} (hn : n ≤ 2 ^ k.LC) (τ o : ℕ → Q) {r p : List Q} (j) (l : r.length = k.f.gg + k.LC) (m : 9 + k.f.gg ≤ p.length) :
    ∑ y ∈ range 128 ×ˢ range 4 ×ˢ range (2 ^ (k.f.gg + k.LC)), (o y.1 * (τ y.2.1 * eqT r y.2.2)) ^ 2 ^ j * (if brev k.LC (y.2.2 / 2 ^ k.f.gg) < n then
      some (blk k.f.gg (y.2.1 + 4 * y.1) (brev k.f.gg (y.2.2 % 2 ^ k.f.gg)) (brev k.LC (y.2.2 / 2 ^ k.f.gg))) else none).elim 0 (eqT p) =
    ee j (r.take k.f.gg).reverse (p.drop 9) * (∑ u ∈ range n, et (r.drop k.f.gg) u ^ 2 ^ j * eqT (p.drop (9 + k.f.gg)) u) * (∑ d ∈ range 128, o d ^ 2 ^ j * eqT ((ic p).drop 2) d) * ∑ i ∈ range 4, τ i ^ 2 ^ j * eqT ((ic p).take 2) i := by
  generalize k.f.gg = g, k.LC = lc at *
  have a := fun F => sum_app (r.take g) (r.drop g) (m := g) (n := lc) (by simp; omega) F
  rw [List.take_append_drop] at a
  rw [← WeightExact.ee_take j _ _ (n := g) (by simp), ← ee_sum j (n := g) (by simp; omega) (by simp; omega), mul_assoc, sum_mul_sum (range 128), mul_sum, sum_product]
  refine sum_congr rfl fun d x => ?_
  rw [sum_product, mul_sum]; refine sum_congr rfl fun i y => ?_
  have x := mem_range.mp x; have y := mem_range.mp y
  have q := eqT_add ((ic p).take 2) ((ic p).drop 2) (n := 2) rfl (show i < 2 ^ 2 by omega) d
  rw [List.take_append_drop, show 2 ^ 2 * d = 4 * d by norm_num] at q
  rw [a fun v e => (o d * (τ i * v)) ^ 2 ^ j * (if brev lc (e / 2 ^ g) < n then some (blk g (i + 4 * d) (brev g (e % 2 ^ g)) (brev lc (e / 2 ^ g))) else none).elim 0 (eqT p),
    ← sum_et (r.take g) (by simp; omega) fun x i => x ^ 2 ^ j * eqT _ i, show range n = (range (2 ^ lc)).filter (· < n) by ext; simp; omega, sum_filter,
    ← sum_et (r.drop g) (by simp; omega) fun x u => if u < n then x ^ 2 ^ j * eqT _ u else 0, mul_sum, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_mul, sum_mul]; refine sum_congr rfl fun e z => ?_
  rw [(dm (mem_range.mp z) u).1, (dm (mem_range.mp z) u).2]; split_ifs
  · rw [Option.elim_some, blk_eq _ _ m (by omega) (brev_lt _ _), q]; ring
  · simp
end TowerProofs.ReferenceVerifier.Vk
