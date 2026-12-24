import TowerProofs.NodeRelationJoin
import TowerProofs.FieldCardinality
/-! A lane at the chosen layout: the relation of Core.merge gives SlotProgramsModel.Prog.Rows for every client. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP IndexMaps Rows SlotProgramsModel
/-- 2^g clients; C tiles, H hint blocks, nu units (the last one public) on ub bits; 2^n slots; 2^ne instances -/
structure KL where (g C H nu ub n ne nJ : ℕ)
namespace KL
variable (L : KL) (P : SlotProgramsModel.Prog) (pub : ℕ → ℕ → Q) (W : T2 Q)
def in9 (o : ℕ) : ℕ := o / 64 % 8 + 8 * (o % 64)
def cidx (o s : ℕ) : ℕ := brev 9 (in9 o) + 512 * (brev L.ub (o / 512) + 2 ^ L.ub * s)
def place (al o s : ℕ) : Option ℕ := (unit L.C L.H 0 (4 * L.C) (2 * (o / 512) + s)).map (blk L.g (in9 o) al)
/-- client al of the table W -/
def cl (al : ℕ) : Client := ⟨fun c => calB L.nJ W (fun s => if c / 2 / 512 < L.C then some (blk L.g (in9 (c / 2)) al (4 * (c / 2 / 512) + s)) else none) (c % 2),
  fun n z => rd L.nJ W (L.place al (n / 4096) (ppos (n % 4096) z / 2048)) (brev 11 (ppos (n % 4096) z % 2048)) = 1⟩
def x : T3 Q := fun j c u => if brev L.ub (c / 512 % 2 ^ L.ub) = L.nu - 1 ∧ c % 512 = 0 ∧ c / 2 ^ (9 + L.ub) = 0 then (if brev 11 u = 0 then 1 else pub (brev L.g j) (brev 11 u)) else 0
def tF (t : ℕ × ℕ × Q) : T2 Q := fun b u => if 52 ≤ t.1 % 4096 then (if b = L.cidx (t.1 / 4096) 0 ∧ u = brev 11 (t.1 % 4096 - 52) then 1 else 0) else
  ∑ i ∈ range 128, if b = L.cidx (t.1 / 4096) (ppos (t.1 % 4096) i / 2048) ∧ u = brev 11 (ppos (t.1 % 4096) i % 2048) then (P.view.getD t.2.1 #[]).getD i 0 else 0
def sel (k : ℕ) : Array ℕ := [P.sa, P.sb, P.sc, P.sx].getD k #[]
def slot : Slot Q where
  ln := L.g
  n := L.n
  no := 10 + L.ub
  F k p b u := ((P.form.getD ((sel P k).getD (brev L.n p) 0) []).map fun t => t.2.2 * L.tF P t b u).sum
  rw p := row (P.cls.getD · 0) (brev L.n p) 12
  us p := brev L.n p < P.ns
  pl := plK L.g L.C L.H L.ub
def sys : Sys Q := n4 L.ne (fun i d e s => if eN L.ne e / 2 ^ L.g < L.C then some (blk L.g (i + 4 * d) (eN L.ne e % 2 ^ L.g) (4 * (eN L.ne e / 2 ^ L.g) + s)) else none)
  fun d e p => P.ct.getD (eN L.ne e / 2 ^ L.g * 128 + d / 2 * 2 + p) ⟨0, 0, 0, 0⟩
example : (L.sys P).pl = plL L.g L.ne L.C := rfl
/-- the value of table number t on eight vectors -/
def tv (A : Clms Q) (TB : T2 Q) (t : ℕ) (v : List (List Q)) : Q := ip (A.off 8) (TB t) (A.tens (fun i y => (v.getD (go i) []).getD (brev (A.gb i) y) 0) 8)
def up (s : ℕ) : ℕ := if s = 0 then P.ns else P.cls.getD (s - 1) 0
/-- decidable side conditions on the program and the format -/
structure OK (A : Clms Q) (TB : T2 Q) : Prop where
  inb : P.inb = 9
  nu : 2 * L.C + L.H ≤ 2 * (L.nu - 1) ∧ L.nu - 1 < 2 ^ L.ub
  ne : 4 ≤ L.ne ∧ L.C * 2 ^ L.g ≤ 2 ^ L.ne
  ct : P.ct.size ≤ 128 * L.C
  term : ∀ f, ∀ t ∈ P.form.getD f [], if t.1 % 4096 < 20 then t.1 / 4096 / 512 < L.C else if t.1 % 4096 < 52 then t.1 / 4096 / 512 < L.nu - 1 else
    t.1 / 4096 = (L.nu - 1) * 512 ∧ t.1 % 4096 < 2100 ∧ ∀ y, ap P.view t.2.1 y = y
  cls : P.ns ≤ 2 ^ L.n ∧ P.cls.getD 12 0 = 0 ∧ ∀ s < 13, P.cls.getD s 0 ≤ up P s ∧ 2 ^ s ∣ P.cls.getD s 0
  clm : ∀ c ∈ P.clm, ∃ k < 2 ^ A.kv, A.Tb k = TB c.1 ∧ A.vs k = some (brev L.n c.2.1) ∧ c.2.1 < 2 ^ L.n ∧ ∀ i < 8,
    (c.2.2[go i]? = some none ∧ A.fa k i = none) ∨ ∃ l m, c.2.2[go i]? = some (some l) ∧ A.fa k i = some m ∧ ∀ y < 2 ^ A.gb i,
      (l[brev (A.gb i) y]? = none ∧ A.sl m y = none) ∨ ∃ s < 2 ^ L.n, A.sl m y = some (brev L.n s) ∧
        (l[brev (A.gb i) y]? = some s ∨ l[brev (A.gb i) y]? = none ∧ P.form.getD (P.sx.getD s 0) [] = [])
theorem cidx_dec (o s) : L.cidx o s % 512 = brev 9 (in9 o) ∧ L.cidx o s / 512 % 2 ^ L.ub = brev L.ub (o / 512) ∧ L.cidx o s / 2 ^ (9 + L.ub) = s ∧
    (s < 2 → L.cidx o s < 2 ^ (10 + L.ub)) := by
  have a := brev_lt 9 (in9 o); have b := brev_lt L.ub (o / 512)
  have e : L.cidx o s / 512 = brev L.ub (o / 512) + 2 ^ L.ub * s := by unfold cidx; omega
  refine ⟨by unfold cidx; omega, by rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b], ?_, fun h => ?_⟩
  · rw [pow_add, ← Nat.div_div_eq_div_mul, show 2 ^ 9 = 512 by norm_num, e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt b, zero_add]
  · have : 2 ^ L.ub * s ≤ 2 ^ L.ub * 1 := Nat.mul_le_mul_left _ (by omega)
    rw [pow_add]; unfold cidx; omega
theorem apl_eq (m : ℕ → Q) (y : Q) : ∀ n, Q.apl m y n = ∑ i ∈ range n, m i * toK (y.bit i)
  | 0 => rfl
  | n + 1 => by rw [Q.apl, sum_range_succ, apl_eq m y n]; split_ifs with h <;> simp [toK, h]
theorem q2_bit (l h : TowerField.K) (i) : (q2 l h).bit i = if i < 64 then l.getLsbD i else h.getLsbD (i - 64) := BitVec.getLsbD_append
theorem brev_zero : ∀ n, brev n 0 = 0
  | 0 => rfl
  | n + 1 => by simp [brev, brev_zero n]
theorem tens_congr (A : Clms Q) {a b : T2 Q} : ∀ g, (∀ i < g, ∀ y < 2 ^ A.gb i, a i y = b i y) → ∀ y < 2 ^ A.off g, A.tens a g y = A.tens b g y
  | 0, _, _, _ => rfl
  | g + 1, h, y, l => by
    rw [Clms.tens, Clms.tens, tens_congr A g (fun i m => h i (by omega)) _ (Nat.mod_lt _ (by positivity)),
      h g (by omega) _ (Nat.div_lt_of_lt_mul (by rwa [← pow_add, ← show A.off (g + 1) = A.off g + A.gb g from sum_range_succ _ _]))]
variable {L P W} {A : Clms Q} {TB : T2 Q} (h : L.OK P A TB) (hW : ∀ J u, Bit (W J u)) {al : ℕ} (ha : al < 2 ^ L.g)
include h hW ha
theorem env_eq {o} (ho : o / 512 < 2 ^ L.ub) (s u) : (L.slot P).env (L.x pub) L.nJ W (brev L.g al) (L.cidx o s) u = rd L.nJ W (L.place al o s) u +
    if o / 512 = L.nu - 1 ∧ brev 9 (in9 o) = 0 ∧ s = 0 then (if brev 11 u = 0 then 1 else pub al (brev 11 u)) else 0 := by
  simp only [Slot.env, slot, x, plK, place, L.cidx_dec, brev_brev ho, brev_brev ha, brev_brev (show in9 o < 2 ^ 9 by unfold in9; omega)]
theorem term_eq {f t} (m : t ∈ P.form.getD f []) : ∑ y ∈ range (2 ^ 11) ×ˢ range (2 ^ (10 + L.ub)), (L.slot P).env (L.x pub) L.nJ W (brev L.g al) y.2 y.1 * L.tF P t y.2 y.1
    = ap P.view t.2.1 (wd (L.cl W al) (pub al) t.1) := by
  have one : ∀ o s, s < 2 → ∀ v (a : Q) (ρ : T2 Q), ∑ y ∈ range (2 ^ 11) ×ˢ range (2 ^ (10 + L.ub)), ρ y.2 y.1 * (if y.2 = L.cidx o s ∧ y.1 = brev 11 v then a else 0)
      = a * ρ (L.cidx o s) (brev 11 v) := fun o s hs v a ρ => by
    rw [sum_eq_single (brev 11 v, L.cidx o s), if_pos ⟨rfl, rfl⟩, mul_comm]
    · exact fun b _ n => by rw [if_neg fun e => n (Prod.ext e.2 e.1), mul_zero]
    · exact fun n => absurd (mem_product.mpr ⟨mem_range.mpr (brev_lt _ _), mem_range.mpr ((L.cidx_dec o s).2.2.2 hs)⟩) n
  have k := h.term f t m; have nu := h.nu
  unfold tF
  by_cases p : 52 ≤ t.1 % 4096
  · rw [if_neg (by omega), if_neg (by omega)] at k
    simp only [if_pos p]
    rw [one _ _ two_pos, env_eq pub h hW ha (by omega), k.2.2, one_mul, place, unit, if_neg (by omega), if_neg (by omega), brev_brev (by omega),
      if_pos ⟨by omega, by rw [show in9 _ = 0 by unfold in9; omega]; rfl, rfl⟩]
    simp only [wd, show ¬ t.1 % 4096 < 20 by omega, show ¬ t.1 % 4096 < 52 by omega, if_false, show t.1 % 4096 - 52 = 0 ↔ t.1 % 4096 = 52 by omega, Option.map_none, rd, zero_add]
  simp only [if_neg p, mul_sum]
  rw [sum_comm, ap, apl_eq]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  have io4 : io (i % 4) ≤ 42 := by unfold io; split_ifs <;> omega
  rw [one _ _ (by unfold ppos; split_ifs <;> omega), env_eq pub h hW ha (by split_ifs at k <;> omega), if_neg (by split_ifs at k <;> omega), add_zero, ← toK_dec (rd_bit hW _ _)]
  congr 2
  by_cases c : t.1 % 4096 < 20
  · rw [if_pos c] at k
    have : (wd (L.cl W al) (pub al) t.1).bit i = (L.cl W al).cal (2 * (t.1 / 4096) + t.1 % 4096 % 2) (io (i % 4) + t.1 % 4096 / 2) (.ofNat 8 (i / 4)) (.ofNat 4 (i / 32)) := by
      simp only [wd, if_pos c, q2_bit, word, mk_get, wbit]
      split_ifs with l
      · rw [decide_eq_true l, Bool.true_and]; congr 1 <;> first | omega | exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
      · rw [decide_eq_true (by omega), Bool.true_and, show (i - 64) % 4 = i % 4 by omega]; congr 1 <;> first | omega | exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
    rw [this]
    simp only [cl, calB, place, unit, ppos, if_pos c, zi, Fin.val_ofNat, show (2 * (t.1 / 4096) + t.1 % 4096 % 2) / 2 = t.1 / 4096 by omega, if_pos k]
    rw [if_pos (by omega), decide_eq_true (show io (i % 4) + t.1 % 4096 / 2 < 128 by omega), Bool.true_and, Option.map_some]
    have a : i / 32 < 4 := by omega
    have b : t.1 % 4096 % 2 < 2 := by omega
    have d : i / 4 % 8 < 8 := by omega
    have e : io (i % 4) + t.1 % 4096 / 2 < 64 := by omega
    rw [Nat.mod_eq_of_lt a, show (2 * (t.1 / 4096) + t.1 % 4096 % 2) % 2 = t.1 % 4096 % 2 by omega]
    generalize io (i % 4) + t.1 % 4096 / 2 = x, t.1 % 4096 % 2 = y, i / 4 % 8 = z, i / 32 = v, t.1 / 4096 / 512 = w at a b d e ⊢
    congr 5 <;> omega
  · simp only [wd, if_neg c, if_pos (show t.1 % 4096 < 52 by omega), q2_bit, mk_get]
    split_ifs with l
    · rw [decide_eq_true l]; rfl
    · rw [decide_eq_true (show i - 64 < 64 by omega), show 64 + (i - 64) = i by omega]; rfl
theorem val_eq (k) {p} (hp : p < 2 ^ L.n) : (L.slot P).val ((L.slot P).env (L.x pub) L.nJ W (brev L.g al)) k (brev L.n p) = P.fv (wd (L.cl W al) (pub al)) (sel P k) p := by
  have := fun t m => term_eq pub h hW ha (f := (sel P k).getD p 0) (t := t) m
  rw [Slot.val_eq, Prog.fv]
  generalize (L.slot P).env _ _ _ _ = ρ at *
  simp only [slot, brev_brev hp]
  generalize P.form.getD _ [] = l at *
  induction l with
  | nil => simp [SlotProgramsModel.tsum]
  | cons t l ih =>
    rw [SlotProgramsModel.tsum, ← ih fun t m => this t (List.mem_cons_of_mem _ m), ← this t List.mem_cons_self, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [List.map_cons, List.sum_cons]; ring
omit hW ha in
theorem row_eq {p s} (a : P.cls.getD s 0 ≤ p) (b : p < up P s) : ∀ m ≤ 12, s ≤ m → P.cls.getD m 0 ≤ P.cls.getD s 0 ∧ row (P.cls.getD · 0) p m = p / 2 ^ s * 2 ^ s
  | 0, _, e => by obtain rfl : s = 0 := by omega
                  simp [row]
  | m + 1, l, e => by
    rcases e.eq_or_lt with rfl | e
    · exact ⟨le_rfl, if_pos b⟩
    · have := row_eq a b m (by omega) (by omega)
      exact ⟨(h.cls.2.2 (m + 1) (by omega)).1.trans this.1, by rw [row, if_neg (by omega), this.2]⟩
omit hW ha in
theorem cls_ex {p} (b : p < P.ns) : ∃ s < 13, P.cls.getD s 0 ≤ p ∧ p < up P s := by
  have e : ∃ s, P.cls.getD s 0 ≤ p := ⟨12, by rw [h.cls.2.1]; omega⟩
  refine ⟨Nat.find e, Nat.lt_succ_of_le (Nat.find_min' e (by rw [h.cls.2.1]; omega)), Nat.find_spec e, ?_⟩
  unfold up; split_ifs with z
  exacts [b, not_le.mp (Nat.find_min e (by omega))]
theorem join (h1 : (L.sys P).Rows L.nJ W 3) (h2 : (L.slot P).Rows (L.x pub) L.nJ W)
    (h3 : ∀ j < 2 ^ L.g, A.Holds L.n ((L.slot P).val ((L.slot P).env (L.x pub) L.nJ W j) 3)) : P.Rows (tv A TB) (pub al) (L.cl W al) := by
  refine ⟨fun c d e => ?_, fun r m => ?_, fun c m => ?_⟩
  · have lt : ctq P.inb c < P.ct.size := (Array.getElem?_eq_some_iff.mp e).1
    have ct := h.ct
    rw [h.inb] at lt e; unfold ctq at lt e
    obtain ⟨k, ek⟩ : ∃ k, L.ne = k + 4 := ⟨L.ne - 4, by have := h.ne.1; omega⟩
    have E : c / 2 / 512 * 2 ^ L.g + al < 2 ^ k * 2 ^ 4 := by
      have : (c / 2 / 512 + 1) * 2 ^ L.g ≤ L.C * 2 ^ L.g := Nat.mul_le_mul_right _ (by omega)
      have := h.ne.2; rw [ek, pow_add] at this; nlinarith
    generalize hE : c / 2 / 512 * 2 ^ L.g + al = y at E
    have a := brev_lt k (y % 2 ^ k); have b := brev_lt 4 (y / 2 ^ k)
    have en : eN L.ne (brev k (y % 2 ^ k) + 2 ^ k * brev 4 (y / 2 ^ k)) = y := by
      rw [eN, ek, Nat.add_sub_cancel, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt a, zero_add,
        brev_brev (Nat.div_lt_of_lt_mul E), brev_brev (Nat.mod_lt _ (by positivity)), Nat.div_add_mod']
    have := n4_join hW h1 (i := in9 (c / 2) % 4) (d := in9 (c / 2) / 4) (e := brev k (y % 2 ^ k) + 2 ^ k * brev 4 (y / 2 ^ k)) (p := c % 2) (by omega) (by unfold in9; omega)
      (by rw [ek, pow_add]; nlinarith) (by omega)
    simp only [en] at this
    rw [← hE, mul_comm _ (2 ^ L.g), Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt ha, add_zero, Nat.mod_add_div,
      show in9 (c / 2) / 4 / 2 = c / 2 % 64 by unfold in9; omega, Array.getD_eq_getD_getElem?, show (512 : ℕ) = 2 ^ 9 by norm_num, e] at this
    exact this
  · simp only [Prog.rows, List.mem_flatMap, List.mem_range, List.mem_map] at m
    obtain ⟨s, hs, i, hi, rfl⟩ := m
    obtain ⟨t, et⟩ := (h.cls.2.2 s hs).2
    have p0 : 0 < 2 ^ s := by positivity
    have u : P.cls.getD s 0 + i * 2 ^ s + 2 ^ s ≤ up P s := by
      have := (Nat.le_div_iff_mul_le p0).mp hi; have := (h.cls.2.2 s hs).1; rw [Nat.succ_mul] at *; unfold up at *; omega
    have un : ∀ s < 13, up P s ≤ P.ns := fun s => by
      induction s with
      | zero => exact fun _ => le_rfl
      | succ s ih => exact fun l => (h.cls.2.2 s (by omega)).1.trans (ih (by omega))
    have ns := (un s hs).trans h.cls.1
    generalize hq : P.cls.getD s 0 + i * 2 ^ s = q at *
    have q2 : q = (t + i) * 2 ^ s := by rw [← hq, et]; ring
    have rw1 : ∀ p, q ≤ p → p < q + 2 ^ s → row (P.cls.getD · 0) p 12 = q := fun p a b => by
      rw [(row_eq h (by omega) (b.trans_le u) 12 le_rfl (by omega)).2, q2, Nat.div_eq_of_lt_le (q2 ▸ a) (by rw [Nat.succ_mul]; omega)]
    have rv : ∀ w l, P.rowv w l = (l.map fun p => P.fv w P.sa p * P.fv w P.sb p + P.fv w P.sc p).sum := fun w l => by induction l <;> simp_all [Prog.rowv]
    rw [rv, ← List.sum_toFinset _ List.nodup_range', ← h2 _ (brev_lt _ al) _ (brev_lt L.n q), Slot.err, ← sum_brev, ← sum_filter]
    refine sum_congr (Finset.ext fun p => ?_) fun p m => ?_
    · simp only [List.mem_toFinset, List.mem_range'_1, mem_filter, mem_range, slot, decide_eq_true_eq, brev_brev (show q < 2 ^ L.n by omega), rw1 q le_rfl (by omega)]
      refine ⟨fun a => ?_, fun ⟨l, a⟩ => ?_⟩
      · have l : p < 2 ^ L.n := by omega
        rw [brev_brev l]; exact ⟨l, by have := un s hs; omega, rw1 p a.1 a.2⟩
      rw [brev_brev l] at a
      obtain ⟨s', l', b1, b2⟩ := cls_ex h a.1
      have e := a.2; rw [(row_eq h b1 b2 12 le_rfl (by omega)).2] at e
      have c1 := Nat.div_mul_le_self p (2 ^ s')
      obtain ⟨t', et'⟩ := (h.cls.2.2 s' l').2
      have c2 : P.cls.getD s' 0 ≤ q := by rw [← e, et', mul_comm]; exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; omega))
      obtain rfl : s' = s := by
        by_contra n
        rcases lt_or_gt_of_ne n with n | n
        · have := (row_eq h b1 b2 (s - 1) (by omega) (by omega)).1; rw [up, if_neg (by omega)] at u; omega
        · have := (row_eq h (p := q) (s := s) (by omega) (by omega) (s' - 1) (by omega) (by omega)).1; rw [up, if_neg (by omega)] at b2; omega
      exact ⟨by omega, e ▸ Nat.lt_div_mul_add p0⟩
    · have l := mem_range.mp (mem_filter.mp m).1
      exact (congrArg₂ _ (congrArg₂ _ (val_eq pub h hW ha 0 l) (val_eq pub h hW ha 1 l)) (val_eq pub h hW ha 2 l)).symm
  · obtain ⟨k, hk, e1, e2, l2, f⟩ := h.clm c m
    have r : ∀ s < 2 ^ L.n, rd1 L.n ((L.slot P).val ((L.slot P).env (L.x pub) L.nJ W (brev L.g al)) 3) (some (brev L.n s)) = P.fv (wd (L.cl W al) (pub al)) P.sx s :=
      fun s l => (if_pos (brev_lt _ _)).trans (val_eq pub h hW ha 3 l)
    rw [← r _ l2, ← e2, h3 _ (brev_lt _ _) k hk, e1]
    refine sum_congr rfl fun y hy => congrArg _ (tens_congr A 8 (fun i hi y hy => ?_) y (mem_range.mp hy))
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, Clms.vec]
    rcases f i hi with ⟨a, b⟩ | ⟨l, m, a, b, g⟩ <;> rw [a, b]
    · by_cases z : y = 0
      · subst z; simp [brev_zero, eqT]
      · obtain ⟨j, ej⟩ : ∃ j, brev (A.gb i) y = j + 1 := Nat.exists_eq_succ_of_ne_zero fun e => z (by rw [← brev_brev hy, e, brev_zero])
        simp [ej, eqT, z]
    · simp only [Option.elim, Option.map_some, Option.getD_some, List.getElem?_map]
      rcases g y hy with ⟨a, b⟩ | ⟨s, l, b, a | ⟨a, z⟩⟩ <;> rw [a, b]
      exacts [rfl, r s l, by rw [r s l, Prog.fv, z]; rfl]
end KL
#print axioms KL.join
end TowerProofs
