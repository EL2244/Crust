import LinkTest.BlockTest
import LinkTest.BlockSemantics
/-! Block matrices that pass the test mean Blk and Adds. -/
namespace PrimeDesign.CircuitLink.BlockMatrix
variable {y : Tab} {b : Nat} {M : Mats}
def pf (z : Nat → Bool) (n : Nat) (l : List Nat) : Bool := l.foldr (fun c s => (n.testBit c && z c) ^^ s) false
theorem pf_xor (z n m) : ∀ l, pf z (n ^^^ m) l = (pf z n l ^^ pf z m l)
  | [] => rfl
  | c :: l => by
    have := pf_xor z n m l
    simp only [pf, List.foldr_cons, Nat.testBit_xor] at this ⊢
    rw [this]; cases n.testBit c <;> cases m.testBit c <;> cases z c <;> simp
theorem pf_pow (z k) : ∀ n s, pf z (2 ^ k) (List.range' s n) = (decide (s ≤ k ∧ k < s + n) && z k)
  | 0, s => by simp [pf]; omega
  | n + 1, s => by
    have := pf_pow z k n (s + 1)
    simp only [pf, List.range'_succ, List.foldr_cons, Nat.testBit_two_pow] at this ⊢
    rw [this]
    by_cases e : k = s
    · subst e; rw [decide_eq_true rfl, decide_eq_false (by omega), decide_eq_true (by omega)]; simp
    · rw [decide_eq_false e, Bool.false_and, Bool.false_xor]; congr 2; exact propext ⟨fun _ => by omega, fun _ => by omega⟩
theorem par_xor (n m) : par y b (n ^^^ m) = (par y b n ^^ par y b m) := pf_xor ..
theorem par_zero : par y b 0 = false := by rw [← Nat.xor_self 0, par_xor, Bool.xor_self]
theorem par_cl {j i} (hj : j < 256) (hi : i < 64) : par y b (cl j i) = (y (b + j)).getLsbD i := by
  have := pf_pow (fun c => (y (b + c % 256)).getLsbD (c / 256)) (256 * i + j) (2 ^ 14) 0
  rw [← List.range_eq_range', decide_eq_true (by omega), Bool.true_and, show (256 * i + j) % 256 = j by omega, show (256 * i + j) / 256 = i by omega] at this
  exact this
attribute [local irreducible] par cl
theorem g_mk {f i} (h : i < 32) : (mk f).g i = f i := by simp [mk, SW.g, h]
def wv (y : Tab) (b : Nat) (a : SW) : U := (BitVec.ofBoolListLE ((List.range 32).map fun i => par y b (a.g i))).setWidth 32
theorem wv_bit (a : SW) {i} (h : i < 32) : (wv y b a).getLsbD i = par y b (a.g i) := by rw [wv, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]; simp [h]
attribute [local irreducible] wv mk
theorem wv_nil : wv y b #[] = 0 := BitVec.eq_of_getLsbD_eq fun i h => by rw [wv_bit _ h]; simp [SW.g, par_zero]
theorem wv_xr (a c : SW) : wv y b (xr a c) = wv y b a ^^^ wv y b c := BitVec.eq_of_getLsbD_eq fun i h => by
  rw [BitVec.getLsbD_xor, wv_bit _ h, wv_bit _ h, wv_bit _ h, xr, g_mk h, par_xor]
theorem wv_ror (a : SW) (n) : wv y b (ror a n) = (wv y b a).rotateRight n := BitVec.eq_of_getLsbD_eq fun i h => by
  rw [BitVec.getLsbD_rotateRight, wv_bit _ h, ror, g_mk h, ← wv_bit _ (Nat.mod_lt _ (by decide))]
  by_cases e : i < 32 - n % 32
  · rw [ite_eq_left e]; congr 1; omega
  · rw [ite_eq_right e, decide_eq_true h, Bool.true_and]; congr 1; omega
theorem wv_shl (a : SW) : wv y b (shl a) = wv y b a <<< 1 := BitVec.eq_of_getLsbD_eq fun i h => by
  rw [BitVec.getLsbD_shiftLeft, wv_bit _ h, shl, g_mk h, wv_bit _ (by omega)]
  cases i <;> simp [par_zero, h]
theorem wv_w32 {q} (hq : q < 512) : wv y b (w32 q) = (y (b + q / 2)).extractLsb' (32 * (q % 2)) 32 := BitVec.eq_of_getLsbD_eq fun i h => by
  rw [wv_bit _ h, w32, g_mk h, par_cl (by omega) (by omega), BitVec.getLsbD_extractLsb', decide_eq_true h, Bool.true_and]
theorem wv_get (v : List SW) (i) : (v.map (wv y b)).getD i 0 = wv y b (v.getD i #[]) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases v[i]?; exact wv_nil.symm; rfl
theorem low (x n : Nat) : x % 2 ^ (n + 1) = x % 2 ^ n + 2 ^ n * (x.testBit n).toNat := by rw [Nat.mod_pow_succ, Nat.toNat_testBit]
/-- Carries ripple. -/
theorem ripple {x u o : Nat} {c : Nat → Bool} : ∀ n, (∀ i < n, o.testBit i = ((x.testBit i ^^ u.testBit i) ^^ c i) ∧
    ((x.testBit i ^^ c i) && (u.testBit i ^^ c i)) = (c i ^^ c (i + 1))) → o % 2 ^ n + 2 ^ n * (c n).toNat = x % 2 ^ n + u % 2 ^ n + (c 0).toNat
  | 0, _ => by simp [Nat.mod_one]
  | n + 1, h => by
    have ih := ripple n fun i hi => h i (by omega)
    obtain ⟨h1, h2⟩ := h n (by omega)
    rw [low, low, low, h1, Nat.pow_succ]; revert ih h2
    cases x.testBit n <;> cases u.testBit n <;> cases c n <;> cases c (n + 1) <;> simp <;> omega
theorem csa {x u m j : Nat} : ∀ n, (∀ i < n, ((x.testBit i ^^ m.testBit i) && (u.testBit i ^^ m.testBit i)) = (j.testBit i ^^ m.testBit i)) →
    x % 2 ^ n + u % 2 ^ n + m % 2 ^ n = (x ^^^ u ^^^ m) % 2 ^ n + 2 * (j % 2 ^ n)
  | 0, _ => by simp [Nat.mod_one]
  | n + 1, h => by
    have ih := csa n fun i hi => h i (by omega)
    have h2 := h n (by omega)
    rw [low, low, low, low, low, Nat.testBit_xor, Nat.testBit_xor]; revert ih h2
    cases x.testBit n <;> cases u.testBit n <;> cases m.testBit n <;> cases j.testBit n <;> simp <;> omega
theorem add32 {s u o : U} (c : Nat → Bool) (c0 : c 0 = false) (h : ∀ i < 32, o.getLsbD i = ((s.getLsbD i ^^ u.getLsbD i) ^^ c i) ∧
    ((s.getLsbD i ^^ c i) && (u.getLsbD i ^^ c i)) = (c i ^^ c (i + 1))) : o = s + u := BitVec.eq_of_toNat_eq (by
  have := ripple (x := s.toNat) (u := u.toNat) (o := o.toNat) 32 h
  have := s.isLt; have := u.isLt; have := o.isLt
  rw [c0, Bool.toNat_false] at *; rw [BitVec.toNat_add]; omega)
variable (H : M.Holds y b)
include H
theorem row_ok {r p q s} (h : row M r p q s = true) : (par y b p && par y b q) = par y b s := H _ (Array.mem_of_getElem? (of_decide_eq_true h))
theorem put_ok {ρ p q s n} (h : put M ρ p q s n = true) (i) (hi : i < n) : (par y b (p i) && par y b (q i)) = par y b (s i) := row_ok H (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem addN_ok {q s u o} (h : addN M q s u o = true) : wv y b o = wv y b s + wv y b u := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have h2 := row_ok H h2
  have k : ∀ i < 32, par y b ((xr (xr s u) o).g i) = (((wv y b s).getLsbD i ^^ (wv y b u).getLsbD i) ^^ (wv y b o).getLsbD i) := fun i hi => by
    rw [← wv_bit _ hi, wv_xr, wv_xr, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  refine add32 (fun i => if i < 32 then par y b ((xr (xr s u) o).g i) else par y b ((xr (xr s u) o).g 31) ^^
    (((wv y b s).getLsbD 31 ^^ par y b ((xr (xr s u) o).g 31)) && ((wv y b u).getLsbD 31 ^^ par y b ((xr (xr s u) o).g 31)))) (by rw [par_zero] at h2; exact h2.symm) fun i hi => ?_
  simp only [hi, ite_true]
  refine ⟨by rw [k i hi]; cases (wv y b s).getLsbD i <;> cases (wv y b u).getLsbD i <;> simp, ?_⟩
  split
  · rw [← par_xor, ← put_ok H h1 i (by omega), k i hi, ← wv_bit _ hi, ← wv_bit _ hi, wv_xr, wv_xr, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
    cases (wv y b s).getLsbD i <;> cases (wv y b u).getLsbD i <;> cases (wv y b o).getLsbD i <;> rfl
  · rw [show i = 31 by omega]; simp
theorem addW_ok {n j s u} (h : (addW M n j s u).2 = true) : wv y b (addW M n j s u).1 = wv y b s + wv y b u := by
  simp only [addW] at h ⊢
  generalize w32 _ = o at h ⊢
  refine add32 (fun i => if i = 0 then false else par y b (o.g (i - 1))) rfl fun i hi => ?_
  have e : par y b ((shl o).g i) = if i = 0 then false else par y b (o.g (i - 1)) := by rw [shl, g_mk hi]; split; exact par_zero; rfl
  have := put_ok H h i hi
  simp only [xr, g_mk hi, par_xor, wv_bit _ hi, e, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at this ⊢
  exact ⟨Bool.xor_right_comm .., this.trans (Bool.xor_comm ..)⟩
omit H in
theorem nxt_ok {m v : List SW} {g : Mix} {A C} (h1 : wv y b A = wv y b (v.getD g.a #[]) + wv y b (v.getD g.b #[]) + wv y b (m.getD g.m #[]))
    (h2 : wv y b C = wv y b (v.getD g.c #[]) + wv y b (ror (xr (v.getD g.d #[]) A) g.r)) :
    (nxt v g A (ror (xr (v.getD g.d #[]) A) g.r) C).map (wv y b) = Mix.run (m.map (wv y b)) (v.map (wv y b)) g := by
  simp only [nxt, Mix.run, List.map_set, wv_get, wv_ror, wv_xr, h1, h2]
theorem stepN_ok {m v g n} (h : (stepN M m v g n).2 = true) : (stepN M m v g n).1.map (wv y b) = Mix.run (m.map (wv y b)) (v.map (wv y b)) g := by
  simp only [stepN, Bool.and_eq_true] at h
  refine nxt_ok ?_ (addN_ok H h.2)
  rw [addN_ok H h.1.2, wv_shl, wv_xr, wv_xr]
  have := csa (x := (wv y b (v.getD g.a #[])).toNat) (u := (wv y b (v.getD g.b #[])).toNat) (m := (wv y b (m.getD g.m #[])).toNat) (j := (wv y b (w32 (zq (3 * n)))).toNat) 32
    fun i hi => by have := put_ok H h.1.1 i hi; simp only [xr, g_mk hi, par_xor, ← wv_bit _ hi] at this; exact this
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_xor, Nat.shiftLeft_eq]; omega
theorem stepW_ok {m v g n} (h : (stepW M m v g n).2 = true) : (stepW M m v g n).1.map (wv y b) = Mix.run (m.map (wv y b)) (v.map (wv y b)) g := by
  simp only [stepW, Bool.and_eq_true] at h
  exact nxt_ok (by rw [addW_ok H h.1.2, addW_ok H h.1.1]) (addW_ok H h.2)
omit H
theorem go_ok {st m} (hs : ∀ v g n, (st v g n).2 = true → (st v g n).1.map (wv y b) = Mix.run m (v.map (wv y b)) g) :
    ∀ {l n v u}, go st l n v = some u → u.map (wv y b) = l.foldl (Mix.run m) (v.map (wv y b))
  | [], _, _, _, h => by cases h; rfl
  | g :: l, n, v, _, h => by
    simp only [go] at h; split at h
    · rw [go_ok hs h, hs v g n ‹_›]; rfl
    · cases h
theorem bit_eq {n} {f : Nat → BitVec n} {a c i j} (h1 : a = c) (h2 : i = j) : (f a).getLsbD i = (f c).getLsbD j := by rw [h1, h2]
theorem w4_bit (p q r s : K) (i) : (w4 p q r s).getLsbD i = if i < 64 then p.getLsbD i else if i - 64 < 64 then q.getLsbD (i - 64) else if i - 64 - 64 < 64 then r.getLsbD (i - 64 - 64)
    else s.getLsbD (i - 64 - 64 - 64) := by
  show (s ++ r ++ q ++ p).getLsbD i = _; simp only [BitVec.getLsbD_append]
theorem at_bit (j : Nat) {i} (h : i < 256) : (wAt y j).getLsbD i = (y (j + i / 64)).getLsbD (i % 64) := by
  rw [wAt, w4_bit]; (repeat' split) <;> exact bit_eq (by omega) (by omega)
theorem half_at {j i} (hj : j < 250) (hi : i < 8) : wv y b (w32 (2 * j + i)) = (wAt y (b + j)).extractLsb' (32 * i) 32 := (wv_w32 (by omega)).trans <|
  BitVec.eq_of_getLsbD_eq fun k h => by rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', at_bit _ (by omega)]; exact congrArg _ (bit_eq (by omega) (by omega))
theorem ws8 {j} (hj : j < 250) : (ws j 8).map (wv y b) = halves (wAt y (b + j)) := by
  rw [ws, List.map_map]; exact List.map_congr_left fun i m => half_at hj (List.mem_range.mp m)
theorem ext8 {u v : W} (h : ∀ i < 8, u.extractLsb' (32 * i) 32 = v.extractLsb' (32 * i) 32) : u = v := BitVec.eq_of_getLsbD_eq fun i hi => by
  have := congrArg (·.getLsbD (i % 32)) (h (i / 32) (by omega))
  simpa only [BitVec.getLsbD_extractLsb', Nat.div_add_mod, Nat.mod_lt i (show 0 < 32 by decide), decide_true, Bool.true_and] using this
theorem cat8 (o : Nat → U) {i} (h : i < 8) : (o 7 ++ o 6 ++ o 5 ++ o 4 ++ o 3 ++ o 2 ++ o 1 ++ o 0).extractLsb' (32 * i) 32 = o i := BitVec.eq_of_getLsbD_eq fun k hk => by
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
  (repeat' split) <;> exact bit_eq (by omega) (by omega)
theorem start_ok {P : Arx} (g : (y (b + 167)).getLsbD 56 = true) : (start P).map (wv y b) = halves (wAt y (b + 176)) ++ P.iv ++ halves (y (b + 166)) ++ halves (y (b + 167) &&& 0xff000000ff) := by
  simp only [start, List.map_append, ws8 (show 176 < 250 by decide), List.map_map]
  congr 1; congr 1; congr 1
  · refine (List.map_congr_left fun c _ => BitVec.eq_of_getLsbD_eq fun i h => ?_).trans (List.map_id _)
    rw [Function.comp, wv_bit _ h, g_mk h, id]; split
    · rw [par_cl (by decide) (by decide), g]; exact Eq.symm ‹_›
    · rw [par_zero]; exact (Bool.eq_false_iff.mpr ‹_›).symm
  · rw [ws, List.map_map]; exact List.map_congr_left fun i m => by
      have := List.mem_range.mp m
      rw [Function.comp, wv_w32 (by omega)]; congr <;> omega
  · rw [ws, List.map_map]; exact List.map_congr_left fun i m => BitVec.eq_of_getLsbD_eq fun k h => by
      have := List.mem_range.mp m
      have e : (0xff000000ff : K).getLsbD (32 * i + k) = decide (k < 8) := by clear m; revert k; revert i; decide
      rw [Function.comp, Function.comp, wv_bit _ h, g_mk h, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, e, decide_eq_true h, Bool.true_and]
      split <;> rename_i c
      · rw [w32, g_mk h, par_cl (by omega) (by omega), decide_eq_true c, Bool.and_true]; congr <;> omega
      · rw [par_zero, decide_eq_false c, Bool.and_false]
include H
theorem sel_ok {add j} (hj : j < 2) (h : sel M add j = true) (g0 : (y (b + 167)).getLsbD (59 + 2 * j) = true) (g1 : (y (b + 167)).getLsbD (59 + 2 * j + 1) = true) :
    wAt y (b + (168 + 4 * j)) = wAt y (b + 180) := ext8 fun i hi => by
  rw [← half_at (by omega) hi, ← half_at (by omega) hi]
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  have := put_ok H (List.all_eq_true.mp h i (List.mem_range.mpr hi)) k hk
  have g : (y (b + 167)).getLsbD (59 + 2 * j + i / 4) = true := by rcases show i / 4 = 0 ∨ i / 4 = 1 by omega with e | e <;> rw [e]; exact g0; exact g1
  rw [par_cl (by decide) (by omega), g, par_zero, Bool.true_and, ← wv_bit _ hk, wv_xr, BitVec.getLsbD_xor] at this
  exact (by simpa using this : _ = _).symm
theorem adds_ok (h : adds M = true) : Adds y b := by
  simp only [adds, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h2 := row_ok H h2
  rw [par_zero, par_xor, par_cl (by decide) (by decide), par_cl (by decide) (by decide)] at h2
  have lt : (y (b + 191)).toNat < 2 ^ 2 := Nat.lt_pow_two_of_testBit _ fun i hi => by
    by_cases e : i < 64
    · have := put_ok H h3 (i - 2) (by omega)
      rw [par_zero, par_cl (by decide) (by omega), Nat.sub_add_cancel hi] at this; exact this.symm
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  refine ⟨lt, ?_, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  · have := ripple (x := (y (b + 188)).toNat) (u := (y (b + 189)).toNat) (o := (y (b + 188) ^^^ y (b + 189) ^^^ y (b + 190)).toNat)
      (c := fun i => if i < 64 then (y (b + 190)).getLsbD i else (y (b + 191)).getLsbD 0) 64 fun i hi => by
        have := put_ok H h1 i hi
        simp only [par_xor, par_cl (show 188 < 256 by decide) hi, par_cl (show 189 < 256 by decide) hi, par_cl (show 190 < 256 by decide) hi] at this
        simp only [hi, ite_true, BitVec.toNat_xor, Nat.testBit_xor]
        refine ⟨rfl, this.trans ?_⟩
        split
        · rw [par_cl (by decide) (by omega), ite_eq_left (by omega)]
        · rw [par_cl (by decide) (by decide), ite_eq_right (by omega)]
    have e : (y (b + 190)).getLsbD 0 = (y (b + 191)).getLsbD 1 := by simpa using h2
    rw [ite_eq_right (by decide), ite_eq_left (by decide), e, BitVec.getLsbD, BitVec.getLsbD, Nat.toNat_testBit, Nat.toNat_testBit,
      Nat.mod_eq_of_lt (BitVec.isLt _), Nat.mod_eq_of_lt (BitVec.isLt _), Nat.mod_eq_of_lt (BitVec.isLt _), Nat.pow_zero, Nat.div_one, Nat.pow_one,
      Nat.mod_eq_of_lt (a := _ / 2) (by omega)] at this
    exact this
  · have := put_ok H h4 i hi
    rw [par_cl (by decide) hi, par_cl (by decide) hi, par_cl (by decide) hi] at this
    rw [BitVec.getLsbD_and, this]
theorem outs_ok {add v} (h : outs M add v = true) {u : List U} (k : v.map (wv y b) = u) (i) (hi : i < 8) : (wAt y (b + 184)).extractLsb' (32 * i) 32 = u.getD i 0 ^^^ u.getD (i + 8) 0 := by
  rw [← k, wv_get, wv_get, ← wv_xr, ← half_at (by decide) hi]
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  have := put_ok H (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j hj
  rw [par_zero, ← wv_bit _ hj, wv_xr, BitVec.getLsbD_xor] at this
  revert this; cases (wv y b (w32 (2 * 184 + i))).getLsbD j <;> cases (wv y b (xr (v.getD i #[]) (v.getD (i + 8) #[]))).getLsbD j <;> decide
theorem step_ok (add : Bool) (m v g n) : ((if add then stepN M m else stepW M m) v g n).2 = true →
    ((if add then stepN M m else stepW M m) v g n).1.map (wv y b) = Mix.run (m.map (wv y b)) (v.map (wv y b)) g := by
  cases add
  · rw [ite_eq_right Bool.false_ne_true]; exact stepW_ok H
  · rw [ite_eq_left rfl]; exact stepN_ok H
omit H
theorem cmp_half (P : Arx) (k p q : W) (t lf : K) {i} (hi : i < 8) {u} (e : P.l.foldl (Mix.run (halves p ++ halves q)) (halves k ++ P.iv ++ halves t ++ halves lf) = u) :
    (P.cmp k p q t lf).extractLsb' (32 * i) 32 = u.getD i 0 ^^^ u.getD (i + 8) 0 := by
  simp only [Arx.cmp, e]; exact cat8 (fun i => u.getD i 0 ^^^ u.getD (i + 8) 0) hi
theorem block {P add cv} (h : test P add M = true) (H : M.Holds y b) : Blk ⟨P.cmp, cv⟩ y b ∧ (add → Adds y b) := by
  simp only [test, Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨v, h1, h2, _⟩, h3⟩, h4⟩, h5⟩ := h
  have s0 := sel_ok H (by decide) h3
  have s1 := sel_ok H (by decide) h4
  simp only [Nat.reduceMul, Nat.reduceAdd] at s0 s1
  simp only [Blk]
  refine ⟨⟨fun g => ext8 fun i hi => ?_, fun g => s0 g.2.1 g.2.2, fun g => s1 g.2.1 g.2.2⟩, fun e => adds_ok H (by rwa [e] at h5)⟩
  have k := go_ok (step_ok H add _) h1
  rw [start_ok g, List.map_append, ws8 (by decide), ws8 (by decide)] at k
  rw [cmp_half _ _ _ _ _ _ hi k.symm, outs_ok H h2 rfl i hi]
theorem upper_ok {P} (h : test P true M = true) (H : M.Holds y b) (g : (y (b + 167)).getLsbD 56 = true) (g' : (y (b + 167)).getLsbD 63 = true) :
    wAt y (b + 180) = P.hi (wAt y (b + 176)) (wAt y (b + 168)) (wAt y (b + 172)) (y (b + 166)) (y (b + 167) &&& 0xff000000ff) := ext8 fun i hi => by
  simp only [test, Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨v, h1, _, h2⟩, _⟩, _⟩, _⟩ := h
  have k := go_ok (step_ok H true _) h1
  rw [start_ok g, List.map_append, ws8 (by decide), ws8 (by decide)] at k
  simp only [Arx.hi, ← k]
  rw [cat8 (fun i => (v.map (wv y b)).getD (i + 8) 0 ^^^ (wAt y (b + 176)).extractLsb' (32 * i) 32) hi, wv_get, ← half_at (by decide) hi, ← half_at (by decide) hi]
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  have := put_ok H (List.all_eq_true.mp h2 i (List.mem_range.mpr hi)) j hj
  rw [par_cl (by decide) (by decide), g', par_zero, Bool.true_and, ← wv_bit _ hj, wv_xr, wv_xr, BitVec.getLsbD_xor, BitVec.getLsbD_xor] at this
  rw [BitVec.getLsbD_xor]; revert this
  cases (wv y b (w32 (2 * 180 + i))).getLsbD j <;> cases (wv y b (w32 (2 * 176 + i))).getLsbD j <;> cases (wv y b (v.getD (i + 8) #[])).getLsbD j <;> decide
theorem blocks : Blocks test := fun _ _ _ _ _ h H => ⟨H.1, H.2.1, fun q a b => block h (H.2.2 q a b)⟩
end PrimeDesign.CircuitLink.BlockMatrix
#print axioms PrimeDesign.CircuitLink.BlockMatrix.blocks
