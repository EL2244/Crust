import LeafSpec.LoopGadgets
import CellSpec.CellRelation
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Cell
open TowerField RowChecker Leaf
/-! ## The signature row as a gadget (part of the statement)
Columns: 0 the constant, 1-4 ak, 5-8 msg, 256 (k+1) + j word j of the k-th hash (j < 188) or k-th adder (188 <= j), 2^24 + n the n-th fresh word. -/
structure Gd where
  (nh na nw : Nat)
  rows : List RowChecker.Row
def Gd.Sat (Γ : Gd) (BS : (Nat → K) → Prop) (ak msg : Dg) (w : Nat → K) : Prop := w 0 = 1#64 ∧ ak = ⟨w 1, w 2, w 3, w 4⟩ ∧ msg = ⟨w 5, w 6, w 7, w 8⟩ ∧
  (∀ k < Γ.nh, ∃ z, BS z ∧ ∀ j < 188, w (256 * (k + 1) + j) = z j) ∧ (∀ k < Γ.na, ∃ z, BS z ∧ ∀ j < 256, 188 ≤ j → w (256 * (k + 1) + j) = z j) ∧ ∀ r ∈ Γ.rows, r.Holds w
def renL (ρ : Nat → Nat) (l : Lc) : Lc := l.map fun e => (ρ e.1, e.2)
def ren (ρ : Nat → Nat) (r : RowChecker.Row) : RowChecker.Row := ⟨r.ps.map fun p => (renL ρ p.1, renL ρ p.2), renL ρ r.c⟩
theorem ren_holds (ρ w r) : (ren ρ r).Holds w ↔ r.Holds (fun c => w (ρ c)) := by
  have a : ∀ l, lcv w (renL ρ l) = lcv (fun c => w (ρ c)) l := by intro l; induction l with
    | nil => rfl
    | cons e l ih => simp only [renL, List.map_cons, lcv] at *; rw [ih]
  have b : ∀ ps : List (Lc × Lc), dotv w (ps.map fun p => (renL ρ p.1, renL ρ p.2)) = dotv (fun c => w (ρ c)) ps := by intro l; induction l with
    | nil => rfl
    | cons e l ih => simp only [List.map_cons, dotv, a, ih]
  unfold RowChecker.Row.Holds ren; rw [a, b]
theorem and_fld (x : K) (k n : Nat) (m : K) (hm : m.toNat = (2 ^ n - 1) * 2 ^ k) : (x &&& m).toNat = x.toNat / 2 ^ k % 2 ^ n * 2 ^ k := by
  rw [BitVec.toNat_and, hm]; apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h : k ≤ i
  · simp [h, Bool.and_comm]
  · simp [h]
theorem sc_nat (x : K) (n) (hn : n < 64) (h : x.toNat < 2 ^ (64 - n)) : (kmul x (.twoPow 64 n)).toNat = x.toNat * 2 ^ n := by
  rw [kmul_pow x n hn h, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; apply Nat.mod_eq_of_lt
  calc _ < 2 ^ (64 - n) * 2 ^ n := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
theorem n64_of (x : K) (n) (h : x.toNat = n) : x = n64 n := by subst h; simp
theorem xadd (a b k : Nat) (h : a < 2 ^ k) : a ^^^ b * 2 ^ k = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.add_comm, Nat.testBit_xor, Nat.testBit_mul_two_pow, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ h]
  by_cases c : i < k
  · simp [c, Nat.not_le.2 c]
  · simp [c, Nat.not_lt.1 c, Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (Nat.not_lt.1 c)))]
theorem flags (o : Bool) (a b : K) (n l) (hn : n < 256) (ha : a.toNat = n * 2 ^ 8) (hb : b.toNat = l * 2 ^ 16) : bitK o ^^^ a ^^^ b = n64 (o.toNat + 2 ^ 8 * n + 2 ^ 16 * l) := by
  have e : (bitK o).toNat = o.toNat := by cases o <;> rfl
  have : o.toNat < 2 := by cases o <;> simp
  apply n64_of; rw [BitVec.toNat_xor, BitVec.toNat_xor, ha, hb, e, xadd _ _ 8 (by omega), xadd _ _ 16 (by omega)]; omega
theorem idx2 : ∀ i < 2048, ∀ j < 2, (n64 (i * 2 ^ 1) ^^^ n64 j).toNat = 2 * i + j := by decide +kernel
theorem idx4 : ∀ a b c d : Bool, (0 ^^^ kmul (bitK a) (.twoPow 64 16) ^^^ kmul (bitK b) (.twoPow 64 17) ^^^ kmul (bitK c) (.twoPow 64 18) ^^^ kmul (bitK d) (.twoPow 64 19) : K).toNat =
  (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat) * 2 ^ 16 := by decide +kernel
variable [X : Ctx] (P : Par)
def nc : M Nat := modifyGet fun s => (X.cols.getD s.i 0, { s with i := s.i + 1 })
def ncd : M (D Nat) := do let a ← nc; let b ← nc; let c ← nc; let d ← nc; pure ⟨a, b, c, d⟩
def vrd (x : D Nat) : D Kv := ⟨vr x.a, vr x.b, vr x.c, vr x.d⟩
def gadG (Γ : Gd) (ak msg : D Nat) : G (Nat → Nat) fun ρ w => Γ.Sat X.BS ((vrd ak).e w) ((vrd msg).e w) (fun c => w (ρ c)) := do
  let (i, nh, na) ← modifyGet fun s => ((s.i, s.nh, s.na), { s with i := s.i + Γ.nw, nh := s.nh + Γ.nh, na := s.na + Γ.na })
  let ρ := fun c => if c < 256 then (X.o :: ak.l ++ msg.l).getD c 0 else if c < 2 ^ 24 then 256 * ((if c % 256 < 188 then nh else na) + c / 256 - 1) + c % 256 else X.cols.getD (i + c - 2 ^ 24) 0
  let rs := Γ.rows.map fun r => let r := normR (ren ρ r); (r, X.find r)
  if h : (X.zb ≤ nh ∧ nh + Γ.nh ≤ X.cap ∧ X.zb ≤ na ∧ na + Γ.na ≤ X.cap ∧ X.cap < 65535) ∧ rs.all fun p => X.R[p.2]? = some p.1 then
    modify fun s => { s with used := rs.foldl (fun u p => u.setIfInBounds p.2 true) s.used }
    pure ⟨ρ, fun w hw => ⟨hw.1, by simp [ρ, vrd, D.e, D.l, e_vr], by simp [ρ, vrd, D.e, D.l, e_vr],
      fun k hk => ⟨_, hw.2.2.2 (nh + k) (by omega) (by omega), fun j hj => by
        simp only [ρ, blk]; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]; congr 1; omega⟩,
      fun k hk => ⟨_, hw.2.2.2 (na + k) (by omega) (by omega), fun j hj hj' => by
        simp only [ρ, blk]; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]; congr 1; omega⟩,
      fun r hr => by
        have := List.all_eq_true.1 h.2 _ (List.mem_map_of_mem (f := fun r => let r := normR (ren ρ r); (r, X.find r)) hr)
        exact (ren_holds ..).1 ((holds_norm w _).1 (hw.2.2.1 _ (Array.mem_of_getElem? (of_decide_eq_true this))))⟩⟩
  else throw s!"gadget rows missing: {(rs.filter fun p => X.R[p.2]? ≠ some p.1).length}"
def cvG (k : D Kv) (m : List Kv) : (n : Nat) → G (D Kv) fun r w => r.e w = cv (k.e w) (ev w m) n
  | 0 => pure ⟨k, fun _ _ => rfl⟩
  | i+1 => do
    let ⟨s, hs⟩ ← cvG k m i
    let ⟨r, h⟩ ← cmpG (ck 0) 64 (16 + if i = 0 then 1 else 0) s (m.drop (8 * i)); pure ⟨r, by sp; rw [cv, h, hs, ev_drop, e_ck]⟩
def KHG (k : D Kv) (len : Nat) (m : List Kv) : G (D Kv) fun r w => r.e w = KH (k.e w) len (ev w m) := do
  let ⟨s, hs⟩ ← cvG k m (lastB len)
  let ⟨r, h⟩ ← cmpG (ck 0) (len - 64 * lastB len) (lastF len) s (m.drop (8 * lastB len)); pure ⟨r, by sp; rw [KH, h, hs, ev_drop, e_ck]⟩
def HG (dom : String) (m : List Kv) : G (D Kv) fun r w => r.e w = H P dom (ev w m) := do let ⟨r, h⟩ ← KHG (cd (kd P dom)) (8 * m.length) m; pure ⟨r, by sp; rw [h, H, e_cd, ev_len]⟩
abbrev nn (x : Kv) (w : Wv) : Nat := (x.e w).toNat
def ltN (x y : Kv) : G Bit fun r w => r.b w = decide (nn x w < nn y w) := do let ⟨r, h⟩ ← lt x y; pure ⟨r, by sp; simpa only [BitVec.lt_def] using h⟩
def isLt (x y : Kv) : C fun w => nn x w < nn y w := do let ⟨r, h⟩ ← ltN x y; let ⟨e⟩ ← isB r true; pure ⟨by sp; simpa [h] using e⟩
def isGe (x y : Kv) : C fun w => nn y w ≤ nn x w := do let ⟨r, h⟩ ← ltN x y; let ⟨e⟩ ← isB r false; pure ⟨by sp; simpa [h] using e⟩
def geIf (g : Bit) (x y : Kv) : C fun w => g.b w → nn y w ≤ nn x w := do let ⟨r, h⟩ ← ltN x y; let ⟨e⟩ ← nand g r; pure ⟨by sp; intro a; simpa [h] using e a⟩
def fldG (x : Kv) (k n : Nat) : G Kv fun r w => nn r w = nn x w / 2 ^ k % 2 ^ n * 2 ^ k :=
  if hm : (n64 ((2 ^ n - 1) * 2 ^ k)).toNat = (2 ^ n - 1) * 2 ^ k then do let ⟨r, h⟩ ← andc x (n64 ((2 ^ n - 1) * 2 ^ k)); pure ⟨r, by sp; rw [nn, h]; exact and_fld _ _ _ _ hm⟩ else throw "mask"
def zeroOr (g : Kv) (x y : D Kv) : C fun w => g.e w = 0 ∨ x.e w = y.e w := do
  let ⟨a⟩ ← enf g (x.a ^^^ y.a) (ck 0); let ⟨b⟩ ← enf g (x.b ^^^ y.b) (ck 0); let ⟨c⟩ ← enf g (x.c ^^^ y.c) (ck 0); let ⟨d⟩ ← enf g (x.d ^^^ y.d) (ck 0)
  pure ⟨by
    sp; simp only [e_ck, e_xor, BitVec.ofNat_eq_ofNat, kmul_eq_zero, xz] at *; by_cases z : g.e w = 0#64
    · exact .inl z
    · exact .inr (D.ext (a.resolve_left z) (b.resolve_left z) (c.resolve_left z) (d.resolve_left z))⟩
def pnS (l : Nat) : String := ["pn0", "pn1", "pn2", "pn3"].getD l ""
omit X in theorem H64 (dom) (a b : Dg) : h 0 (kd P dom) (a.l ++ b.l) = H P dom (a.l ++ b.l) := by rw [H, show (a.l ++ b.l).length = 8 from rfl]; rfl
/-- one binary level under a constant key: bit, sibling, node -/
def binG (dom : String) (cur : D Kv) : G (Bit × (Wv → Dg) × D Kv) fun r w => r.2.2.e w = H P dom (if r.1.b w then (r.2.1 w).l ++ (cur.e w).l else (cur.e w).l ++ (r.2.1 w).l) := do
  let b ← bit; let p ← nd; let q ← nd; let ⟨r, h⟩ ← selG (ck 0) (ck 12 ^^^ b.v.sc 60) (cd (kd P dom)) p q cur
  pure ⟨(b, fun w => if b.b w then p.e w else q.e w, r), by
    sp; simp only [e_xor, e_sc, e_ck, e_cd, b.h w hw] at h; revert h; cases b.b w <;> intro h
    · have := h 12 (by simp) (by decide +kernel); rw [this.1, this.2.2.1 rfl, H64]; rfl
    · have := h 48 (by simp) (by decide +kernel); rw [this.1, this.2.2.2.1 rfl, H64]; rfl⟩
def keyG (l : Nat) (cur : D Kv) := binG P (pnS l) cur
end Cell
