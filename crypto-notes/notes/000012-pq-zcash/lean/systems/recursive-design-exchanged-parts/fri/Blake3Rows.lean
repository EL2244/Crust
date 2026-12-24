import HistoryTable
/-! Rows satisfied => BLAKE3's compression on embedded words. -/
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace LedgerRules.TenWordLedger
open LedgerRules.ChainCircuits LedgerRules.Safe List ByteBridge
abbrev V := UInt32
def Lm (x : ℕ → Z) (a : V) : Prop := x 0 = (a.toNat % 65536 : ℕ) ∧ x 1 = (a.toNat / 65536 : ℕ)
def Bt (f : ℕ → Z) (a : V) : Prop := ∀ i < 32, f i = ind (a.toNat.testBit i)
def u32 (f : ℕ → Z) : V := .ofNat (pkN f 32)
def lb (f : ℕ → Z) (l : ℕ) : Z := pk (fun i => f (16 * l + i)) 16
def at' (c : Rw') (o : ℕ) : ℕ → Z := fun i => c (o + i)
def xz (x y : Z) : Z := x + y - x * (2 * y)
def xr (x y : ℕ → Z) (r : ℕ) : ℕ → Z := fun i => xz (x i) (y ((i + 32 - r) % 32))
theorem ind_one {b : Prop} [Decidable b] : ind b = 1 ↔ b := by unfold ind; split <;> simp [*]
theorem xz_ind (a b : Bool) : xz (ind a) (ind b) = ind (a ^^ b) := by cases a <;> cases b <;> simp [xz, ind]; norm_num
theorem Bl.bt {f} (h : Bl f 32) : Bt f (u32 f) := fun i l => by
  rw [u32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (pkN_lt f 32), pkN_bit]; obtain e | e := h i l <;> simp [ind, e, l]
theorem pk_bits {f n} {x o : ℕ} (h : ∀ i < n, f i = ind (x.testBit (o + i))) : pk f n = (x / 2 ^ o % 2 ^ n : ℕ) := by
  rw [pk_cast fun i l => by rw [h i l, ind]; split; exact .inr rfl; exact .inl rfl]; congr 1
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [pkN_bit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]; by_cases l : i < n
  · simp [l, h i l, ind_one]
  · simp [l]
theorem Bt.lm {f a} (h : Bt f a) : Lm (lb f) a := by
  have := a.toNat_lt
  exact ⟨(pk_bits (o := 0) fun i l => h _ (by omega)).trans (by congr 1; omega), (pk_bits (o := 16) fun i l => h _ (by omega)).trans (by congr 1; omega)⟩
theorem Lm.inj {x a b} (h : Lm x a) (k : Lm x b) : a = b := by
  have := a.toNat_lt; have := b.toNat_lt
  have := cast_inj (by simp only [p]; omega) (by simp only [p]; omega) (h.1.symm.trans k.1); have := cast_inj (by simp only [p]; omega) (by simp only [p]; omega) (h.2.symm.trans k.2)
  exact UInt32.toNat_inj.1 (by omega)
theorem Lm.of {x y a} (h : Lm x a) (e : ∀ l < 2, y l = x l) : Lm y a := ⟨(e 0 (by omega)).trans h.1, (e 1 (by omega)).trans h.2⟩
theorem Bt.xor {f g a b} (h : Bt f a) (k : Bt g b) : Bt (fun i => xz (f i) (g i)) (a ^^^ b) := fun i l => by rw [UInt32.toNat_xor, Nat.testBit_xor, ← xz_ind, ← h i l, ← k i l]
theorem v_ext {a b : V} (h : ∀ i < 32, a.toNat.testBit i = b.toNat.testBit i) : a = b := UInt32.toNat_inj.1 (Nat.eq_of_testBit_eq fun i => by
  by_cases l : i < 32; exact h i l
  have u : ∀ x : V, x.toNat.testBit i = false := fun x => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [u, u])
theorem ror_bit (x k : V) (a : 0 < k.toNat) (b : k.toNat < 32) {i} (l : i < 32) : (ror x k).toNat.testBit i = x.toNat.testBit ((i + k.toNat) % 32) := by
  have e : (32 - k).toNat % 32 = 32 - k.toNat := by rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 (Nat.le_of_lt b))]; exact Nat.mod_eq_of_lt (by show 32 - _ < _; omega)
  rw [ror, UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, e, Nat.mod_eq_of_lt b, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases c : i + k.toNat < 32
  · simp [Nat.mod_eq_of_lt c, Nat.add_comm, show ¬ 32 ≤ i + k.toNat by omega]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))), show (i + k.toNat) % 32 = i - (32 - k.toNat) by omega]; simp [l]; omega
/-- y = x xor (x' <<< k) on limbs: y is a word, and x' = (x xor y) >>> k -/
theorem xrot {x x' y a} (k : V) (u : 0 < k.toNat) (v : k.toNat < 32) (h : Bt x a) (b : Bl x' 32) (e : ∀ l < 2, y l = lb (xr x x' k.toNat) l) : ∃ c, Lm y c ∧ Bt x' (ror (a ^^^ c) k) := by
  have q := (Bl.bt (f := fun i => x' ((i + 32 - k.toNat) % 32)) fun i l => b _ (by omega))
  refine ⟨_, (h.xor q).lm.of e, fun i l => ?_⟩
  rw [← UInt32.xor_assoc, UInt32.xor_self, UInt32.zero_xor, ror_bit _ _ u v l, ← q _ (by omega)]; congr 1; omega
theorem tri {k : Z} (h : k * (k - 1) * (k - 2) = 0) : ∃ n ≤ 2, k = (n : ℕ) := by
  obtain h | h := mul_eq_zero.1 h; obtain h | h := bool h
  exacts [⟨0, by omega, by simp [h]⟩, ⟨1, by omega, by simp [h]⟩, ⟨2, by omega, by simp [sub_eq_zero.1 h]⟩]
theorem add3 {x y z s k : ℕ → Z} {a b c d} (hx : Lm x a) (hy : Lm y b) (hz : Lm z c) (hs : Lm s d) (t : ∀ l < 2, k l * (k l - 1) * (k l - 2) = 0)
    (e0 : s 0 + k 0 * 65536 = y 0 + x 0 + z 0) (e1 : s 1 + k 1 * 65536 - k 0 = y 1 + x 1 + z 1) : d = a + b + c := by
  obtain ⟨i, u, p0⟩ := tri (t 0 (by omega)); obtain ⟨j, v, p1⟩ := tri (t 1 (by omega))
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  have q0 := cast_inj (a := d.toNat % 65536 + i * 65536) (b := b.toNat % 65536 + a.toNat % 65536 + c.toNat % 65536) (by simp only [p]; omega) (by simp only [p]; omega) (by simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ← hx.1, ← hy.1, ← hz.1, ← hs.1, ← p0]; exact e0)
  have q1 := cast_inj (a := d.toNat / 65536 + j * 65536) (b := b.toNat / 65536 + a.toNat / 65536 + c.toNat / 65536 + i) (by simp only [p]; omega) (by simp only [p]; omega) (by simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ← hx.2, ← hy.2, ← hz.2, ← hs.2, ← p0, ← p1]; linear_combination e1)
  exact UInt32.toNat_inj.1 (by simp only [UInt32.toNat_add]; omega)
def lo2 (s y x : ℕ → Z) : Z := s 0 - y 0 - x 0
def al2 (s y x : ℕ → Z) : Z := lo2 s y x + (s 1 - y 1 - x 1) * 65536
theorem add2 {x y s : ℕ → Z} {a b d} (hx : Lm x a) (hy : Lm y b) (hs : Lm s d) (e0 : lo2 s y x * (lo2 s y x + 65536) = 0) (e1 : al2 s y x * (al2 s y x + 65536 * 65536) = 0) : d = a + b := by
  have n : (65536 : Z) ≠ 0 := fun e => absurd (cast_inj (a := 65536) (b := 0) (by decide) (by decide) (by simpa using e)) (by decide)
  have g : ∀ i j : Z, i * (i - 1) = 0 → j * (j - 1) = 0 → lo2 s y x + i * 65536 = 0 → al2 s y x + j * (65536 * 65536) = 0 → d = a + b := fun i j u v e f => by
    have := add3 (z := fun _ => 0) (k := fun l => if l = 0 then i else j) (c := 0) hx hy ⟨by simp, by simp⟩ hs (fun l _ => by split <;> simp only [u, v, zero_mul])
      (by simp only [lo2, ite_true] at e ⊢; linear_combination e) (mul_left_cancel₀ n (by simp only [al2, ite_true, one_ne_zero, ite_false] at f ⊢; linear_combination f - e))
    rwa [UInt32.add_zero] at this
  obtain u | u := mul_eq_zero.1 e0 <;> obtain v | v := mul_eq_zero.1 e1
  exacts [g 0 0 (by ring) (by ring) (by linear_combination u) (by linear_combination v), g 0 1 (by ring) (by ring) (by linear_combination u) (by linear_combination v),
    g 1 0 (by ring) (by ring) (by linear_combination u) (by linear_combination v), g 1 1 (by ring) (by ring) (by linear_combination u) (by linear_combination v)]
abbrev Q := V × V × V × V
def half (r s : V) (x : Q) (m : V) : Q := let a := x.1 + x.2.1 + m; let d := ror (x.2.2.2 ^^^ a) r; let c := x.2.2.1 + d; (a, ror (x.2.1 ^^^ c) s, c, d)
def Ln (a b c d : ℕ → Z) (x : Q) : Prop := Lm a x.1 ∧ Bt b x.2.1 ∧ Lm c x.2.2.1 ∧ Bt d x.2.2.2
/-- half of G on one lane -/
theorem half_ok {a b c d a' b' c' d' m k : ℕ → Z} {x y} (r s : V) (hr : 0 < r.toNat ∧ r.toNat < 32 ∧ 0 < s.toNat ∧ s.toNat < 32) (h : Ln a b c d x) (hm : Lm m y) (bb : Bl b' 32) (bd : Bl d' 32) (t : ∀ l < 2, k l * (k l - 1) * (k l - 2) = 0)
    (e : ∀ l < 2, a' l + k l * 65536 - (if l = 1 then k 0 else 0) = lb b l + a l + m l ∧ a' l = lb (xr d d' r.toNat) l ∧ c' l = lb (xr b b' s.toNat) l)
    (e0 : lo2 c' (lb d') c * (lo2 c' (lb d') c + 65536) = 0) (e1 : al2 c' (lb d') c * (al2 c' (lb d') c + 65536 * 65536) = 0) : Ln a' b' c' d' (half r s x y) := by
  obtain ⟨u, u1, u2⟩ := xrot r hr.1 hr.2.1 h.2.2.2 bd fun l q => (e l q).2.1
  obtain ⟨v, v1, v2⟩ := xrot s hr.2.2.1 hr.2.2.2 h.2.1 bb fun l q => (e l q).2.2
  obtain rfl := add3 h.1 h.2.1.lm hm u1 t (by have := (e 0 (by omega)).1; rwa [if_neg (by omega), sub_zero] at this) (by have := (e 1 (by omega)).1; rwa [if_pos rfl] at this)
  obtain rfl := add2 h.2.2.1 u2.lm v1 e0 e1
  exact ⟨u1, v2, v1, u2⟩
def ivN (j : ℕ) : V := [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A].getD j 0
def ivL (j l : ℕ) : Z := ((if l = 0 then (ivN j).toNat % 65536 else (ivN j).toNat / 65536 : ℕ) : Z)
def outB (c n : Rw') (q : ℕ) : Z := if q < 128 then n (154 + q) else xz (c (26 + 32 * ((5 - (q / 32 - 4)) % 4) + q % 32)) (c (154 + 32 * ((7 - (q / 32 - 4)) % 4) + q % 32))
/-- the steps of the BLAKE3 table -/
def stepK (s0 sa sb sf : Z) (m : ℕ → ℕ → Z) (d0 : ℕ → Z) (c n : Rw') : List Z :=
  (range 256).map (fun i => c (26 + i) * (c (26 + i) - 1)) ++ ((range 8).map (fun i => c (18 + i) * (c (18 + i) - 1) * (c (18 + i) - 2)) ++
  ((range 4).flatMap (fun j => let ja := (4 - j) % 4; let jb := (5 - j) % 4; let jc := (6 - j) % 4; let jd := (7 - j) % 4
    let B (r : Rw') (j : ℕ) := at' r (26 + 32 * j); let D (r : Rw') (j : ℕ) := at' r (154 + 32 * j); let A (r : Rw') (j : ℕ) := at' r (2 * j); let C (r : Rw') (j : ℕ) := at' r (9 + 2 * j)
    let u (x : ℕ → Z) := lo2 (C n j) (lb (D n j)) x; let v (x : ℕ → Z) := al2 (C n j) (lb (D n j)) x
    (range 2).flatMap (fun l => [(s0 + sa + sb) * (A n j l + at' n (18 + 2 * j) l * 65536 - if l = 1 then at' n (18 + 2 * j) 0 else 0) - (s0 + sb) * (lb (B c j) l + A c j l) - sa * (lb (B c jb) l + A c ja l) - m j l,
      (s0 + sa + sb) * A n j l - s0 * lb (xr (at' d0 (32 * j)) (D n j) 16) l - sa * lb (xr (D c jd) (D n j) 16) l - sb * lb (xr (D c j) (D n j) 8) l,
      (s0 + sa + sb) * C n j l - s0 * lb (xr (B c j) (B n j) 12) l - sa * lb (xr (B c jb) (B n j) 12) l - sb * lb (xr (B c j) (B n j) 7) l,
      s0 * (lb (D c j) l - A c j l) + sf * (lb (B n j) l - C c jc l), sf * (lb (xr (B n j) (D n j) 0) l - A c ja l)]) ++
    [s0 * u (ivL j) * (u (ivL j) + 65536) + sa * u (C c jc) * (u (C c jc) + 65536) + sb * u (C c j) * (u (C c j) + 65536),
     s0 * v (ivL j) * (v (ivL j) + 65536 * 65536) + sa * v (C c jc) * (v (C c jc) + 65536 * 65536) + sb * v (C c j) * (v (C c j) + 65536 * 65536)]) ++
  (range 9).map fun i => sf * (embB (outB c n) i - n (9 + i))))
def Rep (c : Rw') (s : ℕ → Q) : Prop := ∀ j < 4, Ln (at' c (2 * j)) (at' c (26 + 32 * j)) (at' c (9 + 2 * j)) (at' c (154 + 32 * j)) (s j)
def refl (s : ℕ → Q) (j : ℕ) : Q := ((s ((4 - j) % 4)).1, (s ((5 - j) % 4)).2.1, (s ((6 - j) % 4)).2.2.1, (s ((7 - j) % 4)).2.2.2)
def get (s : S) (i : ℕ) : V := [s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7, s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15].getD i 0
def ofS (s : S) (j : ℕ) : Q := (get s j, get s (4 + j), get s (8 + j), get s (12 + j))
def idx (i : ℕ) : ℕ := [0, 2, 4, 6, 1, 3, 5, 7, 8, 14, 12, 10, 9, 15, 13, 11].getD i 0
def sig (i : ℕ) : ℕ := [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8].getD i 0
def sched (t j : ℕ) : ℕ := sig^[t / 4] (idx (4 * (t % 4) + j))
def fw (s m : S) : ℕ → S × S | 0 => (s, m) | k + 1 => (rnd (fw s m k).1 (fw s m k).2, prm (fw s m k).2)
theorem fw_get (s m) : ∀ k, ∀ i < 16, get (fw s m k).2 i = get m (sig^[k] i)
  | 0, _, _ => rfl
  | k + 1, i, l => by rw [Function.iterate_succ_apply, ← fw_get s m k _ (by revert i; decide), fw]; interval_cases i <;> rfl
theorem round (s m : S) : ∀ j < 4, refl (fun j => half 8 7 (half 16 12 (refl (fun j => half 8 7 (half 16 12 (ofS s j) (get m (idx j))) (get m (idx (4 + j)))) j) (get m (idx (8 + j)))) (get m (idx (12 + j)))) j = ofS (rnd s m) j :=
  fun j l => by interval_cases j <;> rfl
def mkW (O : ℕ → V) : W4 := ⟨ByteBridge.pk (O 0) (O 1), ByteBridge.pk (O 2) (O 3), ByteBridge.pk (O 4) (O 5), ByteBridge.pk (O 6) (O 7)⟩
theorem pk_nat (l h : V) : (ByteBridge.pk l h).toNat = l.toNat + 2 ^ 32 * h.toNat := by
  have := h.toNat_lt
  rw [ByteBridge.pk, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt l.toNat_lt, Nat.add_comm]
theorem lo_pk (l h : V) : lo (ByteBridge.pk l h) = l ∧ hi (ByteBridge.pk l h) = h := by
  have := h.toNat_lt; have := l.toNat_lt
  simp only [lo, hi, ← UInt32.toNat_inj, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, pk_nat, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]; omega
theorem emb_of {f O} (h : ∀ k < 8, Bt (at' f (32 * k)) (O k)) : w (embB f) = emb (mkW O) := by
  have e : ∀ k < 8, (mkW O).toNat / 2 ^ (32 * k) % 2 ^ 32 = (O k).toNat := fun k l => by
    have := (O 0).toNat_lt; have := (O 1).toNat_lt; have := (O 2).toNat_lt; have := (O 3).toNat_lt; have := (O 4).toNat_lt; have := (O 5).toNat_lt; have := (O 6).toNat_lt; have := (O 7).toNat_lt
    simp only [mkW, W4.toNat, limbs, pk_nat]; interval_cases k <;> omega
  have b : ∀ q < 256, f q = ind ((mkW O).toNat.testBit q) := fun q l => by
    have := h (q / 32) (by omega) (q % 32) (by omega)
    rw [← e _ (by omega), Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, at', Nat.div_add_mod, Nat.add_comm, Nat.div_add_mod] at this; simpa [show q % 32 < 32 by omega] using this
  funext i; unfold w emb embN; split; swap; rfl
  rw [embB, pk_bits fun q l => b _ (by split at l <;> omega), toF_cast, ← Nat.pow_mul]; congr 1; split; rfl
  have := (mkW O).toNat_lt; rw [show i.1 = 8 by omega]; omega
theorem load {c : Rw'} (b : Bl (at' c 26) 256) : ∀ k < 8, Bt (at' (fun q => c (wbit q)) (32 * k)) (u32 (at' c (wbit (32 * k)))) := fun k l i v => by
  have e : ∀ i < 32, wbit (32 * k) + i = 26 + (wbit (32 * k) + i - 26) ∧ wbit (32 * k) + i - 26 < 256 := fun i v => by unfold wbit; split <;> omega
  rw [← Bl.bt (fun i v => by rw [at', (e i v).1]; exact b _ (e i v).2) i v]; exact congrArg c (by unfold wbit; split <;> split <;> omega)
theorem idx_lt : ∀ q < 4, ∀ j < 4, idx (4 * q + j) < 16 := by decide
set_option maxHeartbeats 1600000 in
/-- 30 rows: the first holds the chaining value, the last the output -/
theorem steps_ok {R : ℕ → Rw'} {mz : ℕ → ℕ → ℕ → Z} {d0 : ℕ → Rw'} (h : ∀ t < 30, ∀ x ∈ stepK (ind (t = 0)) (ind (0 < t ∧ t < 28 ∧ t % 2 = 0)) (ind (t < 28 ∧ t % 2 = 1)) (ind (t = 28)) (mz t) (d0 t) (R t) (R (t + 1)), x = 0)
    {a b : W4} {z : UInt64} (hm : ∀ t < 28, ∀ j < 4, Lm (mz t j) (get (ByteBridge.un a b) (sched t j))) (hd : ∀ j < 4, Bt (at' (d0 0) (32 * j)) ([0, 0, lo z, hi z].getD j 0)) :
    ∃ x, w (embB fun q => R 0 (wbit q)) = emb x ∧ wA (R 29) 9 = emb (cmp 0 z x a b) := by
  simp only [stepK, forall_mem_append, forall_mem_cons, forall_mem_flatMap, forall_mem_map, mem_range, not_mem_nil, false_imp_iff, implies_true, and_true] at h
  have bl : ∀ t < 30, Bl (at' (R t) 26) 256 := fun t l i v => bool ((h t l).1 i v)
  have bb : ∀ t < 30, ∀ j < 4, Bl (at' (R t) (26 + 32 * j)) 32 := fun t l j u i v => by simpa only [at', Nat.add_assoc] using bl t l (32 * j + i) (by omega)
  have bd : ∀ t < 30, ∀ j < 4, Bl (at' (R t) (154 + 32 * j)) 32 := fun t l j u i v => by have := bl t l (128 + 32 * j + i) (by omega); rwa [at', show 26 + (128 + 32 * j + i) = 154 + 32 * j + i by omega] at this
  have tk : ∀ t < 30, ∀ j < 4, ∀ l < 2, at' (R t) (18 + 2 * j) l * (at' (R t) (18 + 2 * j) l - 1) * (at' (R t) (18 + 2 * j) l - 2) = 0 := fun t u j v l q => by simpa only [at', Nat.add_assoc] using (h t u).2.1 (2 * j + l) (by omega)
  have sB : ∀ t < 28, t % 2 = 1 → ∀ s (y : ℕ → V), (∀ j < 4, Lm (mz t j) (y j)) → Rep (R t) s → Rep (R (t + 1)) fun j => half 8 7 (s j) (y j) := fun t l e s y m r j u => by
    obtain ⟨q, q0, q1⟩ := (h t (by omega)).2.2.1 j u
    simp only [ind, show t ≠ 0 by omega, show t ≠ 28 by omega, l, e, one_ne_zero, and_false, and_self, ite_true, ite_false] at q q0 q1
    exact half_ok 8 7 (by decide) (r j u) (m j u) (bb (t + 1) (by omega) j u) (bd (t + 1) (by omega) j u) (tk (t + 1) (by omega) j u)
      (fun l v => ⟨by linear_combination (q l v).1, by show _ = lb (xr _ _ 8) l; linear_combination (q l v).2.1, by show _ = lb (xr _ _ 7) l; linear_combination (q l v).2.2.1⟩) (by linear_combination q0) (by linear_combination q1)
  have rf : ∀ t s, Rep (R t) s → ∀ j, Ln (at' (R t) (2 * ((4 - j) % 4))) (at' (R t) (26 + 32 * ((5 - j) % 4))) (at' (R t) (9 + 2 * ((6 - j) % 4))) (at' (R t) (154 + 32 * ((7 - j) % 4))) (refl s j) :=
    fun t s r j => ⟨(r _ (by omega)).1, (r _ (by omega)).2.1, (r _ (by omega)).2.2.1, (r _ (by omega)).2.2.2⟩
  have sA : ∀ t < 28, 0 < t → t % 2 = 0 → ∀ s (y : ℕ → V), (∀ j < 4, Lm (mz t j) (y j)) → Rep (R t) s → Rep (R (t + 1)) fun j => half 16 12 (refl s j) (y j) := fun t l n e s y m r j u => by
    obtain ⟨q, q0, q1⟩ := (h t (by omega)).2.2.1 j u
    simp only [ind, show t ≠ 0 by omega, show t ≠ 28 by omega, l, e, n, zero_ne_one, and_false, and_self, ite_true, ite_false] at q q0 q1
    exact half_ok 16 12 (by decide) (rf t s r j) (m j u) (bb (t + 1) (by omega) j u) (bd (t + 1) (by omega) j u) (tk (t + 1) (by omega) j u)
      (fun l v => ⟨by linear_combination (q l v).1, by show _ = lb (xr _ _ 16) l; linear_combination (q l v).2.1, by show _ = lb (xr _ _ 12) l; linear_combination (q l v).2.2.1⟩) (by linear_combination q0) (by linear_combination q1)
  let x := mkW fun k => u32 (at' (R 0) (wbit (32 * k))); let W := fw (ByteBridge.un x ⟨IV.a, IV.b, 0, z⟩) (ByteBridge.un a b)
  have ms : ∀ k < 7, ∀ q < 4, ∀ j < 4, Lm (mz (4 * k + q) j) (get (W k).2 (idx (4 * q + j))) := fun k l q u j v => by
    have := hm (4 * k + q) (by omega) j v
    rwa [sched, show (4 * k + q) / 4 = k by omega, show (4 * k + q) % 4 = q by omega, ← fw_get _ _ k _ (idx_lt q u j v)] at this
  have rd : ∀ k < 7, Rep (R (4 * k + 1)) (fun j => half 16 12 (ofS (W k).1 j) (get (W k).2 (idx j))) → ∃ u, Rep (R (4 * (k + 1))) u ∧ ∀ j < 4, refl u j = ofS (W (k + 1)).1 j := fun k l r =>
    ⟨_, sB (4 * k + 3) (by omega) (by omega) _ _ (ms k l 3 (by omega)) (sA (4 * k + 2) (by omega) (by omega) (by omega) _ _ (ms k l 2 (by omega)) (sB _ (by omega) (by omega) _ _ (ms k l 1 (by omega)) r)), round _ _⟩
  have I : ∀ k < 7, ∃ u, Rep (R (4 * (k + 1))) u ∧ ∀ j < 4, refl u j = ofS (W (k + 1)).1 j := fun k => by
    induction k with
    | zero =>
      refine fun _ => rd 0 (by omega) fun j u => ?_
      obtain ⟨q, q0, q1⟩ := (h 0 (by omega)).2.2.1 j u
      simp only [ind, Nat.lt_irrefl, Nat.reduceEqDiff, Nat.reduceMod, zero_ne_one, false_and, and_false, ite_true, ite_false] at q q0 q1
      have e : ofS (W 0).1 j = (u32 (at' (R 0) (154 + 32 * j)), u32 (at' (R 0) (26 + 32 * j)), ivN j, [0, 0, lo z, hi z].getD j 0) := by
        simp only [W, fw, x, mkW, ByteBridge.un, lo_pk]; interval_cases j <;> rfl
      refine half_ok (a := at' (R 0) (2 * j)) (b := at' (R 0) (26 + 32 * j)) (c := ivL j) (d := at' (d0 0) (32 * j)) 16 12 (by decide) (x := ofS (W 0).1 j) (by rw [e]; exact ⟨(bd 0 (by omega) j u).bt.lm.of fun l v => by linear_combination -(q l v).2.2.2.1, (bb 0 (by omega) j u).bt, ⟨rfl, rfl⟩, hd j u⟩)
        (by simpa using ms 0 (by omega) 0 (by omega) j u) (bb 1 (by omega) j u) (bd 1 (by omega) j u) (tk 1 (by omega) j u)
        (fun l v => ⟨by linear_combination (q l v).1, by show _ = lb (xr _ _ 16) l; linear_combination (q l v).2.1, by show _ = lb (xr _ _ 12) l; linear_combination (q l v).2.2.1⟩) (by linear_combination q0) (by linear_combination q1)
    | succ k ih =>
      intro l; obtain ⟨u, r, e⟩ := ih (by omega)
      exact rd _ l fun j v => by have := sA _ (by omega) (by omega) (by omega) u _ (ms _ l 0 (by omega)) r j v; simp only [e j v, Nat.mul_zero, Nat.zero_add] at this; exact this
  obtain ⟨u, r, e⟩ := I 6 (by omega)
  obtain ⟨-, -, q, f⟩ := h 28 (by omega)
  simp only [ind, Nat.lt_irrefl, Nat.reduceEqDiff, false_and, and_false, ite_true, ite_false, one_mul, zero_mul, zero_add, sub_eq_zero] at q f
  refine ⟨x, emb_of (load (bl 0 (by omega))), (w_congr fun i v => (f i v).symm).trans ((emb_of (O := fun k => get (W 7).1 k ^^^ get (W 7).1 (8 + k)) fun k l => ?_).trans ?_)⟩
  · by_cases c : k < 4
    · have g := e k c ▸ rf 28 u r k; have b1 := (bb 29 (by omega) k c).bt; have b2 := (bd 29 (by omega) k c).bt
      have y1 := g.2.2.1.inj (b1.lm.of fun l v => ((q k c).1 l v).2.2.2.1.symm)
      have y2 := g.1.inj (Lm.of (Bt.lm (f := xr _ _ 0) fun i v => by rw [xr, show (i + 32 - 0) % 32 = i by omega]; exact b1.xor b2 i v) fun l v => ((q k c).1 l v).2.2.2.2.symm)
      simp only [ofS] at y1 y2; intro i v
      rw [y1, y2, UInt32.xor_comm, ← UInt32.xor_assoc, UInt32.xor_self, UInt32.zero_xor, ← b2 i v, at', at', outB, if_pos (by omega), Nat.add_assoc]
    · have g := e (k - 4) (by omega) ▸ rf 28 u r (k - 4); have y := g.2.1.xor g.2.2.2
      simp only [ofS, show 4 + (k - 4) = k by omega, show 12 + (k - 4) = 8 + k by omega] at y; intro i v
      rw [← y i v, at', outB, if_neg (by omega), show (32 * k + i) / 32 = k by omega, show (32 * k + i) % 32 = i by omega]; rfl
  · have : rnds 7 (ByteBridge.un x ⟨IV.a, IV.b, 0, z⟩) (ByteBridge.un a b) = (W 7).1 := by simp only [W, rnds, fw]
    rw [ByteBridge.cmp, this]; generalize (W 7).1 = y; rfl
/-! the BLAKE3 side of the history table -/
def histS (r : ℕ) (c n : Rw') : List Z := stepK (ind (r = 0)) (ind (0 < r ∧ r < 28 ∧ r % 2 = 0)) (ind (r < 28 ∧ r % 2 = 1)) (ind (r = 28))
  (fun j l => ind (r < 28 ∧ sched r j = 0) * c (539 + l)) (fun i => ind (i = 69 ∨ i = 97 ∨ i = 99)) (at' c 239) (at' n 239)
theorem ic {a b : Prop} [Decidable a] [Decidable b] (e : a ↔ b) : ind a = ind b := if_congr e rfl rfl
theorem sched_lt : ∀ t < 28, ∀ j < 4, sched t j < 16 := by decide
theorem histS_ok {R : ℕ → Rw'} (h : ∀ r < 32, ∀ x ∈ histS r (R r) (R (r + 1)), x = 0) : B3ok R := by
  refine ⟨fun r l i v => ?_, fun a b u v q => ?_⟩
  · have := bool (h r l _ (mem_append_left _ (mem_map_of_mem (mem_range.2 v)))); rwa [at', show 239 + (26 + i) = 265 + i by omega] at this
  · refine (steps_ok (R := fun t => at' (R t) 239) (fun t l => h t (by omega)) (a := ⟨.ofNat (a + 65536 * b), 0, 0, 0⟩) (b := .z) (z := lf 32 10) (fun t l j m => ?_) fun j l i m => ic (by revert i j; decide)).imp
      fun x y => ⟨y.1, (w_congr fun i _ => congrArg (R 29) (by omega)).trans y.2⟩
    have e1 : (lo (.ofNat (a + 65536 * b))).toNat = a + 65536 * b := by simp only [lo, UInt64.toNat_toUInt32, UInt64.toNat_ofNat']; omega
    have e2 : hi (.ofNat (a + 65536 * b)) = 0 := by
      simp only [hi, ← UInt32.toNat_inj, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow, UInt32.toNat_zero]; omega
    have s := sched_lt t l j m; generalize sched t j = i at s ⊢; by_cases c : i = 0
    · subst c; simp only [ind, l, and_self, ite_true, one_mul]
      exact ⟨(q t (by omega)).1.trans (congrArg _ (by show a = (lo (.ofNat (a + 65536 * b))).toNat % _; omega)), (q t (by omega)).2.trans (congrArg _ (by show b = (lo (.ofNat (a + 65536 * b))).toNat / _; omega))⟩
    · have : get (ByteBridge.un ⟨.ofNat (a + 65536 * b), 0, 0, 0⟩ .z) i = 0 := by simp only [ByteBridge.un, e2]; interval_cases i; exact (c rfl).elim; all_goals rfl
      rw [this]; simp only [ind, c, and_false, ite_false, zero_mul]; exact ⟨Nat.cast_zero.symm, Nat.cast_zero.symm⟩
/-- The whole history table: the Poseidon2 row is the only part taken as given -/
theorem lh_rows {Pm chid pv o} {P : Par} (hP : P.Ok) (u : Uses Pm chid o) {n} (n0 : 0 < n) {T : ℕ → Rw'} (hp : ∀ r < 32 * n, P2 Pm (T r))
    (h : ∀ r < 32 * n, ∀ x ∈ histS (r % 32) (T r) (T ((r + 1) % (32 * n))) ++ histR chid pv (r % 32) (ind (r = 0)) (ind (r + 1 = 32 * n)) (ind (¬ r + 1 = 32 * n)) (T r) (T ((r + 1) % (32 * n))), x = 0)
    {lo : ℕ → U} {us : ℕ → Bool} (ow : ∀ j < 8, (lo j).toNat < p ∧ pv (19 + 10 * j) = (lo j).toNat ∧ pv (90 + j) = ind (us j)) :
    ∃ rs, Rd o P 13 8 n (w pv) ((range 8).map fun j => ⟨[wA pv (10 + 10 * j)], [lo j], [us j], []⟩) rs :=
  hist_rows hP u n0 hp (fun j l => histS_ok fun r m => by
    have := (forall_mem_append.1 (h (32 * j + r) (by omega))).1; rw [show (32 * j + r) % 32 = r by omega] at this
    unfold win; rw [Nat.mod_eq_of_lt (show 32 * j + r < 32 * n by omega)]; exact this) (fun r l => (forall_mem_append.1 (h r l)).2) ow
/-! the plug-in table: pre = the preprocessed row -/
def inv (i : ℕ) : ℕ := [0, 4, 1, 5, 2, 6, 3, 7, 8, 12, 11, 15, 10, 14, 9, 13].getD i 0
def tabK (s0 s1 s2 s3 s4 s5 s6 : Z) (pre c n : Rw') : List Z := let on := s2 + s3 + s4
  stepK s2 s3 s4 s5 (fun j l => on * c (282 + 2 * j + l)) (fun i => if i = 69 then pre 4 else if i = 70 then 1 - pre 4 else if i = 96 then pre 5 else if i = 97 then pre 6 else if i = 99 then pre 7 else if i = 100 then pre 8 else 0) c n ++
  ((range 9).map (fun i => (s0 + s1 + s2) * (embB (fun q => c (wbit q)) i - c (9 + i))) ++
  ((range 8).flatMap (fun i => (range 2).map fun l => (s0 + s1) * lb (at' c (wbit (32 * i))) l - s0 * c (282 + 2 * inv i + l) - s1 * c (282 + 2 * inv (8 + i) + l)) ++
  (range 16).flatMap fun k => (range 2).map fun l => (s0 + s1 + on) * n (282 + 2 * k + l) - (s0 + s1) * c (282 + 2 * k + l) - (on - s6) * c (282 + 2 * ((k + 4) % 16) + l) - s6 * c (282 + 2 * ((inv (sig (idx k)) + 4) % 16) + l)))
def tabR (r : ℕ) := tabK (ind (r = 0)) (ind (r = 1)) (ind (r = 2)) (ind (2 < r ∧ r < 30 ∧ r % 2 = 0)) (ind (2 < r ∧ r < 30 ∧ r % 2 = 1)) (ind (r = 30)) (ind (2 < r ∧ r % 4 = 1))
def ρ (t k : ℕ) : ℕ := sig^[t / 4] (idx ((4 * (t % 4) + k) % 16))
theorem get_un (A B : ℕ → V) : ∀ i < 8, get (ByteBridge.un (mkW A) (mkW B)) i = A i ∧ get (ByteBridge.un (mkW A) (mkW B)) (8 + i) = B i := fun i l => by
  simp only [mkW, ByteBridge.un, lo_pk]; interval_cases i <;> exact ⟨rfl, rfl⟩
/-- a call: the four port words are byte words, and the last is the compression of the others at the length and flags of the key -/
theorem tab_rows {R pre : ℕ → Rw'} (h : ∀ r < 32, ∀ x ∈ tabR r (pre r) (R r) (R (r + 1)), x = 0) {s f0 f1 f3 f4 : Bool} (k : pre 2 4 = ind s ∧ pre 2 5 = ind f0 ∧ pre 2 6 = ind f1 ∧ pre 2 7 = ind f3 ∧ pre 2 8 = ind f4) :
    ∃ x a b, wA (R 2) 9 = emb x ∧ wA (R 0) 9 = emb a ∧ wA (R 1) 9 = emb b ∧ wA (R 31) 9 = emb (cmp 0 (lf (if s then 32 else 64) (f0.toNat + 2 * f1.toNat + 8 * f3.toNat + 16 * f4.toNat)) x a b) := by
  simp only [tabR, tabK, forall_mem_append, forall_mem_flatMap, forall_mem_map, mem_range, imp_and, forall_and] at h; obtain ⟨h, ld, cp, rg⟩ := h
  have bl : ∀ t < 32, Bl (at' (R t) 26) 256 := fun t l i v => bool (h t l _ (mem_append_left _ (mem_map_of_mem (mem_range.2 v))))
  let A (r k : ℕ) := u32 (at' (R r) (wbit (32 * k))); let m := ByteBridge.un (mkW (A 0)) (mkW (A 1))
  have ld : ∀ r < 3, wA (R r) 9 = w (embB fun q => R r (wbit q)) := fun r l => w_congr fun i v => by
    have := ld r (by omega) i v; interval_cases r <;> simp only [ind, Nat.reduceEqDiff, ite_true, ite_false] at this <;> linear_combination -this
  have lm : ∀ r < 2, ∀ i < 8, Lm (lb (at' (R r) (wbit (32 * i)))) (A r i) := fun r l i v => Bt.lm fun q u => by
    rw [← load (bl r (by omega)) i v q u]; exact congrArg (R r) (by unfold wbit; split <;> split <;> omega)
  have c0 := cp 0 (by omega); have c1 := cp 1 (by omega); have r0 := rg 0 (by omega); have r1 := rg 1 (by omega)
  simp only [ind, Nat.reduceEqDiff, Nat.reduceLT, false_and, ite_true, ite_false, Nat.reduceAdd] at c0 c1 r0 r1
  have I : ∀ t < 28, ∀ k < 16, Lm (at' (R (t + 2)) (282 + 2 * k)) (get m (ρ t k)) := fun t => by
    induction t with
    | zero =>
      intro _ k v
      have e : ρ 0 k < 16 ∧ inv (ρ 0 k) = k := by revert k; decide
      generalize ρ 0 k = i at e; obtain ⟨e, rfl⟩ := e; by_cases c : i < 8
      · rw [(get_un _ _ i c).1]; exact (lm 0 (by omega) i c).of fun l u => by rw [at']; linear_combination r1 _ v l u + r0 _ v l u - c0 i c l u
      · obtain ⟨i, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
        rw [(get_un _ _ i (by omega)).2]; exact (lm 1 (by omega) i (by omega)).of fun l u => by rw [at']; linear_combination r1 _ v l u - c1 i (by omega) l u
    | succ t ih =>
      intro u k v; have q := rg (t + 2) (by omega) k v
      have on : ind (t + 2 = 2) + ind (2 < t + 2 ∧ t + 2 < 30 ∧ (t + 2) % 2 = 0) + ind (2 < t + 2 ∧ t + 2 < 30 ∧ (t + 2) % 2 = 1) = 1 := by unfold ind; split <;> split <;> split <;> first | omega | simp
      have e : ρ (t + 1) k = ρ t (if t % 4 = 3 then (inv (sig (idx k)) + 4) % 16 else (k + 4) % 16) := (by decide : ∀ t < 27, ∀ k < 16, ρ (t + 1) k = ρ t (if t % 4 = 3 then (inv (sig (idx k)) + 4) % 16 else (k + 4) % 16)) t (by omega) k v
      rw [on, ind, ind, if_neg (by omega), if_neg (by omega), ic (b := t % 4 = 3) (by omega), ind] at q; rw [e]
      split <;> simp only [*, ite_true, ite_false] at q <;> exact (ih (by omega) _ (by omega)).of fun l y => by rw [at', at']; linear_combination q l y
  obtain ⟨x, x1, x2⟩ := steps_ok (R := fun t => R (t + 2)) (a := mkW (A 0)) (b := mkW (A 1)) (z := lf (if s then 32 else 64) (f0.toNat + 2 * f1.toNat + 8 * f3.toNat + 16 * f4.toNat)) (fun t l => by
      have := h (t + 2) (by omega)
      rwa [ic (a := t + 2 = 2) (b := t = 0) (by omega), ic (a := _ ∧ _ ∧ _ = 0) (b := 0 < t ∧ t < 28 ∧ t % 2 = 0) (by omega), ic (a := 2 < _ ∧ _ ∧ _ = 1) (b := t < 28 ∧ t % 2 = 1) (by omega), ic (a := t + 2 = 30) (b := t = 28) (by omega)] at this)
    (fun t l j v => by
      have on : ind (t = 0) + ind (0 < t ∧ t < 28 ∧ t % 2 = 0) + ind (t < 28 ∧ t % 2 = 1) = 1 := by unfold ind; split <;> split <;> split <;> first | omega | simp
      rw [show sched t j = ρ t j by rw [ρ, Nat.mod_eq_of_lt (show 4 * (t % 4) + j < 16 by omega)]; rfl]; exact (I t l j (by omega)).of fun l _ => by rw [on, one_mul]; rfl)
    (fun j l i v => by
      have n : 1 - ind s = ind (!s) := by cases s <;> simp [ind]
      have z : (0 : Z) = ind false := rfl
      simp only [at', Nat.zero_add, k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2, n]; rw [z]; simp only [← apply_ite (fun b : Bool => ind b)]
      exact congrArg (fun b : Bool => ind b) (by clear k n; revert s f0 f1 f3 f4 i j; decide +kernel))
  exact ⟨x, _, _, (ld 2 (by omega)).trans x1, (ld 0 (by omega)).trans (emb_of (load (bl 0 (by omega)))), (ld 1 (by omega)).trans (emb_of (load (bl 1 (by omega)))), x2⟩
end LedgerRules.TenWordLedger
#print axioms LedgerRules.TenWordLedger.steps_ok
#print axioms LedgerRules.TenWordLedger.lh_rows
#print axioms LedgerRules.TenWordLedger.tab_rows
