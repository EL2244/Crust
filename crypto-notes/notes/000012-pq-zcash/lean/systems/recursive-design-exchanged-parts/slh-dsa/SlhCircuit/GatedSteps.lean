import SlhCircuit.SeedState
/-! Values: digits, one gated step (pre, then step), chains. -/
namespace SlhRows
open Fast
open TowerField
theorem hf_nat (x : K) (o) : (hf x o).toNat = x.toNat / 2 ^ o % 2 ^ 32 := by simp [hf, Nat.shiftRight_eq_div_pow]
def nibs : Nat → Nat → List Nat | 0, _ => [] | n+1, v => v / 2 ^ (4 * n) % 16 :: nibs n v
theorem b2b (n k v r) : base2b 4 (n + k) (nb (4 * n) v ++ r) = nibs n v ++ base2b 4 k r := by
  induction n with
  | zero => simp [nibs, nb]
  | succ n ih =>
    rw [show n + 1 + k = n + k + 1 by omega, show 4 * (n + 1) = 4 + 4 * n by omega, nb_split, List.append_assoc, base2b, List.take_left' (nb_len _ _), List.drop_left' (nb_len _ _), ih, toN_nb]; rfl
theorem and_split (n x k : Nat) : x &&& k = 2 ^ n * (x / 2 ^ n &&& k / 2 ^ n) + (x % 2 ^ n &&& k % 2 ^ n) := by
  rw [← Nat.and_div_two_pow, ← Nat.and_mod_two_pow, Nat.div_add_mod]
theorem a15 (x : Nat) : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
theorem a255 (x : Nat) : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8
theorem a0f (x : Nat) : x &&& 0x0f0f0f0f = x % 16 + 256 * (x / 256 % 16) + 65536 * (x / 65536 % 16) + 16777216 * (x / 16777216 % 16) := by
  rw [and_split 8 x, and_split 8 (x / _), and_split 8 (x / _ / _)]; simp only [Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, a15]; omega
theorem aff (x : Nat) : x &&& 0xff00ff = x % 256 + 65536 * (x / 65536 % 256) := by
  rw [and_split 16 x]; simp only [Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, a255]; omega
theorem f2_nat (k n x) : (SlhRows.f2 k n x).toNat = ((x.toNat &&& k.toNat) + (x.toNat / 2 ^ n &&& k.toNat)) % 2 ^ 32 := by simp [SlhRows.f2, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
def cs15 (l : List Nat) : Nat := (l.map (15 - ·)).sum
theorem st0 (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) (h0 : d0 ≤ 15) (h1 : d1 ≤ 15) (h2 : d2 ≤ 15) (h3 : d3 ≤ 15) (h4 : d4 ≤ 15) (h5 : d5 ≤ 15) (h6 : d6 ≤ 15) (h7 : d7 ≤ 15) : ∃ b0 b1 b2 b3, b0 ≤ 30 ∧ b1 ≤ 30 ∧ b2 ≤ 30 ∧ b3 ≤ 30 ∧
    (d0 + 256 * d2 + 65536 * d4 + 16777216 * d6 + (d1 + 256 * d3 + 65536 * d5 + 16777216 * d7)) % 4294967296 = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 ∧ b0 + b1 + b2 + b3 = d7 + (d6 + (d5 + (d4 + (d3 + (d2 + (d1 + (d0 + 0))))))) :=
  ⟨d0 + d1, d2 + d3, d4 + d5, d6 + d7, by omega, by omega, by omega, by omega, by omega, by omega⟩
theorem st1 (a : W) : ∃ b0 b1 b2 b3, b0 ≤ 30 ∧ b1 ≤ 30 ∧ b2 ≤ 30 ∧ b3 ≤ 30 ∧ (SlhRows.f2 0x0f0f0f0f 4 (a ^^^ -1)).toNat = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 ∧ b0 + b1 + b2 + b3 = cs15 (nibs 8 a.toNat) := by
  have e : (a ^^^ -1).toNat = 4294967295 - a.toNat := by rw [show (-1 : W) = BitVec.allOnes 32 from rfl, BitVec.xor_allOnes, BitVec.toNat_not]
  have l := a.isLt
  rw [f2_nat, e, show (0x0f0f0f0f : W).toNat = 0x0f0f0f0f from rfl, a0f, a0f]; simp only [cs15, nibs, List.map, List.sum_cons, List.sum_nil, Nat.reduceMul, Nat.reducePow] at *
  generalize a.toNat = x at *
  have h0 : (4294967295 - x) % 16 = 15 - x / 1 % 16 := by clear * - l; omega
  have h1 : (4294967295 - x) / 16 % 16 = 15 - x / 16 % 16 := by clear * - l; omega
  have h2 : (4294967295 - x) / 256 % 16 = 15 - x / 256 % 16 := by clear * - l; omega
  have h3 : (4294967295 - x) / 16 / 256 % 16 = 15 - x / 4096 % 16 := by clear * - l; omega
  have h4 : (4294967295 - x) / 65536 % 16 = 15 - x / 65536 % 16 := by clear * - l; omega
  have h5 : (4294967295 - x) / 16 / 65536 % 16 = 15 - x / 1048576 % 16 := by clear * - l; omega
  have h6 : (4294967295 - x) / 16777216 % 16 = 15 - x / 16777216 % 16 := by clear * - l; omega
  have h7 : (4294967295 - x) / 16 / 16777216 % 16 = 15 - x / 268435456 % 16 := by clear * - l; omega
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact st0 _ _ _ _ _ _ _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _)
theorem st2 (y : W) (c0 c1 c2 c3) (h0 : c0 ≤ 60) (h1 : c1 ≤ 60) (h2 : c2 ≤ 60) (h3 : c3 ≤ 60) (e : y.toNat = c0 + 256 * c1 + 65536 * c2 + 16777216 * c3) : (SlhRows.f2 0xffff 16 (SlhRows.f2 0xff00ff 8 y)).toNat = c0 + c1 + c2 + c3 := by
  have a : (SlhRows.f2 0xff00ff 8 y).toNat = c0 + c1 + 65536 * (c2 + c3) := by
    rw [f2_nat, e, show (0xff00ff : W).toNat = 0xff00ff from rfl, aff, aff]
    have g0 : (c0 + 256 * c1 + 65536 * c2 + 16777216 * c3) % 256 = c0 := by omega
    have g1 : (c0 + 256 * c1 + 65536 * c2 + 16777216 * c3) / 65536 % 256 = c2 := by omega
    have g2 : (c0 + 256 * c1 + 65536 * c2 + 16777216 * c3) / 2 ^ 8 % 256 = c1 := by omega
    have g3 : (c0 + 256 * c1 + 65536 * c2 + 16777216 * c3) / 2 ^ 8 / 65536 % 256 = c3 := by omega
    rw [g0, g1, g2, g3]; omega
  rw [f2_nat, a, show (0xffff : W).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  clear a e; rw [show (c0 + c1 + 65536 * (c2 + c3)) % 2 ^ 16 = c0 + c1 by omega, show (c0 + c1 + 65536 * (c2 + c3)) / 2 ^ 16 = c2 + c3 by omega]; omega
theorem csH_nat (a b : W) : (csH a b).toNat = cs15 (nibs 8 a.toNat) + cs15 (nibs 8 b.toNat) ∧ (csH a b).toNat ≤ 240 := by
  obtain ⟨a0, a1, a2, a3, p0, p1, p2, p3, p, p'⟩ := st1 a; obtain ⟨b0, b1, b2, b3, q0, q1, q2, q3, q, q'⟩ := st1 b
  rw [csH, st2 _ (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (by omega) (by omega) (by omega) (by omega) (by rw [BitVec.toNat_add, p, q]; omega)]; omega
theorem r35 (g : Nat → Nat) (y) : (List.range 35).map (fun i => (if i < 32 then g (i / 16) / 2 ^ (60 - i % 16 * 4) else y / 2 ^ (136 - 4 * i)) % 16) = nibs 16 (g 0) ++ (nibs 16 (g 1) ++ []) ++ (nibs 3 y ++ []) := by rfl
theorem nib3 (y) : base2b 4 3 (nb 16 ((y % 2 ^ 32) <<< 4)) = nibs 3 y ++ [] := by
  rw [show nb 16 _ = _ from nb_split (4 * 3) 4 _]; refine (b2b 3 0 _ _).trans ?_
  rw [Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by omega)]
  simp only [nibs, base2b, List.append_nil, List.cons.injEq, and_true]; exact ⟨by omega, by omega, by omega⟩
theorem nibw (x : K) (o) : (0#32 ++ (hf x o &&& 15)).toNat = x.toNat / 2 ^ o % 16 := by
  rw [BitVec.toNat_append, BitVec.toNat_and, show (15 : W).toNat = 15 from rfl, a15, hf_nat]; generalize x.toNat / 2 ^ o = z; simp
theorem dig_eq {p} (h : DF p) : digits (b64 (p 0) ++ b64 (p 1)) = (List.range 35).map (fun i => (p (2 + i)).toNat) ∧ ∀ i < 35, (p (2 + i)).toNat < 16 := by
  obtain ⟨y, c, d⟩ := h
  have e : ∀ i < 35, (p (2 + i)).toNat = (if i < 32 then (p (i / 16)).toNat / 2 ^ (60 - i % 16 * 4) else y.toNat / 2 ^ (136 - 4 * i)) % 16 := by
    intro i hi; rw [d i (List.mem_range.2 hi)]; split <;> exact nibw _ _
  refine ⟨?_, fun i hi => by rw [e i hi]; omega⟩
  refine Eq.trans ?_ ((List.map_congr_left fun i m => e i (List.mem_range.1 m)).trans (r35 (fun i => (p i).toNat) _)).symm; clear e d
  have a : base2b 4 32 (b64 (p 0) ++ b64 (p 1)) = nibs 16 (p 0).toNat ++ (nibs 16 (p 1).toNat ++ []) := by
    rw [← List.append_nil (b64 (p 1))]; exact (b2b 16 16 _ _).trans (congrArg _ (b2b 16 0 _ _))
  have b : base2b 4 32 (b64 (p 0) ++ b64 (p 1)) = nibs 8 (hf (p 0) 32).toNat ++ (nibs 8 (hf (p 0) 0).toNat ++ (nibs 8 (hf (p 1) 32).toNat ++ (nibs 8 (hf (p 1) 0).toNat ++ []))) := by
    rw [← List.append_nil (b64 (p 1)), ← nb_hf, ← nb_hf, List.append_assoc, List.append_assoc]
    exact (b2b 8 24 _ _).trans (congrArg _ ((b2b 8 16 _ _).trans (congrArg _ ((b2b 8 8 _ _).trans (congrArg _ (b2b 8 0 _ _))))))
  have s : ((base2b 4 32 (b64 (p 0) ++ b64 (p 1))).map (15 - ·)).sum = y.toNat % 2 ^ 32 := by
    have c := congrArg BitVec.toNat c
    have u := csH_nat (hf (p 0) 0) (hf (p 1) 0); have v := csH_nat (hf (p 0) 32) (hf (p 1) 32)
    rw [hf_nat, BitVec.toNat_add] at c; rw [b]; simp only [List.map_append, List.sum_append, List.map_nil, List.sum_nil]; simp only [cs15] at u v; omega
  rw [digits, s, a, nib3]
/-! one block -/
def bits32 (l : List W) : B := l.flatMap fun x => nb 32 x.toNat
theorem bits32_get (l : List W) : ∀ i j, j < 32 → (bits32 l).getD (32 * i + j) false = (l.getD i 0).getLsbD (31 - j) := by
  induction l with
  | nil => intros; simp [bits32]
  | cons x l ih =>
    intro i j h; rw [show bits32 (x :: l) = nb 32 x.toNat ++ bits32 l from rfl]; cases i with
    | zero => rw [gdl _ _ _ _ (by simpa using h), getD_nb _ (by omega)]; simp [BitVec.getLsbD]
    | succ i => rw [show 32 * (i + 1) + j = (nb 32 x.toNat).length + (32 * i + j) by simp; omega, gdr, ih _ _ h]; rfl
theorem ex_words (n) : ∀ l : B, l.length = 64 * n → ∃ V, bitsL V = l := by
  induction n with
  | zero => intro l e; exact ⟨[], (List.length_eq_zero_iff.1 e).symm⟩
  | succ n ih =>
    intro l e; obtain ⟨V, h⟩ := ih (l.drop 64) (by simp; omega)
    exact ⟨BitVec.ofNat 64 (toN (l.take 64)) :: V, by rw [bitsL_cons, h, b64_toN (by simp; omega), List.take_append_drop]⟩
theorem th1 {seed H a x l} (M : Mid seed H) (n : (a ++ x).length = 304) (e : bits32 l = a ++ x ++ pad 816) :
    th seed a x = b64 ((comp H (l.getD · 0)).a ++ (comp H (l.getD · 0)).b) ++ b64 ((comp H (l.getD · 0)).c ++ (comp H (l.getD · 0)).d) := by
  have p : (pad 816).length = 208 := by simp [pad]
  obtain ⟨V, h⟩ := ex_words 9 (zs 16 ++ (a ++ x ++ pad 816 ++ zs 48)) (by simp only [List.length_append (bs := _ ++ zs 48), List.length_append (as := _ ++ _), n, p, zs_len])
  have s : Str V (a ++ x ++ pad 816) := ⟨_, h⟩
  rw [th_eq (V := V) (n := 1) M (by rw [n]; exact s) (by rw [n, show 512 + 304 = 816 from rfl, p]), hw_succ, hw, comp_congr (n := (l.getD · 0)), b64_cat, b64_cat, outB, List.take_left' (by simp)]
  intro i hi; apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [msgW_bit _ _ _ hb, ← s.get _ (by rw [List.length_append, n, p]; omega), ← e, bits32_get _ _ _ (by omega)]; congr 1; omega
theorem nb_mod {n k} (v) (h : n ≤ k) : nb n (v % 2 ^ k) = nb n v := nb_congr fun i c => by rw [Nat.testBit_mod_two_pow]; simp; omega
theorem nb_sx (j k) (e : j + k = 32) (a b : W) (h : b.toNat < 2 ^ k) : nb 32 (a <<< k ^^^ b).toNat = nb j a.toNat ++ nb k b.toNat := by
  rw [← congrArg (nb · _) e, nb_split]; congr 1 <;> refine nb_congr fun i c => ?_
  · rw [Nat.testBit_div_two_pow, BitVec.toNat_xor, Nat.testBit_xor, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))), BitVec.testBit_toNat, BitVec.getLsbD_shiftLeft]
    simp [show i + k < 32 by omega, BitVec.getLsbD]
  · rw [BitVec.toNat_xor, Nat.testBit_xor, BitVec.testBit_toNat, BitVec.getLsbD_shiftLeft]; simp [c]
theorem nb_s (j k) (e : j + k = 32) (a : W) : nb 32 (a <<< k).toNat = nb j a.toNat ++ nb k 0 := by
  have := nb_sx j k e a 0#32 (by simp); rwa [BitVec.xor_zero] at this
theorem nb3 (x : K) (a b) (e : a + b = 32) : b64 x = nb a (hf x (32 + b)).toNat ++ (nb 32 (hf x b).toNat ++ nb b (hf x 0).toNat) := by
  rw [hf_nat, hf_nat, hf_nat, nb_mod _ (by omega), nb_mod _ (by omega), nb_mod _ (by omega), b64, ← congrArg (nb · _) (show a + (32 + b) = 64 by omega), nb_split, nb_split]; simp
theorem nb16 {v} (h : v < 65536) : nb 32 v = nb 16 0 ++ nb 16 v := by rw [show 32 = 16 + 16 from rfl, nb_split, Nat.div_eq_of_lt (b := 2 ^ 16) h]
theorem cs_congr (h) {u v : Nat → W} (e0 : u 0 = v 0) (e1 : u 1 = v 1) (e2 : u 2 = v 2) (e3 : u 3 = v 3) (e4 : u 4 = v 4) : cs h u = cs h v := by
  unfold cs; rw [f5, f5]; simp only [e0, e1, e2, e3, e4]
theorem lane_step {seed hp cp m t ctl x0 x1 y0 y1 l s} (M : Mid seed (stW hp)) (hc : (List.range 17).map (fun i => hf (cp i) l) = cs (stW hp) (adW m t)) (hs : (hf ctl 0 &&& 15).toNat = s) (sl : s < 16)
    (F : SlhRows.FF hp (Kc 63 + (stW hp).a) cp ctl x0 x1 y0 y1 l) : b64 y0 ++ b64 y1 =
      if ctl.getLsbD (24 + l / 2) then th seed (adr (m.toNat / 1024 % 32) t.toNat 0 (m.toNat / 32768 % 8) (m.toNat / 16 % 64) s) (b64 x0 ++ b64 x1) else b64 x0 ++ b64 x1 := by
  unfold SlhRows.FF at F; split at F
  · next g =>
    let L : List W := [adW m t 0, adW m t 1, adW m t 2, adW m t 3, adW m t 4, (hf ctl 0 &&& 15) <<< 16 ^^^ hf x0 48, hf x0 16, hf x0 0 <<< 16 ^^^ hf x1 48, hf x1 16, hf x1 0 <<< 16 ^^^ 0x8000, 0#32, 0#32, 0#32, 0#32, 0#32, 816]
    have := F.trans (fnum_eq (stW hp) (L.getD · 0) _ (hc.trans (cs_congr _ rfl rfl rfl rfl rfl)) rfl rfl rfl rfl rfl rfl)
    rw [if_pos g, th1 (l := L) M (by simp), ← (Prod.mk.inj this).1, ← (Prod.mk.inj this).2]
    have b : ∀ (x : K) o k, o + k = 64 → (hf x o).toNat < 2 ^ k := fun x o k e => by
      rw [hf_nat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, e]; exact x.isLt))
    have c : ∀ o k (q : W), q.toNat = 2 ^ k - 1 → k ≤ 32 → (hf m o &&& q).toNat = m.toNat / 2 ^ o % 2 ^ k := fun o k q e h => by
      rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod, hf_nat, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)]
    have p : pad 816 = nb 16 (0x8000 : W).toNat ++ (nb 32 (0#32).toNat ++ (nb 32 (0#32).toNat ++ (nb 32 (0#32).toNat ++ (nb 32 (0#32).toNat ++ (nb 32 (0#32).toNat ++ nb 32 (816 : W).toNat))))) := by decide +kernel
    have z : nb 24 0 = nb 8 0 ++ nb 16 0 := by decide
    simp only [L, bits32, List.flatMap_cons, List.flatMap_nil, adW, List.append_nil]
    rw [nb_sx 8 24 rfl _ _ (b _ _ _ rfl), nb_s 8 24 rfl, nb_s 16 16 rfl, nb_s 16 16 rfl, nb_sx 16 16 rfl _ _ (b _ _ _ rfl), nb_sx 16 16 rfl _ _ (b _ _ _ rfl), nb_sx 16 16 rfl _ _ (by decide), c 10 5 _ rfl (by omega), c 15 3 _ rfl (by omega), c 4 6 _ rfl (by omega), hs, p, z, adr,
      nb3 x0 16 16 rfl, nb3 x1 16 16 rfl, show nb 64 t.toNat = _ from nb3 t 24 8 rfl, nb16 (v := s) (by omega), nb16 (v := _ % 8) (by omega), nb16 (v := _ % 64) (by omega)]
    simp only [List.append_assoc, Nat.reducePow, Nat.reduceAdd]
  · next g => rw [if_neg g]; cases F; rfl
def thN (a b : Nat) : K := thr (a.testBit 0) (a.testBit 1) (a.testBit 2) (a.testBit 3) (b.testBit 0) (b.testBit 1) (b.testBit 2) (b.testBit 3)
theorem thK_eq (a b : K) : thK a b = thN (a.toNat % 16) (b.toNat % 16) := by
  have : ∀ (x : K) i, i < 4 → (x.toNat % 16).testBit i = x.getLsbD i := fun x i h => by rw [show 16 = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]; simp [h, BitVec.getLsbD]
  simp only [thK, thN, this _ 0 (by omega), this _ 1 (by omega), this _ 2 (by omega), this _ 3 (by omega)]
theorem chain_r (seed L T kp i n) : ∀ s x, chain seed L T kp i (n + 1) s x = th seed (adr L T 0 kp i (s + n)) (chain seed L T kp i n s x) := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro s x; rw [chain, ih, chain, show s + 1 + n = s + (n + 1) by omega]
theorem shB_eq (m : K) : shB m [0, 1, 2, 3, 4] = 3 * (m.toNat / 1024 % 32) := by
  have : ∀ k c : Nat, (if m.getLsbD k then c else 0) = c * (m.toNat / 2 ^ k % 2) := fun k c => by rw [← Nat.toNat_testBit, BitVec.testBit_toNat]; cases m.getLsbD k <;> simp
  simp only [shB, this]; omega
end SlhRows
