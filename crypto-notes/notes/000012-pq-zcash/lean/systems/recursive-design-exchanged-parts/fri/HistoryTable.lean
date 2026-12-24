import Bits
/-! The history table. Rows satisfied => the short reads hold. -/
set_option linter.unusedVariables false
namespace LedgerRules.TenWordLedger
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows
def wbit (k : ℕ) : ℕ := if k < 128 then 154 + k else 26 + (k - 128)
def embB (f : ℕ → Z) (i : ℕ) : Z := pk (fun q => f (29 * i + q)) (if i < 8 then 29 else 24)
def bt (c : Rw') (o : ℕ) : ℕ → Z := fun i => c (265 + o + i)
def cmpK (s31 : Z) (c : Rw') (o d g : ℕ) : List Z := (range 8).map (fun i => s31 * sm (bt c o) (i + 1) * c (d + (i + 1))) ++
  [s31 * (sm (bt c o) 9 - c 542), s31 * (sm (fun i => bt c o i * c (d + i)) 9 - c 542 - pk (bt c g) 29)]
/-- the constraints after the Poseidon2 row and the BLAKE3 steps -/
def histK (rec : Z) (chid pv : ℕ → Z) (s0 sa s26 s29 s30 s31 st first last tr : Z) (c n : Rw') : List Z :=
  [c 9, c 19, c 544 * (c 544 - 1), c 545 * (c 545 - 1), c 542 * (c 542 - 1), c 545 * c 544, n 545 * c 544, (s0 + s30 + s31) * c 545 + s29 * (c 545 - 1),
   (1 - s31) * n 544 * (1 - c 544), (s0 + sa) * (c 544 - n 544), s26 * c 544] ++ (((range 24).filter (· % 10 ≠ 9)).map (fun i => (n i - c i) * c 544) ++
  ((range 9).flatMap (fun i => [(1 - s31 - c 544) * (n (215 + i) + n i) - c 545 * c i - (1 - s30 - s31 - c 544 - c 545) * c (10 + i) - s30 * c (239 + i), s29 * (n (239 + i) - c (10 + i))]) ++
  ([(1 - c 544) * (n 20 - st), first * (c 20 - rec)] ++ ((range 3).map (fun i => (1 - c 544 - s31) * (n (21 + i) - chid i)) ++
  ([s0 * (c 21 - c 539 - c 540 * 65536), s0 * (c 22 - c 541), s0 * (pk (fun i => c (257 + i)) 8 - c 23)] ++ ((range 8).map (fun i => s0 * c (257 + i) * (c (257 + i) - 1)) ++
  ([s30 * (pk (bt c 0) 16 - c 539), s30 * (pk (bt c 16) 8 - c 540), s30 * (pk (bt c 24) 24 - c 541)] ++ ((range 13).map (fun i => (1 - s31) * (n (530 + i) - c (530 + i))) ++
  ((range 9).flatMap (fun i => [s0 * (embB (fun q => c (239 + wbit q)) i - c (530 + i)), s0 * (c (521 + i) - c i),
    (1 - s30 - s31) * (n (521 + i) - c (521 + i)) + s30 * (n (521 + i) - pv i - (c (521 + i) - pv i) * n 341),
    tr * s31 * n 542 * (n (215 + i) + n i - c (521 + i)), first * c 542 * (c (215 + i) + c i - pv i), tr * s31 * c 341 * (n (530 + i) - c (530 + i)),
    s29 * (n (248 + i) - c (248 + i)) + s30 * (n (248 + i) + c (248 + i) - c 313 * c (10 + i) - c 314 * n i - c 315 * n (10 + i)),
    s30 * (n (239 + i) - c (248 + i) + c 313 * c i + c 314 * c (10 + i) + c 315 * n i)]) ++
  ([s30 * (c 313 + c 314 + c 315 - 1), s31 * c 341 * (1 - c 542)] ++ (cmpK s31 c 0 239 18 ++ (cmpK s31 c 9 248 47 ++
  ((range 8).flatMap (fun j => [s30 * bt c 51 j * (1 - c 542)] ++ ((range 9).map (fun i => s30 * bt c 51 j * (c (530 + i) - pv (10 + 10 * j + i))) ++ [s30 * bt c 51 j * (c 541 - pv (19 + 10 * j))])) ++
  [first * (pk (fun j => pv (90 + j)) 8 - c 543), last * c 543, s30 * (pk (bt c 59) 8 - c 543), tr * (1 - s30) * (n 543 - c 543) + s30 * (n 543 - pk (fun j => bt c 59 j * (1 - bt c 51 j)) 8)])))))))))))))
/-- first element of the tag of row r -/
def tgR (r : ℕ) : Z := ((if r = 0 then 72 + 2048 * 65 else if r = 29 then 65 + 2048 * 130 else if 29 < r then 65 + 2048 * 129 else if r % 2 = 1 then 71 + 2048 * 65 else 70 + 2048 * 65 : ℕ) : Z)
def histR (chid pv : ℕ → Z) (r : ℕ) := histK (tgR 0) chid pv (ind (r = 0)) (ind (0 < r ∧ r < 28 ∧ r % 2 = 0)) (ind (r = 26)) (ind (r = 29)) (ind (r = 30)) (ind (r = 31)) (tgR ((r + 1) % 32))
variable (Pm : (Fin 24 → Z) → ℕ → Z) (chid pv : ℕ → Z) (o : Ops Wd)
def Ct (r : ℕ) (a b : Wd) : Wd := Cp Pm a b (t4 (tgR r) (chid 0) (chid 1) (chid 2))
structure Uses : Prop where
  n2 : ∀ a b, o.H 69 [a, b] = Ct Pm chid 2 a b
  n3 : ∀ a b, o.H 70 [a, b] = Ct Pm chid 1 a b
  lf : ∀ a b c d, o.H DomainTagNumber.leaf [a, b, c, d] = Ct Pm chid 29 (Ct Pm chid 30 a b) (Ct Pm chid 31 c d)
  rc : ∀ a b (f l m : ℕ), f < 2 ^ 24 → l < 2 ^ 24 → m < 2 ^ 24 → o.H 71 [a, (val o).pk (.ofNat f) (.ofNat l) (.ofNat m) 0, b] = Cp Pm a b (t4 (tgR 0) f l m)
  fin : ∀ x j, o.H DomainTagNumber.fin [emb x, (val o).n j] = emb (finB x j)
  lt : ∀ x y, key (2 ^ 29) x < key (2 ^ 29) y → o.lt x y = true
/-- what the BLAKE3 side gives on the 32 rows R of a read -/
def B3ok (R : ℕ → Rw') : Prop := (∀ r < 32, Bl (fun i => R r (265 + i)) 256) ∧ ∀ a b : ℕ, a < 2 ^ 16 → b < 2 ^ 16 → (∀ r < 32, R r 539 = a ∧ R r 540 = b) →
  ∃ x, w (embB fun q => R 0 (239 + wbit q)) = emb x ∧ wA (R 29) 248 = emb (finB x (.ofNat (a + 65536 * b)))
def kid (c : Rw') : Wd := if c 545 = 1 then w c else wA c 10
def rdOf (R : ℕ → Rw') (go : Bool) : Row Wd U Bool :=
  ⟨[w (R 0), w (R 30), wA (R 30) 10, w (R 31), wA (R 31) 10, wA (R 0) 530], [.ofNat (pkN (bt (R 30) 24) 24), .ofNat (pkN (bt (R 30) 0) 16 + 65536 * pkN (bt (R 30) 16) 8), .ofNat (pkN (fun i => R 0 (257 + i)) 8)],
   (range 25).map fun k => if k = 0 then R 0 542 = 1 else if k < 3 then R 30 (313 + k) = 1 else if k = 3 then go else if k < 17 then R (26 - 2 * (k - 3)) 544 = 1 else bt (R 30) 51 (k - 17) = 1,
   (range 28).map fun i => (R (28 - i) 545 ≠ 1, if R (28 - i) 545 = 1 then wA (R (28 - i)) 10 else w (R (28 - i)))⟩
variable {Pm chid pv o}
theorem rd_b (R go) {k} (l : k < 25) : (rdOf R go).b (val o) k = if k = 0 then decide (R 0 542 = 1) else if k < 3 then decide (R 30 (313 + k) = 1) else if k = 3 then go else if k < 17 then decide (R (26 - 2 * (k - 3)) 544 = 1) else decide (bt (R 30) 51 (k - 17) = 1) := by
  simp only [Row.b, rdOf, getD_eq_getElem?_getD, getElem?_map, getElem?_range l, Option.map_some, Option.getD_some]
theorem rd_pr (R go) {i} (l : i < 28) : pr ((rdOf R go).st (val o) i) (kid (R (28 - i))) = [w (R (28 - i)), wA (R (28 - i)) 10] := by
  simp only [Row.st, rdOf, getD_eq_getElem?_getD, getElem?_map, getElem?_range l, Option.map_some, Option.getD_some, pr, kid]; by_cases e : R (28 - i) 545 = 1 <;> simp [e]
theorem const {f : ℕ → Z} {a} : ∀ {b}, a ≤ b → (∀ r, a ≤ r → r < b → f (r + 1) = f r) → f b = f a
  | 0, l, _ => by rw [Nat.le_zero.1 l]
  | b + 1, l, h => by by_cases e : a = b + 1; rw [e]; rw [h b (by omega) (by omega), const (by omega) fun r u v => h r u (by omega)]
/-- one read; R 32 is the row after -/
theorem read_ok {P : Par} (u : Uses Pm chid o) {R : ℕ → Rw'} {fi la : Prop} [Decidable fi] [Decidable la] (hp : ∀ r < 32, P2 Pm (R r)) (hb : B3ok R)
    (h : ∀ r < 32, ∀ x ∈ histR chid pv r (ind (fi ∧ r = 0)) (ind (la ∧ r = 31)) (ind (¬ (la ∧ r = 31))) (R r) (R (r + 1)), x = 0) (go) : let y := rdOf R go; let A := val o; let g := finOf A P true (y.w A 5) (y.n A 1)
    (y.Wid o ∧ (R 0 20 = tgR 0 → outW (R 0) = o.H 71 (y.rec2 A 13)) ∧ (R 0 542 = 1 → o.lt (y.gap A 0) g = true ∧ o.lt g (y.gap A 1) = true)) ∧
    (R 32 20 = tgR 0 ∧ (R 31 341 = 1 → R 0 542 = 1) ∧ (¬ la → (R 31 341 = 1 → wA (R 32) 530 = wA (R 0) 530) ∧ (R 32 542 = 1 → (if R 31 341 = 1 then w (R 0) else w pv) = outW (R 32)) ∧ R 32 543 = R 31 543)) ∧
    (fi → R 0 20 = tgR 0 ∧ (R 0 542 = 1 → w pv = outW (R 0)) ∧ pk (fun j => pv (90 + j)) 8 = R 0 543) ∧ (la → R 31 543 = 0) ∧
    (R 0 543 = pk (bt (R 30) 59) 8 ∧ R 31 543 = pk (fun j => bt (R 30) 59 j * (1 - bt (R 30) 51 j)) 8) ∧
    ∀ j < 8, bt (R 30) 51 j = 1 → R 0 542 = 1 ∧ wA (R 0) 530 = wA pv (10 + 10 * j) ∧ (pkN (bt (R 30) 24) 24 : ℕ) = pv (19 + 10 * j) := by
  intro y A g
  simp only [histR, histK, cmpK, forall_mem_append, forall_mem_cons, forall_mem_flatMap, forall_mem_map, mem_range, mem_filter, not_mem_nil, false_imp_iff, implies_true, and_true, imp_and, forall_and, and_assoc] at h
  obtain ⟨p9, p19, bh, bg, bl, g1, g2, g3, ho, ev, h26, cp, gi, gj, t1, t2, t3, f1, f2, f3, f4, w1, w2, w3, rg, k1, k2, k3, k4, k5, k6, k7, k8, u1, u2, c1, c2, c3, c4, c5, c6, e1, e2, e3, m1, m2, m3, m4⟩ := h
  have bb : ∀ r < 32, ∀ a n, a + n ≤ 256 → Bl (bt (R r) a) n := fun r l a n q i v => by have := hb.1 r l (a + i) (by omega); simpa only [bt, Nat.add_assoc] using this
  have H0 : ∀ r, 26 ≤ r → r < 32 → R r 544 = 0 := fun r a b => by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases e : r + 1 = 26
      · have := h26 26 (by omega); rw [e]; simpa [ind] using this
      · have := ho r (by omega); simpa [ind, ih (by omega) (by omega), show r ≠ 31 by omega] using this
  have rg : ∀ r < 32, ∀ i < 13, R r (530 + i) = R 0 (530 + i) := fun r l i m => const (f := fun r => R r (530 + i)) (Nat.zero_le _) fun r _ v => by
    have := rg r (by omega) i m; simpa [ind, show r ≠ 31 by omega, sub_eq_zero] using this
  have lv := fun r l => rg r l 12 (by omega)
  have C : ∀ r < 31, R r 544 = 0 → outW (R (r + 1)) = Ct Pm chid (r + 1) (w (R (r + 1))) (wA (R (r + 1)) 10) := fun r l e => by
    have a := t1 r (by omega); have b := fun i => t3 r (by omega) i
    simp only [ind, e, show r ≠ 31 by omega, ite_false, sub_zero, one_mul, sub_eq_zero, Nat.mod_eq_of_lt (show r + 1 < 32 by omega)] at a b
    rw [row_C (hp _ (by omega)) (p9 _ (by omega)) (p19 _ (by omega)), tagOf, a, b 0 (by omega), b 1 (by omega), b 2 (by omega)]; rfl
  have K : ∀ r < 30, R r 544 = 0 → kid (R r) = outW (R (r + 1)) := fun r l e => by
    have a := gi r (by omega); simp only [ind, e, show r ≠ 31 by omega, show r ≠ 30 by omega, ite_false] at a
    unfold kid; obtain z | z := bool (bg r (by omega)) <;> simp only [z, zero_ne_one, ite_true, ite_false] at a ⊢ <;> exact w_congr fun i v => by linear_combination -a i v
  have S : ∀ r < 31, R r 544 = 1 → kid (R r) = kid (R (r + 1)) := fun r l e => by
    have a := g1 r (by omega); have b := g2 r (by omega); have c := cp r (by omega); rw [e] at a b c; rw [mul_one] at a b
    simp only [kid, a, b, zero_ne_one, ite_false]; exact w_congr fun i v => by linear_combination -c (10 + i) ⟨by omega, by simp; omega⟩
  have Y : ∀ l ≤ 14, y.y A l = kid (R (28 - 2 * l)) := fun l => by
    induction l with
    | zero =>
      intro _; show o.H DomainTagNumber.leaf [w (R 30), wA (R 30) 10, w (R 31), wA (R 31) 10] = kid (R 28)
      have a : kid (R 29) = w (R 29) := if_pos (by have := g3 29 (by omega); simpa [ind, sub_eq_zero] using this)
      have z : R 30 545 = 0 := by have := g3 30 (by omega); simpa [ind] using this
      have b : outW (R 31) = wA (R 29) 10 := w_congr fun i v => by
        have s := gi 30 (by omega) i v; have t := gj 29 (by omega) i v; simp only [ind, z, H0 30 (by omega) (by omega), Nat.reduceEqDiff, ite_true, ite_false] at s t; linear_combination s + t
      rw [u.lf, ← C 29 (by omega) (H0 _ (by omega) (by omega)), ← C 30 (by omega) (H0 _ (by omega) (by omega)), ← K 29 (by omega) (H0 _ (by omega) (by omega)), a, b, ← C 28 (by omega) (H0 _ (by omega) (by omega)), K 28 (by omega) (H0 _ (by omega) (by omega))]
    | succ l ih =>
      intro q; have ih := ih (by omega)
      have e : R (26 - 2 * l + 1) 544 = R (26 - 2 * l) 544 := by
        have := ev (26 - 2 * l) (by omega); by_cases c : 26 - 2 * l = 0
        · rw [ind, ind, if_pos c, if_neg (by omega)] at this; linear_combination -this
        · rw [ind, ind, if_neg c, if_pos (by omega)] at this; linear_combination -this
      have a1 : 28 - 2 * (l + 1) = 26 - 2 * l := by omega
      have a2 : 28 - (2 * l + 1) = 26 - 2 * l + 1 := by omega
      have a3 : 28 - 2 * l = 26 - 2 * l + 1 + 1 := by omega
      have up : R (26 - 2 * l) 544 = 0 → y.up A l (y.y A l) = kid (R (26 - 2 * l)) := fun z => by
        have x2 : ∀ a b, Ct Pm chid 2 a b = Ct Pm chid (26 - 2 * l + 1 + 1) a b := fun a b => by unfold Ct; rw [show tgR (26 - 2 * l + 1 + 1) = tgR 2 by unfold tgR; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl]
        have x1 : ∀ a b, Ct Pm chid 1 a b = Ct Pm chid (26 - 2 * l + 1) a b := fun a b => by unfold Ct; rw [show tgR (26 - 2 * l + 1) = tgR 1 by unfold tgR; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl]
        rw [up2_eq, ih, rd_pr _ _ (by omega), u.n2, a3, x2, ← C _ (by omega) (e ▸ z), ← K _ (by omega) (e ▸ z), ← a2, rd_pr _ _ (by omega), u.n3, a2, x1, ← C _ (by omega) z, K _ (by omega) z]
      rw [Row.y, a1]; split
      · subst l; exact up (H0 26 (by omega) (by omega))
      · rw [rd_b _ _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 3 + l - 3 = l by omega]
        obtain z | z := bool (bh (26 - 2 * l) (by omega))
        · rw [decide_eq_false (by rw [z]; exact zero_ne_one)]; exact up z
        · rw [decide_eq_true z, S _ (by omega) z, S _ (by omega) (e ▸ z), ← a3]; exact ih
  have l1 := pkN_lt (bt (R 30) 0) 16; have l2 := pkN_lt (bt (R 30) 16) 8; have l3 := pkN_lt (bt (R 30) 24) 24; have l4 := pkN_lt (fun i => R 0 (257 + i)) 8
  have w1 := w1 30 (by omega); have w2 := w2 30 (by omega); have w3 := w3 30 (by omega); have f1 := f1 0 (by omega); have f2 := f2 0 (by omega); have f3 := f3 0 (by omega); have f4 := f4 0 (by omega)
  have k1 := k1 0 (by omega); have k2 := k2 0 (by omega); have k4 := k4 31 (by omega); have k5 := k5 0 (by omega); have k6 := k6 31 (by omega); have k9 := k7 29 (by omega); have k7 := k7 30 (by omega); have k8 := k8 30 (by omega)
  have u1 := u1 30 (by omega); have u2 := u2 31 (by omega); have c1 := c1 31 (by omega); have c2 := c2 31 (by omega); have c3 := c3 31 (by omega); have c4 := c4 31 (by omega); have c5 := c5 31 (by omega); have c6 := c6 31 (by omega)
  have e1 := e1 30 (by omega); have e2 := e2 30 (by omega); have e3 := e3 30 (by omega); have m1 := m1 0 (by omega); have m2 := m2 31 (by omega); have m3 := m3 30 (by omega); have m5 := m4 30 (by omega); have m6 := m4 31 (by omega)
  have k0 := k3 30 (by omega); have t1 := t1 31 (by omega); have t2 := t2 0 (by omega)
  simp only [ind, ite_true, ite_false, Nat.reduceEqDiff, and_true, and_false, not_false_eq_true, one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, sub_self, sub_zero, Nat.reduceAdd, Nat.reduceMod, H0 31 (by omega) (by omega)] at w1 w2 w3 f1 f2 f3 f4 k0 k1 k2 k4 k5 k6 k7 k8 k9 u1 u2 c1 c2 c3 c4 c5 c6 e1 e2 e3 m1 m2 m3 m5 m6 t1 t2
  rw [pk_cast (bb 30 (by omega) _ _ (by omega)), sub_eq_zero] at w1 w2 w3; rw [pk_cast fun i v => bool (f4 i v), sub_eq_zero] at f3
  have r9 := fun r l => (rg r l 9 (by omega)).trans ((rg 30 (by omega) 9 (by omega)).symm.trans w1.symm)
  have r10 := fun r l => (rg r l 10 (by omega)).trans ((rg 30 (by omega) 10 (by omega)).symm.trans w2.symm)
  have pv30 : ∀ i < 9, R 30 (521 + i) = R 0 i := fun i m => (const (f := fun r => R r (521 + i)) (Nat.zero_le _) fun r _ v => by
    have := k3 r (by omega) i m; simpa [ind, show r ≠ 31 by omega, show r ≠ 30 by omega, sub_eq_zero] using this).trans (sub_eq_zero.1 (k2 i m))
  refine ⟨⟨by simp only [Row.Wid, Row.n, y, rdOf, getD_cons_succ, getD_cons_zero, UInt64.toNat_ofNat']; omega, fun t => ?_, fun e => ?_⟩, ⟨sub_eq_zero.1 t1, fun e => ?_, fun n => ⟨fun e => w_congr fun i v => ?_, fun e => ?_, ?_⟩⟩,
    fun n => ⟨?_, fun e => w_congr fun i v => ?_, ?_⟩, fun n => by simpa [n] using m2, ⟨?_, sub_eq_zero.1 m5⟩, fun j l e => ⟨?_, w_congr fun i v => ?_, ?_⟩⟩
  · have z : kid (R 0) = wA (R 0) 10 := if_neg (by have := g3 0 (by omega); simp [ind] at this; rw [this]; exact zero_ne_one)
    have a : R 0 21 = (pkN (bt (R 30) 0) 16 + 65536 * pkN (bt (R 30) 16) 8 : ℕ) := by push_cast; linear_combination f1 + r9 0 (by omega) + 65536 * r10 0 (by omega)
    have b : R 0 22 = (pkN (bt (R 30) 24) 24 : ℕ) := by linear_combination f2 - w3 - rg 30 (by omega) 11 (by omega)
    rw [Row.rec2, Y 14 (by omega), z, row_C (hp 0 (by omega)) (p9 0 (by omega)) (p19 0 (by omega)), tagOf, t, a, b, ← f3]; exact (u.rc _ _ _ _ _ (by omega) l3 (by omega)).symm
  · obtain ⟨x, x1, x2⟩ := hb.2 _ _ l1 (Nat.lt_trans l2 (by decide)) fun r l => ⟨r9 r l, r10 r l⟩
    have a : g = wA (R 29) 248 := by rw [x2, ← u.fin, ← x1, (w_congr fun i v => sub_eq_zero.1 (k1 i v) : w (embB _) = wA (R 0) 530)]; rfl
    have b : ∀ i < 9, (toF (R 29 (248 + i))).1 < 2 ^ 29 := fun i v => by
      have := congrFun x2 ⟨i, by omega⟩; simp only [wA, w, emb, embN, v, ite_true] at this; rw [this]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (Nat.mod_lt _ (by decide))
    have e' := (lv 31 (by omega)).trans e; rw [e'] at c2 c3 c5 c6
    have G : ∀ lo hi : ℕ → Z, (∀ i < 9, R 31 (239 + i) = R 29 (248 + i) - lo i ∧ R 31 (248 + i) = hi i - R 29 (248 + i)) → o.lt (w lo) g = true ∧ o.lt g (w hi) = true := fun lo hi q => a ▸
      ⟨u.lt _ _ (cmp_ok (fun i v => (q i v).1) (bb 31 (by omega) 0 _ (by omega)) (bb 31 (by omega) 18 _ (by omega)) c1 (sub_eq_zero.1 c2) c3 (.inl b)),
       u.lt _ _ (cmp_ok (fun i v => (q i v).2) (bb 31 (by omega) 9 _ (by omega)) (bb 31 (by omega) 47 _ (by omega)) c4 (sub_eq_zero.1 c5) c6 (.inr b))⟩
    obtain ⟨i, l, z, n⟩ := onehot (f := bt (R 30) 48) (n := 3) (by decide) (bb 30 (by omega) _ _ (by omega)) (by simp only [sm, bt]; linear_combination u1)
    have n0 := n 0 (by omega); have n1 := n 1 (by omega); have n2 := n 2 (by omega)
    simp only [Row.gap, y, rd_b R go (show 1 < 25 by omega), rd_b R go (show 2 < 25 by omega), A]
    interval_cases i <;> simp only [bt, Nat.reduceAdd, ne_eq, Nat.reduceEqDiff, not_false_eq_true, forall_const, not_true, false_imp_iff] at z n0 n1 n2 <;>
      simp only [z, n0, n1, n2, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, ite_true, ite_false, zero_ne_one, decide_true, decide_false] at k7 k8 ⊢
    · exact G (R 30) (fun i => R 30 (10 + i)) fun i v => ⟨by linear_combination k8 i v + k9 i v, by linear_combination k7 i v - k9 i v⟩
    · exact G (fun i => R 30 (10 + i)) (R 31) fun i v => ⟨by linear_combination k8 i v + k9 i v, by linear_combination k7 i v - k9 i v⟩
    · exact G (R 31) (fun i => R 31 (10 + i)) fun i v => ⟨by linear_combination k8 i v + k9 i v, by linear_combination k7 i v - k9 i v⟩
  · rw [e] at u2; linear_combination -u2 - lv 31 (by omega)
  · have := k6 i v; rw [if_pos n, e] at this; linear_combination this + rg 31 (by omega) i (by omega)
  · obtain z | z := hb.1 31 (by omega) 76 (by omega) <;> simp only [Nat.reduceAdd] at z <;> simp only [z, e, if_pos n, zero_ne_one, ite_true, ite_false] at k0 k4 ⊢ <;> refine w_congr fun i v => ?_
    · linear_combination -k0 i v - k4 i v
    · linear_combination -k0 i v - k4 i v - pv30 i v
  · rw [if_pos n] at m6; linear_combination m6
  · rw [if_pos n] at t2; linear_combination t2
  · have := k5 i v; rw [if_pos n, e] at this; linear_combination -this
  · rw [if_pos n] at m1; linear_combination m1
  · rw [sub_eq_zero.1 m3]; exact (const (f := fun r => R r 543) (Nat.zero_le 30) fun r _ v => by have := m4 r (by omega); simpa [ind, show r ≠ 31 by omega, show r ≠ 30 by omega, sub_eq_zero] using this).symm
  · have := e1 j l; rw [e] at this; linear_combination -this - lv 30 (by omega)
  · have := e2 j l i v; rw [e] at this; linear_combination this - rg 30 (by omega) i (by omega)
  · have := e3 j l; rw [e] at this; linear_combination this + w3
/-- the 33 rows seen by read j of n -/
def win (T : ℕ → Rw') (n j r : ℕ) : Rw' := T ((32 * j + r) % (32 * n))
/-- rows satisfied, and what pay owes (lo a number below p, use a bit; words end in 0) => n short reads are true on (hist, ports) -/
theorem hist_rows {P : Par} (hP : P.Ok) (u : Uses Pm chid o) {n} (n0 : 0 < n) {T : ℕ → Rw'} (hp : ∀ r < 32 * n, P2 Pm (T r)) (hb : ∀ j < n, B3ok (win T n j))
    (h : ∀ r < 32 * n, ∀ x ∈ histR chid pv (r % 32) (ind (r = 0)) (ind (r + 1 = 32 * n)) (ind (¬ r + 1 = 32 * n)) (T r) (T ((r + 1) % (32 * n))), x = 0)
    {lo : ℕ → U} {us : ℕ → Bool} (ow : ∀ j < 8, (lo j).toNat < p ∧ pv (19 + 10 * j) = (lo j).toNat ∧ pv (90 + j) = ind (us j)) :
    ∃ rs, Rd o P 13 8 n (w pv) ((range 8).map fun j => ⟨[wA pv (10 + 10 * j)], [lo j], [us j], []⟩) rs := by
  let go (j : ℕ) : Bool := 0 < j ∧ win T n (j - 1) 31 341 = 1
  let y (j : ℕ) := rdOf (win T n j) (go j)
  have ic : ∀ {a b : Prop} [Decidable a] [Decidable b], (a ↔ b) → ind a = ind b := fun e => if_congr e rfl rfl
  have F := fun j (l : j < n) => read_ok (P := P) (pv := pv) (fi := j = 0) (la := j + 1 = n) u (R := win T n j) (fun r _ => hp _ (Nat.mod_lt _ (by omega))) (hb j l) (fun r m => by
    have := h (32 * j + r) (by omega)
    rw [show (32 * j + r) % 32 = r by omega, ic (b := j = 0 ∧ r = 0) (by omega), ic (a := _ + 1 = _) (b := j + 1 = n ∧ r = 31) (by omega), ic (a := ¬ _) (b := ¬ (j + 1 = n ∧ r = 31)) (by omega)] at this
    unfold win; rw [Nat.mod_eq_of_lt (show 32 * j + r < 32 * n by omega)]; exact this) (go j)
  have nx : ∀ j, win T n j 32 = win T n (j + 1) 0 := fun j => rfl
  have b0 : ∀ j, (y j).b (val o) 0 = decide (win T n j 0 542 = 1) := fun j => rd_b _ _ (by omega)
  have b3 : ∀ j, (y j).b (val o) 3 = go j := fun j => rd_b _ _ (by omega)
  have bx : ∀ j, ∀ k < 8, (y j).b (val o) (13 + 4 + k) = decide (bt (win T n j 30) 51 k = 1) := fun j k l => by
    rw [rd_b _ _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show 13 + 4 + k - 17 = k by omega]
  have run : ∀ k j lv a b, j + k = n → (0 < j → lv = (y (j - 1)).b (val o) 0 ∧ a = w (win T n (j - 1) 0) ∧ b = wA (win T n (j - 1) 0) 530) → P.ok (runsBlind (val o) P true 13 (w pv) lv a b ((range' j k).map y)) = true := fun k => by
    induction k with
    | zero => exact fun _ _ _ _ _ _ => rfl
    | succ k ih =>
      intro j lv a b e q; refine (runsBlind_cons o true 13 hP ..).2 ⟨?_, ih (j + 1) _ _ _ (by omega) fun _ => ⟨rfl, rfl, rfl⟩⟩
      obtain ⟨⟨-, f1, f2⟩, -, f3, -⟩ := F j (by omega); rw [b0, b3]; simp only [go, decide_eq_true_eq]
      cases j with
      | zero => exact ⟨fun c => absurd c.1 (by omega), fun c => ⟨by rw [if_neg (by omega), (f3 rfl).2.1 c]; exact f1 (f3 rfl).1, f2 c⟩⟩
      | succ j =>
        obtain ⟨rfl, rfl, rfl⟩ := q (by omega); obtain ⟨-, ⟨g1, g2, g3⟩, -⟩ := F j (by omega); obtain ⟨g3, g4, -⟩ := g3 (by omega)
        simp only [Nat.add_sub_cancel, Nat.zero_lt_succ, true_and, b0, decide_eq_true_eq]
        exact ⟨fun c => ⟨g2 c, g3 c⟩, fun c => ⟨(g4 c).trans (f1 g1), f2 c⟩⟩
  have bb : ∀ j < n, ∀ a, a + 8 ≤ 256 → Bl (bt (win T n j 30) a) 8 := fun j l a q i v => by simpa only [bt, Nat.add_assoc] using (hb j l).1 30 (by omega) (a + i) (by omega)
  have bm : ∀ j < n, Bl (fun k => bt (win T n j 30) 59 k * (1 - bt (win T n j 30) 51 k)) 8 := fun j l i v => by
    obtain a | a := bb j l 59 (by omega) i v <;> obtain b | b := bb j l 51 (by omega) i v <;> simp [a, b]
  refine ⟨(range' 0 n).map y, rfl, forall_mem_map.2 fun _ _ => rfl, by simp, (inner2_iff o true 13 hP ..).2 ⟨⟨forall_mem_map.2 fun j m => (F j (by simpa using m)).1.1, run n 0 _ _ _ (by omega) nofun⟩, fun z m => ?_⟩⟩
  obtain ⟨z, k⟩ := z; obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 (mem_zipIdx_iff_getElem?.1 m); simp only [getElem_map, getElem_range, length_map, length_range] at l e; subst e
  refine ⟨fun (c : us k = true) => Classical.byContradiction fun N => ?_, forall_mem_map.2 fun j m c => ?_⟩
  · have N : ∀ j < n, bt (win T n j 30) 51 k = 0 := fun j v => (bb j v 51 (by omega) k l).resolve_right fun e => N ⟨_, mem_map_of_mem (by simpa using v), (bx j k l).trans (decide_eq_true e)⟩
    have ub : Bl (fun j => pv (90 + j)) 8 := fun i s => by
      show pv (90 + i) = 0 ∨ pv (90 + i) = 1
      rw [(ow i s).2.2, ind]; split; exact .inr rfl; exact .inl rfl
    have I : ∀ j < n, bt (win T n j 30) 59 k = 1 := fun j => by
      induction j with
      | zero => exact fun v => pk_inj (f := fun j => pv (90 + j)) (by omega) ub (bb 0 v _ (by omega)) (((F 0 v).2.2.1 rfl).2.2.trans (F 0 v).2.2.2.2.1.1) l ((ow k l).2.2.trans (if_pos c))
      | succ j ih => exact fun v => pk_inj (by omega) (bm j (by omega)) (bb _ v _ (by omega)) ((F j (by omega)).2.2.2.2.1.2.symm.trans ((((F j (by omega)).2.1.2.2 (by omega)).2.2.symm).trans (F _ v).2.2.2.2.1.1)) l (by simp only [ih (by omega), N j (by omega), sub_zero, one_mul])
    have v : n - 1 < n := by omega
    exact zero_ne_one (pk_inj (g := fun _ => 0) (by omega) (bm _ v) (fun _ _ => .inl rfl) ((F _ v).2.2.2.2.1.2.symm.trans (((F _ v).2.2.2.1 (by omega)).trans (pk_zero 8).symm)) l (by simp only [I _ v, N _ v, sub_zero, one_mul]))
  · obtain ⟨a, b, e⟩ := (F j (by simpa using m)).2.2.2.2.2 k l (of_decide_eq_true ((bx j k l).symm.trans c))
    refine ⟨(b0 j).trans (decide_eq_true a), b, ?_⟩
    show UInt64.ofNat _ = lo k
    rw [cast_inj (Nat.lt_trans (pkN_lt ..) (by decide)) (ow k l).1 (e.trans (ow k l).2.1), UInt64.ofNat_toNat]
theorem H0_two {β} (M : Mode Wd β) {t} (x : M.pub t = true) (y : t ≠ 64) (z : t ≠ 71) (a b) : M.H0 t [a, b] = M.C a b (M.τ t 65) := by simp [Mode.H0, Mode.plan, x, y, z, Mode.ch, Mode.G]
theorem H0_lf {β} (M : Mode Wd β) (x : M.pub 64 = true) (a b c d) : M.H0 64 [a, b, c, d] = M.C (M.C a b (M.τ 64 129)) (M.C c d (M.τ 64 129)) (M.τ 64 130) := by simp [Mode.H0, Mode.plan, x, Mode.G]
theorem H0_rc {β} (M : Mode Wd β) (x : M.pub 71 = true) (a b) {n y} (e : M.wid n = some y) : M.H0 71 [a, n, b] = M.C a b (Mode.tg 71 65, y) := by simp [Mode.H0, Mode.plan, x, e, Mode.G]
/-- instance oM (any alg, by Uses.withAlg) on the compression of the rows -/
theorem uses_M (net chw) : let q := fun i => toZ (emb chw (.ofNat 10 i)); let o := oM net chw (Cp Pm) (key (2 ^ 29))
    Uses Pm q o ∧ ∀ a b, ls o a b = Cp Pm a b (t4 ((1034 + 1 + 2048 * 65 : ℕ) : Z) (q 0) (q 1) (q 2)) := by
  intro q o
  have f := (fitM_ops net chw (Cp Pm)).H
  have τ : ∀ t j, (modeM net chw (Cp Pm)).τ t j = t4 ((t + 1 + 2048 * j : ℕ) : Z) (q 0) (q 1) (q 2) := fun t j => by rw [t4, toF_cast]; rfl
  have lt : ∀ k : Wd → ℕ, ∀ x y, k x < k y → (oM net chw (Cp Pm) k).lt x y = true := fun k x y => decide_eq_true
  refine ⟨⟨fun a b => ?_, fun a b => ?_, fun a b c d => ?_, fun a b g l m x y z => ?_, fun x j => ?_, lt _⟩, fun a b => ?_⟩
  · rw [f _ _ (by omega), H0_two _ (by simp [modeM]) (by omega) (by omega), τ]; rfl
  · rw [f _ _ (by omega), H0_two _ (by simp [modeM]) (by omega) (by omega), τ]; rfl
  · rw [f 64 _ (by omega), H0_lf _ (by simp [modeM]), τ, τ]; rfl
  · have e : wid (emb ⟨.ofNat g, .ofNat l, .ofNat m, 0⟩) = some (fp g, fp l, fp m) := by
      simp only [wid, byte_emb, un_emb, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show g < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega)]; exact if_pos ⟨trivial, by omega, by omega, by omega, trivial⟩
    rw [pkM, f _ _ (by omega), H0_rc _ (by simp [modeM]) _ _ e]; simp only [t4, tgR, toF_cast]; rfl
  · have e : (val o).n j = emb ⟨j, 0, 0, 0⟩ := pkM ..
    rw [e]; show (if byte (emb x) then emb (finB (un (emb x)) (un (emb ⟨j, 0, 0, 0⟩)).a) else _) = _; rw [byte_emb, un_emb, un_emb]; rfl
  · rw [ls, f 1034 _ (by omega), H0_two _ (by simp [modeM]) (by omega) (by omega), τ]; rfl
theorem Uses.withAlg {β} (u : Uses Pm chid o) (N : Mode Wd β) : Uses Pm chid (withAlg o N) := ⟨u.n2, u.n3, u.lf, u.rc, u.fin, u.lt⟩
end LedgerRules.TenWordLedger
#print axioms LedgerRules.TenWordLedger.hist_rows
#print axioms LedgerRules.TenWordLedger.uses_M
