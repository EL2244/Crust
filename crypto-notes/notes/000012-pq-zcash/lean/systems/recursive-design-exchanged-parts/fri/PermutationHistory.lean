import Dials
/-! The history table of modeP (D = 12). Rows satisfied => the short reads hold. -/
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.TenWordLedger
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows
def cmpP (s15 s30 : Z) (c n : Rw') (j : ℕ) (u v : ℕ → Z) : List Z := let q := bt n (9 * j); let x := sm (fun i => u i * q i) 9; let y := sm (fun i => v i * q i) 9
  (range 8).map (fun i => s30 * sm q (i + 1) * (u (i + 1) - v (i + 1))) ++ [s30 * (sm q 9 - c 260), s30 * (x - n (283 + 3 * j)), s30 * (y - x - c 260 - n (283 + (3 * j + 1))), s30 * (y + c 260 + n (283 + (3 * j + 2))),
    s15 * (c (283 + 3 * j) + c (283 + (3 * j + 1)) + c (283 + (3 * j + 2)) + c (265 + 2 * j) + c (265 + (2 * j + 1)) - c 260 * 32511)]
def st0 (i : ℕ) : ℕ := if i < 6 then 0 else if i < 8 then 7 else 23
def histPK (rec : Z) (chid pv s : ℕ → Z) (so st first last tr : Z) (c n : Rw') : List Z :=
  [c 9, c 19, c 262 * (c 262 - 1), c 263 * (c 263 - 1), c 260 * (c 260 - 1), c 264 * (c 264 - 1)] ++
  ((range 18).map (fun i => (s 31 + ind (i < 16) * s 5 + ind (i < 4) * s 15 + ind (9 ≤ i ∧ i < 12) * s 29) * (c (265 + i) * (c (265 + i) - 1))) ++
  ([c 263 * c 262, n 263 * c 262, (s 0 + s 29 + s 30 + s 31) * c 263 + s 28 * (c 263 - 1), (1 - s 31) * n 262 * (1 - c 262), s 26 * c 262, s 0 * (1 - c 262) + so * (c 262 - n 262)] ++
  (((range 24).filter (· % 10 ≠ 9)).map (fun i => (n i - c i) * c 262) ++
  ((range 9).flatMap (fun i => [(1 - s 30 - s 31 - c 262) * (n (215 + i) + n i) - c 263 * c i - (1 - s 29 - s 30 - s 31 - c 262 - c 263) * c (10 + i) - s 29 * c (265 + i), s 28 * (n (265 + i) - c (10 + i))]) ++
  ([(1 - c 262) * (n 20 - st), first * (c 20 - rec)] ++ ((range 3).flatMap (fun i => [(1 - c 262 - s 31) * (n (21 + i) - chid i), s 0 * (c (21 + i) - c (257 + i))]) ++
  ((range 13).map (fun i => (1 - s 31) * (n (248 + i) - c (248 + i))) ++
  ((range 9).flatMap (fun i => [(1 - s 31) * ((n (283 + i) - 2 * c (283 + i)) * (n (283 + i) - 2 * c (283 + i) - 1)), s (st0 i) * c (283 + i)]) ++ ((range 3).map (fun i => s 31 * (c (283 + (6 + i)) - c (248 + (9 + i)))) ++
  ((range 9).flatMap (fun i => [s 31 * (c i - c (248 + i)) + s 0 * (c (239 + i) - c i), s 31 * (c (10 + i) - if i = 0 then c 257 else 0),
    (1 - s 30 - s 31) * (n (239 + i) - c (239 + i)) + s 30 * (n (239 + i) - pv i - (c (239 + i) - pv i) * n 264),
    tr * s 31 * n 260 * (n (215 + i) + n i - c (239 + i)), first * c 260 * (c (215 + i) + c i - pv i), tr * s 31 * c 264 * (n (248 + i) - c (248 + i)),
    s 29 * (c 274 * c i + c 275 * c (10 + i) + c 276 * n i - n (265 + i)), s 29 * (c 274 * c (10 + i) + c 275 * n i + c 276 * n (10 + i) - n (274 + i))]) ++
  ([s 29 * (c 274 + c 275 + c 276 - 1), s 31 * c 264 * (1 - c 260)] ++ (cmpP (s 15) (s 30) c n 0 (fun i => c (265 + i)) (fun i => n (215 + i) + n i) ++ (cmpP (s 15) (s 30) c n 1 (fun i => n (215 + i) + n i) (fun i => c (274 + i)) ++
  ((range 8).flatMap (fun j => [s 5 * bt c 0 j * (1 - c 260)] ++ ((range 9).map (fun i => s 5 * bt c 0 j * (c (248 + i) - pv (10 + 10 * j + i))) ++ [s 5 * bt c 0 j * (c 258 - pv (19 + 10 * j))])) ++
  [first * (pk (fun j => pv (90 + j)) 8 - c 261), last * c 261, s 5 * (pk (bt c 8) 8 - c 261), tr * (1 - s 5) * (n 261 - c 261) + s 5 * (n 261 - pk (fun j => bt c 8 j * (1 - bt c 0 j)) 8)]))))))))))))))
def tgP (r : ℕ) : Z := ((if r = 0 then 72 + 2048 * 65 else if r = 28 then 65 + 2048 * 130 else if r = 31 then 8 + 2048 * 98 else if 28 < r then 65 + 2048 * 129 else if r % 2 = 0 then 71 + 2048 * 65 else 70 + 2048 * 65 : ℕ) : Z)
def histQ (chid pv : ℕ → Z) (r : ℕ) := histPK (tgP 0) chid pv (fun k => ind (r = k)) (ind (r % 2 = 1 ∧ r < 27)) (tgP ((r + 1) % 32))
variable (Pm : (Fin 24 → Z) → ℕ → Z) (chid pv : ℕ → Z) (o : Ops Wd)
def Cu (r : ℕ) (a b : Wd) : Wd := Cp Pm a b (t4 (tgP r) (chid 0) (chid 1) (chid 2))
structure UsesP : Prop where
  n2 : ∀ a b, o.H 69 [a, b] = Cu Pm chid 1 a b
  n3 : ∀ a b, o.H 70 [a, b] = Cu Pm chid 2 a b
  lf : ∀ a b c d, o.H DomainTagNumber.leaf [a, b, c, d] = Cu Pm chid 28 (Cu Pm chid 29 a b) (Cu Pm chid 30 c d)
  rc : ∀ a b (f l m : ℕ), f < 2 ^ 24 → l < 2 ^ 24 → m < 2 ^ 24 → o.H 71 [a, (val o).pk (.ofNat f) (.ofNat l) (.ofNat m) 0, b] = Cp Pm a b (t4 (tgP 0) f l m)
  fin : ∀ a (f : ℕ), f < 2 ^ 24 → o.H DomainTagNumber.fin [a, (val o).n (.ofNat f)] = Cu Pm chid 31 a (w fun i => if i = 0 then f else 0)
  lt : ∀ x y, key 0 x < key 0 y → o.lt x y = true
def kp (c : Rw') : Wd := if c 263 = 1 then w c else wA c 10
def vl (x : Z) : ℕ := (toF x).1
theorem vl_cast {a : ℕ} (h : a < p) : vl a = a := by rw [vl, toF_cast]; exact Nat.mod_eq_of_lt h
def rdP (R : ℕ → Rw') (go : Bool) : Row Wd U Bool :=
  ⟨[w (R 0), w (R 29), wA (R 29) 10, w (R 30), wA (R 30) 10, wA (R 0) 248], [.ofNat (vl (R 0 258)), .ofNat (vl (R 0 257)), .ofNat (vl (R 0 259))],
   (range 24).map fun k => if k = 0 then R 0 260 = 1 else if k < 3 then R 29 (274 + k) = 1 else if k = 3 then go else if k < 16 then R (25 - 2 * (k - 3)) 262 = 1 else bt (R 5) 0 (k - 16) = 1,
   (range 26).map fun i => (R (27 - i) 263 ≠ 1, if R (27 - i) 263 = 1 then wA (R (27 - i)) 10 else w (R (27 - i)))⟩
variable {Pm chid pv o}
theorem rp_b (R go) {k} (l : k < 24) : (rdP R go).b (val o) k = if k = 0 then decide (R 0 260 = 1) else if k < 3 then decide (R 29 (274 + k) = 1) else if k = 3 then go else if k < 16 then decide (R (25 - 2 * (k - 3)) 262 = 1) else decide (bt (R 5) 0 (k - 16) = 1) := by
  simp only [Row.b, rdP, getD_eq_getElem?_getD, getElem?_map, getElem?_range l, Option.map_some, Option.getD_some]
theorem rp_pr (R go) {i} (l : i < 26) : pr ((rdP R go).st (val o) i) (kp (R (27 - i))) = [w (R (27 - i)), wA (R (27 - i)) 10] := by
  simp only [Row.st, rdP, getD_eq_getElem?_getD, getElem?_map, getElem?_range l, Option.map_some, Option.getD_some, pr, kp]; by_cases e : R (27 - i) 263 = 1 <;> simp [e]
/-- a column that doubles and takes a bit a row -/
theorem dbl {f : ℕ → Z} (h : ∀ r < 31, f (r + 1) - 2 * f r = 0 ∨ f (r + 1) - 2 * f r = 1) (s) : ∀ k, s + k ≤ 31 → ∃ b < 2 ^ k, f (s + k) = 2 ^ k * f s + (b : ℕ)
  | 0, _ => ⟨0, by omega, by simp⟩
  | k + 1, l => by
    obtain ⟨b, u, e⟩ := dbl h s k (by omega); rw [← Nat.add_assoc]; obtain z | z := h (s + k) (by omega)
    · exact ⟨2 * b, by omega, by push_cast; linear_combination z + 2 * e⟩
    · exact ⟨2 * b + 1, by omega, by push_cast; linear_combination z + 2 * e⟩
def Two (a b : Z) : Prop := ∃ x < 2 ^ 15, ∃ y < 2 ^ 16, a = (x : ℕ) ∧ b = (65536 * x + y : ℕ)
theorem cmpP_ok {u v q : ℕ → Z} {a b c a' b' c' k k' : Z} (hq : Bl q 9) (k1 : ∀ i < 8, sm q (i + 1) * (u (i + 1) - v (i + 1)) = 0) (k2 : sm q 9 - 1 = 0) (k3 : sm (fun i => u i * q i) 9 - a' = 0)
    (k4 : sm (fun i => v i * q i) 9 - sm (fun i => u i * q i) 9 - 1 - b' = 0) (k5 : sm (fun i => v i * q i) 9 + 1 + c' = 0) (k6 : a + b + c + k + k' - 1 * 32511 = 0)
    (ta : Two a a') (tb : Two b b') (tc : Two c c') (hk : k = 0 ∨ k = 1) (hk' : k' = 0 ∨ k' = 1) : key 0 (w u) < key 0 (w v) := by
  obtain ⟨i, l, e, z⟩ := onehot (by decide) hq (sub_eq_zero.1 k2)
  have g : ∀ f j, j < 9 → w f (.ofNat 10 j) = toF (f j) := fun f j l => by simp [w, Fin.ofNat, Nat.mod_eq_of_lt (show j < 10 by omega), l]
  refine key_at i l (fun j s t => ?_) ?_
  · have := k1 (j - 1) (by omega); rw [show j - 1 + 1 = j by omega, sm_one (i := i) fun t m => z t (by omega), if_pos s, e, one_mul] at this
    rw [g _ _ t, g _ _ t, sub_eq_zero.1 this]
  · have m : ∀ f : ℕ → Z, sm (fun i => f i * q i) 9 = f i := fun f => by rw [sm_one (i := i) fun t m n => by rw [z t m n, mul_zero], if_pos l, e, mul_one]
    simp only [m] at k3 k4 k5
    obtain ⟨a, a1, x, a2, rfl, rfl⟩ := ta; obtain ⟨b, b1, y, b2, rfl, rfl⟩ := tb; obtain ⟨c, c1, t, c2, rfl, rfl⟩ := tc
    obtain ⟨n, n1, n2⟩ : ∃ n ≤ 2, k + k' = (n : ℕ) := by
      obtain rfl | rfl := hk <;> obtain rfl | rfl := hk'; exacts [⟨0, by omega, by simp⟩, ⟨1, by omega, by simp⟩, ⟨1, by omega, by simp⟩, ⟨2, by omega, by norm_num⟩]
    have h1 := cast_inj (a := a + b + c + n) (b := 32511) (by simp only [p]; omega) (by decide) (by push_cast; linear_combination k6 - n2)
    have h2 : (65536 * a + x + (65536 * b + y) + (65536 * c + t) + 2) % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 (by push_cast at k3 k4 k5 ⊢; linear_combination k5 - k4 - k3))
    have h3 : u i = (65536 * a + x : ℕ) := sub_eq_zero.1 k3
    have h4 : v i = (65536 * a + x + (65536 * b + y) + 1 : ℕ) := by push_cast at k3 k4 ⊢; linear_combination k4 + k3
    have h5 : ∀ s, s % p = 0 → 0 < s → s < 2 * p → s = p := fun s => by simp only [p]; omega
    have h5 := h5 _ h2 (by omega) (by clear h2; simp only [p]; omega); clear h2
    have h6 : ∀ s t, s < t → t < p → ((fp s).1 + 0) % p < ((fp t).1 + 0) % p := fun s t => by simp only [fp, p]; omega
    rw [g _ _ l, g _ _ l, h3, h4, toF_cast, toF_cast]; exact h6 _ _ (by omega) (by omega)
set_option maxHeartbeats 1000000 in
theorem readp_ok {P : Par} (u : UsesP Pm chid o) {R : ℕ → Rw'} {fi la : Prop} [Decidable fi] [Decidable la] (hp : ∀ r < 32, P2 Pm (R r))
    (h : ∀ r < 32, ∀ x ∈ histQ chid pv r (ind (fi ∧ r = 0)) (ind (la ∧ r = 31)) (ind (¬ (la ∧ r = 31))) (R r) (R (r + 1)), x = 0) (go) : let y := rdP R go; let A := val o; let g := finOf A P true (y.w A 5) (y.n A 1)
    (y.Wid o ∧ (R 0 20 = tgP 0 → outW (R 0) = o.H 71 (y.rec2 A 12)) ∧ (R 0 260 = 1 → o.lt (y.gap A 0) g = true ∧ o.lt g (y.gap A 1) = true)) ∧
    (R 32 20 = tgP 0 ∧ (R 31 264 = 1 → R 0 260 = 1) ∧ (¬ la → (R 31 264 = 1 → wA (R 32) 248 = wA (R 0) 248) ∧ (R 32 260 = 1 → (if R 31 264 = 1 then w (R 0) else w pv) = outW (R 32)) ∧ R 32 261 = R 31 261)) ∧
    (fi → R 0 20 = tgP 0 ∧ (R 0 260 = 1 → w pv = outW (R 0)) ∧ pk (fun j => pv (90 + j)) 8 = R 0 261) ∧ (la → R 31 261 = 0) ∧
    (R 0 261 = pk (bt (R 5) 8) 8 ∧ R 31 261 = pk (fun j => bt (R 5) 8 j * (1 - bt (R 5) 0 j)) 8) ∧
    (∀ j < 8, bt (R 5) 0 j = 1 → R 0 260 = 1 ∧ wA (R 0) 248 = wA pv (10 + 10 * j) ∧ R 0 258 = pv (19 + 10 * j)) ∧ ∀ a, a + 8 ≤ 16 → Bl (bt (R 5) a) 8 := by
  intro y A g
  simp only [histQ, histPK, cmpP, forall_mem_append, forall_mem_cons, forall_mem_flatMap, forall_mem_map, mem_range, mem_filter, not_mem_nil, false_imp_iff, implies_true, and_true, imp_and, forall_and, and_assoc] at h
  obtain ⟨p9, p19, bh, bg, bl, bo, bs, g1, g2, g3, ho, h26, ev, cp, gi, gj, t1, t2, t3, f1, rg, d1, d2, w1, k1, k2, k3, k4, k5, k6, k7, k8, u1, u2, c1, c2, c3, c4, c5, c6, b1, b2, b3, b4, b5, b6, e1, e2, e3, m1, m2, m3, m4⟩ := h
  have bb : ∀ r i, (r = 31 ∧ i < 18) ∨ (r = 5 ∧ i < 16) ∨ (r = 15 ∧ i < 4) ∨ (r = 29 ∧ 9 ≤ i ∧ i < 12) → R r (265 + i) = 0 ∨ R r (265 + i) = 1 := fun r i q => bool (by
    have := bs r (by omega) i (by omega); obtain ⟨rfl, q⟩ | ⟨rfl, q⟩ | ⟨rfl, q⟩ | ⟨rfl, q⟩ := q <;> simpa only [ind, q, Nat.reduceEqDiff, and_self, ite_true, ite_false, mul_zero, add_zero, zero_add, one_mul] using this)
  have H0 : ∀ r, 26 ≤ r → r < 32 → R r 262 = 0 := fun r a b => by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases e : r + 1 = 26
      · have := h26 26 (by omega); rw [e]; simpa [ind] using this
      · have := ho r (by omega); simpa [ind, ih (by omega) (by omega), show r ≠ 31 by omega] using this
  have rg : ∀ r < 32, ∀ i < 13, R r (248 + i) = R 0 (248 + i) := fun r l i m => const (f := fun r => R r (248 + i)) (Nat.zero_le _) fun r _ v => by
    have := rg r (by omega) i m; simpa [ind, show r ≠ 31 by omega, sub_eq_zero] using this
  have lv := fun r l => rg r l 12 (by omega)
  have C : ∀ r < 31, R r 262 = 0 → outW (R (r + 1)) = Cu Pm chid (r + 1) (w (R (r + 1))) (wA (R (r + 1)) 10) := fun r l e => by
    have a := t1 r (by omega); have b := fun i => t3 r (by omega) i
    simp only [ind, e, show r ≠ 31 by omega, ite_false, sub_zero, one_mul, sub_eq_zero, Nat.mod_eq_of_lt (show r + 1 < 32 by omega)] at a b
    rw [row_C (hp _ (by omega)) (p9 _ (by omega)) (p19 _ (by omega)), tagOf, a, b 0 (by omega), b 1 (by omega), b 2 (by omega)]; rfl
  have K : ∀ r < 29, R r 262 = 0 → kp (R r) = outW (R (r + 1)) := fun r l e => by
    have a := gi r (by omega); simp only [ind, e, show r ≠ 31 by omega, show r ≠ 30 by omega, show r ≠ 29 by omega, ite_false] at a
    unfold kp; obtain z | z := bool (bg r (by omega)) <;> simp only [z, zero_ne_one, ite_true, ite_false] at a ⊢ <;> exact w_congr fun i v => by linear_combination -a i v
  have S : ∀ r < 31, R r 262 = 1 → kp (R r) = kp (R (r + 1)) := fun r l e => by
    have a := g1 r (by omega); have b := g2 r (by omega); have c := cp r (by omega); rw [e] at a b c; rw [mul_one] at a b
    simp only [kp, a, b, zero_ne_one, ite_false]; exact w_congr fun i v => by linear_combination -c (10 + i) ⟨by omega, by simp; omega⟩
  have Y : ∀ l ≤ 13, y.y A l = kp (R (27 - 2 * l)) := fun l => by
    induction l with
    | zero =>
      intro _; show o.H DomainTagNumber.leaf [w (R 29), wA (R 29) 10, w (R 30), wA (R 30) 10] = kp (R 27)
      have a : kp (R 28) = w (R 28) := if_pos (by have := g3 28 (by omega); simpa [ind, sub_eq_zero] using this)
      have z : R 29 263 = 0 := by have := g3 29 (by omega); simpa [ind] using this
      have b : outW (R 30) = wA (R 28) 10 := w_congr fun i v => by
        have s := gi 29 (by omega) i v; have t := gj 28 (by omega) i v; simp only [ind, z, H0 29 (by omega) (by omega), Nat.reduceEqDiff, ite_true, ite_false] at s t; linear_combination s + t
      rw [u.lf, ← C 28 (by omega) (H0 _ (by omega) (by omega)), ← C 29 (by omega) (H0 _ (by omega) (by omega)), ← K 28 (by omega) (H0 _ (by omega) (by omega)), a, b, ← C 27 (by omega) (H0 _ (by omega) (by omega)), K 27 (by omega) (H0 _ (by omega) (by omega))]
    | succ l ih =>
      intro q; have ih := ih (by omega)
      have e : R (25 - 2 * l + 1) 262 = R (25 - 2 * l) 262 := by
        have := ev (25 - 2 * l) (by omega); rw [ind, ind, if_neg (by omega), if_pos (by omega)] at this; linear_combination -this
      have a1 : 27 - 2 * (l + 1) = 25 - 2 * l := by omega
      have a2 : 27 - (2 * l + 1) = 25 - 2 * l + 1 := by omega
      have a3 : 27 - 2 * l = 25 - 2 * l + 1 + 1 := by omega
      have up : R (25 - 2 * l) 262 = 0 → y.up A l (y.y A l) = kp (R (25 - 2 * l)) := fun z => by
        have x2 : ∀ a b, Cu Pm chid 1 a b = Cu Pm chid (25 - 2 * l + 1 + 1) a b := fun a b => by unfold Cu; rw [show tgP (25 - 2 * l + 1 + 1) = tgP 1 by unfold tgP; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl]
        have x1 : ∀ a b, Cu Pm chid 2 a b = Cu Pm chid (25 - 2 * l + 1) a b := fun a b => by unfold Cu; rw [show tgP (25 - 2 * l + 1) = tgP 2 by unfold tgP; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl]
        rw [up2_eq, ih, rp_pr _ _ (by omega), u.n2, a3, x2, ← C _ (by omega) (e ▸ z), ← K _ (by omega) (e ▸ z), ← a2, rp_pr _ _ (by omega), u.n3, a2, x1, ← C _ (by omega) z, K _ (by omega) z]
      rw [Row.y, a1]; split
      · subst l; exact up (e.symm.trans (H0 26 (by omega) (by omega)))
      · rw [rp_b _ _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 3 + l - 3 = l by omega]
        obtain z | z := bool (bh (25 - 2 * l) (by omega))
        · rw [decide_eq_false (by rw [z]; exact zero_ne_one)]; exact up z
        · rw [decide_eq_true z, S _ (by omega) z, S _ (by omega) (e ▸ z), ← a3]; exact ih
  have db := fun i (m : i < 9) => dbl (f := fun r => R r (283 + i)) fun r l => bool (by have := d1 r (by omega) i m; simpa only [ind, show r ≠ 31 by omega, ite_false, sub_zero, one_mul] using this)
  have dz : ∀ i < 9, R (st0 i) (283 + i) = 0 := fun i m => by have := d2 (st0 i) (by unfold st0; split; omega; split <;> omega) i m; simpa only [ind, ite_true, one_mul] using this
  have tw : ∀ i < 6, Two (R 15 (283 + i)) (R 31 (283 + i)) := fun i m => by
    obtain ⟨a, a1, a2⟩ := db i (by omega) 0 15 (by omega); obtain ⟨b, q1, q2⟩ := db i (by omega) 15 16 (by omega); have z := dz i (by omega); rw [st0, if_pos m] at z
    exact ⟨a, a1, b, q1, by linear_combination a2 + 2 ^ 15 * z, by push_cast; linear_combination q2 + 2 ^ 16 * a2 + 2 ^ 31 * z⟩
  have wd : ∀ i < 3, ∀ s k, st0 (6 + i) = s → s + k = 31 → k ≤ 24 → vl (R 0 (248 + (9 + i))) < 2 ^ k ∧ R 0 (248 + (9 + i)) = (vl (R 0 (248 + (9 + i))) : ℕ) := fun i m s k e q l => by
    obtain ⟨a, a1, a2⟩ := db (6 + i) (by omega) s k (by omega); have z := dz (6 + i) (by omega); have t := w1 31 (by omega) i m; rw [e] at z; simp only [q, z, mul_zero, zero_add] at a2
    have x : R 0 (248 + (9 + i)) = (a : ℕ) := by rw [ind, if_pos rfl] at t; linear_combination a2 - t - rg 31 (by omega) (9 + i) (by omega)
    rw [x, vl_cast (Nat.lt_trans (Nat.lt_of_lt_of_le a1 (Nat.pow_le_pow_right (by decide) l)) (by decide))]; exact ⟨a1, rfl⟩
  obtain ⟨l1, r1⟩ := wd 0 (by omega) 7 24 rfl rfl (by omega); obtain ⟨l2, r2⟩ := wd 1 (by omega) 7 24 rfl rfl (by omega); obtain ⟨l3, r3⟩ := wd 2 (by omega) 23 8 rfl rfl (by omega)
  have f1 := f1 0 (by omega); have k9 := k1 31 (by omega); have k1 := k1 0 (by omega); have k2 := k2 31 (by omega); have k4 := k4 31 (by omega); have k5 := k5 0 (by omega); have k6 := k6 31 (by omega); have k7 := k7 29 (by omega); have k8 := k8 29 (by omega)
  have u1 := u1 29 (by omega); have u2 := u2 31 (by omega); have c1 := c1 30 (by omega); have c2 := c2 30 (by omega); have c3 := c3 30 (by omega); have c4 := c4 30 (by omega); have c5 := c5 30 (by omega); have c6 := c6 15 (by omega)
  have b1 := b1 30 (by omega); have b2 := b2 30 (by omega); have b3 := b3 30 (by omega); have b4 := b4 30 (by omega); have b5 := b5 30 (by omega); have b6 := b6 15 (by omega)
  have e1 := e1 5 (by omega); have e2 := e2 5 (by omega); have e3 := e3 5 (by omega); have m1 := m1 0 (by omega); have m2 := m2 31 (by omega); have m3 := m3 5 (by omega); have m5 := m4 5 (by omega); have m6 := m4 31 (by omega)
  have k0 := k3 30 (by omega); have t1 := t1 31 (by omega); have t2 := t2 0 (by omega); have h0 := ev 0 (by omega)
  simp only [ind, ite_true, ite_false, Nat.reduceEqDiff, false_and, and_true, and_false, not_false_eq_true, one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, sub_self, sub_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, H0 31 (by omega) (by omega)] at l1 l2 l3 r1 r2 r3 f1 h0 k0 k1 k2 k4 k5 k6 k7 k8 k9 u1 u2 c1 c2 c3 c4 c5 c6 b1 b2 b3 b4 b5 b6 e1 e2 e3 m1 m2 m3 m5 m6 t1 t2
  have pv30 : ∀ i < 9, R 30 (239 + i) = R 0 i := fun i m => (const (f := fun r => R r (239 + i)) (Nat.zero_le _) fun r _ v => by
    have := k3 r (by omega) i m; simpa [ind, show r ≠ 31 by omega, show r ≠ 30 by omega, sub_eq_zero] using this).trans (sub_eq_zero.1 (k1 i m))
  have mm : ∀ r < 31, r ≠ 5 → R (r + 1) 261 = R r 261 := fun r l n => by have := m4 r (by omega); simpa [ind, show r ≠ 31 by omega, n, sub_eq_zero] using this
  refine ⟨⟨by simp only [Row.Wid, Row.n, y, rdP, getD_cons_succ, getD_cons_zero, UInt64.toNat_ofNat']; omega, fun t => ?_, fun e => ?_⟩, ⟨sub_eq_zero.1 t1, fun e => ?_, fun n => ⟨fun e => w_congr fun i v => ?_, fun e => ?_, ?_⟩⟩,
    fun n => ⟨?_, fun e => w_congr fun i v => ?_, ?_⟩, fun n => by simpa [n] using m2, ⟨?_, ?_⟩, fun j l e => ⟨?_, w_congr fun i v => ?_, ?_⟩, fun a q i v => by simpa only [bt, Nat.add_assoc] using bb 5 (a + i) (by omega)⟩
  · have z : kp (R 0) = wA (R 0) 10 := if_neg (by have := g3 0 (by omega); simp [ind] at this; rw [this]; exact zero_ne_one)
    rw [Row.rec2, Y 13 (by omega), ← S 0 (by omega) (by linear_combination -h0), z, row_C (hp 0 (by omega)) (p9 0 (by omega)) (p19 0 (by omega)), tagOf, t, (sub_eq_zero.1 (f1 0 (by omega))).trans r1, (sub_eq_zero.1 (f1 1 (by omega))).trans r2, (sub_eq_zero.1 (f1 2 (by omega))).trans r3]
    exact (u.rc _ _ _ _ _ l1 l2 (by omega)).symm
  · have a : g = outW (R 31) := by
      have x1 : w (R (30 + 1)) = wA (R 0) 248 := w_congr fun i v => (sub_eq_zero.1 (k9 i v)).trans (rg 31 (by omega) i (by omega))
      have x2 : wA (R (30 + 1)) 10 = w fun i => if i = 0 then (vl (R 0 257) : ℕ) else 0 := w_congr fun i v => (sub_eq_zero.1 (k2 i v)).trans (by rw [(rg 31 (by omega) 9 (by omega)).trans r1])
      rw [C 30 (by omega) (H0 _ (by omega) (by omega)), x1, x2]; exact u.fin _ _ l1
    rw [(lv 30 (by omega)).trans e] at c2 c4 c5 b2 b4 b5; rw [(lv 15 (by omega)).trans e] at c6 b6
    have q : ∀ a, a + 9 ≤ 18 → Bl (bt (R 31) a) 9 := fun a l i v => by simpa only [bt, Nat.add_assoc] using bb 31 (a + i) (by omega)
    have G : ∀ lo hi : ℕ → Z, (∀ i < 9, lo i = R 30 (265 + i) ∧ hi i = R 30 (274 + i)) → o.lt (w lo) g = true ∧ o.lt g (w hi) = true := fun lo hi z => by
      rw [a, w_congr fun i v => (z i v).1, w_congr fun i v => (z i v).2]
      exact ⟨u.lt _ _ (cmpP_ok (q 0 (by omega)) c1 c2 c3 c4 c5 c6 (tw 0 (by omega)) (tw 1 (by omega)) (tw 2 (by omega)) (bb 15 0 (by omega)) (bb 15 1 (by omega))),
        u.lt _ _ (cmpP_ok (q 9 (by omega)) b1 b2 b3 b4 b5 b6 (tw 3 (by omega)) (tw 4 (by omega)) (tw 5 (by omega)) (bb 15 2 (by omega)) (bb 15 3 (by omega)))⟩
    obtain ⟨i, l, z, n⟩ := onehot (f := bt (R 29) 9) (n := 3) (by decide) (fun i v => by simpa only [bt, Nat.add_assoc] using bb 29 (9 + i) (by omega)) (by simp only [sm, bt]; linear_combination u1)
    have n0 := n 0 (by omega); have n1 := n 1 (by omega); have n2 := n 2 (by omega)
    simp only [Row.gap, y, rp_b R go (show 1 < 24 by omega), rp_b R go (show 2 < 24 by omega), A]
    interval_cases i <;> simp only [bt, Nat.reduceAdd, ne_eq, Nat.reduceEqDiff, not_false_eq_true, forall_const, not_true, false_imp_iff] at z n0 n1 n2 <;>
      simp only [z, n0, n1, n2, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, ite_true, ite_false, zero_ne_one, decide_true, decide_false] at k7 k8 ⊢
    · exact G (R 29) (fun i => R 29 (10 + i)) fun i v => ⟨by linear_combination k7 i v, by linear_combination k8 i v⟩
    · exact G (fun i => R 29 (10 + i)) (R 30) fun i v => ⟨by linear_combination k7 i v, by linear_combination k8 i v⟩
    · exact G (R 30) (fun i => R 30 (10 + i)) fun i v => ⟨by linear_combination k7 i v, by linear_combination k8 i v⟩
  · rw [e] at u2; linear_combination -u2 - lv 31 (by omega)
  · have := k6 i v; rw [if_pos n, e] at this; linear_combination this + rg 31 (by omega) i (by omega)
  · obtain z | z := bool (bo 31 (by omega)) <;> simp only [z, e, if_pos n, zero_ne_one, ite_true, ite_false] at k0 k4 ⊢ <;> refine w_congr fun i v => ?_
    · linear_combination -k0 i v - k4 i v
    · linear_combination -k0 i v - k4 i v - pv30 i v
  · rw [if_pos n] at m6; linear_combination m6
  · rw [if_pos n] at t2; linear_combination t2
  · have := k5 i v; rw [if_pos n, e] at this; linear_combination -this
  · rw [if_pos n] at m1; linear_combination m1
  · rw [sub_eq_zero.1 m3]; exact (const (f := fun r => R r 261) (Nat.zero_le 5) fun r _ v => mm r (by omega) (by omega)).symm
  · rw [← sub_eq_zero.1 m5]; exact const (f := fun r => R r 261) (a := 6) (b := 31) (by omega) fun r _ v => mm r v (by omega)
  · have := e1 j l; rw [e] at this; linear_combination -this - lv 5 (by omega)
  · have := e2 j l i v; rw [e] at this; linear_combination this - rg 5 (by omega) i (by omega)
  · have := e3 j l; rw [e] at this; linear_combination this - rg 5 (by omega) 10 (by omega)
/-- rows satisfied over n blocks of 32, and what pay owes (lo a number below p, use a bit; words end in 0) => the 8 short reads are true on (hist, ports) -/
theorem histp_rows {P : Par} (hP : P.Ok) (u : UsesP Pm chid o) {n} (n0 : 0 < n) {T : ℕ → Rw'} (hp : ∀ r < 32 * n, P2 Pm (T r))
    (h : ∀ r < 32 * n, ∀ x ∈ histQ chid pv (r % 32) (ind (r = 0)) (ind (r + 1 = 32 * n)) (ind (¬ r + 1 = 32 * n)) (T r) (T ((r + 1) % (32 * n))), x = 0)
    {lo : ℕ → U} {us : ℕ → Bool} (ow : ∀ j < 8, (lo j).toNat < p ∧ pv (19 + 10 * j) = (lo j).toNat ∧ pv (90 + j) = ind (us j)) :
    ∃ rs, Rd o P 12 8 n (w pv) ((range 8).map fun j => ⟨[wA pv (10 + 10 * j)], [lo j], [us j], []⟩) rs := by
  let go (j : ℕ) : Bool := 0 < j ∧ win T n (j - 1) 31 264 = 1
  let y (j : ℕ) := rdP (win T n j) (go j)
  have ic : ∀ {a b : Prop} [Decidable a] [Decidable b], (a ↔ b) → ind a = ind b := fun e => if_congr e rfl rfl
  have F := fun j (l : j < n) => readp_ok (P := P) (pv := pv) (fi := j = 0) (la := j + 1 = n) u (R := win T n j) (fun r _ => hp _ (Nat.mod_lt _ (by omega))) (fun r m => by
    have := h (32 * j + r) (by omega)
    rw [show (32 * j + r) % 32 = r by omega, ic (b := j = 0 ∧ r = 0) (by omega), ic (a := _ + 1 = _) (b := j + 1 = n ∧ r = 31) (by omega), ic (a := ¬ _) (b := ¬ (j + 1 = n ∧ r = 31)) (by omega)] at this
    unfold win; rw [Nat.mod_eq_of_lt (show 32 * j + r < 32 * n by omega)]; exact this) (go j)
  have nx : ∀ j, win T n j 32 = win T n (j + 1) 0 := fun j => rfl
  have b0 : ∀ j, (y j).b (val o) 0 = decide (win T n j 0 260 = 1) := fun j => rp_b _ _ (by omega)
  have b3 : ∀ j, (y j).b (val o) 3 = go j := fun j => rp_b _ _ (by omega)
  have bx : ∀ j, ∀ k < 8, (y j).b (val o) (12 + 4 + k) = decide (bt (win T n j 5) 0 k = 1) := fun j k l => by
    rw [rp_b _ _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show 12 + 4 + k - 16 = k by omega]
  have run : ∀ k j lv a b, j + k = n → (0 < j → lv = (y (j - 1)).b (val o) 0 ∧ a = w (win T n (j - 1) 0) ∧ b = wA (win T n (j - 1) 0) 248) → P.ok (runsBlind (val o) P true 12 (w pv) lv a b ((range' j k).map y)) = true := fun k => by
    induction k with
    | zero => exact fun _ _ _ _ _ _ => rfl
    | succ k ih =>
      intro j lv a b e q; refine (runsBlind_cons o true 12 hP ..).2 ⟨?_, ih (j + 1) _ _ _ (by omega) fun _ => ⟨rfl, rfl, rfl⟩⟩
      obtain ⟨⟨-, f1, f2⟩, -, f3, -⟩ := F j (by omega); rw [b0, b3]; simp only [go, decide_eq_true_eq]
      cases j with
      | zero => exact ⟨fun c => absurd c.1 (by omega), fun c => ⟨by rw [if_neg (by omega), (f3 rfl).2.1 c]; exact f1 (f3 rfl).1, f2 c⟩⟩
      | succ j =>
        obtain ⟨rfl, rfl, rfl⟩ := q (by omega); obtain ⟨-, ⟨g1, g2, g3⟩, -⟩ := F j (by omega); obtain ⟨g3, g4, -⟩ := g3 (by omega)
        simp only [Nat.add_sub_cancel, Nat.zero_lt_succ, true_and, b0, decide_eq_true_eq]
        exact ⟨fun c => ⟨g2 c, g3 c⟩, fun c => ⟨(g4 c).trans (f1 g1), f2 c⟩⟩
  have bb : ∀ j < n, ∀ a, a + 8 ≤ 16 → Bl (bt (win T n j 5) a) 8 := fun j l => (F j l).2.2.2.2.2.2
  have bm : ∀ j < n, Bl (fun k => bt (win T n j 5) 8 k * (1 - bt (win T n j 5) 0 k)) 8 := fun j l i v => by
    obtain a | a := bb j l 8 (by omega) i v <;> obtain b | b := bb j l 0 (by omega) i v <;> simp [a, b]
  refine ⟨(range' 0 n).map y, rfl, forall_mem_map.2 fun _ _ => rfl, by simp, (inner2_iff o true 12 hP ..).2 ⟨⟨forall_mem_map.2 fun j m => (F j (by simpa using m)).1.1, run n 0 _ _ _ (by omega) nofun⟩, fun z m => ?_⟩⟩
  obtain ⟨z, k⟩ := z; obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 (mem_zipIdx_iff_getElem?.1 m); simp only [getElem_map, getElem_range, length_map, length_range] at l e; subst e
  refine ⟨fun (c : us k = true) => Classical.byContradiction fun N => ?_, forall_mem_map.2 fun j m c => ?_⟩
  · have N : ∀ j < n, bt (win T n j 5) 0 k = 0 := fun j v => (bb j v 0 (by omega) k l).resolve_right fun e => N ⟨_, mem_map_of_mem (by simpa using v), (bx j k l).trans (decide_eq_true e)⟩
    have ub : Bl (fun j => pv (90 + j)) 8 := fun i s => by
      show pv (90 + i) = 0 ∨ pv (90 + i) = 1
      rw [(ow i s).2.2, ind]; split; exact .inr rfl; exact .inl rfl
    have I : ∀ j < n, bt (win T n j 5) 8 k = 1 := fun j => by
      induction j with
      | zero => exact fun v => pk_inj (f := fun j => pv (90 + j)) (by omega) ub (bb 0 v _ (by omega)) (((F 0 v).2.2.1 rfl).2.2.trans (F 0 v).2.2.2.2.1.1) l ((ow k l).2.2.trans (if_pos c))
      | succ j ih => exact fun v => pk_inj (by omega) (bm j (by omega)) (bb _ v _ (by omega)) ((F j (by omega)).2.2.2.2.1.2.symm.trans ((((F j (by omega)).2.1.2.2 (by omega)).2.2.symm).trans (F _ v).2.2.2.2.1.1)) l (by simp only [ih (by omega), N j (by omega), sub_zero, one_mul])
    have v : n - 1 < n := by omega
    exact zero_ne_one (pk_inj (g := fun _ => 0) (by omega) (bm _ v) (fun _ _ => .inl rfl) ((F _ v).2.2.2.2.1.2.symm.trans (((F _ v).2.2.2.1 (by omega)).trans (pk_zero 8).symm)) l (by simp only [I _ v, N _ v, sub_zero, one_mul]))
  · obtain ⟨a, b, e⟩ := (F j (by simpa using m)).2.2.2.2.2.1 k l (of_decide_eq_true ((bx j k l).symm.trans c))
    refine ⟨(b0 j).trans (decide_eq_true a), b, ?_⟩
    show UInt64.ofNat _ = lo k
    rw [e, (ow k l).2.1, vl_cast (ow k l).1, UInt64.ofNat_toNat]
theorem usesP_withAlg {β} (u : UsesP Pm chid o) (N : Mode Wd β) : UsesP Pm chid (withAlgHigh o N) := ⟨u.n2, u.n3, u.lf, u.rc, u.fin, u.lt⟩
theorem uses_P (alg chw Gn) : UsesP Pm (fun i => toZ (emb chw (.ofNat 10 i))) (oPA alg chw (Cq Pm) Gn) := by
  have f := (fitP_ops chw (Cq Pm) Gn).H
  have τ : ∀ t j, (modeP chw (Cq Pm) Gn).τ t j = t4 ((t + 1 + 2048 * j : ℕ) : Z) (toZ (emb chw (.ofNat 10 0))) (toZ (emb chw (.ofNat 10 1))) (toZ (emb chw (.ofNat 10 2))) := fun t j => by rw [t4, toF_cast]; rfl
  have c : (modeP chw (Cq Pm) Gn).C = Cq Pm := rfl
  have lt : ∀ k : Wd → ℕ, ∀ x y, k x < k y → (oP chw (Cq Pm) Gn k).lt x y = true := fun k x y => decide_eq_true
  refine usesP_withAlg ⟨fun a b => ?_, fun a b => ?_, fun a b x d => ?_, fun a b g l m x y z => ?_, fun x j l => ?_, lt _⟩ _
  · rw [f _ _ (by omega), H0_two _ (by simp [modeP]) (by omega) (by omega), τ, c, Cq_off _ (by omega)]; rfl
  · rw [f _ _ (by omega), H0_two _ (by simp [modeP]) (by omega) (by omega), τ, c, Cq_off _ (by omega)]; rfl
  · rw [f 64 _ (by omega), H0_lf _ (by simp [modeP]), τ, τ, c, Cq_off _ (by omega), Cq_off _ (by omega), Cq_off _ (by omega)]; rfl
  · have e : wid (emb ⟨.ofNat g, .ofNat l, .ofNat m, 0⟩) = some (fp g, fp l, fp m) := by
      simp only [wid, byte_emb, un_emb, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show g < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega)]; exact if_pos ⟨trivial, by omega, by omega, by omega, trivial⟩
    rw [pkP, f _ _ (by omega), H0_rc _ (by simp [modeP]) _ _ e]; refine Eq.trans ?_ (Cq_off Pm (t := 71) (j := 65) (by omega) a b g l m); simp only [t4, toF_cast]; rfl
  · have e : (val (oP chw (Cq Pm) Gn (key 0))).n (.ofNat j) = w fun i => if i = 0 then (j : Z) else 0 := (pkP chw (Cq Pm) Gn (key 0) (.ofNat j) 0 0).trans (funext fun ⟨i, v⟩ => by
      have t : W4.toNat ⟨.ofNat j, 0, 0, 0⟩ = j := by simp only [W4.toNat, limbs, UInt64.toNat_ofNat', UInt64.toNat_zero]; omega
      simp only [emb, embN, w, t]; split; swap; rfl
      split
      · subst i; rw [toF_cast]; congr 1; omega
      · rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le l (Nat.le_trans (by decide) (Nat.le_self_pow ‹_› _)))]; rfl)
    rw [e]; exact (congrArg (Cq Pm x _) (τ 7 98)).trans (Cq_off Pm (t := 7) (j := 98) (by omega) ..)
theorem sel_P {u v y f l t : Z} (hu : u ≠ 0) (hv : v ≠ 0) (hy : y ≠ 0) {c n pl pv r} : (∀ x ∈ histQ pl pv r (u * f) (v * l) (y * t) c n, x = 0) → ∀ x ∈ histQ pl pv r f l t c n, x = 0 := by
  have e : ind (r = 5) = 0 ∨ ind (r = 5) = 1 := by unfold ind; split; exact .inr rfl; exact .inl rfl
  obtain e | e := e <;> simp only [histQ, histPK, e, forall_mem_append, forall_mem_cons, forall_mem_flatMap, forall_mem_map, sub_self, zero_mul, mul_zero, add_zero, zero_add, mul_assoc, mul_eq_zero_iff_left hu, mul_eq_zero_iff_left hv, mul_eq_zero_iff_left hy] <;> exact id
end LedgerRules.TenWordLedger
#print axioms LedgerRules.TenWordLedger.histp_rows
#print axioms LedgerRules.TenWordLedger.uses_P
#print axioms LedgerRules.TenWordLedger.sel_P
