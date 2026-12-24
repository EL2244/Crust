import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! The hidden counter of Section G, here also called the odometer: the wheel, one increment, the rank map,
the value that a counter carries (its payload), and the order of the keys. README.md matches the names to
the page. -/
set_option linter.deprecated false
namespace HiddenCounter
/-- arc of a phase: 16 arcs, floor(16 x / q), for every modulus q -/
def arc {q : ℕ} (x : ZMod q) : ℕ := 16 * x.val / q
/-- pot = 0 on arcs 0-5; 1 on 10-14; 2 on 6,7; 3 on 15; 4 on 8,9 -/
def potArc : ℕ → ℕ
  | 6 => 2 | 7 => 2 | 8 => 4 | 9 => 4 | 10 => 1 | 11 => 1 | 12 => 1 | 13 => 1 | 14 => 1 | 15 => 3
  | _ => 0
def pot {q : ℕ} (x : ZMod q) : ℕ := potArc (arc x)

theorem arc_lt {q : ℕ} [NeZero q] (x : ZMod q) : arc x < 16 := by
  unfold arc
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have := ZMod.val_lt x
  rw [Nat.div_lt_iff_lt_mul hq]; omega

/-- a move by any integer in [9q/16, 10q/16] advances the arc by 9 or 10 -/
theorem arc_move {q : ℕ} [NeZero q] (x : ZMod q) (m : ℤ) (h1 : 9 * (q:ℤ) ≤ 16 * m) (h2 : 16 * m ≤ 10 * q) :
    arc (x + (m : ZMod q)) = (arc x + 9) % 16 ∨ arc (x + (m : ZMod q)) = (arc x + 10) % 16 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n := ⟨m.toNat, by omega⟩
  have hn : n < q := by omega
  have hx := ZMod.val_lt x
  have hv : (x + ((n:ℤ) : ZMod q)).val = (x.val + n) % q := by
    rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  have ha := arc_lt x
  have hb := arc_lt (x + ((n:ℤ) : ZMod q))
  have e1 := Nat.div_add_mod (16 * x.val) q
  have l1 := Nat.mod_lt (16 * x.val) hq
  have e2 := Nat.div_add_mod (16 * (x + ((n:ℤ) : ZMod q)).val) q
  have l2 := Nat.mod_lt (16 * (x + ((n:ℤ) : ZMod q)).val) hq
  have hy : (x + ((n:ℤ) : ZMod q)).val = x.val + n ∨ (x + ((n:ℤ) : ZMod q)).val + q = x.val + n := by
    rw [hv]
    by_cases h : x.val + n < q
    · left; exact Nat.mod_eq_of_lt h
    · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  unfold arc at *
  generalize (x + ((n:ℤ) : ZMod q)).val = y at *
  generalize 16 * x.val / q = a at *
  generalize 16 * y / q = b at *
  generalize 16 * x.val % q = r1 at *
  generalize 16 * y % q = r2 at *
  interval_cases a <;> interval_cases b <;> omega

/-- phase a is within B of b (centred mod q) -/
def Near {q : ℕ} (a b : ZMod q) (B : ℕ) : Prop := ∃ e : ℤ, |e| ≤ B ∧ a = b + (e : ZMod q)

theorem Near.mono {q : ℕ} {a b : ZMod q} {B B' : ℕ} (h : Near a b B) (hB : B ≤ B') : Near a b B' := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e, h1.trans (by exact_mod_cast hB), h2⟩
theorem Near.trans {q : ℕ} {a b c : ZMod q} {B B' : ℕ} (h : Near a b B) (h' : Near b c B') :
    Near a c (B' + B) := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨e', h1', h2'⟩ := h'
  refine ⟨e' + e, ?_, by rw [h2, h2']; push_cast; ring⟩
  have := abs_add_le e' e
  push_cast; linarith

/-- the move mv and the noise bound: |32 mv - 19 q| + 32 beta ≤ q (any q, any rounding of 19q/32) -/
def MoveOK (q : ℕ) (mv : ℤ) (beta : ℕ) : Prop := |32 * mv - 19 * q| + 32 * beta ≤ q
/-- parameters: 32 | q, mv = 19q/32, beta < q/32 -/
theorem moveOK_of_dvd (t beta : ℕ) (h : beta < 32 * t / 32) : MoveOK (32 * t) ((19 * (32 * t) / 32 : ℕ) : ℤ) beta := by
  have e : 19 * (32 * t) / 32 = 19 * t := by omega
  have h' : beta < t := by omega
  unfold MoveOK; rw [e]; push_cast
  have : (32 * (19 * (t:ℤ)) - 19 * (32 * t)) = 0 := by ring
  rw [this, abs_zero]; omega

theorem arc_step {q : ℕ} [NeZero q] {mv : ℤ} {beta : ℕ} (h : MoveOK q mv beta) {x y : ZMod q}
    (hy : Near y (x + (mv : ZMod q)) beta) :
    arc y = (arc x + 9) % 16 ∨ arc y = (arc x + 10) % 16 := by
  obtain ⟨e, h1, rfl⟩ := hy
  unfold MoveOK at h
  have a1 := abs_le.mp h1
  have a2 := le_abs_self (32 * mv - 19 * (q:ℤ))
  have a3 := neg_abs_le (32 * mv - 19 * (q:ℤ))
  have := arc_move x (mv + e) (by omega) (by omega)
  simpa [add_assoc] using this

theorem pot_le {q : ℕ} [NeZero q] (x : ZMod q) : pot x ≤ 4 := by
  have := arc_lt x
  unfold pot; generalize arc x = a at *
  interval_cases a <;> simp [potArc]
theorem pot_zero_iff {q : ℕ} [NeZero q] (x : ZMod q) : pot x = 0 ↔ arc x ≤ 5 := by
  have := arc_lt x
  unfold pot; generalize arc x = a at *
  interval_cases a <;> simp [potArc]
/-- from Z (the arcs with pot = 0) a move leaves Z -/
theorem move_leaves_zero {q : ℕ} [NeZero q] {mv : ℤ} {beta : ℕ} (h : MoveOK q mv beta) {x y : ZMod q}
    (hy : Near y (x + (mv : ZMod q)) beta) (hx : pot x = 0) : 0 < pot y := by
  have h1 := arc_lt x
  have h2 := arc_step h hy
  unfold pot at *; generalize arc x = a at *; generalize arc y = b at *
  interval_cases a <;> rcases h2 with rfl | rfl <;> simp_all [potArc]
/-- a move ending outside Z raises pot -/
theorem move_raises_pot {q : ℕ} [NeZero q] {mv : ℤ} {beta : ℕ} (h : MoveOK q mv beta) {x y : ZMod q}
    (hy : Near y (x + (mv : ZMod q)) beta) (hp : 0 < pot y) : pot x < pot y := by
  have h1 := arc_lt x
  have h2 := arc_step h hy
  unfold pot at *; generalize arc x = a at *; generalize arc y = b at *
  interval_cases a <;> rcases h2 with rfl | rfl <;> simp_all [potArc]

/-- b = sum 2^j [p_j > 0] -/
def bsum (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bsum p n + if 0 < p n then 2 ^ n else 0
theorem bsum_eq (p : ℕ → ℕ) (n : ℕ) : bsum p n = ∑ j ∈ Finset.range n, if 0 < p j then 2 ^ j else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, bsum, ih]
theorem bsum_lt (p : ℕ → ℕ) (n : ℕ) : bsum p n < 2 ^ n := by
  induction n with
  | zero => simp [bsum]
  | succ n ih => rw [bsum, pow_succ]; split <;> omega
theorem bsum_zero {p : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, p j = 0) : bsum p n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bsum, ih (fun j hj => h j (by omega)), h n (by omega)]; simp
theorem bsum_full {p : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, 0 < p j) : bsum p n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    rw [bsum, if_pos (h n (by omega)), pow_succ]; omega
theorem bsum_le {p p' : ℕ → ℕ} {i n : ℕ} (h0 : ∀ j < i, p j = 0) (h1 : ∀ j < i, 0 < p' j)
    (hin : i ≤ n) (h2 : ∀ j, i < j → j < n → p j = p' j) : bsum p n ≤ bsum p' n + 1 := by
  induction n, hin using Nat.le_induction with
  | base => rw [bsum_zero h0]; omega
  | succ n hn ih =>
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · have a := bsum_zero h0
      have b := bsum_full h1
      rw [bsum, bsum]; split <;> omega
    · have := ih (fun j a b => h2 j a (by omega))
      rw [bsum, bsum, h2 n hlt (by omega)]; omega

abbrev Bits := List Bool
/-- cut or zero-pad to n bits -/
def pad (x : Bits) (n : ℕ) : Bits := (x ++ List.replicate n false).take n

structure Sys (q : ℕ) (Y : Type) where
  L0 : ℕ
  c : ℕ            -- cell overhead
  wz : ℕ           -- bits of a wheel ze_j
  wl : ℕ           -- bits of a latch block la_j
  wx : ℕ           -- extra bits of St_{L0} (the payload block mu); 0 for the plain counter
  M : ℕ            -- payload columns
  beta : ℕ
  mv : ℤ
  phR : ℕ → Bits → ZMod q        -- phase under r_j (any function of the string)
  phT : ℕ → Bits → ℕ → ZMod q    -- phase of column k under t_j
  phM : Bits → ℕ → ZMod q        -- phase of column k under t_mu
  dec : ℕ → Bits → Bits          -- total Dec under X_j
  f : ℕ → Y
  us : ℕ

namespace Sys
variable {q : ℕ} {Y : Type} (S : Sys q Y)

structure WF : Prop where
  move : MoveOK q S.mv S.beta
  us_pos : S.us ≠ 0
  us_lt : S.us < 2 ^ S.L0
  dec_len : ∀ j x, x.length - S.c ≤ (S.dec j x).length
  dec_cut : ∀ j x k, S.dec j (x.take (S.c + k)) = (S.dec j x).take k
  dec_triv : ∀ j x, S.dec j (List.replicate S.c false ++ x) = x

/-- |St_j|: St_j = (ze, la, F), F a cell (overhead c) of |St_{j+1}|+4c bits -/
def len (j : ℕ) : ℕ := (S.L0 - j) * (S.wz + S.wl + 5 * S.c) + (S.wl + S.wx)
theorem len_succ {j : ℕ} (h : j < S.L0) : S.len j = S.wz + S.wl + (S.c + (S.len (j+1) + 4 * S.c)) := by
  unfold len
  have : S.L0 - j = (S.L0 - (j+1)) + 1 := by omega
  rw [this]; ring
def ze (st : Bits) : Bits := st.take S.wz
def la (j : ℕ) (st : Bits) : Bits := if j < S.L0 then (st.drop S.wz).take S.wl else st.take S.wl
def F (st : Bits) : Bits := st.drop (S.wz + S.wl)
def ext (st : Bits) : Bits := st.drop S.wl
def potAt (j : ℕ) (st : Bits) : ℕ := if j < S.L0 then pot (S.phR j (S.ze st)) else 0
/-- parse: St_{j+1} = F_j decrypted pot_j + 1 times (cut to its length) -/
def St (o : Bits) : ℕ → Bits
  | 0 => o
  | j + 1 => ((S.dec j)^[S.potAt j (St o j) + 1] (S.F (St o j))).take (S.len (j+1))
def p (o : Bits) (j : ℕ) : ℕ := S.potAt j (S.St o j)
def b (o : Bits) : ℕ := bsum (S.p o) S.L0
/-- (q/2) u_k -/
def tgt (q u k : ℕ) : ZMod q := if u.testBit k then ((q / 2 : ℕ) : ZMod q) else 0
def Col (j : ℕ) (st : Bits) (u B : ℕ) : Prop := ∀ k < S.L0, Near (S.phT j (S.la j st) k) (tgt q u k) B
def Holds (j : ℕ) (st : Bits) (u : ℕ) : Prop :=
  u < 2 ^ S.L0 ∧ S.f u = S.f S.us ∧ S.Col j st u ((S.potAt j st + 1) * S.beta)
def Below (o : Bits) (j : ℕ) : Prop := ∃ j' < j, ∃ u, S.Holds j' (S.St o j') u
def Cur (o : Bits) : Prop := S.Below o S.L0
def Old (o : Bits) : Prop := ∃ u, S.Holds S.L0 (S.St o S.L0) u
def Lat (o : Bits) : Prop := S.Cur o ∨ (S.Old o ∧ S.b o < S.us)
/-- plaintext of the new F_j -/
def body (o : Bits) (N : ℕ → Bits) (j : ℕ) : Bits :=
  if S.potAt j (N j) = 0 then N (j+1)
  else List.replicate ((S.potAt j (N j) - S.p o j - 1) * S.c) false ++
    (S.F (S.St o j)).take (S.c + S.len (j+1) + S.p o j * S.c)
/-- Inc from sig' = o: N j is the new St_j, sig = N 0. Cp = phase +- beta (any noise); the cells F_j decrypt correctly under X_j. -/
structure Inc (o : Bits) (N : ℕ → Bits) : Prop where
  len : ∀ j ≤ S.L0, (N j).length = S.len j
  ze : ∀ j < S.L0, Near (S.phR j (S.ze (N j))) (S.phR j (S.ze (S.St o j)) + (S.mv : ZMod q)) S.beta
  la0 : S.f (S.b (N 0)) = S.f S.us → S.Col 0 (N 0) (S.b (N 0)) S.beta
  laW : ∀ j ≤ S.L0, S.Below o j → ∃ j' < j, ∃ u, S.Holds j' (S.St o j') u ∧ S.Col j (N j) u S.beta
  laC : ∀ j ≤ S.L0, ¬ (j = 0 ∧ S.f (S.b (N 0)) = S.f S.us) → ¬ S.Below o j →
    ∀ k < S.L0, Near (S.phT j (S.la j (N j)) k) (S.phT j (S.la j (S.St o j)) k) S.beta
  F : ∀ j < S.L0, S.dec j (S.F (N j)) = pad (S.body o N j) (S.len (j+1) + 4 * S.c)
/-- i = least j with pot_j > 0, L0 if none -/
def idx (o : Bits) : ℕ := Nat.find (p := fun j => S.L0 ≤ j ∨ 0 < S.p o j) ⟨S.L0, Or.inl le_rfl⟩
theorem idx_le (o : Bits) : S.idx o ≤ S.L0 := Nat.find_min' _ (Or.inl le_rfl)
theorem idx_zero (o : Bits) {j : ℕ} (h : j < S.idx o) : S.p o j = 0 := by
  have := Nat.find_min (p := fun j => S.L0 ≤ j ∨ 0 < S.p o j) _ h
  omega
theorem idx_pos (o : Bits) (h : S.idx o < S.L0) : 0 < S.p o (S.idx o) := by
  have := Nat.find_spec (p := fun j => S.L0 ≤ j ∨ 0 < S.p o j) ⟨S.L0, Or.inl le_rfl⟩
  unfold idx at *; omega

variable {S} [NeZero q]
theorem potAt_le (j : ℕ) (st : Bits) : S.potAt j st ≤ 4 := by
  unfold potAt; split
  · exact pot_le _
  · omega
omit [NeZero q] in
theorem iter_cut (w : S.WF) (j n k : ℕ) (x : Bits) :
    (S.dec j)^[n] (x.take (n * S.c + k)) = ((S.dec j)^[n] x).take k := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have : (n + 1) * S.c + k = S.c + (n * S.c + k) := by ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, this, w.dec_cut, ih]
omit [NeZero q] in
theorem iter_triv (w : S.WF) (j n : ℕ) (x : Bits) :
    (S.dec j)^[n] (List.replicate (n * S.c) false ++ x) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (n + 1) * S.c = S.c + n * S.c := by ring
    rw [Function.iterate_succ_apply, this, ← List.replicate_append_replicate, List.append_assoc,
      w.dec_triv, ih]
omit [NeZero q] in
theorem iter_len (w : S.WF) (j n : ℕ) (x : Bits) : x.length - n * S.c ≤ ((S.dec j)^[n] x).length := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have a := ih (S.dec j x)
    have b := w.dec_len j x
    have : (n + 1) * S.c = S.c + n * S.c := by ring
    rw [Function.iterate_succ_apply]; omega
theorem St_len (w : S.WF) {o : Bits} (ho : o.length = S.len 0) : ∀ j ≤ S.L0, (S.St o j).length = S.len j := by
  intro j
  induction j with
  | zero => intro _; exact ho
  | succ j ih =>
    intro hj
    have a := ih (by omega)
    have b := S.len_succ (j := j) (by omega)
    have c := iter_len w j (S.potAt j (S.St o j) + 1) (S.F (S.St o j))
    have d : (S.potAt j (S.St o j) + 1) * S.c ≤ 5 * S.c :=
      Nat.mul_le_mul_right _ (by have := potAt_le (S := S) j (S.St o j); omega)
    have e : (S.F (S.St o j)).length = (S.St o j).length - (S.wz + S.wl) := by simp [F]
    rw [St, List.length_take]; omega
theorem pad_take (x : Bits) (n k : ℕ) (hk : x.length = k) (h : k ≤ n) : (pad x n).take k = x := by
  unfold pad
  rw [List.take_take, Nat.min_eq_left h, ← hk, List.take_left']
  rfl

section OD
variable (w : S.WF) {o : Bits} (ho : o.length = S.len 0) {N : ℕ → Bits} (h : S.Inc o N)
include h
omit [NeZero q] in
/-- St_j is new for j ≤ i -/
theorem od_new : ∀ j ≤ S.idx (N 0), S.St (N 0) j = N j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hL := S.idx_le (N 0)
    have e := ih (by omega)
    have z := S.idx_zero (N 0) (j := j) (by omega)
    unfold p at z
    rw [St, z, e]
    rw [e] at z
    simp only [zero_add, Function.iterate_one]
    rw [h.F j (by omega), body, if_pos z]
    exact pad_take _ _ _ (h.len _ (by omega)) (by omega)
include w
/-- pot_i > pot'_i -/
theorem od_pot (hi : S.idx (N 0) < S.L0) : S.p o (S.idx (N 0)) < S.p (N 0) (S.idx (N 0)) := by
  have a := S.idx_pos (N 0) hi
  unfold p potAt at *
  rw [od_new h _ le_rfl] at *
  simp only [if_pos hi] at *
  exact move_raises_pot w.move (h.ze _ hi) a
/-- b'_j = 1 for j < i -/
theorem od_ones : ∀ j < S.idx (N 0), 0 < S.p o j := by
  intro j hj
  have hL := S.idx_le (N 0)
  have z := S.idx_zero (N 0) hj
  have hj' : j < S.L0 := by omega
  unfold p potAt at *
  rw [od_new h _ hj.le] at z
  simp only [if_pos hj'] at *
  by_contra hc
  have := move_leaves_zero w.move (h.ze _ hj') (by omega)
  omega
include ho
/-- St_j = St'_j for j > i (the onion: 1 + (pot-pot'-1) + (pot'+1) layers) -/
theorem od_old : ∀ j, S.idx (N 0) < j → j ≤ S.L0 → S.St (N 0) j = S.St o j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | succ j _ ih => intro hj; rw [St, St, ih (by omega)]
  | base =>
    intro hi
    have hi : S.idx (N 0) < S.L0 := hi
    have a := od_pot w h hi
    have e := od_new h _ (le_refl (S.idx (N 0)))
    generalize S.idx (N 0) = i at *
    have hF := h.F i hi
    have l1 := St_len w ho i hi.le
    have l2 := S.len_succ hi
    have l3 : (S.F (S.St o i)).length = (S.St o i).length - (S.wz + S.wl) := by simp [F]
    have p4 := potAt_le (S := S) i (N i)
    unfold body at hF
    unfold p at a hF
    show S.St (N 0) (i+1) = S.St o (i+1)
    rw [St, St, e]
    rw [e] at a
    generalize S.potAt i (N i) = P at *
    generalize S.potAt i (S.St o i) = P' at *
    obtain ⟨d, rfl⟩ : ∃ d, P = (P' + 1) + d := ⟨P - P' - 1, by omega⟩
    have hd : P' + 1 + d - P' - 1 = d := by omega
    rw [if_neg (by omega), hd] at hF
    have m1 : (P' + 1 + d) * S.c ≤ 4 * S.c := Nat.mul_le_mul_right _ p4
    have m2 : (P' + 1 + d) * S.c = P' * S.c + S.c + d * S.c := by ring
    have m3 : S.c + S.len (i+1) + P' * S.c = (P' + 1) * S.c + S.len (i+1) := by ring
    rw [Function.iterate_succ_apply, hF, ← iter_cut w, pad_take _ _ _ _ (by omega),
      Function.iterate_add_apply, iter_triv w, m3, iter_cut w]
    rw [List.length_append, List.length_replicate, List.length_take]; omega
end OD

section OdometerLemma
variable (w : S.WF) {o : Bits} (ho : o.length = S.len 0) {N : ℕ → Bits} (h : S.Inc o N)
include w ho h
/-- b ≤ b' + 1 -/
theorem od_b : S.b (N 0) ≤ S.b o + 1 :=
  bsum_le (fun _ hj => S.idx_zero _ hj) (od_ones w h) (S.idx_le _)
    (fun j a b => by unfold p; rw [od_old w ho h j a b.le])
omit ho in
/-- i = L0 means b' = 2^L0 - 1 and b = 0 -/
theorem od_wrap (hi : S.idx (N 0) = S.L0) : S.b o + 1 = 2 ^ S.L0 ∧ S.b (N 0) = 0 :=
  ⟨bsum_full (fun j hj => od_ones w h j (by omega)), bsum_zero (fun j hj => S.idx_zero _ (by omega))⟩
omit [NeZero q] ho h in
theorem L0_pos : 0 < S.L0 := by
  have a := w.us_pos
  have b := w.us_lt
  by_contra hc
  have : S.L0 = 0 := by omega
  rw [this] at b; omega
omit [NeZero q] w ho h in
theorem Col.holds {j : ℕ} {st : Bits} {u : ℕ} (c : S.Col j st u S.beta) (h1 : u < 2 ^ S.L0)
    (h2 : S.f u = S.f S.us) : S.Holds j st u :=
  ⟨h1, h2, fun k hk => (c k hk).mono (Nat.le_mul_of_pos_left _ (by omega))⟩
omit [NeZero q] ho in
theorem od_hit' (hb : S.f (S.b (N 0)) = S.f S.us) : S.Cur (N 0) :=
  ⟨0, L0_pos w, _, (h.la0 hb).holds (bsum_lt _ _) hb⟩
omit [NeZero q] ho in
/-- b = u* gives Cur -/
theorem od_hit (hb : S.b (N 0) = S.us) : S.Cur (N 0) := od_hit' w h (by rw [hb])
/-- Cur' gives Cur (i < L0) or Old (i = L0) -/
theorem od_cur (hc : S.Cur o) :
    (S.idx (N 0) < S.L0 → S.Cur (N 0)) ∧ (S.idx (N 0) = S.L0 → S.Old (N 0)) := by
  have e := od_new h _ (le_refl (S.idx (N 0)))
  constructor
  · intro hi
    obtain ⟨j', hj', u, hu⟩ := hc
    by_cases c1 : S.idx (N 0) < j'
    · exact ⟨j', hj', u, by rw [od_old w ho h j' c1 hj'.le]; exact hu⟩
    by_cases c2 : S.f (S.b (N 0)) = S.f S.us
    · exact od_hit' w h c2
    by_cases c3 : S.Below o (S.idx (N 0))
    · obtain ⟨j'', _, v, hv, hc⟩ := h.laW _ hi.le c3
      exact ⟨_, hi, v, by rw [e]; exact hc.holds hv.1 hv.2.1⟩
    have c4 : j' = S.idx (N 0) := by
      by_contra hn
      exact c3 ⟨j', by omega, u, hu⟩
    subst c4
    have a := od_pot w h hi
    refine ⟨_, hi, u, hu.1, hu.2.1, fun k hk => ?_⟩
    have b := (h.laC _ hi.le (fun x => c2 x.2) c3 k hk).trans (hu.2.2 k hk)
    unfold p at a
    rw [e] at a ⊢
    refine b.mono ?_
    have := Nat.mul_le_mul_right S.beta (show S.potAt (S.idx (N 0)) (S.St o (S.idx (N 0))) + 1 + 1 ≤
      S.potAt (S.idx (N 0)) (N (S.idx (N 0))) + 1 by omega)
    rw [Nat.add_mul _ 1, Nat.one_mul] at this
    exact this
  · intro hi
    obtain ⟨j'', _, v, hv, hc⟩ := h.laW _ le_rfl hc
    rw [hi] at e
    exact ⟨v, by rw [e]; exact hc.holds hv.1 hv.2.1⟩
/-- unlatched, b < u* persists -/
theorem od_top (hn : ¬ S.Cur (N 0)) (hb : S.b o < S.us) : S.b (N 0) < S.us := by
  have a := od_b w ho h
  have b : S.b (N 0) ≠ S.us := fun e => hn (od_hit w h e)
  omega
/-- Lat is preserved -/
theorem od_lat (hl : S.Lat o) : S.Lat (N 0) := by
  have u0 := w.us_pos
  have u1 := w.us_lt
  rcases Nat.lt_or_eq_of_le (S.idx_le (N 0)) with hi | hi
  · rcases hl with hc | ⟨⟨u, hu⟩, hb⟩
    · exact Or.inl ((od_cur w ho h hc).1 hi)
    · by_cases c : S.Cur (N 0)
      · exact Or.inl c
      · exact Or.inr ⟨⟨u, by rw [od_old w ho h _ hi le_rfl]; exact hu⟩, od_top w ho h c hb⟩
  · have := od_wrap w h hi
    rcases hl with hc | ⟨_, hb⟩
    · exact Or.inr ⟨(od_cur w ho h hc).2 hi, by omega⟩
    · omega
/-- One increment: Lemma 11(b) to (d), collected -/
theorem odometer_facts : let i := S.idx (N 0)
    (∀ j ≤ i, S.St (N 0) j = N j) ∧ (∀ j, i < j → j ≤ S.L0 → S.St (N 0) j = S.St o j) ∧
    (i < S.L0 → S.p o i < S.p (N 0) i) ∧ (∀ j < i, 0 < S.p o j) ∧ S.b (N 0) ≤ S.b o + 1 ∧
    (i = S.L0 → S.b o + 1 = 2 ^ S.L0 ∧ S.b (N 0) = 0) ∧ (S.b (N 0) = S.us → S.Cur (N 0)) ∧
    (S.Cur o → (i < S.L0 → S.Cur (N 0)) ∧ (i = S.L0 → S.Old (N 0))) ∧ (S.Lat o → S.Lat (N 0)) ∧
    (N 0).length = S.len 0 :=
  ⟨od_new h, od_old w ho h, od_pot w h, od_ones w h, od_b w ho h, od_wrap w h, od_hit w h,
    od_cur w ho h, od_lat w ho h, h.len 0 (Nat.zero_le _)⟩
end OdometerLemma

/-- rank (j,a), a = 1..4, ordered by j up, a down; top = 4 L0 + 1 = L -/
def rk (j a : ℕ) : ℕ := 4 * j + 5 - a
theorem rk_lt {j a j' a' : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ 4) (h3 : 1 ≤ a') (h4 : a' ≤ 4) :
    rk j a < rk j' a' ↔ j < j' ∨ (j = j' ∧ a' < a) := by unfold rk; omega
variable (S) in
/-- {(j,a) : a ≤ pot_j} ∪ {top if t} -/
def Pg (o : Bits) (t : Prop) : Set ℕ :=
  {r | (∃ j < S.L0, ∃ a, 1 ≤ a ∧ a ≤ S.p o j ∧ r = rk j a) ∨ (r = 4 * S.L0 + 1 ∧ t)}
variable (S) in
/-- the rank map -/
def P (o : Bits) : Set ℕ := S.Pg o (S.b o < S.us)
theorem Pg_range {o : Bits} {t : Prop} {r : ℕ} (h : r ∈ S.Pg o t) : 1 ≤ r ∧ r ≤ 4 * S.L0 + 1 := by
  rcases h with ⟨j, hj, a, h1, h2, rfl⟩ | ⟨rfl, _⟩
  · have := potAt_le (S := S) j (S.St o j)
    unfold p at h2; unfold rk; omega
  · omega
theorem Pg_least_lt (o : Bits) (t : Prop) (hi : S.idx o < S.L0) :
    IsLeast (S.Pg o t) (rk (S.idx o) (S.p o (S.idx o))) := by
  have a := S.idx_pos o hi
  refine ⟨Or.inl ⟨_, hi, _, a, le_rfl, rfl⟩, ?_⟩
  rintro r (⟨j, hj, a', h1, h2, rfl⟩ | ⟨rfl, _⟩)
  · have b : S.p o j ≤ 4 := potAt_le j (S.St o j)
    have c : ¬ j < S.idx o := fun x => by have := S.idx_zero o x; omega
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt c) with e | e
    · rw [← e] at h2 ⊢; unfold rk; omega
    · unfold rk; omega
  · unfold rk; omega
omit [NeZero q] in
theorem Pg_top {o : Bits} {t : Prop} (hi : S.idx o = S.L0) {r : ℕ} (h : r ∈ S.Pg o t) : r = 4 * S.L0 + 1 := by
  rcases h with ⟨j, hj, a, h1, h2, rfl⟩ | ⟨rfl, _⟩
  · have := S.idx_zero o (j := j) (by omega); omega
  · rfl
/-- P is a nonempty subset of [L], L = 4 L0 + 1, on EVERY string -/
theorem P_ok (w : S.WF) (o : Bits) : (S.P o).Nonempty ∧ ∀ r ∈ S.P o, 1 ≤ r ∧ r ≤ 4 * S.L0 + 1 := by
  refine ⟨?_, fun r hr => Pg_range hr⟩
  rcases Nat.lt_or_eq_of_le (S.idx_le o) with hi | hi
  · exact ⟨_, (Pg_least_lt o _ hi).1⟩
  · have : S.b o = 0 := bsum_zero (fun j hj => S.idx_zero _ (by omega))
    have := w.us_pos
    exact ⟨_, Or.inr ⟨rfl, by omega⟩⟩
/-- the two rank conditions for rank sets A (parent), A' (child), r = min A: r is not in A', and every rank of A' above r lies in A -/
def DRank (A A' : Set ℕ) : Prop := ∀ r, IsLeast A r → r ∉ A' ∧ ∀ s ∈ A', r < s → s ∈ A

section RankConditions
variable (w : S.WF) {o : Bits} (ho : o.length = S.len 0) {N : ℕ → Bits} (h : S.Inc o N)
include w ho h
theorem dRank_lt {t t' : Prop} (hi : S.idx (N 0) < S.L0) (ht : t' → t) : DRank (S.Pg (N 0) t) (S.Pg o t') := by
  intro r hr
  have e := hr.unique (Pg_least_lt (N 0) t hi)
  have a := od_pot w h hi
  have b : S.p (N 0) (S.idx (N 0)) ≤ 4 := potAt_le _ _
  subst e
  constructor
  · rintro (⟨j, hj, a', h1, h2, e⟩ | ⟨e, _⟩)
    · have c : S.p o j ≤ 4 := potAt_le _ _
      have : j = S.idx (N 0) := by unfold rk at e; omega
      subst this; unfold rk at e; omega
    · unfold rk at e; omega
  · rintro s (⟨j, hj, a', h1, h2, rfl⟩ | ⟨rfl, x⟩) hs
    · have c : S.p o j ≤ 4 := potAt_le _ _
      refine Or.inl ⟨j, hj, a', h1, ?_, rfl⟩
      rcases (rk_lt (by omega) b h1 (by omega)).mp hs with l | ⟨rfl, l⟩
      · unfold p; rw [od_old w ho h j l hj.le]; exact h2
      · omega
    · exact Or.inr ⟨rfl, ht x⟩
/-- the two rank conditions (DRank) hold on every unlatched output (only ¬Cur is used) -/
theorem od_dRank (hn : ¬ S.Lat (N 0)) : DRank (S.P (N 0)) (S.P o) := by
  rcases Nat.lt_or_eq_of_le (S.idx_le (N 0)) with hi | hi
  · exact dRank_lt w ho h hi (od_top w ho h (fun c => hn (Or.inl c)))
  · intro r hr
    have e := Pg_top hi hr.1
    have a := od_wrap w h hi
    have u1 := w.us_lt
    subst e
    constructor
    · rintro (⟨j, hj, a', h1, h2, e⟩ | ⟨_, x⟩)
      · unfold rk at e; omega
      · omega
    · intro s hs hlt
      have := Pg_range hs; omega
/-- closure: if the child is Bad and below the parent at this step, then all three descent conditions hold for y+ = (y,sig), Bad+ = Bad ∧ ¬Lat -/
theorem descent_closure {X : Type} (Bad : X → Prop) (le : X → X → Prop) (y yJ : X)
    (hChild : Bad y → Bad yJ ∧ le yJ y) (hb : Bad y ∧ ¬ S.Lat (N 0)) :
    ((Bad yJ ∧ ¬ S.Lat o) ∧ le yJ y) ∧ DRank (S.P (N 0)) (S.P o) :=
  ⟨⟨⟨(hChild hb.1).1, fun c => hb.2 (od_lat w ho h c)⟩, (hChild hb.1).2⟩, od_dRank w ho h hb.2⟩
end RankConditions

variable (S) in
def mu (o : Bits) (k : ℕ) : ZMod q := S.phM (S.ext (S.St o S.L0)) k
variable (S) in
/-- Val(sig) = m -/
def Val (o : Bits) (m : ℕ) : Prop :=
  ∀ k < S.M, Near (S.mu o k) (tgt q m k) ((1 + if S.b o < S.us then 1 else 0) * S.beta)
variable (S) in
/-- mu = Cp(mu') in the new St_{L0} -/
def MuCp (o : Bits) (N : ℕ → Bits) : Prop := ∀ k < S.M, Near (S.phM (S.ext (N S.L0)) k) (S.mu o k) S.beta
section Pay
variable (w : S.WF) {o : Bits} (ho : o.length = S.len 0) {N : ℕ → Bits} (h : S.Inc o N)
include w ho h
/-- payload invariant: (Lat or Val = m) is preserved for every string and noise -/
theorem payload (hm : S.MuCp o N) (m : ℕ) (hv : S.Lat o ∨ S.Val o m) : S.Lat (N 0) ∨ S.Val (N 0) m := by
  rcases hv with hv | hv
  · exact Or.inl (od_lat w ho h hv)
  by_cases c : S.Cur (N 0)
  · exact Or.inl (Or.inl c)
  right
  intro k hk
  have v := hv k hk
  rcases Nat.lt_or_eq_of_le (S.idx_le (N 0)) with hi | hi
  · unfold mu at *
    rw [od_old w ho h _ hi le_rfl]
    refine v.mono (Nat.mul_le_mul_right _ ?_)
    by_cases x : S.b o < S.us
    · rw [if_pos x, if_pos (od_top w ho h c x)]
    · rw [if_neg x]; omega
  · have a := od_wrap w h hi
    have u0 := w.us_pos
    have u1 := w.us_lt
    have e := od_new h S.L0 (by omega)
    have := (hm k hk).trans v
    rw [if_neg (by omega)] at this
    unfold mu
    rw [e, if_pos (by omega)]
    exact this.mono (by omega)
/-- Enc(m) = Inc of a state whose payload phases are exact (the trivial state) -/
theorem payload_enc (hm : S.MuCp o N) (m : ℕ) (hx : ∀ k < S.M, S.mu o k = tgt q m k) :
    S.Lat (N 0) ∨ S.Val (N 0) m :=
  payload w ho h hm m (Or.inr fun k hk => ⟨0, by rw [abs_zero]; exact Int.natCast_nonneg _, by simp [hx k hk]⟩)
end Pay

omit [NeZero q] in
theorem near_bit {a : ZMod q} {B B' : ℕ} (hB : B + B' < q / 2) (h1 : Near a ((q / 2 : ℕ) : ZMod q) B)
    (h0 : Near a 0 B') : False := by
  obtain ⟨e, b1, e1⟩ := h1
  obtain ⟨e', b2, e2⟩ := h0
  have a1 := abs_le.mp b1
  have a2 := abs_le.mp b2
  have z : ((((q / 2 : ℕ) : ℤ) + e - e' : ℤ) : ZMod q) = 0 := by
    rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, ← e1, e2]; simp
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at z
  have := Int.le_of_dvd (by omega) z
  omega
/-- 10 beta < q/2 (5 beta < q/4; implied by 32 beta ≤ q, q ≥ 2): a latch holds at most one u -/
theorem holds_unique (w : S.WF) (hq : 2 ≤ q) {j : ℕ} {st : Bits} {u v : ℕ}
    (hu : S.Holds j st u) (hv : S.Holds j st v) : u = v := by
  have m := w.move
  unfold MoveOK at m
  have m0 := abs_nonneg (32 * S.mv - 19 * (q:ℤ))
  have d : (S.potAt j st + 1) * S.beta ≤ 5 * S.beta :=
    Nat.mul_le_mul_right _ (by have := potAt_le (S := S) j st; omega)
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < S.L0
  · have a := hu.2.2 k hk
    have b := hv.2.2 k hk
    unfold tgt at a b
    cases x : u.testBit k <;> cases y : v.testBit k <;> simp only [x, y, if_true, Bool.false_eq_true, if_false] at a b
    · rfl
    · exact (near_bit (by omega) b a).elim
    · exact (near_bit (by omega) a b).elim
    · rfl
  · have : 2 ^ S.L0 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (by have := hu.1; omega), Nat.testBit_lt_two_pow (by have := hv.1; omega)]

/-! ### Inc is total: Cp exists => every string has an Inc output (order ze, la_{j>0}, F_{L0-1}..F_0, la_0) -/
variable (S) in
structure Cp : Prop where
  r : ∀ j t, ∃ z : Bits, z.length = S.wz ∧ Near (S.phR j z) t S.beta
  t : ∀ j (t : ℕ → ZMod q), ∃ z : Bits, z.length = S.wl ∧ ∀ k < S.L0, Near (S.phT j z k) (t k) S.beta
  m : ∀ (t : ℕ → ZMod q), ∃ z : Bits, z.length = S.wx ∧ ∀ k < S.M, Near (S.phM z k) (t k) S.beta
omit [NeZero q] in
/-- b is parsed from (ze_0, F_0); it does not read la_0 -/
theorem b_omits_la0 {o o' : Bits} (h1 : S.ze o = S.ze o') (h2 : S.F o = S.F o') : S.b o = S.b o' := by
  have a : ∀ j, S.St o (j+1) = S.St o' (j+1) := by
    intro j
    induction j with
    | zero => simp only [St, potAt, h1, h2]
    | succ j ih => rw [St, ih, ← St]
  have : S.p o = S.p o' := by
    funext j
    cases j with
    | zero => simp only [p, St, potAt, h1]
    | succ j => simp only [p, a]
  unfold b; rw [this]
variable (S) in
def bodyP (o : Bits) (j P : ℕ) (nxt : Bits) : Bits :=
  if P = 0 then nxt else List.replicate ((P - S.p o j - 1) * S.c) false ++
    (S.F (S.St o j)).take (S.c + S.len (j+1) + S.p o j * S.c)
variable (S) in
def cell (o : Bits) (j : ℕ) (z nxt : Bits) : Bits :=
  List.replicate S.c false ++ pad (S.bodyP o j (pot (S.phR j z)) nxt) (S.len (j+1) + 4 * S.c)
variable (S) in
def build (o : Bits) (Z A : ℕ → Bits) (x : Bits) : ℕ → Bits
  | 0 => A S.L0 ++ x
  | d + 1 => Z (S.L0 - (d+1)) ++ (A (S.L0 - (d+1)) ++ S.cell o (S.L0 - (d+1)) (Z (S.L0 - (d+1))) (build o Z A x d))
omit [NeZero q] in
theorem parts {z a f : Bits} (hz : z.length = S.wz) (ha : a.length = S.wl) {j : ℕ} (hj : j < S.L0) :
    S.ze (z ++ (a ++ f)) = z ∧ S.la j (z ++ (a ++ f)) = a ∧ S.F (z ++ (a ++ f)) = f := by
  refine ⟨List.take_left' hz, ?_, ?_⟩
  · unfold la; rw [if_pos hj, List.drop_left' hz, List.take_left' ha]
  · unfold F; rw [← List.append_assoc, List.drop_left' (by simp [hz, ha])]
omit [NeZero q] in
theorem inc_exists (w : S.WF) (c : S.Cp) (o : Bits) :
    ∃ N, S.Inc o N ∧ S.MuCp o N := by
  classical
  have L := L0_pos w
  choose Z hZ using fun j => c.r j (S.phR j (S.ze (S.St o j)) + (S.mv : ZMod q))
  have hA : ∀ j, ∃ a : Bits, a.length = S.wl ∧
      (S.Below o j → ∃ j' < j, ∃ u, S.Holds j' (S.St o j') u ∧ ∀ k < S.L0, Near (S.phT j a k) (tgt q u k) S.beta) ∧
      (¬ S.Below o j → ∀ k < S.L0, Near (S.phT j a k) (S.phT j (S.la j (S.St o j)) k) S.beta) := by
    intro j
    by_cases hb : S.Below o j
    · obtain ⟨j', hj', u, hu⟩ := id hb
      obtain ⟨a, h1, h2⟩ := c.t j (tgt q u)
      exact ⟨a, h1, fun _ => ⟨j', hj', u, hu, h2⟩, fun x => absurd hb x⟩
    · obtain ⟨a, h1, h2⟩ := c.t j (S.phT j (S.la j (S.St o j)))
      exact ⟨a, h1, fun x => absurd x hb, fun _ => h2⟩
  choose A hA using hA
  obtain ⟨x, x1, x2⟩ := c.m (S.mu o)
  obtain ⟨N, nL, nj⟩ : ∃ N : ℕ → Bits, N S.L0 = A S.L0 ++ x ∧
      ∀ j < S.L0, N j = Z j ++ (A j ++ S.cell o j (Z j) (N (j+1))) := by
    refine ⟨fun j => S.build o Z A x (S.L0 - j), by simp [build], fun j hj => ?_⟩
    have e1 : S.L0 - j = (S.L0 - (j+1)) + 1 := by omega
    have e2 : S.L0 - (S.L0 - (j+1) + 1) = j := by omega
    show S.build o Z A x (S.L0 - j) = _
    rw [e1, build, e2]
  obtain ⟨a0, a1, a2, a3⟩ : ∃ a0 : Bits, a0.length = S.wl ∧
      (S.f (S.b (N 0)) = S.f S.us → ∀ k < S.L0, Near (S.phT 0 a0 k) (tgt q (S.b (N 0)) k) S.beta) ∧
      (¬ S.f (S.b (N 0)) = S.f S.us → a0 = A 0) := by
    by_cases hh : S.f (S.b (N 0)) = S.f S.us
    · obtain ⟨a, h1, h2⟩ := c.t 0 (tgt q (S.b (N 0)))
      exact ⟨a, h1, fun _ => h2, fun x => absurd hh x⟩
    · exact ⟨A 0, (hA 0).1, fun x => absurd x hh, fun _ => rfl⟩
  obtain ⟨A', A0, Aj, Al⟩ : ∃ A' : ℕ → Bits, A' 0 = a0 ∧ (∀ j, j ≠ 0 → A' j = A j) ∧ ∀ j, (A' j).length = S.wl :=
    ⟨fun j => if j = 0 then a0 else A j, by simp, fun j hj => by simp [hj],
      fun j => by by_cases hj : j = 0 <;> simp [hj, a1, (hA _).1]⟩
  obtain ⟨N', nL', nj', n1⟩ : ∃ N' : ℕ → Bits, N' S.L0 = A' S.L0 ++ x ∧
      (∀ j < S.L0, N' j = Z j ++ (A' j ++ S.cell o j (Z j) (N' (j+1)))) ∧ N' 1 = N 1 := by
    refine ⟨fun j => if j = 0 then Z 0 ++ (a0 ++ S.cell o 0 (Z 0) (N 1)) else N j, ?_, ?_, by simp⟩
    · simp only [if_neg L.ne', nL, Aj _ L.ne']
    · intro j hj
      by_cases h0 : j = 0
      · subst h0; simp [A0]
      · simp only [if_neg h0, if_neg (Nat.succ_ne_zero j), Aj _ h0]; exact nj j hj
  have pr := fun j (hj : j < S.L0) => parts (S := S) (f := S.cell o j (Z j) (N' (j+1))) (hZ j).1 (Al j) hj
  have p0 := parts (S := S) (f := S.cell o 0 (Z 0) (N 1)) (hZ 0).1 (hA 0).1 L
  have eb : S.b (N' 0) = S.b (N 0) := by
    apply b_omits_la0
    · rw [nj' 0 L, nj 0 L, (pr 0 L).1, p0.1]
    · rw [nj' 0 L, nj 0 L, (pr 0 L).2.2, p0.2.2]; show S.cell o 0 (Z 0) (N' 1) = _; rw [n1]
  have hla : ∀ j ≤ S.L0, S.la j (N' j) = A' j := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with l | rfl
    · rw [nj' j l]; exact (pr j l).2.1
    · rw [nL']; unfold la; rw [if_neg (lt_irrefl _), List.take_left' (Al _)]
  have hx : S.ext (N' S.L0) = x := by rw [nL']; exact List.drop_left' (Al _)
  refine ⟨N', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj
    rcases Nat.lt_or_eq_of_le hj with l | rfl
    · rw [nj' j l, S.len_succ l]; simp [(hZ j).1, Al, cell, pad]; omega
    · rw [nL']; simp [len, Al, x1]
  · intro j l; rw [nj' j l, (pr j l).1]; exact (hZ j).2
  · intro hh; unfold Col; rw [hla 0 L.le, A0, eb]; exact a2 (eb ▸ hh)
  · intro j hj hb
    have j0 : j ≠ 0 := by rintro rfl; obtain ⟨_, h, _⟩ := hb; omega
    unfold Col; rw [hla j hj, Aj j j0]; exact (hA j).2.1 hb
  · intro j hj hn hb
    have : A' j = A j := by
      by_cases j0 : j = 0
      · subst j0; rw [A0]; exact a3 (fun y => hn ⟨rfl, by rw [eb]; exact y⟩)
      · exact Aj j j0
    rw [hla j hj, this]; exact (hA j).2.2 hb
  · intro j l
    have e : S.potAt j (N' j) = pot (S.phR j (Z j)) := by
      unfold potAt; rw [if_pos l, nj' j l, (pr j l).1]
    have e2 : S.F (N' j) = S.cell o j (Z j) (N' (j+1)) := by rw [nj' j l]; exact (pr j l).2.2
    rw [e2, cell, w.dec_triv, body, e, bodyP]
  · intro k hk; rw [hx]; exact x2 k hk

/-! ### chains, uniqueness of Val, key order -/
variable (S) in
/-- one hop: any Inc output with the payload copied -/
def Hop (o o' : Bits) : Prop := ∃ N, S.Inc o N ∧ S.MuCp o N ∧ o' = N 0
/-- unbounded rerandomisation: any number of hops, worst-case noise at every hop -/
theorem payload_chain (w : S.WF) {o o' : Bits} (ho : o.length = S.len 0) (h : Relation.ReflTransGen S.Hop o o')
    (m : ℕ) : o'.length = S.len 0 ∧ (S.Lat o → S.Lat o') ∧ (S.Lat o ∨ S.Val o m → S.Lat o' ∨ S.Val o' m) := by
  induction h with
  | refl => exact ⟨ho, id, id⟩
  | tail _ hh ih =>
    obtain ⟨N, h1, h2, rfl⟩ := hh
    exact ⟨h1.len 0 (Nat.zero_le _), fun x => od_lat w ih.1 h1 (ih.2.1 x),
      fun x => payload w ih.1 h1 h2 m (ih.2.2 x)⟩
omit [NeZero q] in
theorem val_unique (w : S.WF) (hq : 2 ≤ q) {o : Bits} {m m' : ℕ} (h : S.Val o m) (h' : S.Val o m') :
    ∀ k < S.M, m.testBit k = m'.testBit k := by
  intro k hk
  have mo := w.move
  unfold MoveOK at mo
  have m0 := abs_nonneg (32 * S.mv - 19 * (q:ℤ))
  have d : (1 + if S.b o < S.us then 1 else 0) * S.beta ≤ 2 * S.beta :=
    Nat.mul_le_mul_right _ (by split <;> omega)
  have a := h k hk
  have b := h' k hk
  unfold tgt at a b
  cases x : m.testBit k <;> cases y : m'.testBit k <;> simp only [x, y, if_true, Bool.false_eq_true, if_false] at a b
  · rfl
  · exact (near_bit (by omega) b a).elim
  · exact (near_bit (by omega) a b).elim
  · rfl
/-- rounding: 1 on [q/4, 3q/4) -/
def rd (x : ZMod q) : Bool := decide (q ≤ 4 * x.val ∧ 4 * x.val < 3 * q)
theorem rd_near (w : S.WF) (hq : 2 ≤ q) {a : ZMod q} {u k B : ℕ} (hB : B ≤ 5 * S.beta) (h : Near a (tgt q u k) B) :
    rd a = u.testBit k := by
  have mo := w.move
  unfold MoveOK at mo
  have m0 := abs_nonneg (32 * S.mv - 19 * (q:ℤ))
  have val : ∀ n : ℤ, 0 ≤ n → n < q → a = (n : ZMod q) → (a.val : ℤ) = n := fun n h0 h1 e => by
    rw [e, ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]
  obtain ⟨e, b, h⟩ := h
  have b := abs_le.mp b
  unfold tgt at h
  unfold rd
  cases x : u.testBit k <;> simp only [x, if_true, Bool.false_eq_true, if_false] at h
  · rw [decide_eq_false_iff_not]
    by_cases s : 0 ≤ e
    · have := val e s (by omega) (by simpa using h); omega
    · have := val (e + q) (by omega) (by omega) (by simpa using h); omega
  · rw [decide_eq_true_iff]
    have := val (((q / 2 : ℕ) : ℤ) + e) (by omega) (by omega) (by rw [Int.cast_add, Int.cast_natCast]; exact h)
    omega
/-- rounding a latch that holds u gives the bits of u -/
theorem read_latch (w : S.WF) (hq : 2 ≤ q) {j : ℕ} {st : Bits} {u : ℕ} (h : S.Holds j st u) :
    S.f u = S.f S.us ∧ u < 2 ^ S.L0 ∧ ∀ k < S.L0, rd (S.phT j (S.la j st) k) = u.testBit k :=
  ⟨h.2.1, h.1, fun k hk => rd_near w hq
    (Nat.mul_le_mul_right _ (by have := potAt_le (S := S) j st; omega)) (h.2.2 k hk)⟩
/-- Read: rounding the payload of a state of value m gives the bits of m, without u* -/
theorem read_val (w : S.WF) (hq : 2 ≤ q) {o : Bits} {m : ℕ} (h : S.Val o m) :
    ∀ k < S.M, rd (S.mu o k) = m.testBit k := fun k hk =>
  rd_near w hq (Nat.mul_le_mul_right _ (by split <;> omega)) (h k hk)

variable (S) in
/-- the start state of Enc, from d levels below the top: zero wheels and latches, F = 0^c, the next level, 0^4c -/
def start (x : Bits) : ℕ → Bits
  | 0 => List.replicate S.wl false ++ x
  | d + 1 => List.replicate S.wz false ++ (List.replicate S.wl false ++
      (List.replicate S.c false ++ (start x d ++ List.replicate (4 * S.c) false)))
omit [NeZero q] in
theorem start_len {x : Bits} (hx : x.length = S.wx) : ∀ d j, j + d = S.L0 → (S.start x d).length = S.len j
  | 0, j, h => by simp [start, len, hx, ← h]
  | d + 1, j, h => by
    rw [S.len_succ (by omega), ← start_len hx d (j + 1) (by omega)]
    simp [start]; omega
omit [NeZero q] in
/-- the start state parses as given -/
theorem start_St (w : S.WF) (hz : ∀ j, S.phR j (List.replicate S.wz false) = 0) {x : Bits} (hx : x.length = S.wx) :
    ∀ j d, j + d = S.L0 → S.St (S.start x S.L0) j = S.start x d
  | 0, d, h => by rw [← h, Nat.zero_add]; rfl
  | j + 1, d, h => by
    have p := parts (S := S) (j := j) (z := List.replicate S.wz false) (a := List.replicate S.wl false)
      (f := List.replicate S.c false ++ (S.start x d ++ List.replicate (4 * S.c) false)) (by simp) (by simp) (by omega)
    have z : S.potAt j (S.start x (d + 1)) = 0 := by
      unfold potAt; rw [if_pos (by omega), start, p.1, hz]; simp [pot, arc, potArc]
    rw [St, start_St w hz hx j (d + 1) (by omega), z, start, p.2.2]
    simp only [Nat.zero_add, Function.iterate_one, w.dec_triv]
    exact List.take_left' (start_len hx d (j + 1) h)
/-- Enc(m), the increment of the start state whose value x has exact phases, is latched or of value m -/
theorem enc_val (w : S.WF) (hz : ∀ j, S.phR j (List.replicate S.wz false) = 0) {x : Bits} (hx : x.length = S.wx)
    {m : ℕ} (hp : ∀ k < S.M, S.phM x k = tgt q m k) {N : ℕ → Bits} (h : S.Inc (S.start x S.L0) N)
    (hm : S.MuCp (S.start x S.L0) N) : S.Lat (N 0) ∨ S.Val (N 0) m :=
  payload_enc w (start_len hx _ 0 (by omega)) h hm m fun k hk => by
    unfold mu ext
    rw [start_St w hz hx S.L0 0 rfl, start, List.drop_left' (by simp), hp k hk]

/-- same public layout and function f, same image y_f (u* itself may differ) -/
structure SameLay (S S' : Sys q Y) : Prop where
  L0 : S.L0 = S'.L0
  c : S.c = S'.c
  wz : S.wz = S'.wz
  wl : S.wl = S'.wl
  wx : S.wx = S'.wx
  beta : S.beta = S'.beta
  f : S.f = S'.f
  yf : S.f S.us = S'.f S'.us
section Keys
variable {S' : Sys q Y} (l : SameLay S S')
include l
omit [NeZero q]
/-- St_j (so the vector copied under r_j) reads only r_a, X_a with a < j -/
theorem key_St (o : Bits) (j : ℕ) (hr : ∀ a < j, S.phR a = S'.phR a) (hx : ∀ a < j, S.dec a = S'.dec a) :
    S.St o j = S'.St o j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have := ih (fun a h => hr a (by omega)) (fun a h => hx a (by omega))
    simp only [St, potAt, ze, F, len, this, hr j (by omega), hx j (by omega), l.L0, l.c, l.wz, l.wl, l.wx]
/-- the plaintext under X_j reads only r_a (a ≤ j), X_a (a < j) and the public strings N j, N (j+1) -/
theorem key_body (o : Bits) (N : ℕ → Bits) (j : ℕ) (hr : ∀ a ≤ j, S.phR a = S'.phR a)
    (hx : ∀ a < j, S.dec a = S'.dec a) : S.body o N j = S'.body o N j := by
  have := key_St l o j (fun a h => hr a h.le) hx
  have hp : S.potAt j = S'.potAt j := by
    funext st; simp only [potAt, ze, hr j le_rfl, l.L0, l.wz]
  unfold body p F len
  rw [hp, this, l.L0, l.c, l.wz, l.wl, l.wx]
theorem key_holds (hr : S.phR = S'.phR) (hx : S.dec = S'.dec) (o : Bits) (a u : ℕ) (ht : S.phT a = S'.phT a) :
    S.Holds a (S.St o a) u ↔ S'.Holds a (S'.St o a) u := by
  have := key_St l o a (fun _ _ => by rw [hr]) (fun _ _ => by rw [hx])
  have y := l.yf
  simp only [Holds, Col, potAt, ze, la, this, hr, ht, y, l.L0, l.wz, l.wl, l.beta]
  rw [l.f]
/-- pot_j and b (the choice f(b) = y_f under t_0) read only the keys r, X -/
theorem key_b (hr : S.phR = S'.phR) (hx : S.dec = S'.dec) (o : Bits) :
    S.p o = S'.p o ∧ S.b o = S'.b o := by
  have st := fun a => key_St l o a (fun _ _ => by rw [hr]) (fun _ _ => by rw [hx])
  have e : S.p o = S'.p o := by
    funext a; simp only [p, potAt, ze, st, hr, l.L0, l.wz]
  exact ⟨e, by unfold b; rw [e, l.L0]⟩
/-- the choice under t_j, j > 0, reads only r, X, t_a (a < j) and y_f; at j = L0 this is Cur -/
theorem key_below (hr : S.phR = S'.phR) (hx : S.dec = S'.dec) (o : Bits) (j : ℕ)
    (ht : ∀ a < j, S.phT a = S'.phT a) : S.Below o j ↔ S'.Below o j :=
  exists_congr fun a => and_congr_right fun ha => exists_congr fun u => key_holds l hr hx o a u (ht a ha)
/-- Cur or Old is decided from the counter's keys and y_f, without u* -/
theorem key_curold (hr : S.phR = S'.phR) (hx : S.dec = S'.dec) (ht : S.phT = S'.phT) (o : Bits) :
    (S.Cur o ∨ S.Old o ↔ S'.Cur o ∨ S'.Old o) := by
  unfold Cur Old
  rw [← l.L0]
  exact or_congr (key_below l hr hx o _ (fun _ _ => by rw [ht]))
    (exists_congr fun u => key_holds l hr hx o _ u (by rw [ht]))
end Keys
omit [NeZero q] in
/-- Cur or Old (so also Lat) exhibits a preimage of y_f -/
theorem curold_inverts {o : Bits} (h : S.Cur o ∨ S.Old o) :
    ∃ j ≤ S.L0, ∃ u, S.Holds j (S.St o j) u ∧ u < 2 ^ S.L0 ∧ S.f u = S.f S.us := by
  rcases h with ⟨j, hj, u, hu⟩ | ⟨u, hu⟩
  · exact ⟨j, hj.le, u, hu, hu.1, hu.2.1⟩
  · exact ⟨_, le_rfl, u, hu, hu.1, hu.2.1⟩

omit [NeZero q] in
theorem bsum_lt_of {p p' : ℕ → ℕ} {r n : ℕ} (h1 : 0 < p r) (h2 : p' r = 0)
    (h3 : ∀ s, r < s → 0 < p' s → 0 < p s) (hn : r + 1 ≤ n) : bsum p' n < bsum p n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have := bsum_lt p' r
    rw [bsum, bsum, if_pos h1, if_neg (by omega)]; omega
  | succ n hn ih =>
    rw [bsum, bsum]
    by_cases c : 0 < p' n
    · rw [if_pos c, if_pos (h3 n (by omega) c)]; omega
    · rw [if_neg c]; omega
/-- P rises as an L-bit integer along unlatched hops: from ANY string and noise, a chain that is still
unlatched after k hops has k < 2^L, L = 4 L0 + 1 (so there is no unlatched cycle) -/
theorem unlatched_bound (w : S.WF) (o : ℕ → Bits) (h0 : (o 0).length = S.len 0)
    (k : ℕ) (hs : ∀ n < k, ∃ N, S.Inc (o n) N ∧ o (n+1) = N 0) (hk : ¬ S.Lat (o k)) : k < 2 ^ (4 * S.L0 + 1) := by
  classical
  have hl : ∀ n ≤ k, (o n).length = S.len 0 := by
    intro n hnk
    cases n with
    | zero => exact h0
    | succ n => obtain ⟨N, a, b⟩ := hs n (by omega); rw [b]; exact a.len 0 (Nat.zero_le _)
  have key : ∀ n ≤ k, ¬ S.Lat (o n) →
      n ≤ bsum (fun s => if s + 1 ∈ S.P (o n) then 1 else 0) (4 * S.L0 + 1) := by
    intro n
    induction n with
    | zero => intro _ _; exact Nat.zero_le _
    | succ n ih =>
      intro hnk hn
      obtain ⟨N, a, b⟩ := hs n (by omega)
      rw [b] at hn ⊢
      have i1 := ih (by omega) (fun x => hn (od_lat w (hl n (by omega)) a x))
      have ne := (P_ok w (N 0)).1
      have le : IsLeast (S.P (N 0)) (Nat.find ne) := ⟨Nat.find_spec ne, fun _ x => Nat.find_min' ne x⟩
      obtain ⟨d2, d3⟩ := od_dRank w (hl n (by omega)) a hn _ le
      have rg := (P_ok w (N 0)).2 _ le.1
      obtain ⟨r, hr⟩ : ∃ r, Nat.find ne = r + 1 := ⟨Nat.find ne - 1, by omega⟩
      rw [hr] at le d2 d3 rg
      have := bsum_lt_of (p := fun s => if s + 1 ∈ S.P (N 0) then 1 else 0)
        (p' := fun s => if s + 1 ∈ S.P (o n) then 1 else 0) (r := r) (n := 4 * S.L0 + 1)
        (by simp [le.1]) (by simp [d2])
        (fun s hs x => by
          have y : s + 1 ∈ S.P (o n) := by by_contra z; simp [z] at x
          simp [d3 _ y (by omega)]) rg.2
      omega
  exact (key k le_rfl hk).trans_lt (bsum_lt _ _)

/-- b = b' + 1, or b = b' - (2^i - 1) (b may drop) -/
theorem od_b_exact (w : S.WF) {o : Bits} (ho : o.length = S.len 0) {N : ℕ → Bits} (h : S.Inc o N) :
    S.b (N 0) = S.b o + 1 ∨ S.b (N 0) + 2 ^ S.idx (N 0) = S.b o + 1 := by
  have a : bsum (S.p (N 0)) (S.idx (N 0)) = 0 := bsum_zero (fun _ hj => S.idx_zero (N 0) hj)
  have b := bsum_full (od_ones w h)
  have key : ∀ n, S.idx (N 0) ≤ n → n ≤ S.L0 → bsum (S.p (N 0)) n = bsum (S.p o) n + 1 ∨
      bsum (S.p (N 0)) n + 2 ^ S.idx (N 0) = bsum (S.p o) n + 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; omega
    | succ n hn ih =>
      intro hL
      rcases Nat.eq_or_lt_of_le hn with rfl | hlt
      · rw [bsum, bsum, if_pos (S.idx_pos (N 0) (by omega))]; split <;> omega
      · have := ih (by omega)
        have e : S.p (N 0) n = S.p o n := by unfold p; rw [od_old w ho h n hlt (by omega)]
        rw [bsum, bsum, e]; omega
  exact key _ (S.idx_le _) le_rfl
end Sys

/-- visits to Z have gaps in [2,5], for every start and noise -/
theorem gaps {q : ℕ} [NeZero q] {mv : ℤ} {beta : ℕ} (h : MoveOK q mv beta) (x : ℕ → ZMod q)
    (hx : ∀ n, Near (x (n+1)) (x n + (mv : ZMod q)) beta) (n : ℕ) :
    (pot (x n) = 0 → pot (x (n+1)) ≠ 0) ∧ ∃ d, 1 ≤ d ∧ d ≤ 5 ∧ pot (x (n+d)) = 0 := by
  refine ⟨fun z => (move_leaves_zero h (hx n) z).ne', ?_⟩
  by_contra hc
  have nz : ∀ d, 1 ≤ d → d ≤ 5 → 0 < pot (x (n+d)) := fun d a b =>
    Nat.pos_of_ne_zero fun z => hc ⟨d, a, b, z⟩
  have a1 := nz 1 (by omega) (by omega)
  have a2 := move_raises_pot h (hx (n+1)) (nz 2 (by omega) (by omega))
  have a3 := move_raises_pot h (hx (n+2)) (nz 3 (by omega) (by omega))
  have a4 := move_raises_pot h (hx (n+3)) (nz 4 (by omega) (by omega))
  have a5 := move_raises_pot h (hx (n+4)) (nz 5 (by omega) (by omega))
  have a6 := pot_le (x (n+4+1))
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

/-- shrunk cells: header h = (a,z) of c bits, Dec_k = w_k xor mask(h,k), mask(h,k) = round(<s_k,a>+z) -/
def maskDec (c : ℕ) (mask : Bits → ℕ → Bool) (x : Bits) : Bits :=
  (x.drop c).mapIdx fun k w => xor w (mask (x.take c) k)
/-- such cells obey the three cell laws of WF once mask(0,k) = 0 -/
theorem maskDec_laws (c : ℕ) (mask : Bits → ℕ → Bool) (h0 : ∀ k, mask (List.replicate c false) k = false) :
    (∀ x, x.length - c ≤ (maskDec c mask x).length) ∧
    (∀ x k, maskDec c mask (x.take (c + k)) = (maskDec c mask x).take k) ∧
    (∀ x, maskDec c mask (List.replicate c false ++ x) = x) := by
  refine ⟨fun x => by simp [maskDec], fun x k => ?_, fun x => ?_⟩
  · unfold maskDec
    rw [List.take_take, Nat.min_eq_left (Nat.le_add_right c k)]
    apply List.ext_getElem
    · simp; omega
    · intro n h1 h2; simp
  · unfold maskDec
    rw [List.drop_left' (by simp), List.take_left' (by simp)]
    apply List.ext_getElem
    · simp
    · intro n h1 h2; simp [h0]

theorem near_iff {q : ℕ} (a b : ZMod q) (B : ℕ) :
    Near a b B ↔ ∃ n < 2 * B + 1, a + (B : ZMod q) = b + ((n : ℕ) : ZMod q) := by
  constructor
  · rintro ⟨e, h1, rfl⟩
    have := abs_le.mp h1
    obtain ⟨n, hn⟩ : ∃ n : ℕ, e + B = n := ⟨(e + B).toNat, by omega⟩
    refine ⟨n, by omega, ?_⟩
    have : ((e + B : ℤ) : ZMod q) = ((n : ℤ) : ZMod q) := by rw [hn]
    push_cast at this
    rw [add_assoc, this]
  · rintro ⟨n, h1, h2⟩
    refine ⟨(n : ℤ) - B, abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
    push_cast
    rw [← add_sub_assoc, ← h2]; ring
instance {q : ℕ} (a b : ZMod q) (B : ℕ) : Decidable (Near a b B) := decidable_of_iff _ (near_iff a b B).symm
section Dec
variable {q : ℕ} {Y : Type} [DecidableEq Y] (S : Sys q Y)
instance (j st u B) : Decidable (S.Col j st u B) := by unfold Sys.Col; infer_instance
instance (j st u) : Decidable (S.Holds j st u) := by unfold Sys.Holds; infer_instance
instance (j st) (R : ℕ → Prop) [DecidablePred R] : Decidable (∃ u, S.Holds j st u ∧ R u) :=
  decidable_of_iff (∃ u < 2 ^ S.L0, S.Holds j st u ∧ R u)
    ⟨fun ⟨u, _, h⟩ => ⟨u, h⟩, fun ⟨u, h⟩ => ⟨u, h.1.1, h⟩⟩
instance (j st) : Decidable (∃ u, S.Holds j st u) :=
  decidable_of_iff (∃ u < 2 ^ S.L0, S.Holds j st u) ⟨fun ⟨u, _, h⟩ => ⟨u, h⟩, fun ⟨u, h⟩ => ⟨u, h.1, h⟩⟩
instance (o j) : Decidable (S.Below o j) := by unfold Sys.Below; infer_instance
instance (o) : Decidable (S.Lat o) := by unfold Sys.Lat Sys.Cur Sys.Old; infer_instance
instance (o N) : Decidable (S.MuCp o N) := by unfold Sys.MuCp; infer_instance
instance (o m) : Decidable (S.Val o m) := by unfold Sys.Val; infer_instance
end Dec

/-! ### Instance: q = 128, beta = 3, move 76 = 19q/32, L0 = 2, u* = 1, f = id, xor cells (c = 1), 7-bit columns -/
namespace OdometerExamples
def val (z : Bits) : ZMod 128 := ((z.foldr (fun b a => 2 * a + b.toNat) 0 : ℕ) : ZMod 128)
def enc (x : ZMod 128) : Bits := (List.range 7).map (Nat.testBit x.val)
def dec : Bits → Bits
  | [] => []
  | h :: x => x.map (xor h)
def S : Sys 128 ℕ where
  L0 := 2
  c := 1
  wz := 7
  wl := 14
  wx := 7
  M := 1
  beta := 3
  mv := 76
  phR := fun _ z => val z
  phT := fun _ z k => val ((z.drop (7 * k)).take 7)
  phM := fun z _ => val (z.take 7)
  dec := fun _ => dec
  f := id
  us := 1
theorem wf : S.WF where
  move := by unfold MoveOK; decide
  us_pos := by decide
  us_lt := by decide
  dec_len := by intro j x; cases x <;> simp [S, dec]
  dec_cut := by
    intro j x k
    cases x with
    | nil => simp [S, dec]
    | cons h x => simp [S, dec, Nat.add_comm 1 k, List.map_take]
  dec_triv := by
    intro j x
    show List.map (xor false) x = x
    induction x with
    | nil => rfl
    | cons a x ih => rw [List.map_cons, ih, Bool.false_xor]
theorem val_enc : ∀ x : ZMod 128, val (enc x) = x := by decide +kernel
theorem enc_len (x : ZMod 128) : (enc x).length = 7 := by simp [enc]
theorem near_refl (x : ZMod 128) (B : ℕ) : Near x x B := ⟨0, by simp, by simp⟩
theorem cp : S.Cp where
  r := fun _ t => ⟨enc t, enc_len t, by simp only [S, val_enc]; exact near_refl _ _⟩
  t := fun _ t => ⟨enc (t 0) ++ enc (t 1), by simp [enc_len, S], fun k hk => by
    have hk : k < 2 := hk
    interval_cases k
    · show Near (val (((enc (t 0) ++ enc (t 1)).drop 0).take 7)) _ _
      rw [List.drop_zero, List.take_left' (enc_len _), val_enc]; exact near_refl _ _
    · show Near (val (((enc (t 0) ++ enc (t 1)).drop 7).take 7)) _ _
      rw [List.drop_left' (enc_len _), List.take_of_length_le (enc_len _).le, val_enc]; exact near_refl _ _⟩
  m := fun t => ⟨enc (t 0), by simp [enc_len, S], fun k hk => by
    have hk : k < 1 := hk
    interval_cases k
    show Near (val ((enc (t 0)).take 7)) _ _
    rw [List.take_of_length_le (enc_len _).le, val_enc]; exact near_refl _ _⟩
/-- every string has an Inc output in the instance -/
theorem total (o : Bits) : ∃ N, S.Inc o N ∧ S.MuCp o N :=
  Sys.inc_exists wf cp o
/-- a real (non-trivial) encryption layer -/
def E (m : Bits) : Bits := true :: m.map not
def top (a b m : ZMod 128) : Bits := enc a ++ enc b ++ enc m
/-- a state at level j with wheel phase z of pot 1, latch phases a, b, above it nxt under two layers -/
def lvl (j : ℕ) (z a b : ZMod 128) (nxt : Bits) : Bits := enc z ++ enc a ++ enc b ++ E (pad (E nxt) (S.len (j+1) + 4))
def new (o : Bits) (j : ℕ) (z a b : ZMod 128) (nxt : Bits) : Bits :=
  enc z ++ enc a ++ enc b ++ E (pad (S.bodyP o j (pot z) nxt) (S.len (j+1) + 4))
def round (x : ZMod 128) : Bool := decide (32 ≤ x.val ∧ x.val < 96)
/-- wrap: both wheels in arc 10, payload phase q/4 - 1, no latch -/
def o1 : Bits := lvl 0 80 32 32 (lvl 1 80 32 32 (top 32 32 31))
def N1 : ℕ → Bits
  | 0 => new o1 0 31 35 29 (new o1 1 25 35 35 (top 29 29 34))
  | 1 => new o1 1 25 35 35 (top 29 29 34)
  | _ => top 29 29 34
theorem inc1 : S.Inc o1 N1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
/-- rounding of the payload is NOT invariant on all strings (unlatched, one Inc, wrap) -/
theorem payload_rounding_moves : o1.length = S.len 0 ∧ S.Inc o1 N1 ∧ S.MuCp o1 N1 ∧ ¬ S.Lat (N1 0) ∧ S.b o1 = 3 ∧ S.b (N1 0) = 0 ∧
    S.mu o1 0 = 31 ∧ S.mu (N1 0) 0 = 34 ∧ round (S.mu o1 0) ≠ round (S.mu (N1 0) 0) :=
  ⟨by decide +kernel, inc1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
/-- i = 1 < L0, pot 1 -> 4 (two trivial layers), unlatched, Val = 1 at extreme noise; b DROPS from 3 to 2 -/
def o2 : Bits := lvl 0 80 32 32 (lvl 1 119 32 32 (top 32 32 67))
def N2 : ℕ → Bits
  | 0 => new o2 0 31 35 29 (new o2 1 70 35 35 (top 29 29 70))
  | 1 => new o2 1 70 35 35 (top 29 29 70)
  | _ => top 29 29 70
theorem inc2 : S.Inc o2 N2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem nonvac_step : o2.length = S.len 0 ∧ S.Inc o2 N2 ∧ S.MuCp o2 N2 ∧ ¬ S.Lat (N2 0) ∧ S.Val o2 1 ∧
    S.p o2 1 = 1 ∧ S.p (N2 0) 0 = 0 ∧ S.p (N2 0) 1 = 4 ∧ S.b o2 = 3 ∧ S.b (N2 0) = 2 ∧ S.St (N2 0) 2 ≠ N2 2 :=
  ⟨by decide +kernel, inc2, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
/-- latched input (la_0 holds u* = 1 at noise 2 beta), wrap: the copy in la_0 is lost to pot 0, la_2 is rewritten -/
def o3 : Bits := lvl 0 80 70 6 (lvl 1 80 32 32 (top 32 32 31))
def N3 : ℕ → Bits
  | 0 => new o3 0 31 73 9 (new o3 1 25 67 3 (top 61 125 34))
  | 1 => new o3 1 25 67 3 (top 61 125 34)
  | _ => top 61 125 34
theorem inc3 : S.Inc o3 N3 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem nonvac_lat : o3.length = S.len 0 ∧ S.Inc o3 N3 ∧ S.Lat o3 ∧ ¬ S.Holds 0 (N3 0) 1 ∧
    S.Holds 2 (S.St (N3 0) 2) 1 :=
  ⟨by decide +kernel, inc3, by decide +kernel, by decide +kernel, by decide +kernel⟩
/-- the trivial state (all zero, payload 1); Enc(1) = its Inc has b = 1 = u*, latches, and top LEAVES P:
the second rank condition fails on this latched output, so the hypothesis ¬Lat of od_dRank is needed -/
def o5 : Bits := enc 0 ++ enc 0 ++ enc 0 ++
  (false :: pad (enc 0 ++ enc 0 ++ enc 0 ++ (false :: pad (top 0 0 64) (S.len 2 + 4))) (S.len 1 + 4))
def N5 : ℕ → Bits
  | 0 => new o5 0 76 64 0 (new o5 1 76 0 0 (top 0 0 64))
  | 1 => new o5 1 76 0 0 (top 0 0 64)
  | _ => top 0 0 64
theorem inc5 : S.Inc o5 N5 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ctl_latched : S.WF ∧ o5.length = S.len 0 ∧ S.Inc o5 N5 ∧ S.b o5 = 0 ∧ S.b (N5 0) = 1 ∧ ¬ S.Lat o5 ∧ S.Lat (N5 0) ∧
    ¬ Sys.DRank (S.P (N5 0)) (S.P o5) := by
  have b0 : S.b o5 = 0 := by decide +kernel
  have b1 : S.b (N5 0) = 1 := by decide +kernel
  have p0 : S.p (N5 0) 0 = 4 := by decide +kernel
  refine ⟨wf, by decide +kernel, inc5, b0, b1, by decide +kernel, by decide +kernel, fun h => ?_⟩
  have l : IsLeast (S.P (N5 0)) 1 :=
    ⟨Or.inl ⟨0, by decide, 4, by decide, p0.ge, by decide⟩, fun r hr => (Sys.Pg_range hr).1⟩
  rcases (h 1 l).2 9 (Or.inr ⟨by decide, by rw [b0]; decide⟩) (by decide) with ⟨j, hj, a, h1, _, e⟩ | ⟨_, x⟩
  · have hj : j < 2 := hj
    unfold Sys.rk at e; omega
  · rw [b1] at x; exact absurd x (by decide)
/-- o5 is the start state of Enc(1), and the hypotheses of enc_val hold in the instance -/
theorem start_o5 : S.start (enc 64) S.L0 = o5 ∧ (∀ j, S.phR j (List.replicate S.wz false) = 0) ∧
    (enc 64).length = S.wx ∧ ∀ k < S.M, S.phM (enc 64) k = Sys.tgt 128 1 k :=
  ⟨by decide, fun _ => (by decide : val (List.replicate 7 false) = 0), by decide, by decide⟩
/-- With u* known, a free sig is latched at rank 1 (Bad+ is false on it and on all its descendants) -/
def o4 : Bits := enc 64 ++ enc 64 ++ enc 0 ++ List.replicate (1 + S.len 1 + 4) false
theorem planted : o4.length = S.len 0 ∧ S.p o4 0 = 4 ∧ S.Lat o4 ∧
    ∀ o', Relation.ReflTransGen S.Hop o4 o' → S.Lat o' :=
  have a : o4.length = S.len 0 := by decide +kernel
  have b : S.Lat o4 := by decide +kernel
  ⟨a, by decide +kernel, b, fun _ h => (Sys.payload_chain wf a h 0).2.1 b⟩
/-- controls for the wheel: a move of q/2, or noise beta = q/32 + 1, breaks move_raises_pot -/
theorem ctl_wheel : (∃ x : ZMod 128, 0 < pot (x + 64) ∧ ¬ pot x < pot (x + 64)) ∧
    (∃ x y : ZMod 128, Near y (x + 76) 5 ∧ 0 < pot y ∧ ¬ pot x < pot y) :=
  ⟨⟨48, by decide +kernel, by decide +kernel⟩, ⟨48, 119, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
/-- 32 ∤ q: at q = 33 and beta = 1, where 32 beta < q, no move meets MoveOK, and both roundings of 19q/32 = 19.6 fail (19: move_raises_pot, 20: move_leaves_zero);
so the bound beta < q/32 needs 32 | q, or the rounding counted inside beta (MoveOK) -/
theorem ctl_round : (32 * 1 < 33 ∧ 32 * 19 < 19 * 33 ∧ 19 * 33 < 32 * 20) ∧ (∀ mv, ¬ MoveOK 33 mv 1) ∧
    (∃ x y : ZMod 33, Near y (x + 19) 1 ∧ 0 < pot y ∧ ¬ pot x < pot y) ∧
    (∃ x y : ZMod 33, Near y (x + 20) 1 ∧ pot x = 0 ∧ pot y = 0) :=
  ⟨by decide, fun mv h => by
    unfold MoveOK at h
    have a := le_abs_self (32 * mv - 19 * ((33 : ℕ) : ℤ))
    have b := neg_abs_le (32 * mv - 19 * ((33 : ℕ) : ℤ))
    omega,
   ⟨31, 16, by decide +kernel, by decide +kernel, by decide +kernel⟩,
   ⟨12, 0, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
/-- u* = 3: trivial wheels, payload phase m; one Inc, b 0 -> 1 < u*, unlatched, top stays -/
def S3 : Sys 128 ℕ := { S with us := 3 }
theorem wf3 : S3.WF := ⟨wf.move, by decide, by decide, wf.dec_len, wf.dec_cut, wf.dec_triv⟩
def o6 (m : ZMod 128) : Bits := enc 0 ++ enc 0 ++ enc 0 ++
  (false :: pad (enc 0 ++ enc 0 ++ enc 0 ++ (false :: pad (top 0 0 m) (S.len 2 + 4))) (S.len 1 + 4))
def N6 (m : ZMod 128) : ℕ → Bits
  | 0 => new (o6 m) 0 79 3 125 (new (o6 m) 1 73 3 3 (top 125 3 (m + 3)))
  | 1 => new (o6 m) 1 73 3 3 (top 125 3 (m + 3))
  | _ => top 125 3 (m + 3)
/-- m = 64: unlatched Enc(1); m = 70: payload at the 2 beta bound -/
theorem nonvac_top : ∀ m ∈ [(64 : ZMod 128), 70], (o6 m).length = S3.len 0 ∧ S3.Inc (o6 m) (N6 m) ∧
    S3.MuCp (o6 m) (N6 m) ∧ S3.b (o6 m) = 0 ∧ S3.b (N6 m 0) = 1 ∧ ¬ S3.Lat (N6 m 0) ∧ S3.mu (o6 m) 0 = m ∧
    S3.Val (o6 m) 1 ∧ S3.Val (N6 m 0) 1 := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;>
  exact ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
/-- unlatched wrap: the payload goes from the beta bound (67) to the 2 beta bound (70) -/
def o7 : Bits := lvl 0 80 32 32 (lvl 1 80 32 32 (top 32 32 67))
def N7 : ℕ → Bits
  | 0 => new o7 0 31 35 29 (new o7 1 25 35 35 (top 29 29 70))
  | 1 => new o7 1 25 35 35 (top 29 29 70)
  | _ => top 29 29 70
theorem nonvac_wrap : o7.length = S3.len 0 ∧ S3.Inc o7 N7 ∧ S3.MuCp o7 N7 ∧ ¬ S3.Lat (N7 0) ∧ S3.b o7 = 3 ∧
    S3.b (N7 0) = 0 ∧ S3.Val o7 1 ∧ S3.mu (N7 0) 0 = 70 ∧ S3.Val (N7 0) 1 :=
  ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
/-- two counters with one layout and one image, and different secret points -/
theorem sameLay : Sys.SameLay { S with f := (· % 2) } { S3 with f := (· % 2) } ∧ S.us ≠ S3.us :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide⟩
end OdometerExamples
end HiddenCounter
#print axioms HiddenCounter.arc_move
#print axioms HiddenCounter.moveOK_of_dvd
#print axioms HiddenCounter.arc_step
#print axioms HiddenCounter.move_leaves_zero
#print axioms HiddenCounter.move_raises_pot
#print axioms HiddenCounter.bsum_eq
#print axioms HiddenCounter.Sys.St_len
#print axioms HiddenCounter.Sys.odometer_facts
#print axioms HiddenCounter.Sys.od_lat
#print axioms HiddenCounter.Sys.rk_lt
#print axioms HiddenCounter.Sys.P_ok
#print axioms HiddenCounter.Sys.od_dRank
#print axioms HiddenCounter.Sys.descent_closure
#print axioms HiddenCounter.Sys.payload
#print axioms HiddenCounter.Sys.payload_enc
#print axioms HiddenCounter.Sys.holds_unique
#print axioms HiddenCounter.Sys.b_omits_la0
#print axioms HiddenCounter.Sys.inc_exists
#print axioms HiddenCounter.Sys.payload_chain
#print axioms HiddenCounter.Sys.val_unique
#print axioms HiddenCounter.Sys.read_latch
#print axioms HiddenCounter.Sys.read_val
#print axioms HiddenCounter.Sys.enc_val
#print axioms HiddenCounter.OdometerExamples.start_o5
#print axioms HiddenCounter.Sys.key_holds
#print axioms HiddenCounter.Sys.key_St
#print axioms HiddenCounter.Sys.key_body
#print axioms HiddenCounter.Sys.key_below
#print axioms HiddenCounter.Sys.key_curold
#print axioms HiddenCounter.Sys.curold_inverts
#print axioms HiddenCounter.Sys.od_b_exact
#print axioms HiddenCounter.gaps
#print axioms HiddenCounter.maskDec_laws
#print axioms HiddenCounter.OdometerExamples.wf
#print axioms HiddenCounter.OdometerExamples.cp
#print axioms HiddenCounter.OdometerExamples.total
#print axioms HiddenCounter.OdometerExamples.payload_rounding_moves
#print axioms HiddenCounter.OdometerExamples.nonvac_step
#print axioms HiddenCounter.OdometerExamples.nonvac_lat
#print axioms HiddenCounter.OdometerExamples.ctl_latched
#print axioms HiddenCounter.OdometerExamples.planted
#print axioms HiddenCounter.OdometerExamples.ctl_wheel
#print axioms HiddenCounter.OdometerExamples.ctl_round
#print axioms HiddenCounter.Sys.unlatched_bound
#print axioms HiddenCounter.Sys.key_b
#print axioms HiddenCounter.OdometerExamples.wf3
#print axioms HiddenCounter.OdometerExamples.sameLay
#print axioms HiddenCounter.OdometerExamples.nonvac_top
#print axioms HiddenCounter.OdometerExamples.nonvac_wrap
