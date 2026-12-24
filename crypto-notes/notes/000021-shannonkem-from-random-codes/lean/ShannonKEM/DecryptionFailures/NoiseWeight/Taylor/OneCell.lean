import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.Digits
import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.RationalSteps
/-! This file proves that one cell of the computation for the Taylor bound on the distribution of
the noise weight is sound, in the sense of `Lay`. The main result, `cell_ok`, says that under the
side conditions `Ctx` and for a size `u ≤ k.l`, if `P.cell` succeeds on sound cells of the two
preceding layers, then its continuation accepts a sound cell of the next layer. -/
noncomputable section
namespace ShannonKEM.Slots.Taylor
open NoiseLaw.Packed Counting Scheme
/-- The bound of a cell for the sign `s`. -/
def T.sd (x : T) (s : Bool) : ℕ := cond s x.p x.m
section
variable (k : P) (j a z : ℕ)
/-- This is digit `j` of `x` read as a signed number, that is, with the offset `2 ^ (k.w - 1)`
subtracted. -/
def sv (x : ℕ) : ℚ := dig k.b x j - (2 ^ (k.w - 1) : ℕ)
/-- The relation `Bd` for the noise weight of digit `j`, and total overlaps from `a` to `z`. -/
abbrev Bx (i : ℕ) := Bd k.n k.l k.a k.t (k.v + j) k.Q k.o k.c a z (i + 1)
/-- Digit `j` of `x` is the term `γ` up to the error `e`, in units of `μ * 2 ^ u`. -/
def Near (i : ℕ) (μ : ℚ) (u x e : ℕ) : Prop := ∀ s, sgn s * (γ k.n k.l k.a k.t (k.v + j) i u - μ * 2 ^ u * sv k j x) ≤ μ * 2 ^ u * e
/-- The cell `x` is sound for weight `i - 1` and size `u`, in units of `μ * 2 ^ u`. -/
structure Lay (i : ℕ) (μ : ℚ) (N u : ℕ) (x : T) : Prop where
  sz : S k j x.z 1 (dig k.b x.z j)
  sa : S k j x.a 4 (dig k.b x.a j)
  sp : ∀ s, S k j (x.sd s) 4 (dig k.b (x.sd s) j)
  g : u ≤ k.l → Near k j i μ u x.z x.e
  bN : ∀ s, Bx k j a z i s u (μ * 2 ^ u * N)
  ba : ∀ s, Bx k j a z i s u (μ * 2 ^ u * dig k.b x.a j)
  bp : ∀ s, Bx k j a z i s u (μ * 2 ^ u * sv k j (x.sd s))
/-- The constants `r` are the right ones for the step from the weight `i`, nothing overflows, and
the range `d` contains the one from `a` to `z`. -/
structure Ctx (r : R) (d : B) (i N O : ℕ) (ν x : ℚ) : Prop where
  o : Ok k j
  p : 0 ≤ ν ∧ (0 : ℚ) ≤ r.al ∧ i < k.t ∧ (r.be : ℚ) = (k.t - i - 1) * (k.t - i) * ((i + 1) * i)
  q : (r.f : ℚ) = (k.t - i) * x ∧ (r.al : ℚ) = (i + 1) * x ∧ (r.C : ℚ) = (k.t - i) * i * ((k.n - i + 1) * (k.t - i + 1))
  n : 2 * k.a * k.l ≤ k.n ∧ k.t ≤ k.n ∧ r.σ + k.w < k.b
  d : d.a ≤ a ∧ a ≤ z ∧ z ≤ d.z
  m : r.al * (4 * k.Q) * 12 + r.al * (40 * k.Q / 13 + 1) * 8 + r.al * (16 * k.Q / 13 + 1) * 4 + r.be * 4 ≤ k.H
  f : r.far ≤ 0 ∨ r.N ≤ 3 * (2 ^ k.w - 1)
  N : r.N = (r.al * (9 * k.Q) * N + r.be * O) >>> r.σ + 2 ^ k.w
end
variable {k : P} {j a z i N O u x e : ℕ} {r : R} {d : B} {ν κ μ : ℚ} {y : T} {X : ℕ → T} {go : T → Bool}
/-- A shift rounds down by less than one unit. -/
theorem shr_up (x σ : ℕ) : (x : ℚ) ≤ 2 ^ σ * (x >>> σ : ℕ) + 2 ^ σ := by
  have := Nat.lt_mul_div_succ x (Nat.two_pow_pos σ)
  rw [Nat.shiftRight_eq_div_pow]; norm_cast; rw [Nat.mul_succ] at this; omega
/-- The bound for one sign is sound: the checked coefficients satisfy `Rule`, and the result is at
least the sum of the term, the correction and the older bound. -/
theorem side_ok {g y n m} {go : ℕ → Bool} (c : Ctx k j a z r d i N O ν κ) {W V : ℕ → ℕ} (hW : ∀ i, i ≤ 5 → S k j (W i) 4 (dig k.b (W i) j)) (hV : ∀ i, i ≤ 5 → S k j (V i) 4 (dig k.b (V i) j))
    [S k j g 2 n] [S k j y 4 m] (b : 2 ^ r.σ * 2 + r.al * (d.a + (d.z - d.a) + k.Q + k.o * u + k.c * (u * (u - 1) / 2)) + r.be * 4 ≤ k.H)
    (h : k.side r d u g y (W 0) (W 2) (W 3) (W 4) (W 5) (V 1) (V 2) (V 3) (V 4) go = true) : ∃ q ρ, go (k.cut q) = true ∧
    Rule k.l k.Q k.o k.c a z u (fun i => 2 ^ i * sv k j (W i)) (fun i => 2 ^ i * sv k j (V i)) ρ ∧
    2 ^ r.σ * ((n : ℚ) - (2 ^ (k.w - 1) : ℕ) - 1) + r.al * ρ + r.be * (m - (2 ^ (k.w - 1) : ℕ)) ≤ 2 ^ r.σ * sv k j (k.cut q) := by
  have guess_ok {a u N e2 e3 e4 e5 o1 o2 o3 o4 go} (h : k.guess a u N e2 e3 e4 e5 o1 o2 o3 o4 go = true) : ∃ α a1 a2 a3, go α a1 (k.cut a2) (k.cut a3) = true := ⟨_, _, _, _, h⟩
  simp only [P.side] at h
  obtain ⟨α, a1, a2, a3, h⟩ := guess_ok h
  have := hW 0 (by decide); have := hW 2 (by decide); have := hW 3 (by decide); have := hW 4 (by decide); have := hW 5 (by decide)
  have := hV 1 (by decide); have := hV 2 (by decide); have := hV 3 (by decide); have := hV 4 (by decide)
  simp only [P.cases, P.s2, P.f3, P.f4, and_iff, Bool.or_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h5, ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h6⟩, h7⟩ := h
  have o := c.o
  obtain ⟨q, h, -, h7⟩ := quo_ok o h7 c.n.2.2 (by simp only [Nat.mul_one]; exact b) (by rw [Nat.add_assoc d.a, Nat.add_assoc d.a, Nat.add_assoc d.a, Nat.mul_add] at b; show r.al * d.a + r.be ≤ _; omega)
  replace h5 := le_ok o h5; replace h6 := le_ok o h6
  replace h0 := And.intro (And.intro (le_ok o h0.1.1.1) (le_ok o h0.1.1.2)) (And.intro (le_ok o h0.1.2) (le_ok o h0.2))
  replace h1 := h1.imp_right fun h => And.intro (And.intro (le_ok o h.1.1.1) (le_ok o h.1.1.2)) (And.intro (le_ok o h.1.2) (le_ok o h.2))
  replace h2 := h2.imp_right fun h => And.intro (And.intro (le_ok o h.1.1.1) (le_ok o h.1.1.2)) (And.intro (le_ok o h.1.2) (le_ok o h.2))
  replace h3 := h3.imp_right fun h => And.intro (le_ok o h.1) (le_ok o h.2)
  replace h4 := h4.imp_right fun h => And.intro (le_ok o h.1) (le_ok o h.2)
  have e := c.d
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, ← Nat.choose_two_right, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat, Nat.cast_sub (show d.a ≤ d.z by omega), Nat.cast_pow _ r.σ] at h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨q, sv k j (k.cut α) * d.a + dig k.b (k.cut (k.ts α (k.cu 1))) j * (d.z - d.a) + dig k.b (k.cut a1) j * k.Q + dig k.b (k.cut a2) j * (k.o * u) + dig k.b (k.cut a3) j * (k.c * Nat.choose u 2), h,
    cased (sv k j (k.cut α)) (dig k.b (k.cut a1) j) (dig k.b (k.cut a2) j) (dig k.b (k.cut a3) j) ⟨Rat.natCast_nonneg, Rat.natCast_nonneg, Rat.natCast_nonneg⟩ (fun y w => ?_) ?_ (fun w => ?_) (fun w => ?_) (fun w => ?_) fun w => ?_, ?_⟩ <;> simp only [sv]
  · have x1 := mul_le_mul_of_nonneg_left h6 (Rat.natCast_nonneg (a := y - d.a))
    have x2 := mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (show y ≤ d.z by omega)) (Rat.natCast_nonneg (a := dig k.b (k.cut (k.ts α (k.cu 1))) j))
    rw [Nat.cast_sub (by omega)] at x1
    keep x1 x2; lin
  · keep h0; refine ⟨?_, ?_, ?_, ?_⟩ <;> lin
  · have := h1.resolve_left (by omega); keep this; refine ⟨?_, ?_, ?_, ?_⟩ <;> lin
  · have := h2.resolve_left (by omega); keep this h5; refine ⟨?_, ?_, ?_, ?_⟩ <;> lin
  · have := h3.resolve_left (by omega); keep this h5; refine ⟨?_, ?_⟩ <;> lin
  · have := h4.resolve_left (by omega); keep this h5; refine ⟨?_, ?_⟩ <;> lin
  · generalize (2 : ℚ) ^ r.σ = τ at *; keep h7; lin
/-- A bound on the rounded term plus its error is a bound on the term. -/
theorem Near.le {s w} (h : Near k j i μ u x e) (p : 0 ≤ μ) (q : sgn s * sv k j x + e ≤ w) : sgn s * γ k.n k.l k.a k.t (k.v + j) i u ≤ μ * 2 ^ u * w := by
  have a := h s; have b := mul_le_mul_of_nonneg_left q (Rat.mul_nonneg p (pow_nonneg zero_le_two u))
  generalize μ * 2 ^ u = w at *; keep a b; lin
/-- A bound that holds for both signs gives a sound cell. -/
theorem both_ok {w n} (o : Ok k j) (h : S k j x 1 (dig k.b x j)) (g : u ≤ k.l → Near k j i μ u x e) (b : ∀ s, Bx k j a z i s u (μ * 2 ^ u * N)) [S k j w 3 n] (c : ∀ s, Bx k j a z i s u (μ * 2 ^ u * n)) :
    Lay k j a z i μ N u (k.both x e w) :=
  have p := S.own (x := w.add (k.cu 1)) o
  ⟨h, (S.own (x := w) o).1, fun s => s.casesOn p.1 p.1, g, b, fun s => (c s).more (le_of_eq (congrArg (fun n : ℕ => _ * (n : ℚ)) (S.own (x := w) o).2.symm)), fun s => (c s).more (le_of_eq (congrArg _ (by
    rw [show T.sd _ s = w.add (k.cu 1) from s.casesOn rfl rfl, sv, p.2, Nat.one_mul, Rat.natCast_add, Rat.add_sub_cancel])))⟩
section
variable (c : Ctx k j a z r d i N O ν κ) (hy : Lay k j a z i (i * (i + 1) * ν) O u y) (hX : ∀ h, h ≤ 5 → Lay k j a z (i + 1) (r.al * ν) N (u + h) (X h))
include c hy hX
section
variable (sx : S k j x 1 (dig k.b x j)) (g : Near k j (i + 2) (2 ^ r.σ * ν) u x e) (he : e ≤ 2 ^ (k.w - 2)) (b : ∀ s, Bx k j a z (i + 2) s u (2 ^ r.σ * ν * 2 ^ u * r.N))
include sx g he b
/-- A cell inside the window is sound. -/
theorem win_ok (h : k.win r d u y (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) go e x = true) : ∃ w, go w = true ∧ Lay k j a z (i + 2) (2 ^ r.σ * ν) r.N u w := by
  simp only [P.win, and_iff, Nat.ble_eq] at h
  have o := c.o
  have μ0 : 0 ≤ 2 ^ r.σ * ν := Rat.mul_nonneg (pow_nonneg (by decide) _) c.p.1
  have : S k j ((e.add 1).mul k.U) 1 (e + 1) := S.all (x := e + 1) fun o => by have := o.two; omega
  have : S k j y.p 4 _ := hy.sp true; have : S k j y.m 4 _ := hy.sp false
  obtain ⟨p, ρ, h', R, q⟩ := side_ok c (fun i w => (hX i w).sp true) (fun i w => (hX i w).sp false) h.1.1 h.2
  obtain ⟨m, ρ', h', R', q'⟩ := side_ok c (fun i w => (hX i w).sp false) (fun i w => (hX i w).sp true) h.1.1 h'
  simp only [and_iff] at h'
  have x1 := le_ok o h.1.2; have x2 := le_ok o h'.1.1; have x3 := le_ok o h'.1.2
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at x1 x2 x3 q q'
  have v := Rat.mul_nonneg μ0 (pow_nonneg zero_le_two u)
  have B := put (s := true) (fun s h => sv k j ((X h).sd s)) c.p (fun s h w => (hX h w).bp s) (hy.bp _) R (g.le μ0 (by rw [show sgn true = 1 from rfl, sv]; keep; lin)) q
  have B' := put (s := false) (fun s h => sv k j ((X h).sd s)) c.p (fun s h w => (hX h w).bp s) (hy.bp _) R' (g.le μ0 (by rw [show sgn false = -1 from rfl, sv]; keep x1; lin)) q'
  exact ⟨_, h'.2, sx, S.up (n := 1) (by decide), fun s => s.casesOn (S.up (h := S.cut) (by decide)) (S.up (h := S.cut) (by decide)), fun _ => g, b,
    fun s => s.casesOn (B'.more (mul_le_mul_of_nonneg_left (by rw [sv]; keep x3; lin) v)) (B.more (mul_le_mul_of_nonneg_left (by rw [sv]; keep x2; lin) v)), fun s => s.casesOn B' B⟩
/-- A cell outside the window is sound. -/
theorem mid_ok (h : k.mid r y (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) go e x = true) : ∃ w, go w = true ∧ Lay k j a z (i + 2) (2 ^ r.σ * ν) r.N u w := by
  simp only [P.mid, and_iff] at h
  have o := c.o
  have : S k j ((e.add 2).mul k.U) 1 (e + 2) := S.all (x := e + 2) fun o => by have := o.two; omega
  have : S k j (k.low (k.w.sub 1)) 1 (2 ^ (k.w - 1) - 1) := S.all (x := 2 ^ (k.w - 1) - 1) fun o => by have := o.two; omega
  have := S.low (k := k) (j := j) (x := k.abs x) (r := k.w.sub 1) (Nat.sub_le ..)
  have := hy.sa; have := (hX 0 (by decide)).sa; have := (hX 1 (by decide)).sa; have := (hX 2 (by decide)).sa; have := (hX 3 (by decide)).sa; have := (hX 4 (by decide)).sa; have := (hX 5 (by decide)).sa
  obtain ⟨q, h', -, x3⟩ := quo_ok o h.2 c.n.2.2 c.m (Nat.zero_le _)
  have x1 := le_ok o h.1.1; have x2 := le_ok o h.1.2
  have y3 := Rat.natCast_le_natCast.2 (show 40 * k.Q ≤ 13 * (40 * k.Q / 13 + 1) by omega); have y5 := Rat.natCast_le_natCast.2 (show 16 * k.Q ≤ 13 * (16 * k.Q / 13 + 1) by omega)
  have n (h) := Rat.natCast_nonneg (a := dig k.b (X h).a j)
  have n0 := n 0; have n1 := n 1; have n2 := n 2; have n3 := n 3; have n4 := n 4; have n5 := n 5
  replace y5 := mul_le_mul_of_nonneg_left y5 n5; have y4 := mul_le_mul_of_nonneg_left y3 n4; replace y3 := mul_le_mul_of_nonneg_left y3 n3
  simp only [Nat.add_eq, Nat.mul_eq, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat, Nat.cast_sub (Nat.two_pow_pos _)] at x1 x2 x3 y3 y4 y5
  refine ⟨_, h', both_ok o sx (fun _ => g) b fun s => put (x := dig k.b ((k.abs x).land (k.low (k.w.sub 1))) j + e + 1) (fun _ h => dig k.b (X h).a j) c.p (fun s h w => (hX h w).ba s) (hy.ba s)
    (cased (r := 4 * k.Q * (dig k.b (X 0).a j + dig k.b (X 1).a j + dig k.b (X 2).a j) + ((40 * k.Q / 13 : ℕ) + 1) * (dig k.b (X 3).a j + dig k.b (X 4).a j) + ((16 * k.Q / 13 : ℕ) + 1) * dig k.b (X 5).a j)
      0 (4 * (dig k.b (X 0).a j + dig k.b (X 1).a j + dig k.b (X 2).a j) + 40 / 13 * (dig k.b (X 3).a j + dig k.b (X 4).a j) + 16 / 13 * dig k.b (X 5).a j) 0 0 ?_ (fun _ _ => by keep y3 y4 y5; lin) ?_ (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) fun _ => ?_)
    (g.le (Rat.mul_nonneg (pow_nonneg (by decide) _) c.p.1) (by cases s <;> simp only [sgn, sv] <;> keep x1 x2 <;> lin)) (by
      simp only [Rat.natCast_add, Rat.natCast_ofNat]; generalize (2 : ℚ) ^ r.σ = τ at *; keep x3; lin)⟩ <;> keep n0 n1 n2 n3 n4 n5 <;> (repeat' apply And.intro) <;> lin
end
/-- From sound cells for the two preceding weights, `cell` computes a sound cell for the next. -/
theorem cell_ok (hu : u ≤ k.l) (h : k.cell r d u y (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) go = true) : ∃ w, go w = true ∧ Lay k j a z (i + 2) (2 ^ r.σ * ν) r.N u w := by
  simp only [P.cell, P.term, and_iff, Nat.ble_eq] at h
  have o := c.o
  have h0 := hX 0 (by decide); have h1 := hX 1 (by decide)
  have := hy.sz; have := h0.sz; have := h1.sz
  obtain ⟨⟨b, h'⟩, h⟩ := h
  obtain ⟨q, h, x1, x2⟩ := quo_ok o h c.n.2.2 (by simpa only [Nat.mul_one, Nat.add_eq] using b) (by simp only [Nat.add_eq] at b ⊢; generalize 2 ^ r.σ = τ at b; omega)
  generalize he : Nat.add (Nat.shiftRight _ _) 2 = e at h h'
  have ⟨p1, p2, p3, p4⟩ := c.p
  have ⟨q1, q2, q3⟩ := c.q
  have l1 : 2 * k.a * u ≤ k.n := Nat.le_trans (Nat.mul_le_mul_left _ hu) c.n.1
  have n (a b : ℕ) (h : b ≤ a) : (0 : ℚ) ≤ a - b := sub_nonneg.2 (mod_cast h)
  have τ0 : (0 : ℚ) ≤ 2 ^ r.σ := pow_nonneg (by decide) _
  have g : Near k j (i + 2) (2 ^ r.σ * ν) u (k.cut q) e := fun s => by
    have x3 := shr_up (r.f * (k.n - 2 * k.a * u) * (X 0).e + r.f * (2 * k.a * (k.l - u)) * (X 1).e + r.C * y.e) r.σ
    have g0 := h0.g hu s; have g2 := hy.g hu !s
    have i0 := Rat.natCast_nonneg (a := i)
    have n1 := n _ _ (Nat.le_of_lt p3); have n2 := n _ _ l1; have n3 := n k.n i (by have := c.n; omega)
    rw [← he, Rat.mul_assoc _ ν]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.shiftRight_eq', Nat.add_zero, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat, Nat.cast_sub l1, Nat.cast_sub hu, Nat.cast_pow _ r.σ, q1, q2, q3, Rat.mul_assoc _ ν,
      show sgn (!s) = -sgn s from s.casesOn (by decide +kernel) rfl] at x1 x2 x3 g0 g2 n2 ⊢
    refine err (z1 := sv k j (X 1).z) (e1 := (X 1).e) ⟨Rat.mul_nonneg p1 (pow_nonneg (by decide) _), by keep i0; lin, n1, n2, Rat.mul_nonneg (by keep n3; lin) (by keep n1; lin)⟩ γ_step g0 ?_ g2 ?_
    · by_cases w : u = k.l
      · rw [w, Rat.sub_self, Rat.mul_zero, Rat.zero_mul, Rat.zero_mul]
      · have := h1.g (by omega) s
        rw [q2, pow_succ, ← Rat.mul_assoc _ _ 2, Rat.mul_assoc _ ν] at this
        exact mul_le_mul_of_nonneg_left this (Rat.mul_nonneg Rat.natCast_nonneg (n _ _ hu))
    · generalize (2 : ℚ) ^ r.σ = τ at *
      cases s <;> simp only [sgn, sv] <;> keep x1 x2 x3 τ0 <;> lin
  have b (s) : Bx k j a z (i + 2) s u (2 ^ r.σ * ν * 2 ^ u * r.N) := by
    have x3 := shr_up (r.al * (9 * k.Q) * N + r.be * O) r.σ
    have n0 := Rat.natCast_nonneg (a := N)
    have x4 : dig k.b (k.cut q) j + e + 1 ≤ 2 ^ k.w + 2 ^ (k.w - 1) ∧ 2 ^ (k.w - 1) + e + 1 ≤ 2 ^ k.w + dig k.b (k.cut q) j := by
      have := cut_lt (x := q) o (show k.w ≤ _ by have := o.2.2; omega) j; have := o.two; have : e ≤ 2 ^ (k.w - 2) := h'; rw [P.cut]; omega
    simp only [← Rat.natCast_le_natCast, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at x3 x4
    refine put (x := (2 ^ k.w : ℕ) - 1) (fun _ _ => N) c.p (fun s h w => (hX h w).bN s) (hy.bN s) (cased (r := 9 * N * k.Q) 0 (9 * N) 0 0 ?_ (fun _ _ => by keep; lin) ?_ (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) fun _ => ?_)
      (g.le (Rat.mul_nonneg τ0 p1) (by cases s <;> simp only [sgn, sv] <;> keep x4 <;> lin)) (by rw [c.N, Rat.natCast_add]; generalize (2 : ℚ) ^ r.σ = τ at *; keep x3; lin) <;> keep n0 <;> (repeat' apply And.intro) <;> lin
  cases w : r.far.ble 0 <;> rw [w] at h
  · have : S k j (r.N.mul k.U) 3 r.N := S.all fun _ => c.f.resolve_left fun x => by rw [Nat.ble_eq.mpr x] at w; cases w
    exact ⟨_, h, both_ok o S.cut (fun _ => g) b b⟩
  · replace h : k.near r d u y (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) go e (k.cut q) = true := h
    rw [P.near, P.win'.2, P.mid'.2] at h
    generalize @Bool.rec (fun _ => Bool) false _ _ = w at h
    cases w
    · exact mid_ok c hy hX S.cut g h' b h
    · exact win_ok c hy hX S.cut g h' b h
end
end ShannonKEM.Slots.Taylor
