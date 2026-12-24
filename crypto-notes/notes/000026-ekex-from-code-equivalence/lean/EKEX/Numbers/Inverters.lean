import EKEX.Inverter
import EKEX.Statements

/-! # The cost of an inverter, in rational arithmetic

All bounds are stated for observers of size 2¹⁵⁴, and are proportional to the size. -/

noncomputable section
namespace EKEX.Numbers
open Geometry Inverter

/-- The assumption holds, and an observer of size `T` with `k` preparations has at most `scale` times 2¹⁵⁴ gates. Beyond the scale 3600
the bound on a run is trivial. -/
structure Room (G : GateSet) (scale T : ℝ) (k : ℕ) : Prop where
  hard : Assumption G
  large : 2 ^ 135 ≤ T
  fits : T + k * overhead ≤ scale * 2 ^ 154
  limit : scale ≤ 3600

variable {G : GateSet} {scale T : ℝ} {k : ℕ}

theorem Room.next (room : Room G scale T (k + 1)) : Room G scale (T + overhead) k :=
  ⟨room.hard, room.large.trans (le_add_of_nonneg_right Masks.overhead_nonneg), le_of_eq_of_le (by push_cast; ring) room.fits, room.limit⟩

theorem Room.le (room : Room G scale T k) : T ≤ scale * 2 ^ 154 :=
  (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg Masks.overhead_nonneg)).trans room.fits

theorem Room.pos (room : Room G scale T k) : 0 < scale := by linarith only [room.le, room.large]

/-- A sufficient condition for `Decays` that takes few steps to check. -/
def DecaysFast (c H d b : ℕ) : Prop := d + d / 37 ≤ c ∧
  2 ^ (b + 1) * 37 ^ (d + d / 37 + 2) * c ^ c * (d / 37).factorial ≤ 37 ^ H * (d ^ d * (c - d) ^ (c - d)) * (d + d / 37).descFactorial (d / 37)

instance (c H d b : ℕ) : Decidable (DecaysFast c H d b) := inferInstanceAs (Decidable (_ ∧ _))

theorem DecaysFast.decays {c H d b : ℕ} (fast : DecaysFast c H d b) : Decays 37 c H d (d + d / 37) b := by
  obtain ⟨le, main⟩ := fast
  refine ⟨by omega, le, ?_⟩
  generalize d / 37 = e at *
  generalize 2 ^ (b + 1) * 37 ^ (d + e + 2) = K at *
  have term : d ^ d * (c - d) ^ (c - d) * c.choose d ≤ c ^ c := by
    have := add_pow d (c - d) c
    rw [show d + (c - d) = c by omega] at this
    rw [this]
    exact Finset.single_le_sum (f := fun m => d ^ m * (c - d) ^ (c - m) * c.choose m) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← Nat.choose_symm_add] at main
  have ratio : K * c.choose d ≤ 37 ^ H * (d + e).choose d := Nat.le_of_mul_le_mul_right
    (le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right e.factorial (Nat.mul_le_mul_left K term)).trans (main.trans_eq (by ring))))
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_self_pos (n := d)) (Nat.pow_self_pos (n := c - d))) e.factorial_pos)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, mul_left_comm, mul_left_comm (37 ^ H)]
  exact Nat.mul_le_mul_left _ ratio

/-- One of the assumed triples, with the rate `d / (n - 8)` at which bad candidates become rarer there. -/
structure Size where
  (n H P d : ℕ)
  valid : (n, H, P) ∈ triples ∧ DecaysFast (n - 8) H d 150 ∧ 2400 ≤ n ∧ n ≤ 5400 ∧ 305 ≤ H ∧ 2 * H ≤ n ∧ 200 ≤ P ∧ P ≤ 890

/-- The product of `1 + (X / 1000) (R / 1000) ^ i` over `i < b`, without its denominator. -/
def numerator (R X : ℕ) : ℕ → ℕ
  | 0 => 1
  | b + 1 => numerator R X b * (1000 ^ (b + 1) + X * R ^ b)

theorem numerator_eq (R X b : ℕ) :
    (numerator R X b : ℝ) = (∏ i ∈ Finset.range b, (1 + (X : ℝ) / 1000 * (R / 1000) ^ i)) * 1000 ^ (b * (b + 1) / 2) := by
  induction b with
  | zero => simp [numerator]
  | succ b ih =>
    rw [numerator, Finset.prod_range_succ, show (b + 1) * (b + 1 + 1) / 2 = b * (b + 1) / 2 + (b + 1) by
      rw [← Nat.add_mul_div_right _ _ two_pos]; congr 1; ring]
    push_cast
    rw [ih, div_pow _ _ b]
    generalize ∏ i ∈ Finset.range b, (1 + (X : ℝ) / 1000 * (R / 1000) ^ i) = z
    generalize b * (b + 1) / 2 = e
    field_simp
    ring

/-- An inverter that tolerates `B` bad candidates for a coordinate, if they become rarer by the factor `R / 1000`. It scans `b` coordinates.
On all but about a share `ς` of the codes its pass succeeds with probability `w`, and `f` times the square root of the number of guesses raises that
to `ψ`. -/
structure Method where
  R : ℕ
  B : ℚ
  (b X : ℕ)
  (ς w x ψ f : ℚ)
  valid : 0 < R ∧ R < 1000 ∧ 0 < X ∧ b ≤ 200 ∧ 1e-6 ≤ B ∧ 0 ≤ ψ ∧ 0.5 ≤ f ∧
    B * (R / 1000) ^ b + 1e-14 ≤ ς * (X / 1000) * (R / 1000) ^ b ∧
    w * numerator R X b ≤ 0.993 * 0.9974 ^ b * 1000 ^ (b * (b + 1) / 2) ∧
    0.5001 ≤ ψ * (0.9999 - ς - B * (R / 1000) ^ b / (1 - R / 1000)) ∧ x ^ 2 ≤ f ^ 2 * w ∧
    (f ≤ 1.49 ∧ 0 < x ∧ 0 ≤ max (x - x ^ 3 / 6) (1 - (1.5708 - x) ^ 2 / 2) ∧
        ψ ≤ max (x - x ^ 3 / 6) (1 - (1.5708 - x) ^ 2 / 2) ^ 2 - 1 / 2 ^ 30 ∨
      1.6 ≤ x ∧ x ≤ 2.57 ∧ ψ ≤ 0.95 ∧ (1 - (x - 1.5708) ^ 2 / 2 + (x - 1.57) ^ 4 * (5 / 96)) ^ 2 ≤ (0.9999 - ψ) * x ^ 2)

/-- Reads rational inequalities as real ones. -/
macro "to_real " h:ident : tactic =>
  `(tactic| (simp only [← Rat.cast_le (K := ℝ), ← Rat.cast_lt (K := ℝ)] at $h:ident; push_cast at $h:ident))

theorem Method.amplifies (m : Method) {n : ℝ} (many : 2 ^ 84 ≤ n) : ∃ M, 0 ≤ M ∧ M ≤ 1.002 * (m.f * √n) ∧ Amplifies G m.w n M m.ψ := by
  have valid := m.valid
  to_real valid
  obtain ⟨-, -, -, -, -, -, f0, -, -, -, enough, kind⟩ := valid
  have n0 : 0 ≤ n := le_trans (by positivity) many
  have root : 2 ^ 42 ≤ √n := Real.le_sqrt_of_sq_le (by linarith only [many])
  have long : 0.5 * 2 ^ 42 ≤ m.f * √n := mul_le_mul f0 root (by positivity) (by linarith only [f0])
  have enough' : (m.x : ℝ) ^ 2 * n ≤ (m.f * √n) ^ 2 * m.w := by
    rw [mul_pow, Real.sq_sqrt n0]; linarith only [mul_le_mul_of_nonneg_right enough n0]
  rcases kind with ⟨f1, x0, s0, sine⟩ | ⟨x0, x1, cap, sine⟩
  · have below := Nat.floor_le (show 0 ≤ m.f * √n / 2 by linarith only [long])
    have above := Nat.lt_floor_add_one (m.f * √n / 2)
    generalize ⌊m.f * √n / 2⌋₊ = i at below above
    have w0 : (0 : ℝ) ≤ m.w := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans enough) (pow_pos (by linarith only [f0]) 2)
    refine ⟨1.001 * (2 * (i + 1) + 1 : ℕ), by positivity, by push_cast; linarith only [below, long], fun K R runs large small short => ?_⟩
    obtain ⟨K', cost, wins⟩ := amplifies_once (w := m.w) ⟨i + 1, rfl⟩ many x0
      (enough'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [long]) (by push_cast; linarith only [above]) 2) w0))
      ((pow_le_pow_left₀ (b := 1.5 * √n) (by positivity)
        (by push_cast; linarith only [below, root, mul_le_mul_of_nonneg_right f1 (Real.sqrt_nonneg n)]) 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt n0]; norm_num)) s0 le_rfl K R runs large small short
    exact ⟨K', cost, fun H y low high => sine.trans (wins H y low high)⟩
  · exact ⟨_, by linarith only [long], by linarith only [long], amplifies_search many (by linarith only [long]) x0 x1 enough' cap sine⟩

theorem descFactorial_le_mean : ∀ u n : ℕ, 2 ^ u * (n + u).descFactorial u ≤ (2 * n + u + 1) ^ u
  | 0, _ => le_rfl
  | 1, n => by simp; omega
  | u + 2, n => by
    have ih := descFactorial_le_mean u (n + 1)
    rw [show n + (u + 2) = n + 1 + u + 1 by omega, Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Nat.add_sub_cancel,
      show 2 * n + (u + 2) + 1 = 2 * (n + 1) + u + 1 by omega, pow_add _ u 2, pow_add _ u 2]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul ih (show 4 * (n + 1) * (n + 1 + u + 1) ≤ _ by nlinarith only [Nat.zero_le (u * u)]))

structure Use where
  size : Size
  method : Method

/-- The share of bad pairs that the inverter tolerates. -/
def Use.β (i : Use) : ℚ := i.method.B / i.size.n

/-- The cost of a pass with `L` searches, in calls of the observer, times the gap `y`. The number `root` is near √(0.6 L + 2). -/
def calls (n b L root : ℕ) (y : ℚ) : ℚ :=
  2.002 * ((8.08 * b * n + 2.201 * (5 / 9 * (0.6 * L + 2) * ((0.6 * L + 2) / root + root) + 6800) + 14.1 * L) / 0.4999 +
    (4.1 * b * n + 9 * L + 1) * 3600 * y)

theorem passCost_le {n b L root : ℕ} {y : ℚ} (pos : 0 < root) (y0 : (0 : ℝ) < y) (room : Room G scale T k) :
    passCost n b L (0.4999 * (y * scale)) * (2.002 * T) ≤ calls n b L root y / y * 2 ^ 154 := by
  have scale0 := room.pos
  have cube : √(0.6 * L + 2) ^ 3 ≤ (0.6 * L + 2) * (((0.6 * L + 2) / root + root) / 2 : ℝ) := by
    have square := Real.sq_sqrt (show 0 ≤ 0.6 * (L : ℝ) + 2 by positivity)
    rw [pow_succ, square]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ two_pos, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    linarith only [square, sq_nonneg (√(0.6 * (L : ℝ) + 2) - root)]
  have search : searchCost L ≤ 2.201 * (5 / 9 * (0.6 * L + 2) * ((0.6 * L + 2) / root + root) + 6800) + 14.1 * L := by
    have : ((min L 425 : ℕ) : ℝ) ≤ 425 := by exact_mod_cast min_le_right _ _
    rw [searchCost]; linarith only [cube, this]
  calc _ ≤ passCost n b L (0.4999 * (y * scale)) * (2.002 * (scale * 2 ^ 154)) :=
        mul_le_mul_of_nonneg_left (by linarith only [room.le]) (by unfold passCost searchCost; positivity)
    _ = 2.002 * ((8.08 * b * n + searchCost L) / 0.4999 + (4.1 * b * n + 9 * L + 1) * scale * y) / y * 2 ^ 154 := by
        rw [passCost]; field_simp; ring
    _ ≤ _ := by
        rw [calls]; push_cast
        rw [add_assoc (8.08 * (b : ℝ) * n)]
        have := room.limit
        gcongr

/-- With `u` coordinates to guess and the gap `y`, the inverter stays within the assumed number of gates. -/
def Use.Affords (i : Use) (u : ℕ) (y : ℚ) : Prop :=
  8 ≤ u ∧ u ≤ 300 ∧ 1 - 0.99997 * (i.size.d : ℚ) / (i.size.n - 8 : ℕ) ≤ i.method.R / 1000 ∧ 1e-18 ≤ y ∧ y ≤ 5.55e-4 ∧
    (1.002 * i.method.f * calls i.size.n i.method.b (27 * ((i.size.n + 142 - u) / 16)) (i.size.n / 130 + 33) y) ^ 2 *
      ((2 * (i.size.n - u) + u + 1) ^ u : ℕ) ≤ (0.998 * 2 ^ (i.size.P - 154) * y) ^ 2 * 2 ^ u

instance (i : Use) (u : ℕ) (y : ℚ) : Decidable (i.Affords u y) := inferInstanceAs (Decidable (_ ∧ _))

theorem Use.β_large (i : Use) : (1 / 2 ^ 100 : ℝ) ≤ i.β := by
  have valid := i.method.valid.2.2.2.2.1
  to_real valid
  have short : (i.size.n : ℝ) ≤ 5400 := by exact_mod_cast i.size.valid.2.2.2.1
  rw [Use.β]; push_cast
  rw [le_div_iff₀ (Nat.cast_pos.2 (by have := i.size.valid.2.2.1; omega))]
  linarith only [valid, short]

/-- The rational inequalities of a certificate give the hypotheses of `Inverter.refutes`. -/
theorem Use.Affords.refutes {i : Use} {u : ℕ} {y : ℚ} (affords : i.Affords u y) (room : Room G scale T k) :
    (observers G).Refutes 37 T i.size.n i.size.H u i.β (y * scale) := by
  have β0 := le_trans (by positivity : (0 : ℝ) ≤ _) i.β_large
  obtain ⟨⟨n, H, P, d, listed, decays, sizes⟩, m⟩ := i
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨u0, u1, numbers⟩ := affords
  obtain ⟨R0, R1, X0, few, valid⟩ := m.valid
  dsimp only [Use.β] at numbers β0 ⊢
  have guesses := descFactorial_le_mean u (N + 1 - u)
  rw [Nat.sub_add_cancel (by omega), ← Nat.cast_le (α := ℝ)] at guesses
  generalize (2 * (N + 1 - u) + u + 1) ^ u = Z at guesses numbers
  to_real numbers
  to_real valid
  push_cast at β0 guesses ⊢
  obtain ⟨rate, y0, y1, fits⟩ := numbers
  obtain ⟨-, ψ0, f0, early, chance, enough, -⟩ := valid
  have pos : (0 : ℝ) < y := by linarith only [y0]
  have short : (N : ℝ) + 1 ≤ 5400 := by exact_mod_cast sizes.2.1
  have cancel : ((N : ℝ) + 1) * (m.B / (N + 1)) = m.B := mul_div_cancel₀ _ (by positivity)
  obtain ⟨M, M0, M1, amplifies⟩ := m.amplifies (G := G) (n := (N + 1).descFactorial u) (by
    exact_mod_cast le_trans (by norm_num) (((Nat.pow_le_pow_right (by omega) u0).trans
      (Nat.pow_le_pow_left (show 2048 ≤ N + 1 + 1 - u by omega) u)).trans (Nat.pow_sub_le_descFactorial (N + 1) u)))
  refine Inverter.refutes (b := m.b) (t := (N + 1 + 142 - u) / 16) (r := m.R / 1000) (ξ := m.X / 1000) (ς := m.ς)
    (room.hard _ _ _ listed) (by omega) (by omega) room.large (by linarith only [room.le, room.limit])
    (le_trans (by norm_num) (mul_le_mul y0 (show 1 / 2 ^ 19 ≤ scale by linarith only [room.le, room.large]) (by positivity) pos.le))
    ((mul_le_mul y1 room.limit room.pos.le (by norm_num)).trans (by norm_num)) decays.decays rate (by positivity)
    ((div_lt_one (by norm_num)).2 (by exact_mod_cast R1)) β0 (by positivity)
    (by rw [mul_add, ← mul_assoc, cancel]; linarith only [early, short]) ?_ amplifies ψ0 ?_ (by rwa [cancel])
  · rw [numerator_eq, ← mul_assoc] at chance
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, div_mul_eq_mul_div,
      le_div_iff₀ (Finset.prod_pos fun _ _ => by positivity), mul_comm _ (0.993 : ℝ)]
    exact (le_of_mul_le_mul_right chance (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith only [short]) _) (by norm_num))
  · refine (mul_le_mul_of_nonneg_left (passCost_le (root := (N + 1) / 130 + 33) (by omega) pos room) M0).trans ?_
    have c0 : (0 : ℝ) ≤ calls (N + 1) m.b (27 * ((N + 1 + 142 - u) / 16)) ((N + 1) / 130 + 33) y := by rw [calls]; push_cast; positivity
    generalize (calls (N + 1) m.b (27 * ((N + 1 + 142 - u) / 16)) ((N + 1) / 130 + 33) y : ℝ) = c at c0 fits
    have root : 1.002 * m.f * c * √((N + 1).descFactorial u) ≤ 0.998 * 2 ^ (P - 154) * y := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact le_of_mul_le_mul_right (le_trans (by linarith only [mul_le_mul_of_nonneg_left guesses (sq_nonneg (1.002 * m.f * c))]) fits)
        (by positivity)
    rw [show (2 : ℝ) ^ P = 2 ^ (P - 154) * 2 ^ 154 by rw [← pow_add, Nat.sub_add_cancel (by omega)], ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← mul_div_assoc, div_le_iff₀ pos]
    linarith only [root, mul_le_mul_of_nonneg_right M1 c0]

end EKEX.Numbers
