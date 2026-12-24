import ThreeXors.Compression.NoiseSystem.NumberOfCodes
import ThreeXors.IndependentFactors.Shifts.Reduction.NumericalConditions

/-! # The remaining constants

The constants of Section 27.7, in the order in which they are chosen: the exponents of the index sets, then the number
of regions, and last the constant c of Theorem 28.1 (`Large`). The rest of the file is the arithmetic in the proof of
Theorem 27.20. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Sig

open Pke.Keys Noise Shift

/-- Eight numbers have a common bound. Constants are chosen by this lemma so that Lean cannot try to evaluate them. -/
private theorem exists_bound_of_eight (a b c d e f g h : ℕ) :
    ∃ z, a ≤ z ∧ b ≤ z ∧ c ≤ z ∧ d ≤ z ∧ e ≤ z ∧ f ≤ z ∧ g ≤ z ∧ h ≤ z := ⟨a + b + c + d + e + f + g + h, by omega⟩

/-- A common bound on the constants of the reduction for the first component, as `Setting.Bounded` asks. -/
noncomputable def cc : ℕ :=
  (exists_bound_of_eight (expQ (consts 0) nP 1) (2 ^ (R + 3)) s wt 174 (Fintype.card (Quad.Ty ht))
    ((ht + 1) * 343) (frameLen ht 24)).choose

/-- The constants that `cc` bounds. -/
theorem le_cc : expQ (consts 0) nP 1 ≤ cc ∧ 2 ^ (R + 3) ≤ cc ∧ s ≤ cc ∧ wt ≤ cc ∧ 174 ≤ cc ∧
    Fintype.card (Quad.Ty ht) ≤ cc ∧ (ht + 1) * 343 ≤ cc ∧ frameLen ht 24 ≤ cc := (exists_bound_of_eight ..).choose_spec

/-- The number n_K of kinds of noise products, enough for all pairs of a format and a type. -/
noncomputable def nK : ℕ := 2 ^ expFormat cc * Fintype.card (Quad.Ty ht)

/-- The exponent a of a standard noise design: the last entry of a name has 2^(au) values. -/
noncomputable def aa : ℕ := expUnknown cc

/-- The exponent r of Lemma 25.20: with H chunks, the basic index sets of the reduction for the noise factors have at
most H^r elements. -/
noncomputable def ee : ℕ := 3 * (7 * unit cc + aa)

/-- The exponent b of a standard noise design: the last entry of a helper name has 2^(bu) values. -/
noncomputable def bb : ℕ := 8 * ee

/-- The number k₀ of regions, which is the number of chunks in a name. -/
noncomputable def kk : ℕ :=
  (exists_bound_of_eight (3 * expAll cc aa bb R + Lane.areas ee ht 24) (frameLen ht 24) (ka * 5 + 1)
    (c₀ ht + 1) (3 * (17 * expQ (consts 0) nP 1 + aa + bb)) 171 0 0).choose

/-- There are enough regions for the names in the two reductions, in the quadratic generator and in the noise designs,
and for the signature to be small. -/
theorem le_kk : 3 * expAll cc aa bb R + Lane.areas ee ht 24 ≤ kk ∧ frameLen ht 24 ≤ kk ∧ ka * 5 < kk ∧ c₀ ht < kk ∧
    3 * (17 * expQ (consts 0) nP 1 + aa + bb) ≤ kk ∧ 171 ≤ kk :=
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := (exists_bound_of_eight ..).choose_spec
  ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

instance : NeZero kk := ⟨(Nat.zero_lt_of_lt le_kk.2.2.1).ne'⟩

/-- The depth E of the decryption circuits, if the label circuit and the pad circuit have depth `D` together. -/
def depthAt (D : ℕ) : ℕ := 2 ^ (R + 3) + 1 + D

/-- The bound L₀ on the levels of the noise products, for the same `D`. -/
def levelAt (D : ℕ) : ℕ := depthAt D + 1 + (R - 1)

/-- The number `c` is large enough to be the constant of Theorem 28.1, if there are `b * u` reference labels. -/
structure Large (b c : ℕ) : Prop where
  /-- The constants that u has to exceed. Public data have u ≥ c. -/
  chunks : 2 * kk + 2 ^ cc + expFormat cc + 3249 * (R + 1) + b ≤ c
  /-- The reduction for invariance under shifts loses this power of the length of a table. -/
  loss : 2 * R + 1 + ht + 52 ≤ c
  /-- The exponent that `stacks_le` needs. -/
  gates : 6 * (2 ^ (R + 3) + 2) * (2 ^ (R + 3) + 4) ≤ c
  /-- The aggregates of four pairs of designs, with the frames and noise products of one pair, number at most
  p = cu(D + 1). -/
  seeds : ∀ u D, 0 < u → 4 * seedBound cc ht (levelAt D) (b * u) + 57 +
    2 * planeBound (consts nK) (levelAt D) (b * u) ≤ c * u * (D + 1)

/-- The numbers of aggregates and noise products are affine in `v`, the number of pairs of a level and a reference
label. So they are O(ud) if `v` is. -/
private theorem aggregates_le_linear {x y z g u d v : ℕ} (pos : 1 ≤ u * d) (le : v ≤ g * (u * d)) :
    4 * (x * (v + 1) + 196 * z + 1333) + 57 + 2 * (y * v) ≤
      (4 * (x * (g + 1) + 196 * z + 1333) + 57 + 2 * (y * g)) * u * d := by
  rw [mul_assoc _ u]
  generalize u * d = w at *
  calc _ ≤ 4 * (x * (g * w + w) + 196 * z * w + 1333 * w) + 57 * w + 2 * (y * (g * w)) := by
        have := Nat.le_mul_of_pos_right (196 * z) pos
        have := Nat.mul_le_mul_left x (Nat.add_le_add le pos)
        have := Nat.mul_le_mul_left y le
        omega
    _ = _ := by ring

/-- The number of levels is O(D + 1). -/
private theorem levels_le_linear (t r D : ℕ) : t + 1 + D + 1 + (r - 1) + 1 ≤ (t + r + 3) * (D + 1) := by
  nlinarith [Nat.sub_le r 1, Nat.zero_le (D * r), Nat.zero_le (D * t)]

/-- Such a constant exists, because the numbers of aggregates and of noise products are O(u(D + 1)). -/
theorem exists_large (b : ℕ) : ∃ c, Large b c := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ u D, 0 < u → 4 * seedBound cc ht (levelAt D) (b * u) + 57 +
      2 * planeBound (consts nK) (levelAt D) (b * u) ≤ c * u * (D + 1) := ⟨_, fun u D hu => by
    rw [seedBound, planeBound, mul_assoc _ (levelAt D + 1)]
    exact aggregates_le_linear (g := (2 ^ (R + 3) + R + 3) * b) (Nat.mul_pos hu D.succ_pos)
      ((Nat.mul_le_mul_right _ (levels_le_linear ..)).trans_eq (by ac_rfl))⟩
  obtain ⟨c', h, h₁, h₂, h₃, -⟩ := exists_bound_of_eight c _ _ _ 0 0 0 0
  exact ⟨c', h₁, h₂, h₃, fun u D hu => (hc u D hu).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))⟩

theorem three_le_ee : 3 ≤ ee :=
  Nat.le_mul_of_pos_right 3 (Nat.add_pos_left (Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.succ_pos _) (lt_of_lt_of_le (by decide) le_cc.2.2.2.2.1))) _)

private theorem sq_le_two_pow {u : ℕ} (h : 4 ≤ u) : u * u ≤ 2 ^ u := by
  induction u, h using Nat.le_induction with
  | base => decide
  | succ u hu ih => rw [pow_succ 2]; nlinarith

/-- The inequalities that the construction uses between the numbers u, ℓ, D and M of public data (Definition 27.19).
Most of them say that some count is at most 2^u. -/
structure Fit (b c u l D M : ℕ) : Prop where
  le_c : 52 ≤ c
  le_u : 342 ≤ u
  le_l : 171 * u ≤ l
  /-- There are no more regions than chunks. -/
  areas : kk ≤ 2 ^ (u / 2)
  consts : 2 ^ cc ≤ u
  kind : expFormat cc ≤ u
  /-- The number of pairs of a frame pair and a pass. There are 57² frame pairs. -/
  slots : 3249 * (R + 1) ≤ 2 ^ u
  /-- The number of reference labels. -/
  ids : b * u ≤ 2 ^ u
  level : levelAt D < 2 ^ u
  /-- The parameter p of the noise system. -/
  tables : c * u * (D + 1) ≤ 2 ^ u
  /-- The size of the circuits. -/
  size : M ≤ 2 ^ u
  /-- With at least 10ℓ coordinates, the index sets of the two reductions are no larger than a table. -/
  coords : (expAll cc aa bb R + 5 * Lane.areas ee ht 24) * u ≤ 10 * l

/-- The linear inequalities behind `Large.fit`, with variables in place of the constants. -/
private theorem linear_bounds_of_large {k x y z b c u l D R t e a cc : ℕ} (h : 2 * k + x + y + z + b ≤ c)
    (hu : c * (D + 1) ≤ u) (hk : 171 ≤ k) (wide : k * u ≤ l) (hR : R + 3 < t) (ht : t ≤ cc) (hx : cc < x)
    (he : 3 * e + a ≤ k) :
    52 ≤ c ∧ 342 ≤ u ∧ 171 * u ≤ l ∧ k ≤ u / 2 ∧ x ≤ u ∧ y ≤ u ∧ z ≤ u ∧ b ≤ u ∧ t + 1 + D + 1 + (R - 1) ≤ 3 * u ∧
      (e + 5 * a) * u ≤ 10 * l := by
  have : c ≤ u := (Nat.le_mul_of_pos_right c D.succ_pos).trans hu
  have : D + 1 ≤ u := (Nat.le_mul_of_pos_left _ (by omega)).trans hu
  have := Nat.mul_le_mul_right u hk
  have : (e + 5 * a) * u ≤ 10 * k * u := Nat.mul_le_mul_right u (by omega)
  rw [mul_assoc] at this
  omega

/-- The three conditions on the numbers in Definition 27.19 give all these inequalities. -/
theorem Large.fit {b c u l D M : ℕ} (h : Large b c) (hu : c * (D + 1) ≤ u)
    (circuits : (M + D + 2) ^ (c * (D + 1)) ≤ 2 ^ u) (wide : kk * u ≤ l) : Fit b c u l D M := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₀⟩ :=
    linear_bounds_of_large h.chunks hu le_kk.2.2.2.2.2 wide Nat.lt_two_pow_self le_cc.2.1 Nat.lt_two_pow_self le_kk.1
  have sq := sq_le_two_pow (le_trans (by decide) h₂)
  refine ⟨h₁, h₂, h₃, h₄.trans Nat.lt_two_pow_self.le, h₅, h₆, h₇.trans Nat.lt_two_pow_self.le,
    (Nat.mul_le_mul_right u h₈).trans sq, h₉.trans_lt (lt_of_lt_of_le ?_ sq),
    (mul_right_comm ..).trans_le ((Nat.mul_le_mul_right u hu).trans sq), le_trans (le_trans (Nat.le_add_right ..)
      (Nat.le_add_right _ 2)) ((Nat.le_self_pow (Nat.mul_pos (lt_of_lt_of_le (by decide) h₁) D.succ_pos).ne' _).trans
        circuits), h₀⟩
  exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide) h₂) (lt_of_lt_of_le (by decide) h₂)

/-- The bound on the number of stacks of wires in the proof of Theorem 27.20. It is the reason for the condition (M + D
+ 2)^(c(D + 1)) ≤ 2^u on public data. -/
theorem stacks_le {M D t w c : ℕ} (hw : w ≤ (t + 1) * (M + t + 2)) (hc : 6 * (t + 2) * (t + 4) ≤ c) :
    (2 * (2 ^ t * ((t + 1 + D + 1) * w) + 1) + 2) ^ (t + 1 + D + 3) ≤ (M + D + 2) ^ (c * (D + 1)) := by
  have lt : t < 2 ^ t := Nat.lt_two_pow_self
  have low : 2 ^ t ≤ (M + D + 2) ^ t := Nat.pow_le_pow_left (by omega) t
  have up : M + D + 2 ≤ (M + D + 2) ^ (t + 1) := Nat.le_self_pow t.succ_ne_zero _
  have step : (M + D + 2) ^ t ≤ (M + D + 2) ^ (t + 1) := Nat.pow_le_pow_right (by omega) t.le_succ
  have step' : 2 * (M + D + 2) ^ (t + 1) ≤ (M + D + 2) ^ (t + 2) :=
    (Nat.mul_le_mul_right _ (by omega)).trans_eq (pow_succ' ..).symm
  have base : 2 * (2 ^ t * ((t + 1 + D + 1) * w) + 1) + 2 ≤ ((M + D + 2) ^ (t + 2)) ^ 6 := by
    generalize (M + D + 2) ^ (t + 2) = W at *
    have two : 2 ^ 2 ≤ W := by omega
    calc _ ≤ 2 * (W * (W * (W * W)) + 1) + 2 := by gcongr <;> [omega; omega; exact hw.trans (by gcongr <;> omega)]
      _ ≤ _ := by monomial_bound two
  refine (Nat.pow_le_pow_left base _).trans ?_
  rw [← pow_mul, ← pow_mul]
  refine Nat.pow_le_pow_right (by omega) (le_trans ?_ (Nat.mul_le_mul_right _ hc))
  nlinarith [Nat.zero_le (t * D), Nat.zero_le (t * t * D)]

/-- A distinguisher of size `S`, with the gates added in Proposition 13.13 and the factor `Y` lost in the reduction, has
size at most S³. -/
theorem reduction_size_le_cube {S Z Y p : ℕ} (big : 2 ^ 4 ≤ Z) (hp : p ≤ Z) (hZ : Z ^ 3 ≤ S) (hY : Y ≤ S) :
    (S + Z * (8 * p + 3) + 1) * Y ≤ S ^ 3 := by
  have : Z * (8 * p + 3) ≤ Z ^ 3 := by monomial_bound big
  have large : 2 ^ 4 ≤ S := big.trans ((Nat.le_self_pow three_ne_zero Z).trans hZ)
  calc _ ≤ (S + S + S) * S := by gcongr <;> omega
    _ ≤ _ := by monomial_bound large

/-- An advantage 1/S³, times the factor `Y` lost in the reduction and the factor 2 of Proposition 13.13, is at most
1/S. -/
theorem reduction_loss_le_inv {S Y : ℝ} (big : 2 ≤ S) (hY : Y ≤ S) : 2 * (Y * (1 / S ^ 3)) ≤ 1 / S :=
  have pos : 0 < S := by linarith
  calc _ ≤ 2 * (S * (1 / S ^ 3)) := by gcongr
    _ = 2 / S * (1 / S) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one pos).2 big)

end Pke.IndependentFactors.Sig
