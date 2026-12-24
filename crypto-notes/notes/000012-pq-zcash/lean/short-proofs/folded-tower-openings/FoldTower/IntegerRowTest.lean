import FoldTower.ParameterRowClaims
import FoldTower.SamplesStrataCells
import PolyMultipliers.IntegerCertificates
/-! The integer test behind the rows. -/
open Finset
open scoped NNReal
namespace FoldTowerTests

def bitsOK (u : ℚ) (g N : ℕ) : Bool := decide ((u / 2 ^ g) ^ 100 * 2 ^ N ≤ 1)

lemma bits_of {x : ℝ≥0} {u : ℚ} {g N : ℕ} (h : bitsOK u g N = true) (hx : (x : ℝ) ≤ u) : Bits x g N := by
  have h1 : (((u / 2 ^ g) ^ 100 * 2 ^ N : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.2 (of_decide_eq_true h)
  push_cast at h1
  refine le_trans (by gcongr) (le_of_pow_le_pow_left₀ (a := (u : ℝ) / 2 ^ g) (n := 100) (by norm_num)
    (by positivity) ?_)
  rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num),
    show -(N : ℝ) / 100 * (100 : ℕ) = -(N : ℝ) by push_cast; ring, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, ← one_div, le_div_iff₀ (by positivity)]
  exact h1

theorem Bits.target {x : ℝ≥0} {g N b : ℕ} (h : Bits x g N) (hb : 100 * b ≤ N) : x / 2 ^ g ≤ 1 / 2 ^ b := by
  have : (100 * b : ℝ) ≤ N := by exact_mod_cast hb
  have h2 := h.trans (Real.rpow_le_rpow_of_exponent_le (z := -(b : ℝ)) (by norm_num) (by linarith))
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div] at h2
  exact_mod_cast h2

lemma eta_le {q J D R l τ : ℕ} {θ : ℕ → ℚ} (h0 : ∀ i, 0 ≤ θ i)
    (h : ∀ i < R, ((q * J : ℚ) / D) ^ 3 * ((l : ℚ) / q) ^ τ ≤ θ i ^ (i + 1)) :
    (eta q J D R (((l : ℕ) / q) ^ τ) : ℝ) ≤ (∑ i ∈ range R, θ i : ℚ) := by
  rw [eta, NNReal.coe_sum, Rat.cast_sum]
  refine sum_le_sum fun i hi => le_of_pow_le_pow_left₀ (n := i + 1) (by omega)
    (by exact_mod_cast h0 i) ?_
  rw [← NNReal.coe_pow, NNReal.rpow_inv_natCast_pow _ (Nat.succ_ne_zero i)]
  have := (Rat.cast_le (K := ℝ)).2 (h i (mem_range.1 hi))
  push_cast at this ⊢
  exact this

instance (n k a ω d₁ d₂ : ℕ) : Decidable (Star n k a ω d₁ d₂) := by unfold Star; infer_instance
instance (x : Row) : Decidable x.Fits := by
  unfold Row.Fits
  cases x.wn <;> infer_instance

namespace Row
/-- `th` is advice: upper roots of `η₁`, times `2^40 q`. -/
def check (x : Row) (th : List ℕ) : Bool :=
  let θ : ℕ → ℚ := fun i => (th.getD i 0 : ℕ) / (x.q * 2 ^ 40 : ℕ)
  decide x.Fits && (match x.wn with
    | .values D τ' => decide (∀ i < x.R, ((x.q * JJ x.n x.k x.a : ℚ) / D) ^ 3 *
          (((x.l - 1 : ℕ) : ℚ) / x.q) ^ τ' ≤ θ i ^ (i + 1)) && bitsOK (∑ i ∈ range x.R, θ i) x.gf x.bs &&
        bitsOK (x.roots / x.q + ((D + cc x.n x.a x.j : ℕ) / x.q + ∑ i ∈ range x.R, θ i)) x.gf x.bf
    | .unique => bitsOK (x.roots / x.q + (max (cc x.n x.a x.j) (GG x.n x.k x.a) : ℕ) / x.q) x.gf x.bf
    | .count _ d₁ d₂ => bitsOK (JJ x.n x.k x.a * (x.roots / x.q) +
        (N0 x.n x.k x.a d₁ d₂ + d₁ * cc x.n x.a x.j : ℕ) / x.q) x.gf x.bf) &&
  bitsOK ((x.Lp * (x.Lp - 1) / 2 : ℕ) * (x.k - 1 : ℕ) / x.q) 0 x.bz &&
  bitsOK (((x.A - 1 : ℕ) / x.n) ^ x.t + x.Lp * x.m / x.q) x.gp x.bp &&
  bitsOK (2 / x.q) x.gl (100 * x.target) &&
  decide (100 * x.target ≤ x.bs ∧ 100 * x.target ≤ x.bf ∧ 100 * x.target ≤ x.bz ∧ 100 * x.target ≤ x.bp)

theorem sound {x : Row} {th : List ℕ} (h : x.check th = true) : x.Holds := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have z : ∀ g N, Bits 0 g N := fun g N => by unfold Bits; simp; positivity
  have key : Bits (x.way.η x.q x.n x.k x.a x.R) x.gf x.bs ∧
      Bits (x.way.L x.n x.k x.a * (x.roots / x.q) + x.way.ε x.q x.n x.k x.a x.j x.R) x.gf x.bf := by
    unfold way
    generalize x.wn = wn at h2
    cases wn with
    | values D τ' =>
      simp only [Bool.and_eq_true] at h2
      have e := eta_le (fun i => by positivity) (of_decide_eq_true h2.1.1)
      refine ⟨bits_of h2.1.2 e, bits_of h2.2 ?_⟩
      simp only [Way.L, Way.ε]
      rw [Rat.cast_add, Rat.cast_add, NNReal.coe_add, NNReal.coe_add]
      exact add_le_add (le_of_eq (by simp)) (add_le_add (le_of_eq (by simp)) e)
    | unique => exact ⟨z _ _, bits_of h2 (le_of_eq (by simp [Way.L, Way.ε]))⟩
    | count ω d₁ d₂ => exact ⟨z _ _, bits_of h2 (le_of_eq (by simp [Way.L, Way.ε]))⟩
  refine ⟨of_decide_eq_true h1, key.1, key.2, bits_of h3 (le_of_eq ?_), bits_of h4 (le_of_eq ?_),
    bits_of h5 (le_of_eq (by simp)), of_decide_eq_true h6⟩
  · rw [← Nat.choose_two_right, zetaErr]; generalize x.k - 1 = d; simp
  · rw [ptsErr]; generalize x.A - 1 = d; simp

theorem sound_all {xs : List Row} {ths : List (List ℕ)} (hl : xs.length ≤ ths.length)
    (h : (xs.zip ths).all (fun p => p.1.check p.2) = true) : ∀ x ∈ xs, x.Holds := fun x hx => by
  rw [← List.map_fst_zip hl] at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact sound (List.all_eq_true.1 h p hp)

variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F] {lv : Level B F} {x : Row}

theorem level_ok (h : x.Holds) (hm : x.Matches lv) (hq : Spread lv.pts) (hd : lv.Decodes lv.dec)
    (hz : match x.wn with
      | .values _ τ' => lv.Kills lv.z (((lv.r + lv.ν : ℕ) / Fintype.card F) ^ τ')
      | _ => lv.τ = 0) : lv.OK := by
  obtain ⟨⟨-, -, -, -, -, f1, f2, f3, -, f4⟩, -⟩ := h
  obtain ⟨m1, m2, m3, m4, m5, -, m7, m8, m9⟩ := hm
  refine ⟨by rw [m5, m7, m8]; rwa [← m2] at f1, by rwa [m7, m4], by rwa [m4, m5, m7], hq, hd, ?_⟩
  rw [m9, way]
  generalize x.wn = wn at hz f4
  cases wn with
  | values D τ' => exact ⟨f4, by rwa [← m1, show x.l - 1 = lv.r + lv.ν by omega]⟩
  | unique => exact ⟨hz, by rwa [m4, m5, m7]⟩
  | count ω d₁ d₂ => exact ⟨hz, by rwa [m4, m5, m7, m8]⟩

/-- Its labels give the bits of the row. -/
theorem level_bits (h : x.Holds) (hm : x.Matches lv) :
    Bits lv.η x.gf x.bs ∧ Bits (lv.L * (x.roots / Fintype.card F) + lv.ε) x.gf x.bf ∧
    Bits (zetaErr (Fintype.card F) lv.k x.Lp) 0 x.bz ∧
    Bits (ptsErr (Fintype.card F) lv.n lv.A lv.t x.Lp x.m) x.gp x.bp ∧
    Bits (2 / Fintype.card F) x.gl (100 * x.target) ∧
    lv.L = match x.wn with | .count .. => x.J | _ => 1 := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, f, -⟩, h1, h2, h3, h4, h5, -⟩ := h
  obtain ⟨m1, m2, -, m4, m5, m6, m7, m8, m9⟩ := hm
  have : lv.A = x.A := by rw [Level.A, Row.A, ← m2, m7, m8]; rfl
  rw [Level.η, Level.ε, Level.L, this, m1, m2, m4, m5, m6, m7, m8, m9]
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [way]
  cases x.wn <;> simp [Way.L, f]
end Row

def Leaf.check (x : Leaf) : Bool :=
  decide (max (x.k + 2 * x.r + 1) (x.k + 3 * x.r) ≤ x.A ∧ 16 ∣ x.k) &&
  bitsOK ((x.w / 2 ^ 64) ^ (x.r + 1) * PolyMultLevels.ch x.n (x.k + 2 * x.r + 1) / PolyMultLevels.ch (x.A - (x.r + 1)) (x.k + x.r))
    0 x.bs &&
  bitsOK ((x.k / 16 + x.r - 1 : ℕ) / (2 ^ 128 - 2 ^ 64 : ℕ)) x.gz x.bz &&
  bitsOK (((max x.A (x.k + 127 + x.r) - 1 : ℕ) / x.n) ^ x.t + x.t / 2 ^ 128) x.gp x.bp

theorem Leaf.sound {x : Leaf} (h : x.check = true) : x.Holds := by
  simp only [check, Bool.and_eq_true, PolyMultLevels.ch_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have := of_decide_eq_true h1
  refine ⟨this.1, this.2, bits_of h2 (le_of_eq ?_), bits_of h3 (le_of_eq ?_), bits_of h4 (le_of_eq ?_)⟩
  · push_cast; rfl
  · generalize (2 ^ 128 - 2 ^ 64 : ℕ) = d, x.k / 16 + x.r - 1 = e; simp
  · generalize max x.A (x.k + 127 + x.r) - 1 = d; simp
end FoldTowerTests
