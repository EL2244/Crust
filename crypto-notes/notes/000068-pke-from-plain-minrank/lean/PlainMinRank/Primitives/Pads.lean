import PlainMinRank.Attackers.Levels
import PlainMinRank.Attackers.Primitives
import PlainMinRank.Cipher
import PlainMinRank.OnePoint

/-!
# From pads of all shapes to the range of Definition 6.6

Pads of all shapes have sides that are powers of the unit `q`. Definition 6.6 asks for all powers of two in a range. With a small
enough unit, the exponents can be rounded up to multiples of `log q`, and only finitely many shapes occur.
-/

noncomputable section
namespace PlainMinRank
open Complexity Filter

/-- Common-support pads with parameters `(ρ, lam)` exist in the range `(dmin, lmax)` (Definition 6.6). -/
def Tests.PadsInRange (𝒟 : Tests) (ε : ℝ) (ρ lam N dmin lmax : ℕ) : Prop :=
  ∀ l d g, Even g → dmin ≤ 2 * ρ * g → 2 * ρ * g ≤ d → 4 * lam * d ≤ N → 6 * lam * d ≤ l → l ≤ lmax →
    𝒟.FamilyPad ε (2 ^ l) (2 ^ d) (2 ^ l) (2 ^ (2 * ρ * g)) (2 ^ (l - g)) (2 ^ (l - g))

variable {𝒞 : Circuits} {f : Filter Budget} [Lossy f] {ρ lam g₀ B : ℕ}

/-- From tests back to circuits. -/
theorem hasCommonSupportPads_of_padsInRange (pos : 0 < lam)
    (pads : ∀ᶠ x in f, (𝒞.tests x.S).PadsInRange x.ε ρ lam (Nat.log 2 x.t) (Nat.log 2 x.t / B) (B * Nat.log 2 x.t)) :
    ∀ᶠ x in f, 𝒞.HasCommonSupportPads ρ lam (Nat.log 2 x.t) (Nat.log 2 x.t / B) (B * Nat.log 2 x.t) x.S x.ε := by
  filter_upwards [Lossy.enlarge (4 * B + 1) pads, Lossy.large (f := f) 2, Lossy.pos (f := f)] with x pads large hS
  intro l d g even hg hd hN hl hmax
  refine (pads l d g even hg hd hN hl hmax).hasPad (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))) ?_
  have dl : d ≤ l := le_trans (Nat.le_mul_of_pos_left d (by omega)) hl
  have size {n} (h : n ≤ l) : 2 ^ n ≤ x.t ^ B := (Nat.pow_le_pow_right two_pos (h.trans hmax)).trans
    (by rw [pow_mul']; exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) B)
  simp only [len_fun, len_matrix, len_F2, Fintype.card_fin, mul_one]
  calc _ ≤ (x.t ^ B + x.t ^ B) * (x.t ^ B * (x.t ^ B * x.t ^ B)) := Nat.mul_le_mul
        (add_le_add (size (hd.trans dl)) (size l.zero_le)) (Nat.mul_le_mul (size dl) (Nat.mul_le_mul (size le_rfl) (size le_rfl)))
    _ = x.t ^ (4 * B) * 2 * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ large) hS.1

/-- Rounding the three exponents to multiples of `n`. -/
theorem Tests.familyPad_of_rounding {𝒟 : Tests} {ε : ℝ} {n bound l d g : ℕ} (pos : 0 < n)
    (pads : ∀ p ≤ bound + 2, ∀ D ≤ bound + 2, ∀ G ≤ bound + 2, g₀ ≤ G ∧ ρ * G ≤ D ∧ lam * D ≤ p →
      𝒟.FamilyPad ε ((2 ^ n) ^ p) ((2 ^ n) ^ D) ((2 ^ n) ^ p) ((2 ^ n) ^ (ρ * G)) ((2 ^ n) ^ (p - G)) ((2 ^ n) ^ (p - G)))
    (hg : (g₀ + 2) * n ≤ g) (hd : 2 * (ρ + 1) * g ≤ d) (hl : 6 * (lam + 1) * d ≤ l) (hmax : l ≤ n * bound) :
    𝒟.FamilyPad ε (2 ^ l) (2 ^ d) (2 ^ l) (2 ^ (2 * (ρ + 1) * g)) (2 ^ (l - g)) (2 ^ (l - g)) := by
  have round (k : ℕ) : ∃ K, n * K ≤ k ∧ k < n * K + n := ⟨k / n, Nat.mul_div_le k n, Nat.lt_mul_div_succ k pos⟩
  obtain ⟨p, p₁, p₂⟩ := round l
  obtain ⟨D, D₁, D₂⟩ := round d
  obtain ⟨G, G₁, G₂⟩ := round g
  have cancel {a b : ℕ} (h : n * a ≤ n * b) : a ≤ b := Nat.le_of_mul_le_mul_left h pos
  have ng : 2 * n ≤ g := le_trans (Nat.mul_le_mul_right n (by omega)) hg
  have gd : g ≤ d := le_trans (Nat.le_mul_of_pos_left g (by omega)) hd
  have dl : d ≤ l := le_trans (Nat.le_mul_of_pos_left d (by omega)) hl
  have secret : n * (ρ * (G + 2)) ≤ 2 * (ρ + 1) * g := by
    linarith [Nat.mul_le_mul_left ρ (show n * G + 2 * n ≤ 2 * g by omega)]
  have pad := pads (p + 1) (by have : p ≤ bound := cancel (by omega); omega) (D + 1)
    (by have : D ≤ bound := cancel (by omega); omega) (G + 2) (by have : G ≤ bound := cancel (by omega); omega)
    ⟨cancel (by linarith), cancel (by linarith),
      cancel (by linarith [Nat.mul_le_mul_left lam (show n * D + n ≤ 6 * d by omega)])⟩
  refine pad.mono le_rfl ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [← pow_mul] <;> refine Nat.pow_le_pow_right two_pos ?_ <;>
    first | exact secret | (simp only [Nat.mul_sub, Nat.mul_add]; omega)

/-- Pads of all shapes, with a small enough unit, fill the range `(N / B, B N)`. -/
theorem padsInRange_of_allShapes {h : ℕ} (hh : 0 < h) (hB : 0 < B)
    (pads : HasPadsOfAllShapes (coarser h (𝒞.regime (B * (2 * (ρ + 1) * ((g₀ + 2) * h))) f)) ρ lam g₀) :
    ∀ᶠ x in f, (𝒞.tests x.S).PadsInRange x.ε (ρ + 1) (lam + 1) (Nat.log 2 x.t) (Nat.log 2 x.t / B) (B * Nat.log 2 x.t) := by
  obtain ⟨B', eq⟩ : ∃ B', B * (2 * (ρ + 1) * ((g₀ + 2) * h)) = B' := ⟨_, rfl⟩
  have pos : 0 < B' := by rw [← eq]; positivity
  rw [eq] at pads
  have all := eventually_forall_le (2 * B * B' + 2) fun p _ => eventually_forall_le (2 * B * B' + 2) fun D _ =>
    eventually_forall_le (2 * B * B' + 2) fun G _ =>
      eventually_imp_distrib_left.2 fun c : g₀ ≤ G ∧ ρ * G ≤ D ∧ lam * D ≤ p => pads p D G c.1 c.2.1 c.2.2
  filter_upwards [Circuits.eventually_regime.1 (eventually_coarser.1 all), Lossy.large_log f B'] with x all large
  intro l d g _ hg hd _ hl hmax
  have one : 1 ≤ Nat.log 2 x.t / B' := Nat.div_pos large pos
  rw [show unit B' x.t ^ h = 2 ^ (Nat.log 2 x.t / B' * h) from (pow_mul _ _ _).symm] at all
  refine Tests.familyPad_of_rounding (Nat.mul_pos one hh) all ?_ hd hl (hmax.trans ?_)
  · refine Nat.le_of_mul_le_mul_left (le_trans ((Nat.le_div_iff_mul_le hB).2 ?_) hg) (by omega)
    exact le_trans (le_of_eq (by nth_rw 3 [← eq]; ring)) (Nat.div_mul_le_self _ B')
  · have : Nat.log 2 x.t ≤ B' * (2 * (Nat.log 2 x.t / B' * h)) := (Nat.lt_mul_div_succ _ pos).le.trans
      (Nat.mul_le_mul_left _ (by have := Nat.le_mul_of_pos_right (Nat.log 2 x.t / B') hh; omega))
    linarith [Nat.mul_le_mul_left B this]

end PlainMinRank
