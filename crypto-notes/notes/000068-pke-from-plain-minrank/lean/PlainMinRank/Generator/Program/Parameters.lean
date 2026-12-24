import PlainMinRank.Generator.Program.Masks
import PlainMinRank.Generator.Program.ReadOnce
import PlainMinRank.Generator.Program.Tower
import PlainMinRank.Stages

/-!
# The parameters of Section 23.1

All sizes are powers of two, and the letters stand for their exponents. The constants differ a little from the paper's.
-/

noncomputable section
namespace PlainMinRank.Program
open Complexity Matrix

/-- The pads that the construction starts from: the conclusions of Lemma 21.8(a) and (b), and of Proposition 21.10. -/
structure Supplies (𝒟 : Tests) (ε : ℝ) (ρ lam N dmin : ℕ) : Prop where
  valid : 1 ≤ ρ ∧ 1 ≤ lam ∧ lam ≤ (88 * ρ ^ 2) ^ 2 ∧ N ≤ dmin ^ 2
  pad : ∀ d l, dmin ≤ d → 6 * lam * d ≤ l → l ≤ N → 𝒟.FamilyPad ε (2 ^ l) (2 ^ d) (2 ^ l) (2 ^ dmin) (2 ^ (l - 4)) (2 ^ (l - 4))
  few : ∀ i q d H l, i ≤ N → dmin ≤ q → 4 * ρ * q ≤ d → 6 * lam * d ≤ l → H + l ≤ N →
    𝒟.ShortForm ε (2 ^ i) (2 ^ d) (2 ^ (4 * ρ * q)) (2 ^ H) (2 ^ l) (2 ^ (H + l - 2 * q))
  twoSided : ∀ q r h l, N ≤ 2 ^ q → dmin ≤ r * q → lam ≤ r ^ 2 → h = 2 ^ 13 * ρ * r ^ 2 * (r * q) → h ≤ l → h + l ≤ N →
    𝒟.TwoSidedForm ε (2 ^ (r * q)) (2 ^ (4 * q)) (2 ^ h) (2 ^ l) (2 ^ (h + l - r * q))

/-- Equations (23.1) and (23.2). A symbol has at most `t` bits, and the index of a tuple has `4q + 1`. The middle and inner pads
of a mask have `2 ^ (rq)` members. The operators of each order act on `h` more index bits than those of the order before. -/
structure Parameters (ρ lam N t q r h : ℕ) : Prop where
  zones : N ≤ 2 ^ q
  ratio : lam ≤ r ^ 2
  members : r * q = 4 * ρ * (22 * (ρ * t))
  bits : h = 2 ^ 13 * ρ * r ^ 2 * (r * q)
  ordered : 1 ≤ q ∧ q ≤ t ∧ t ≤ ρ * t ∧ 88 * (ρ * t) ≤ r * q ∧ r * q ≤ 6 * lam * (r * q) ∧ 6 * lam * (r * q) ≤ h

variable {𝒟 : Tests} {ε : ℝ} {ρ lam N dmin t q r h d₀ H : ℕ}

theorem two_pow_le {a b : ℕ} (h : a ≤ b := by omega) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h

theorem fourth_power_le (h : 16 ≤ q) : q ^ 4 ≤ 2 ^ q := by
  induction q, h using Nat.le_induction with
  | base => norm_num
  | succ q h ih =>
    linarith [pow_succ 2 q, Nat.mul_le_mul_right q h, Nat.mul_le_mul_right (q ^ 2) h, Nat.mul_le_mul_right (q ^ 3) h]

/-- For symbols of `d` bits and `L` orders, take `q` about `d / L`. Then `h` is about `ρ⁷ L² d`. -/
theorem Supplies.parameters (supplies : Supplies 𝒟 ε ρ lam N dmin) {L d b : ℕ} (hL : 3 ≤ L) (hd : dmin ≤ d) (pos : 0 < d)
    (hb : 2 ^ 38 * ρ ^ 7 * (L ^ 4 * d) ≤ b) (hN : b ≤ N) :
    ∃ q r h, Parameters ρ lam N (q * L) q r h ∧ d ≤ q * L ∧ 16 * (L * (L * h)) ≤ b := by
  obtain ⟨hρ, hlam, bound, root⟩ := supplies.valid
  have root := root.trans (Nat.pow_le_pow_left hd 2)
  have long : L ^ 4 ≤ d := Nat.le_of_mul_le_mul_right
    (sq d ▸ (((Nat.le_mul_of_pos_left _ (by positivity)).trans hb).trans hN).trans root) pos
  obtain ⟨q, above, below⟩ : ∃ q, d ≤ q * L ∧ q * L ≤ 2 * d := ⟨d / L + 1, by
    have := Nat.lt_div_mul_add (a := d) (b := L) (by omega)
    have := Nat.div_mul_le_self d L
    have := Nat.le_self_pow (n := 4) (by omega) L
    rw [Nat.add_one_mul]
    omega⟩
  have cube : L ^ 3 ≤ q := Nat.le_of_mul_le_mul_right (long.trans above) (by omega)
  have large : 3 ^ 3 ≤ q := (Nat.pow_le_pow_left hL 3).trans cube
  have square : d ≤ q * q := above.trans (Nat.mul_le_mul_left q ((Nat.le_self_pow (by omega) L).trans cube))
  have ratio : lam ≤ (88 * ρ ^ 2 * L) ^ 2 := bound.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) 2)
  refine ⟨q, 88 * ρ ^ 2 * L, _, ⟨?_, ratio, by ring, rfl, by omega, Nat.le_mul_of_pos_right _ (by omega),
    Nat.le_mul_of_pos_left _ hρ, ?_, Nat.le_mul_of_pos_left _ (by omega),
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) ratio)⟩, above, le_trans ?_ hb⟩
  · linarith only [root, Nat.pow_le_pow_left square 2, fourth_power_le (show 16 ≤ q by omega)]
  · linarith only [Nat.le_mul_of_pos_left (ρ * (q * L)) hρ]
  · linarith only [Nat.mul_le_mul_left (ρ ^ 7 * L ^ 4) below, Nat.zero_le (ρ ^ 7 * L ^ 4 * d)]

/-- There are masks for all alphabets of at most `t` bits, and all arrays of at most `2 ^ d₀` families. -/
def HasMasks (𝒟 : Tests) (ε : ℝ) (t q d₀ H : ℕ) (𝒜 𝒜' : Subalgebra F2 (Mat (2 ^ H) (2 ^ H))) : Prop :=
  ∀ (Y U : Type) [Fintype Y] [Fintype U], Fintype.card Y ≤ 2 ^ t → Fintype.card U ≤ 2 ^ d₀ →
    HasMask 𝒟 ε Y U (Fin (2 ^ (4 * q))) (Fin (2 ^ d₀)) 𝒜 𝒜' (2 ^ (H - 12 * t))

/-- The noise of the three pads, added up. -/
theorem mask_noise_le {k x₁ x₂ x₃ a n x : ℕ} (h₁ : x₁ + 1 ≤ x) (h₂ : k + x₂ + n + 3 ≤ x) (h₃ : k + x₃ + a + n + 3 ≤ x) :
    2 ^ k * (2 * (2 ^ x₃ * 2 ^ a + 2 ^ x₂)) * 2 ^ n + 2 ^ x₁ ≤ 2 ^ x := by
  replace h₁ := two_pow_le h₁
  replace h₂ := two_pow_le h₂
  replace h₃ := two_pow_le h₃
  simp only [pow_add] at h₁ h₂ h₃
  linarith

/-- Lemma 23.4 with its parameters. The old operators act on `a` index bits, and the new ones on `h` more. -/
theorem Supplies.masks (supplies : Supplies 𝒟 ε ρ lam N dmin) (p : Parameters ρ lam N t q r h) {a a' : ℕ}
    (fits : dmin ≤ t ∧ h ≤ a ∧ h ≤ d₀ ∧ a' = a + h ∧ a + 2 * h + 6 * lam * (2 * d₀) ≤ H ∧ H ≤ N)
    (e : Fin (2 ^ H) ≃ Fin (2 ^ a) × Fin (2 ^ (H - a))) : ∃ e' : Fin (2 ^ H) ≃ Fin (2 ^ a') × Fin (2 ^ (H - a')),
      (onFirstPart e).range ≤ (onFirstPart e').range ∧
      HasMasks 𝒟 (3 * 2 ^ N * ε) t q d₀ H (onFirstPart e).range (onFirstPart e').range := by
  have ordered := p.ordered
  obtain ⟨l, hl⟩ : ∃ l, H = h + l + a + 6 * lam * (2 * d₀) := ⟨H - (h + a + 6 * lam * (2 * d₀)), by omega⟩
  obtain ⟨e', w, le, old, new⟩ := exists_refinement e (h := 2 ^ h) (n₃ := 2 ^ l) (n₄ := 2 ^ (6 * lam * (2 * d₀))) (n₁' := 2 ^ a')
    (n₂' := 2 ^ (H - a')) (by simp only [← pow_add]; congr 1; omega) (by rw [← pow_add]; congr 1; omega)
    (by rw [← pow_add]; congr 1; omega)
  refine ⟨e', le, fun Y U _ _ hY hU => ?_⟩
  have count : 4 * ρ * (7 * t) = 28 * (ρ * t) := by ring
  have outer := supplies.few (r * q) (7 * t) (2 * d₀) (h + l + a) _ (by omega) (by omega) (by omega) le_rfl (by omega)
  have middle := supplies.few (4 * ρ * (7 * t)) (22 * (ρ * t)) (r * q) (h + l) a (by omega) (by omega) p.members.ge (by omega)
    (by omega)
  have inner := supplies.twoSided q r h l p.zones (by omega) p.ratio p.bits (by omega) (by omega)
  have symbols : Fintype.card Y * (2 * 2 ^ (4 * q)) ≤ 2 ^ (r * q) :=
    (Nat.mul_le_mul_right _ hY).trans (by rw [← pow_succ', ← pow_add]; exact two_pow_le)
  rw [pow_add 2 (h + l) a, pow_add 2 h l] at outer
  rw [pow_add 2 h l, ← p.members] at middle
  obtain ⟨μ, good, hidden⟩ := hasMask (Y := Y) (U := U) (J := Fin (2 ^ d₀)) (θ := 2 ^ (H - 12 * t)) outer middle inner
    (by simpa using symbols) (by simpa [two_mul, pow_add] using hU) (mask_noise_le (by omega) (by omega) (by omega)) w old new
  refine ⟨μ, good, hidden.mono ?_⟩
  obtain ⟨_, _, _, _, _, -, outer⟩ := outer
  have : ((2 ^ (4 * ρ * (7 * t)) : ℕ) : ℝ) ≤ 2 ^ N := by exact_mod_cast two_pow_le (a := 4 * ρ * (7 * t)) (b := N)
  nlinarith only [this, outer.nonneg, one_le_pow₀ (M₀ := ℝ) (n := N) one_le_two]

/-- There are masks of `k` orders, whose operators all act on the first `(k + 1) h` index bits. -/
theorem Supplies.tower (supplies : Supplies 𝒟 ε ρ lam N dmin) (p : Parameters ρ lam N t q r h) (k : ℕ) (long : dmin ≤ t)
    (members : 2 * ((k + 1) * h) ≤ d₀) (side : 13 * (lam * d₀) ≤ H) (hN : H ≤ N) :
    ∃ (𝒜 : Subalgebra F2 (Mat (2 ^ H) (2 ^ H))) (tower : ℕ → Subalgebra F2 (Mat (2 ^ H) (2 ^ H))), Monotone tower ∧
      (∀ i, tower i ≤ 𝒜) ∧ Module.finrank F2 𝒜 ≤ 2 ^ ((k + 1) * h) * 2 ^ ((k + 1) * h) ∧
      ∀ i < k, HasMasks 𝒟 (3 * 2 ^ N * ε) t q d₀ H (tower i) (tower (i + 1)) := by
  have outer : d₀ ≤ lam * d₀ ∧ 6 * lam * (2 * d₀) = 12 * (lam * d₀) := ⟨Nat.le_mul_of_pos_left _ supplies.valid.2.1, by ring⟩
  have first := Nat.add_one_mul k h
  obtain ⟨e, tower, mono, -, below, masks⟩ := exists_tower (HasMasks 𝒟 (3 * 2 ^ N * ε) t q d₀ H) (fun i => 2 ^ ((i + 1) * h))
    (fun i => 2 ^ (H - (i + 1) * h)) (by rw [Fintype.card_fin, ← pow_add]; congr 1; omega) k fun i hi => supplies.masks p <| by
      have := Nat.mul_le_mul_right h (show i + 1 ≤ k by omega)
      have := Nat.add_one_mul i h
      have := Nat.add_one_mul (i + 1) h
      omega
  exact ⟨_, tower, mono, below, finrank_range_onFirstPart e, masks⟩

/-- For operators on `ν` index bits, the program for the merged operator of order `k` has about `6kν` bits of state. -/
theorem exists_small_mergeProgram {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {𝒜 : Subalgebra F2 (Matrix P P F2)} {ν : ℕ}
    (dimension : Module.finrank F2 𝒜 ≤ 2 ^ ν * 2 ^ ν) (few : 8 * q + 2 < ν) (k : ℕ) :
    ∃ (R S : Type) (_ : Fintype R) (_ : Fintype S), Fintype.card R < 2 ^ (3 * ν) ∧ Fintype.card S ≤ 2 ^ (6 * ((k + 1) * ν)) ∧
      Nonempty (MergeProgram 𝒜 (Fin (2 ^ (4 * q))) R S k) := by
  obtain ⟨R, S, _, _, hR, hS, G⟩ := exists_mergeProgram 𝒜 (Fin (2 ^ (4 * q))) k
  replace hR : Fintype.card R < 2 ^ (3 * ν) := by
    refine (hR.trans_le (Nat.mul_le_mul_left _ dimension)).trans_lt ?_
    simp only [Fintype.card_fin, ← pow_succ', ← pow_mul, ← pow_add]
    exact Nat.pow_lt_pow_right one_lt_two (by omega)
  refine ⟨R, S, _, _, hR, hS.trans_le ((Nat.mul_le_mul hR (Nat.pow_le_pow_left (Nat.pow_le_pow_left hR.le 2) k)).trans ?_), G⟩
  simp only [← pow_mul, ← pow_add]
  exact two_pow_le (by linarith only [ν.zero_le])

end PlainMinRank.Program
