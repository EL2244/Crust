import Common.Lattice
/-! # The table sampler for discrete Gaussians

`Gauss(ν)` reads a word of `B` bits and compares it with a table of tail chances. The statements bound its distance from
the discrete Gaussian of variance parameter `ν`, for one draw, for a mask `u + λu'` and for all the draws of a state. -/
noncomputable section
namespace Vrf.TableGauss
open Common Real
open scoped ENNReal

/-- Entry `i` of the table: `⌊2^(B-1)·Pr[|y| ≥ i]⌋`. -/
def entry (B : ℕ) (ν : ℝ) (i : ℕ) : ℕ := ⌊2 ^ (B - 1) * ((gauss √ν).toOuterMeasure {y | (i : ℤ) ≤ |y|}).toReal⌋₊
/-- The sample that the word `u` gives: `(-1)^u` times the number of `i ≥ 1` whose entry passes `⌊u/2⌋`. -/
def read (B : ℕ) (ν : ℝ) (u : ℕ) : ℤ := (-1) ^ u * ({i | 1 ≤ i ∧ u / 2 < entry B ν i}.ncard : ℤ)
/-- The law of the sample for a uniform word of `B` bits. -/
def table (B : ℕ) (ν : ℝ) : PMF ℤ := (unif (Fin (2 ^ B))).map fun u : Fin (2 ^ B) => read B ν u.val
/-- The law of `u + l·u'` for independent draws from `p`. -/
def mask (p : PMF ℤ) (l : ℤ) : PMF ℤ := conv p (p.map (l * ·))
/-- The first term of Poisson's sum at variance parameter `ν`. -/
def ripple (ν : ℝ) : ℝ := exp (-2 * π ^ 2 * ν)

/-- A table with at most `n` nonzero entries errs by at most `(n + 2)/2^B`. -/
def Precision : Prop := ∀ (B n : ℕ) (ν : ℝ), 1 ≤ B → 0 < ν → entry B ν (n + 1) = 0 →
  statDist (table B ν) (gauss √ν) ≤ (n + 2) / 2 ^ B
/-- The entries fall, and vanish once `i² > 2·ln 2·Bν`: from `13.33√ν` on at 128 bits and from `14.9√ν` on at 160 bits. -/
def Length : Prop := ∀ ν : ℝ, 0 < ν → (∀ B, Antitone (entry B ν)) ∧
  (∀ B i : ℕ, 1 ≤ B → 2 * log 2 * B * ν < i ^ 2 → entry B ν i = 0) ∧
  (∀ i : ℕ, 13.33 * √ν ≤ i → entry 128 ν i = 0) ∧ ∀ i : ℕ, 14.9 * √ν ≤ i → entry 160 ν i = 0
/-- The two together. -/
def Draw : Prop := ∀ ν : ℝ, 0 < ν → statDist (table 128 ν) (gauss √ν) ≤ (13.33 * √ν + 2) / 2 ^ 128 ∧
  statDist (table 160 ν) (gauss √ν) ≤ (14.9 * √ν + 2) / 2 ^ 160
/-- An exact mask is a Gaussian of variance parameter `ν(1 + l²)`, up to a relative error in each mass. -/
def Mask : Prop := ∀ (ν : ℝ) (l : ℤ), 1 + (l : ℝ) ^ 2 ≤ ν →
  let p := mask (gauss √ν) l; let g := gauss √(ν * (1 + l ^ 2)); let ε := 2.1 * ripple (ν / (1 + l ^ 2))
  (∀ x, |(p x).toReal - (g x).toReal| ≤ ε * (g x).toReal) ∧ statDist p g ≤ ε
/-- Twice a Gaussian of variance parameter `ν/4` is a Gaussian of variance parameter `ν`, given that it is even. -/
def Doubled : Prop := ∀ ν : ℝ, 0 < ν → (gauss √(ν / 4)).map (2 * ·) = given (gauss √ν) Even
/-- Distances add over independent draws. -/
def Product : Prop := ∀ (ι β : Type) [Fintype ι] (p p' : ι → PMF β),
  statDist (indep p) (indep p') ≤ ∑ i, statDist (p i) (p' i)

/-- Independent samples, and independent masks, are read from uniform words. -/
def Words : Prop := ∀ (B : ℕ) (ν : ℝ) (l : ℤ) (ι : Type) [Fintype ι] [DecidableEq ι],
  (indep fun _ : ι => table B ν) = (unif (ι → Fin (2 ^ B))).map (fun u i => read B ν (u i).val) ∧
  (indep fun _ : ι => mask (table B ν) l) =
    (unif (ι → Fin (2 ^ B) × Fin (2 ^ B))).map fun u i => read B ν (u i).1.val + l * read B ν (u i).2.val

/-- No point weighs more than `1/(σ√(2π))`, and the tails are subgaussian. -/
def Masses : Prop := ∀ σ : ℝ, 0 < σ → (∀ x, gauss σ 0 x ≤ .ofReal (1 / (σ * √(2 * π)))) ∧
  ∀ t : ℝ, 0 ≤ t → (gauss σ).toOuterMeasure {y | t ≤ |(y : ℝ)|} ≤ .ofReal (2 * exp (-t ^ 2 / (2 * σ ^ 2)))
/-- The total weight, at any centre, is close to `√(2πν)`; at centre 0 it is not below it. -/
def Total : Prop := ∀ ν : ℝ, 1 ≤ ν →
  (∀ c : ℝ, |∑' y : ℤ, exp (-(y - c) ^ 2 / (2 * ν)) - √(2 * π * ν)| ≤ 2.01 * ripple ν * √(2 * π * ν)) ∧
  √(2 * π * ν) ≤ ∑' y : ℤ, exp (-(y : ℝ) ^ 2 / (2 * ν))
/-- Each class modulo `m ≤ σ` has about its share, so two draws agree modulo `m` about that often. -/
def Classes : Prop := ∀ (σ : ℝ) (m : ℕ), 1 ≤ m → m ≤ σ → let share := ENNReal.ofReal ((1 + 2.01 * ripple ((σ / m) ^ 2)) / m)
  (∀ r : ℤ, mean (gauss σ) (fun x => if x ≡ r [ZMOD m] then 1 else 0) ≤ share) ∧
  mean (gauss σ) (fun x => mean (gauss σ) fun y => if x ≡ y [ZMOD m] then 1 else 0) ≤ share
/-- Two draws of width at least 30 agree modulo 4 about one time in four. -/
def Agree : Prop := ∀ σ : ℝ, 30 ≤ σ →
  mean (gauss σ) (fun x => mean (gauss σ) fun y => if x ≡ y [ZMOD 4] then 1 else 0) ≤ .ofReal ((1 + 1 / 2 ^ 1000) / 4)

/-- The numbers that fix the draws of a state: word length, variance parameter, the weight of `c`, the masks' multipliers. -/
structure Widths where
  (B : ℕ) (ν κ : ℝ) (l₁ l₂ : ℤ)
variable (w : Widths) (C Z M₁ M₂ : Type) [Fintype C] [Fintype Z] [Fintype M₁] [Fintype M₂]
/-- A state `(c, z, m₁, m₂)` with independent coefficients, of one law in each part. -/
def parts (c z m₁ m₂ : PMF ℤ) : PMF ((C → ℤ) × (Z → ℤ) × (M₁ → ℤ) × (M₂ → ℤ)) := do
  pure (← indep fun _ => c, ← indep fun _ => z, ← indep fun _ => m₁, ← indep fun _ => m₂)
/-- A state as the table sampler draws it. -/
def drawn := parts C Z M₁ M₂ ((table w.B (w.ν / w.κ / 4)).map (2 * ·)) (table w.B w.ν)
  (mask (table w.B w.ν) w.l₁) (mask (table w.B w.ν) w.l₂)
/-- A state with even `c`, drawn by weight. -/
def exact := parts C Z M₁ M₂ (given (gauss √(w.ν / w.κ)) Even) (gauss √w.ν)
  (gauss √(w.ν * (1 + w.l₁ ^ 2))) (gauss √(w.ν * (1 + w.l₂ ^ 2)))
variable {C Z M₁ M₂} in
/-- The weight of a state. -/
def weight (y : (C → ℤ) × (Z → ℤ) × (M₁ → ℤ) × (M₂ → ℤ)) : ℝ :=
  exp (-(w.κ * ∑ i, (y.1 i : ℝ) ^ 2 + ∑ i, (y.2.1 i : ℝ) ^ 2 + (∑ i, (y.2.2.1 i : ℝ) ^ 2) / (1 + w.l₁ ^ 2) +
    (∑ i, (y.2.2.2 i : ℝ) ^ 2) / (1 + w.l₂ ^ 2)) / (2 * w.ν))

open Classical in
/-- The exact law is the weight on states with even `c`, normalised. -/
def ByWeight : Prop := ∀ (w : Widths) (C Z M₁ M₂ : Type) [Fintype C] [Fintype Z] [Fintype M₁] [Fintype M₂],
  0 < w.ν → 0 < w.κ → ∃ K : ℝ, 0 < K ∧ ∀ y, exact w C Z M₁ M₂ y = if ∀ i, Even (y.1 i) then .ofReal (weight w y / K) else 0
/-- Each kind of coefficient is within its error of the exact law. -/
def Kinds (c z m₁ m₂ : ℝ) : Prop :=
  statDist ((table w.B (w.ν / w.κ / 4)).map (2 * ·)) (given (gauss √(w.ν / w.κ)) Even) ≤ c ∧
  statDist (table w.B w.ν) (gauss √w.ν) ≤ z ∧
  statDist (mask (table w.B w.ν) w.l₁) (gauss √(w.ν * (1 + w.l₁ ^ 2))) ≤ m₁ ∧
  statDist (mask (table w.B w.ν) w.l₂) (gauss √(w.ν * (1 + w.l₂ ^ 2))) ≤ m₂
/-- A state whose parts have these numbers of coefficients is within `ε` of an exact one. -/
def Within (T n f₁ f₂ : ℕ) (ε : ℝ) : Prop := ∀ (C Z M₁ M₂ : Type) [Fintype C] [Fintype Z] [Fintype M₁] [Fintype M₂],
  Fintype.card C = T → Fintype.card Z = n → Fintype.card M₁ = f₁ → Fintype.card M₂ = f₂ →
  statDist (drawn w C Z M₁ M₂) (exact w C Z M₁ M₂) ≤ ε

/-- With tables of at most `a` and `b` nonzero entries, each draw costs its table's error and each mask its ripple. -/
def State : Prop := ∀ (w : Widths) (a b : ℕ), 1 ≤ w.B → 0 < w.κ → 1 + (w.l₁ : ℝ) ^ 2 ≤ w.ν → 1 + (w.l₂ : ℝ) ^ 2 ≤ w.ν →
  entry w.B (w.ν / w.κ / 4) (a + 1) = 0 → entry w.B w.ν (b + 1) = 0 →
  let c : ℝ := (a + 2) / 2 ^ w.B; let z : ℝ := (b + 2) / 2 ^ w.B
  let m (l : ℤ) : ℝ := 2 * z + 2.1 * ripple (w.ν / (1 + l ^ 2))
  Kinds w c z (m w.l₁) (m w.l₂) ∧ ∀ T n f₁ f₂, Within w T n f₁ f₂ (T * c + n * z + f₁ * m w.l₁ + f₂ * m w.l₂)

/-- Category 1. -/
def one : Widths := ⟨128, 1450, 230, 5, 10⟩
/-- Category 3. -/
def three : Widths := ⟨128, 2188, 370, 4, 14⟩
/-- Category 5. -/
def five : Widths := ⟨128, 1830, 322, 7, 19⟩
/-- Category 1 with words of 20 bytes. -/
def wide : Widths := ⟨160, 1450, 230, 5, 10⟩

/-- The masks' relative error is below `2^-400` at category 1, `2^-310` at category 3 and `2^-142` at category 5. -/
def Ripples : Prop := (∀ l : ℤ, |l| ≤ 10 → 2.1 * ripple (1450 / (1 + l ^ 2)) ≤ 1 / 2 ^ 400) ∧
  (∀ l : ℤ, |l| ≤ 14 → 2.1 * ripple (2188 / (1 + l ^ 2)) ≤ 1 / 2 ^ 310) ∧
  ∀ l : ℤ, |l| ≤ 19 → 2.1 * ripple (1830 / (1 + l ^ 2)) ≤ 1 / 2 ^ 142
/-- The error of each kind of coefficient in the four sets. -/
def SetKinds : Prop :=
  Kinds one (18 / 2 ^ 128) (509 / 2 ^ 128) (1018 / 2 ^ 128 + 1 / 2 ^ 400) (1018 / 2 ^ 128 + 1 / 2 ^ 400) ∧
  Kinds three (18 / 2 ^ 128) (625 / 2 ^ 128) (1250 / 2 ^ 128 + 1 / 2 ^ 310) (1250 / 2 ^ 128 + 1 / 2 ^ 310) ∧
  Kinds five (17 / 2 ^ 128) (571 / 2 ^ 128) (1142 / 2 ^ 128 + 1 / 2 ^ 142) (1142 / 2 ^ 128 + 1 / 2 ^ 142) ∧
  Kinds wide (20 / 2 ^ 160) (569 / 2 ^ 160) (1138 / 2 ^ 160 + 1 / 2 ^ 400) (1138 / 2 ^ 160 + 1 / 2 ^ 400)
/-- The error of all the draws of one attempt (38,272, 58,560, 78,080 and 38,272 draws) in the four sets. -/
def Sets : Prop := Within one 128 768 7168 11520 (1.158 / 2 ^ 104) ∧ Within three 192 1024 10752 17920 (1.088 / 2 ^ 103) ∧
  Within five 256 1536 16384 21760 (1.325 / 2 ^ 103) ∧ Within wide 128 768 7168 11520 (1.294 / 2 ^ 136)
end Vrf.TableGauss
