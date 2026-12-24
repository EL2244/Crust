import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring.RingNF
/-! # The identities behind the affine form of the fourth-root map

In any field in which −1 is not a square. Names follow `denominators` and `inverse_in_power` of
code/reference/fourth_root.py; σ is the sign, and q lacks the factor B. -/
namespace HashToGroup.InPower

variable {F : Type} [Field F]

/-- −1 is not a square. -/
def Anisotropic (F : Type) [Field F] : Prop := ∀ a b : F, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0

/-- What the last lines need: j scales the terms X, h, Y₁, Y₂ to x₁, x₂ − x₁, y₁, y₂. -/
structure Scales (z j X h Y₁ Y₂ x₁ y₁ x₂ y₂ : F) : Prop where
  x : X * (z * j ^ 2) = x₁
  dx : h * (z * j ^ 2) = x₂ - x₁
  y₁ : Y₁ * (z * j ^ 2 * j) = y₁
  y₂ : Y₂ * (z * j ^ 2 * j) = y₂

/-- The sum of two points with different abscissas. -/
def chord (x₁ y₁ x₂ y₂ : F) : F × F :=
  let l := (y₂ - y₁) / (x₂ - x₁)
  let x := l ^ 2 - x₁ - x₂
  (x, l * (x₁ - x) - y₁)

/-- The last lines of the program. -/
def finish (z i X h Y₁ Y₂ : F) : F × F :=
  let l := (Y₂ - Y₁) * i
  let j := h * i
  let x := l ^ 2 - h * (z * j ^ 2) - X * (z * j ^ 2) - X * (z * j ^ 2)
  (x, l * (X * (z * j ^ 2) - x) - Y₁ * (z * j ^ 2 * j))

theorem Scales.finish {z X h Y₁ Y₂ x₁ y₁ x₂ y₂ i : F} (s : Scales z (h * i) X h Y₁ Y₂ x₁ y₁ x₂ y₂) (hx : x₁ ≠ x₂) :
    finish z i X h Y₁ Y₂ = chord x₁ y₁ x₂ y₂ := by
  have : (y₂ - y₁) / (x₂ - x₁) = (Y₂ - Y₁) * i := by
    rw [div_eq_iff (sub_ne_zero.2 hx.symm), ← s.dx, ← s.y₁, ← s.y₂]; ring
  simp only [InPower.finish, chord, this, s.x, s.dx, s.y₁, Prod.mk.injEq]
  constructor <;> ring

theorem Scales.eq_iff {z j X h Y₁ Y₂ x₁ y₁ x₂ y₂ : F} (s : Scales z j X h Y₁ Y₂ x₁ y₁ x₂ y₂) (hj : z * j ≠ 0) :
    x₁ = x₂ ↔ h = 0 := by
  have : z * j ^ 2 ≠ 0 := by simpa [not_or] using hj
  rw [eq_comm, ← sub_eq_zero, ← s.dx, mul_eq_zero_iff_right this]

/-- The constants; cp and cm are IP and −IM times the sign. -/
structure Constants (b B K η x₀ x₁ σ κ r₂ X0 X1 H W2 W3 MP MM cp cm : F) : Prop where
  hb : b = 12 * B
  hK : K * B ^ 2 = -3
  hσ : σ ^ 2 = 1
  hκ : κ ^ 2 * B = σ
  hr : r₂ ^ 2 = 2
  two : (2 : F) ≠ 0
  hX0 : x₀ = X0 * η
  hcp : η = 4 * cp ^ 2
  hW2 : W2 * cp ^ 2 = B
  hW3 : W3 * (cp * κ) ^ 3 = 1
  hMP : MP = 8 * cp ^ 3
  hcm : cm * (r₂ * κ) = 1
  hX1 : x₁ = 8 * X1 * cm ^ 2
  hH : η = 8 * H * cm ^ 2
  hMM : 16 * MM * cm ^ 3 = -η ^ 3

section
variable (K W2 σ s U x N : F)
def n : F := (1 - s) ^ 2 + 16 * s
def q : F := n s ^ 3 + K * s * (1 - s) * (1 - s) ^ 3
def hp0 : F := W2 * n s - 8 * x * s
def hp1 : F := -(4 * (x + x * s))
def hm0 : F := σ * U * (((1 - s) ^ 2) ^ 2 - 256 * s ^ 2 + K * s * (1 - s) ^ 2) + 16 * N * (3 * (s ^ 3 + s) + 10 * s ^ 2)
def hm1 : F := 8 * (σ * U * n s - N * (1 - s) ^ 2)
def Dp : F := (1 - s) * (hp0 W2 s x ^ 2 - s * hp1 s x ^ 2)
def Dm (u : F) : F := u * ((s + 1) * n s) * (hm0 K σ s U N ^ 2 + s * (1 - s) ^ 2 * hm1 σ s U N ^ 2)
end

variable {b B K η x₀ x₁ σ κ r₂ X0 X1 H W2 W3 MP MM cp cm : F}
  (C : Constants b B K η x₀ x₁ σ κ r₂ X0 X1 H W2 W3 MP MM cp cm) {s z r u v x N y j G i d : F}

/-- The inverse that the power gives, cut down to the branch taken. -/
theorem inverse_p {IP : F} (hs : s = z ^ 2) (hz : z ≠ 0) (hi : i * s * (Dp W2 s x * d) = σ * z) :
    (hp0 W2 s x + z * hp1 s x) * (i * d * IP * ((1 - z) * (hp0 W2 s x - z * hp1 s x))) * (z * (1 + z)) = σ * IP := by
  subst hs; unfold Dp at hi
  exact mul_left_cancel₀ hz (by linear_combination IP * hi)

theorem inverse_m {IM U : F} (hs : s = -z ^ 2) (hz : z ≠ 0) (hi : i * s * (d * Dm K σ s U N u) = σ * z) :
    (hm0 K σ s U N + (z - s * z) * hm1 σ s U N) *
      (i * d * IM * ((1 + 3 * s - (3 * z + s * z)) * (hm0 K σ s U N - (z - s * z) * hm1 σ s U N))) *
        (z * u * ((1 - z) * (1 - s + 4 * z))) = -(σ * IM) := by
  subst hs; unfold Dm at hi
  generalize hm0 K σ _ U N = h0 at *; generalize hm1 σ _ U N = h1 at *
  unfold n at hi
  exact mul_left_cancel₀ hz (by linear_combination -IM * hi)

include C

theorem Constants.ne : B ≠ 0 ∧ σ ≠ 0 ∧ κ ≠ 0 ∧ r₂ ≠ 0 ∧ cp ≠ 0 ∧ cm ≠ 0 ∧ W2 ≠ 0 := by
  have hσ : σ ≠ 0 := fun e => by simpa [e] using C.hσ
  have hB : B ≠ 0 := fun e => hσ (by rw [← C.hκ, e, mul_zero])
  refine ⟨hB, hσ, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · simpa [e] using C.hcm
  · simpa [e] using C.hcm
  · simpa [e] using C.hW3
  · simpa [e] using C.hcm
  · exact hB (by rw [← C.hW2, e, zero_mul])

theorem scales_p (hs : s = z ^ 2) (hG : s = G * v * η ^ 3) (hr : z = σ * (r ^ 2 * q K s)) (hv : v ≠ 0)
    (hj : j * (z * (1 + z)) = cp) :
    let f := r * (1 + z) * κ
    f ^ 2 * f * q K s ≠ 0 ∧ z * j ≠ 0 ∧
    Scales z j (x * (2 * ((z + s) * (2 * (1 + z))))) (hp0 W2 s x + z * hp1 s x)
      (G * (2 * (1 + z)) * (2 * ((z + s) * (2 * (1 + z)))) * MP) (r * q K s * W3)
      (η * x) (z / v) (n s * f / (f ^ 2 * f * q K s)) (1 / (f ^ 2 * f * q K s)) := by
  obtain ⟨hB, hσ, hκ, -, hc, -, -⟩ := C.ne
  have h2 := C.two
  have h0 : j * (z * (1 + z)) ≠ 0 := hj ▸ hc
  obtain ⟨hj0, hz, h1⟩ : j ≠ 0 ∧ z ≠ 0 ∧ 1 + z ≠ 0 := by simpa [not_or] using h0
  obtain ⟨hr0, hq⟩ : r ≠ 0 ∧ q K s ≠ 0 := by simpa [not_or, hσ] using hr.symm.trans_ne hz
  refine ⟨by positivity, by positivity, ?_⟩
  unfold hp0 hp1
  generalize q K s = q at *
  generalize n s = n at *
  have e : r ^ 2 * q = σ * z := by linear_combination -σ * hr - r ^ 2 * q * C.hσ
  subst hs
  constructor
  · rw [C.hcp, ← hj]; ring
  · rw [eq_sub_iff_add_eq, eq_div_iff (by positivity), C.hcp]
    have : W2 * cp ^ 2 * κ ^ 2 * σ = 1 := by linear_combination κ ^ 2 * σ * C.hW2 + σ * C.hκ + C.hσ
    rw [← hj] at this ⊢
    linear_combination n * r * (1 + z) * κ * this + W2 * n * z * j ^ 2 * r * (1 + z) ^ 3 * κ ^ 3 * e
  · rw [eq_div_iff hv, C.hMP]
    rw [C.hcp] at hG
    refine mul_left_cancel₀ hz ?_
    have : (j * (z * (1 + z))) ^ 3 = cp ^ 3 := by rw [hj]
    linear_combination -hG + 64 * G * v * cp ^ 3 * this
  · rw [eq_div_iff (by positivity)]
    have := C.hW3
    rw [← hj] at this
    linear_combination this + W3 * z * j ^ 3 * (1 + z) ^ 3 * κ ^ 3 * ((r ^ 2 * q + σ * z) * e + z ^ 2 * C.hσ)

theorem scales_m (hs : s = -z ^ 2) (hG : s = G * v * η ^ 3) (hr : z = σ * (r ^ 2 * q K s)) (hv : v ≠ 0)
    (hj : j * (z * u * ((1 - z) * (1 - s + 4 * z))) = cm) :
    let N := X1 * u ^ 2 - H
    let m := 1 - s + 4 * z
    let f := r * ((1 - z) * m) * (r₂ * κ)
    let zp := 2 * (1 + 3 * s + (3 * z + s * z))
    let Q := 4 * ((z + (3 * (s * z - s) - s ^ 2)) * zp)
    f ^ 2 * f * q K s ≠ 0 ∧ z * j ≠ 0 ∧
    Scales z j (N * Q) (hm0 K σ s (u ^ 2) N + (z - s * z) * hm1 σ s (u ^ 2) N) (G * zp * Q * MM)
      (r * q K s * ((1 - s) ^ 3 - 48 * s * (1 - s) - K * s * (1 - s) + 4 * z * (3 * (1 - s) ^ 2 - 16 * s)) * u ^ 3)
      ((x₁ * u ^ 2 - η) / u ^ 2) (z / (u ^ 3 * v))
      ((n s * m ^ 2 + K * s * (1 - s) * (1 - s)) * f / (f ^ 2 * f * q K s))
      ((m ^ 2 * m - K * s * (1 - s)) / (f ^ 2 * f * q K s)) := by
  obtain ⟨hB, hσ, hκ, hr₂, -, hc, -⟩ := C.ne
  have h2 := C.two
  have h0 : j * (z * u * ((1 - z) * (1 - s + 4 * z))) ≠ 0 := hj ▸ hc
  obtain ⟨hj0, ⟨hz, hu⟩, h1, hm⟩ : j ≠ 0 ∧ (z ≠ 0 ∧ u ≠ 0) ∧ 1 - z ≠ 0 ∧ 1 - s + 4 * z ≠ 0 := by
    simpa only [ne_eq, mul_eq_zero, not_or] using h0
  obtain ⟨hr0, hq⟩ : r ≠ 0 ∧ q K s ≠ 0 := by simpa [not_or, hσ] using hr.symm.trans_ne hz
  refine ⟨by positivity, by positivity, ?_⟩
  generalize q K s = q at *
  have e : r ^ 2 * q = σ * z := by linear_combination -σ * hr - r ^ 2 * q * C.hσ
  have k := C.hcm
  generalize r₂ * κ = km at *
  have hk : km ≠ 0 := right_ne_zero_of_mul_eq_one k
  have ea : 1 + 3 * s + (3 * z + s * z) = (1 - z) * (1 - s + 4 * z) := by rw [hs]; ring
  have ez : z + (3 * (s * z - s) - s ^ 2) = z * ((1 - z) * (1 - s + 4 * z)) := by rw [hs]; ring
  have eh (N) : hm0 K σ s (u ^ 2) N + (z - s * z) * hm1 σ s (u ^ 2) N =
      σ * u ^ 2 * (n s * (1 - s + 4 * z) ^ 2 + K * s * (1 - s) * (1 - s)) - 8 * N * z * ((1 - z) * (1 - s + 4 * z)) ^ 2 := by
    unfold hm0 hm1 n; rw [hs]; ring
  have ey : (1 - s) ^ 3 - 48 * s * (1 - s) - K * s * (1 - s) + 4 * z * (3 * (1 - s) ^ 2 - 16 * s) =
      (1 - s + 4 * z) ^ 2 * (1 - s + 4 * z) - K * s * (1 - s) := by rw [hs]; ring
  simp only [ea, ez, eh, ey]
  have ha : (1 - z) * (1 - s + 4 * z) ≠ 0 := by positivity
  generalize n s * (1 - s + 4 * z) ^ 2 + K * s * (1 - s) * (1 - s) = X, (1 - s + 4 * z) ^ 2 * (1 - s + 4 * z) - K * s * (1 - s) = Y
  generalize (1 - z) * (1 - s + 4 * z) = a at *
  have x1 : (x₁ * u ^ 2 - η) / u ^ 2 = 8 * (X1 * u ^ 2 - H) * (j * z * a) ^ 2 := by
    rw [div_eq_iff (by positivity), C.hX1, C.hH, ← hj]; ring
  rw [x1]
  rw [← hj] at k
  constructor
  · ring
  · rw [eq_sub_iff_add_eq, eq_div_iff (by positivity)]
    linear_combination X * r * a * km * ((j * (z * u * a) * km + 1) * k + σ * z * (u * j * a * km) ^ 2 * e +
      (z * u * j * a * km) ^ 2 * C.hσ)
  · rw [eq_div_iff (by positivity)]
    have := C.hMM
    rw [← hj] at this
    exact mul_left_cancel₀ hz (by linear_combination G * v * this + hG - hs)
  · rw [eq_div_iff (by positivity)]
    linear_combination Y * (((j * (z * u * a) * km) ^ 2 + j * (z * u * a) * km + 1) * k +
      z * (u * j * a * km) ^ 3 * ((r ^ 2 * q + σ * z) * e + z ^ 2 * C.hσ))

variable (R : Anisotropic F)
include R

/-- The branch not taken, when s is not a square. -/
theorem Dp_other (hs : s = -z ^ 2) (hz : z ≠ 0) (h1 : 1 - s ≠ 0) (h2 : (s + 1) * n s ≠ 0) : Dp W2 s x ≠ 0 := fun e => by
  obtain ⟨e0, e1⟩ := R (hp0 W2 s x) (z * hp1 s x)
    (by linear_combination (mul_eq_zero.1 e).resolve_left h1 + hp1 s x ^ 2 * hs)
  have hx : x = 0 := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hz (pow_ne_zero 2 C.two)) (left_ne_zero_of_mul h2))
    (by unfold hp1 at e1; linear_combination -e1)
  exact mul_ne_zero C.ne.2.2.2.2.2.2 (right_ne_zero_of_mul h2) (by simpa [hp0, hx] using e0)

/-- The branch not taken, when s is a square. -/
theorem Dm_other (hs : s = z ^ 2) (hz : z ≠ 0) (hu : u ≠ 0) (h1 : 1 - s ≠ 0) (h2 : (s + 1) * n s ≠ 0) (hq : q K s ≠ 0) :
    Dm K σ s (u ^ 2) N u ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero hu h2) fun e => ?_
  obtain ⟨e0, e1⟩ := R (hm0 K σ s (u ^ 2) N) (z * (1 - s) * hm1 σ s (u ^ 2) N)
    (by linear_combination e - (1 - s) ^ 2 * hm1 σ s (u ^ 2) N ^ 2 * hs)
  replace e1 := (mul_eq_zero.1 e1).resolve_left (mul_ne_zero hz h1)
  refine mul_ne_zero (mul_ne_zero C.ne.2.1 (pow_ne_zero 2 hu)) hq ?_
  unfold hm0 hm1 q n at *
  linear_combination (1 - s) ^ 2 * e0 + 2 * (3 * (s ^ 3 + s) + 10 * s ^ 2) * e1

/-- With −z in the place of z, equal abscissas would make −1 a square. -/
theorem conj_p (hs : s = z ^ 2) (hz : z ≠ 0) (hr : z = σ * (r ^ 2 * q K s))
    (hy : y ^ 2 = (η * x) ^ 3 - 3 * (η * x) + b) : hp0 W2 s x - z * hp1 s x ≠ 0 := fun e => by
  have hx : η * x * (-z * (1 - z) ^ 2) = B * n s := by
    subst hs; unfold hp0 hp1 at e; rw [C.hcp, ← C.hW2]; linear_combination -cp ^ 2 * e
  have key : y ^ 2 * (-z * (1 - z) ^ 2) ^ 3 = B ^ 3 * q K s := by
    rw [hy, C.hb]; subst hs; unfold q
    have hn : n (z ^ 2) = (1 - z ^ 2) ^ 2 + 16 * z ^ 2 := rfl
    linear_combination ((η * x * (-z * (1 - z) ^ 2)) ^ 2 + η * x * (-z * (1 - z) ^ 2) * (B * n (z ^ 2)) + (B * n (z ^ 2)) ^ 2
      - 3 * (z * (1 - z) ^ 2) ^ 2) * hx - B * z ^ 2 * (1 - z ^ 2) ^ 4 * C.hK -
        3 * B * (z * (1 - z) ^ 2) ^ 2 * hn
  refine C.ne.1 (R (y * z * (1 - z) ^ 3 * r * κ) B (mul_left_cancel₀ hz ?_)).2
  linear_combination -(r * κ) ^ 2 * key + B ^ 2 * hr - B ^ 2 * r ^ 2 * q K s * C.hκ

theorem conj_m (hs : s = -z ^ 2) (hz : z ≠ 0) (hr : z = σ * (r ^ 2 * q K s)) (hu : u ≠ 0) (h2 : (s + 1) * n s ≠ 0)
    (hy : y ^ 2 = x ^ 3 - 3 * x + b) (hy0 : y ≠ 0) (hx : x * u ^ 2 = x₁ * u ^ 2 - η) (hN : N = X1 * u ^ 2 - H) :
    hm0 K σ s (u ^ 2) N - (z - s * z) * hm1 σ s (u ^ 2) N ≠ 0 := fun e => by
  obtain ⟨hB, hσ, hκ, hr₂, -, hc, -⟩ := C.ne
  obtain ⟨a, ha⟩ : ∃ a, a = (1 + z) * (1 - s - 4 * z) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = n s * (1 - s - 4 * z) ^ 2 + K * s * (1 - s) * (1 - s) := ⟨_, rfl⟩
  have a0 : a ≠ 0 := fun e => h2 (by
    rw [show (s + 1) * n s = a * ((1 - z) * (1 - s + 4 * z)) by rw [ha, hs, n]; ring, e, zero_mul])
  have r0 : r ≠ 0 := fun e => hz (by rw [hr, e]; ring)
  have cB : 2 * cm ^ 2 * σ = B := by
    linear_combination B * (cm * (r₂ * κ) + 1) * C.hcm - B * (cm * κ) ^ 2 * C.hr - 2 * cm ^ 2 * C.hκ
  have e' : σ * u ^ 2 * X + 8 * N * z * a ^ 2 = 0 := by rw [← e, hX, ha]; unfold hm0 hm1 n; rw [hs]; ring
  have hx' : x * (-2 * z * a ^ 2) = B * X := mul_left_cancel₀ (pow_ne_zero 2 hu) (by
    rw [C.hX1, C.hH] at hx; rw [hN] at e'
    linear_combination -2 * z * a ^ 2 * hx - 2 * cm ^ 2 * e' + u ^ 2 * X * cB)
  have key : y ^ 2 * (-2 * z * a ^ 2) ^ 3 = B ^ 3 * ((1 - s - 4 * z) ^ 3 - K * s * (1 - s)) ^ 2 * q K s := by
    have id : (B * X) ^ 3 - 3 * (B * X) * (2 * z * a ^ 2) ^ 2 + 12 * B * (-2 * z * a ^ 2) ^ 3 =
        B ^ 3 * ((1 - s - 4 * z) ^ 3 - K * s * (1 - s)) ^ 2 * q K s := by
      obtain rfl : K = -3 / B ^ 2 := eq_div_of_mul_eq (pow_ne_zero 2 hB) C.hK
      rw [hX, ha, hs, q, n]; field_simp; ring
    rw [hy, C.hb]
    linear_combination ((x * (-2 * z * a ^ 2)) ^ 2 + x * (-2 * z * a ^ 2) * (B * X) + (B * X) ^ 2
      - 3 * (2 * z * a ^ 2) ^ 2) * hx' + id
  have h2 := C.two
  refine (by positivity : r₂ * 2 * y * z * a ^ 3 * r * κ ≠ 0)
    (R _ (B * ((1 - s - 4 * z) ^ 3 - K * s * (1 - s))) (mul_left_cancel₀ hz ?_)).1
  generalize (1 - s - 4 * z) ^ 3 - K * s * (1 - s) = Y at *
  linear_combination -(r * κ) ^ 2 * key + (B * Y) ^ 2 * hr - (B * Y) ^ 2 * r ^ 2 * q K s * C.hκ +
    z * (2 * y * z * a ^ 3 * r * κ) ^ 2 * C.hr

end HashToGroup.InPower
