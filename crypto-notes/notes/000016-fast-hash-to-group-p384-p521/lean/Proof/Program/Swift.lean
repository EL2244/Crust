import Proof.Program.TwoSymbols
import Theorems.Rfc9380.Isogeny
/-! # SwiftEC on a 5-isogenous curve -/
namespace HashToGroup.Program
open Standards HashToGroup Code Baseline
open Rfc9380 (CMOV is_square_iff Poly.Hom)
open scoped Rfc9380.Poly

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} {L : ℕ} {w : Which} {S : Sem E L w} {c : Swift p}

/-! ## The constants -/

def swift (κ : Cst → GF p) : Swift p :=
  ⟨κ .SW_A, κ .SW_B, κ .SW_X0, κ .SW_X1, κ .SW_X2, κ .SW_Y0, κ .SW_Y1, κ .SW_K0, κ .SW_K1, κ .SW_M0, κ .SW_M1, κ .SW_N0, κ .SW_N1⟩

/-- The identities of `Swift.Valid` on lists of coefficients, and the roots of K. -/
def check (E : Weierstrass (GF p)) (c : Swift p) : Bool :=
  let (G, X, Y, K, M, N) : List (GF p) × List (GF p) × List (GF p) × List (GF p) × List (GF p) × List (GF p) :=
    ([c.b, c.a, 0, 1], [c.X0, c.X1, c.X2], [c.Y0, c.Y1], [c.K0, c.K1, 1], [c.M0, c.M1], [c.N0, c.N1])
  let I := [0, 1] * (K * K) + M * K + N
  let D := K * K * K + ([c.M1] * K + [c.N1]) * K + [-c.K1, -2] * (M * K + [2] * N)
  let s := (SQRT (c.K1 ^ 2 - 4 * c.K0)).2
  (X * X + [4 * c.a, 0, 3] * (Y * Y) + G).all (· = 0) &&
    (G * (D * D) + [-1] * (I * I * I) + [1875] * (I * (K * K * (K * K))) + [-15625 * E.b] * (K * K * K * (K * K * K))).all (· = 0) &&
    s ^ 2 = c.K1 ^ 2 - 4 * c.K0 && !IS_SQUARE (c.g ((s - c.K1) / 2)) && !IS_SQUARE (c.g ((-s - c.K1) / 2))

theorem polynomial_zero {k : List (GF p)} (h : k.all (· = 0)) (x : GF p) : Rfc9380.polynomial (k.map id) x = 0 := by
  induction k with
  | nil => rfl
  | cons a k ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    show a + x * Rfc9380.polynomial (k.map id) x = 0
    rw [h.1, ih h.2]; simp

theorem valid_of_check [Fact (3 < p)] (h : check E c) : c.Valid E := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, s⟩, r₁⟩, r₂⟩ := h
  have ev (x : GF p) := Poly.Hom.eval (f := id) ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩ x
  refine ⟨fun x => ?_, fun x => ?_, fun x e => ?_⟩
  · have := polynomial_zero h₁ x
    simp only [(ev x).add, (ev x).mul] at this
    simp only [Swift.X, Swift.Y, Swift.g, Rfc9380.polynomial, List.map, List.foldr, id, numeral] at this ⊢
    linear_combination this
  · have := polynomial_zero h₂ x
    simp only [(ev x).add, (ev x).mul] at this
    simp only [Swift.image, Swift.derivative, Swift.K, Swift.M, Swift.N, Swift.g, Rfc9380.polynomial, List.map, List.foldr, id,
      numeral] at this ⊢
    linear_combination this
  · generalize (SQRT (c.K1 ^ 2 - 4 * c.K0)).2 = t at *
    have two := Rfc9380.two_ne_zero (F := GF p)
    simp only [Swift.K, Rfc9380.polynomial, List.foldr, numeral] at *
    obtain k | k := sq_eq_sq_iff_eq_or_eq_neg.1 (show (2 * x + c.K1) ^ 2 = t ^ 2 by linear_combination 4 * e - s)
    · rw [show x = (t - c.K1) / 2 by field_simp; linear_combination k, r₁]; simp
    · rw [show x = (-t - c.K1) / 2 by field_simp; linear_combination k, r₂]; simp

theorem swift521 : (swift κ521).Valid E521 ∧ κ521 .SW_A4 = 4 * κ521 .SW_A :=
  ⟨have : Fact (3 < Sp800186.P521.p) := ⟨by decide +kernel⟩; valid_of_check (by decide +kernel), by decide +kernel⟩

/-! ## The map -/

/-- D⁴ g(n / D) on the isogenous curve. -/
def swiftRadicand (c : Swift p) : GF p × GF p → GF p := fun (n, D) => (n ^ 3 + c.a * n * D ^ 2 + c.b * D ^ 3) * D

theorem radicand_eq {n D : GF p} (h : D ≠ 0) : swiftRadicand c (n, D) = c.g (n / D) * (D ^ 2) ^ 2 := by
  simp only [swiftRadicand, Swift.g]; field_simp

variable [A : Admissible E] (V : c.Valid E)

include A in
theorem five_ne : (5 : GF p) ≠ 0 := fun e => by
  have := three_lt (E := E); have := Rfc9380.charP (F := GF p); have := A.p_mod
  have := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff (GF p) p 5).1 e)
  omega

include V

/-- The isogeny takes points to points. -/
theorem image_onCurve {x y : GF p} (h : y ^ 2 = c.g x) : 125 * c.K x ^ 3 ≠ 0 ∧
    (y * c.derivative x / (125 * c.K x ^ 3)) ^ 2 = g E (5 * c.image x * c.K x / (125 * c.K x ^ 3)) := by
  have := three_lt (E := E)
  have k : c.K x ≠ 0 := fun e => V.poles x e (is_square_iff.2 (h ▸ .sq y))
  have five := five_ne (E := E)
  have := V.isogeny x
  simp only [g, numeral] at *
  rw [show (125 : GF p) = 5 ^ 3 by norm_num]
  refine ⟨by positivity, ?_⟩
  field_simp
  linear_combination this + c.derivative x ^ 2 * h

theorem g_ne (x : GF p) : c.g x ≠ 0 := fun e =>
  Claim.no_root E _ (by rw [← (image_onCurve V (x := x) (y := 0) (by simp [e])).2]; simp)

omit A V in
/-- One of the three candidates is an abscissa. -/
theorem swift_candidates [Fact (3 < p)] {u X Y Z : GF p} (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (h : X ^ 2 + (3 * u ^ 2 + 4 * c.a) * Y ^ 2 = -c.g u * Z ^ 2)
    (h₃ : ¬IsSquare (swiftRadicand c (u * Z ^ 2 + 4 * Y ^ 2, Z ^ 2))) (h₂ : ¬IsSquare (swiftRadicand c (-X - u * Y, 2 * Y))) :
    IsSquare (swiftRadicand c (X - u * Y, 2 * Y)) := by
  have two := Rfc9380.two_ne_zero (F := GF p)
  rw [radicand_eq (by positivity), isSquare_scaled (by positivity)] at h₃ h₂ ⊢
  convert third_square (a := c.a) (b := c.b) (u := u) (y := 2 * Y / Z) (by positivity) ?_
    (by convert h₃ using 2; show c.g _ = c.g _; congr 1; field_simp; ring) h₂ using 1
  · show c.g _ = c.g _; congr 1; field_simp; ring
  · show _ = -c.g u; field_simp; linear_combination h

/-- The isogeny in homogeneous form. -/
theorem isogeny_lands {n D r k m N dk X Y Z : GF p} (hD : D ≠ 0) (hr : r ^ 2 = swiftRadicand c (n, D))
    (hk : k = (n + c.K1 * D) * n + c.K0 * D ^ 2) (hm : m = c.M1 * n + c.M0 * D) (hN : N = (c.N1 * n + c.N0 * D) * D ^ 4)
    (hdk : dk = 2 * n + c.K1 * D) (hX : X = 5 * (n * k ^ 2 + m * D ^ 2 * k + N) * D * k)
    (hY : Y = r * (k ^ 3 + D ^ 2 * k * (c.M1 * k + c.N1 * D ^ 2) - dk * (m * D ^ 2 * k + 2 * N))) (hZ : Z = 125 * D ^ 2 * k ^ 3) :
    Lands E (X, Y, Z) (affine (5 * c.image (n / D) * c.K (n / D), r / D ^ 2 * c.derivative (n / D), 125 * c.K (n / D) ^ 3)) := by
  obtain ⟨a, b⟩ := image_onCurve V (x := n / D) (y := r / D ^ 2) (by rw [div_pow, hr, radicand_eq hD]; field_simp)
  obtain ⟨s, t⟩ := lands_affine a b
  refine ⟨?_, t⟩
  obtain ⟨x, rfl⟩ : ∃ x, n = x * D := ⟨n / D, by field_simp⟩
  rw [mul_div_cancel_right₀ _ hD] at *
  obtain rfl : k = c.K x * D ^ 2 := by simp only [hk, Swift.K, Rfc9380.polynomial, List.foldr]; ring
  obtain rfl : m = c.M x * D := by simp only [hm, Swift.M, Rfc9380.polynomial, List.foldr]; ring
  obtain rfl : N = c.N x * D ^ 5 := by simp only [hN, Swift.N, Rfc9380.polynomial, List.foldr]; ring
  rw [affine, if_neg a] at s ⊢
  obtain ⟨s₁, s₂, -⟩ := s
  obtain rfl : Z = 125 * c.K x ^ 3 * D ^ 8 := by rw [hZ]; ring
  refine ⟨?_, ?_, by positivity⟩
  · rw [← mul_assoc, ← s₁, hX, Swift.image]; ring
  · rw [← mul_assoc, ← s₂, hY, hdk, Swift.derivative, numeral]; field_simp; ring

omit V A
variable (U : Unfolds S.D S.κ Gen.own521)
include U

theorem swift_rhs {n d r} (h : S.D .swift_rhs [n, d] [r]) : r.f = swiftRadicand (swift S.κ) (n.f, d.f) := by
  prog U h [S.prims]
  simp only [*, swiftRadicand, swift]; ring

theorem linear {a n b d r} (h : S.D .linear [a, n, b, d] [r]) : r.f = a.f * n.f + b.f * d.f := by
  prog U h [S.prims]
  simp only [*]

include A in
theorem swiftec (V : (swift S.κ).Valid E ∧ S.κ .SW_A4 = 4 * S.κ .SW_A) {a b x y z} (h : S.D .swiftec [a, b] [x, y, z]) :
    Lands E (x.f, y.f, z.f) (Baseline.swiftec (swift S.κ) (half a.b) (half b.b) (a.b.headD 0).msb) := by
  prog U h [S.prims, triple, swift_rhs U, linear U, pow_p1d4, cneg]
  have := three_lt (E := E)
  obtain ⟨V, a4⟩ := V
  have H : (ρ 6).f = 3 * (ρ 2).f ^ 2 + 4 * (swift S.κ).a := by rw [h6, h5, h4, a4]; rfl
  have X₀ : (ρ 8).f = (swift S.κ).X (ρ 2).f := by
    simp only [h8, h7, h4, Swift.X, swift, Rfc9380.polynomial, List.foldr]; ring
  have Y₀ : (ρ 10).f = (swift S.κ).Y (ρ 2).f := by simp only [h10, h9, Swift.Y, swift, Rfc9380.polynomial, List.foldr]; ring
  have X : (ρ 18).f = (ρ 8).f * ((ρ 6).f - (ρ 3).f ^ 2) - 2 * (ρ 3).f * (ρ 6).f * (ρ 10).f := by
    rw [h18, h17, h16, h15, h14, h12, h11]; ring
  have Y : (ρ 21).f = -(ρ 10).f * ((ρ 6).f - (ρ 3).f ^ 2) - 2 * (ρ 3).f * (ρ 8).f := by
    rw [h21, h20, h19, h14, h12, h11]; ring
  have Z : (ρ 13).f = (ρ 6).f + (ρ 3).f ^ 2 := by rw [h13, h11]
  simp only [Baseline.swiftec, numeral, ← h2, ← h3, ← h46, ← H, ← X₀, ← Y₀, ← X, ← Y, ← Z, h76, h77, h78, h24, h22, h23,
    S.zero, S.one, mul_eq_zero]
  split_ifs with z
  · have : (decide ((ρ 21).f = 0) || decide ((ρ 13).f = 0)) = true := by simpa using z
    simp [this, CMOV, Lands, Stands, Weierstrass.OnCurve]
  obtain ⟨y₀, z₀⟩ := not_or.1 z
  simp only [y₀, z₀, decide_false, Bool.or_self, CMOV, ite_true] at h22 h23 ⊢
  simp only [h22, h23, CMOV, ite_true] at h25 h26
  have c₃ : ((ρ 32).f, (ρ 28).f) = ((ρ 2).f * (ρ 13).f ^ 2 + 4 * (ρ 21).f ^ 2, (ρ 13).f ^ 2) := by
    rw [h32, h31, h30, h29, h28, h26, h25]; congr 1; ring
  have c₂ : ((ρ 36).f, (ρ 29).f) = (-(ρ 18).f - (ρ 2).f * (ρ 21).f, 2 * (ρ 21).f) := by
    rw [h36, h35, h34, h29, h27, h25]; congr 1 <;> ring
  have c₁ : ((ρ 33).f, (ρ 29).f) = ((ρ 18).f - (ρ 2).f * (ρ 21).f, 2 * (ρ 21).f) := by
    rw [h33, h29, h27, h25]; congr 1; ring
  have d₃ : (ρ 28).f ≠ 0 := by rw [h28, h26]; positivity
  have d₂ : (ρ 29).f ≠ 0 := by rw [h29, h25, ← two_mul]; exact mul_ne_zero Rfc9380.two_ne_zero y₀
  have ne {n D : GF p} (h : D ≠ 0) : swiftRadicand (swift S.κ) (n, D) ≠ 0 :=
    radicand_eq (c := swift S.κ) h ▸ mul_ne_zero (g_ne V _) (by positivity)
  have s₃ := (h39.1 (h37 ▸ ne d₃)).trans (congrArg _ h37)
  have s₂ := (h39.2 (h38 ▸ ne d₂)).trans (congrArg _ h38)
  have conic : (ρ 18).f ^ 2 + (ρ 6).f * (ρ 21).f ^ 2 = -(swift S.κ).g (ρ 2).f * (ρ 13).f ^ 2 := by
    rw [← V.conic, numeral, numeral, ← H, ← X₀, ← Y₀, X, Y, Z]; ring
  have sq := firstSquare_sq (swift_candidates y₀ z₀ (H ▸ conic))
  have C : firstSquare (swiftRadicand (swift S.κ)) ((ρ 32).f, (ρ 28).f) ((ρ 36).f, (ρ 29).f) ((ρ 33).f, (ρ 29).f) =
      ((ρ 42).f, (ρ 43).f) := by
    rw [firstSquare, ← s₃, ← s₂, h43, h42, h41]
    cases (ρ 39).m <;> cases (ρ 40).m <;> rfl
  have d : (ρ 43).f ≠ 0 := by rw [h43]; cases (ρ 39).m <;> assumption
  rw [c₁, c₂, c₃] at C
  rw [C] at sq
  erw [C]
  rw [show CNEG _ _ = (ρ 47).f by rw [h47, h45, h44]; rfl]
  refine isogeny_lands V d (by rw [h47, CNEG_sq, h45, h44, root_sq (E := E) sq]) (k := (ρ 52).f) (m := (ρ 55).f) (N := (ρ 57).f)
    (dk := (ρ 54).f) (by rw [h52, h51, h50, h48]; rfl) h55 (by rw [h57, h56, h49, h48, ← pow_mul]; rfl)
    (by rw [h54, h53, h51, h50]; simp only [swift]; ring) ?_ ?_ ?_
  · rw [h66, h65, h64, h63, h62, h61, h60, h59, h58, h48, small]; push_cast; ring
  · rw [h73, h72, h71, h70, h69, h68, h67, h60, h59, h58, h48]; simp only [swift]; ring
  · rw [h75, h74, h59, h58, h48, small]; push_cast; ring

end HashToGroup.Program
