import Proof.Program.Rfc9380
/-! # The sum of two maps with the inversion inside the power -/
namespace HashToGroup.Program
open Standards HashToGroup Code Baseline
open Rfc9380 (CMOV IsSqrt)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} {L : ℕ} {w : Which}

theorem common_iff {a b d a' b' d' : GF p} (h : d ≠ 0) (h' : d' ≠ 0) : (∃ x ∈ [a / d, b / d], x ∈ [a' / d', b' / d']) ↔
    (a * d' - a' * d) * (a * d' - b' * d) * ((b * d' - a' * d) * (b * d' - b' * d)) = 0 := by
  simp [div_eq_div_iff h h', sub_eq_zero]

theorem chord {x₀ y₀ x₁ y₁ v : GF p} (h : v * (x₀ - x₁) = 1) : E.add (some (x₀, y₀)) (some (x₁, y₁)) =
    some (((y₀ - y₁) * v) ^ 2 - x₀ - x₁, (y₀ - y₁) * v * (x₀ - (((y₀ - y₁) * v) ^ 2 - x₀ - x₁)) - y₀) := by
  have e : x₀ ≠ x₁ := fun e => by simp [e] at h
  have l : (y₁ - y₀) / (x₁ - x₀) = (y₀ - y₁) * v := by
    rw [div_eq_iff (sub_ne_zero.2 e.symm)]; linear_combination (y₀ - y₁) * h
  simp [Weierstrass.add, e, l]

variable [A : Admissible E] {S : Sem E L w} {Z : GF p} {sqrt : GF p → GF p}

theorem sswu_hash_inverse_in_power (C : Swu E w S.κ Z) (s : IsSqrt sqrt) {a b x y}
    (h : S.D .sswu_hash_inverse_in_power [a, b] [x, y]) :
    (x.f, y.f) = (sswuTwiceAlmost E sqrt Z (wide a) (wide b)).getD (0, 0) := by
  prog S.common h [S.prims, cneg, sswu_begin C, pow2_m3d4, sswu_root, sswu_affine C s]
  have n₀ := h2.ne C; have n₁ := h10.ne C
  have e : (∃ x ∈ sswuCandidates E Z (wide (ρ 0)), x ∈ sswuCandidates E Z (wide (ρ 1))) ↔ (ρ 28).f = 0 := by
    rw [h2.candidates C, h10.candidates C, common_iff n₀ n₁, h28, h27, h26, h25, h24, h23, h22, h21, h20, h19, h18]
    ring_nf
  simp only [sswuTwiceAlmost, e, h67, h66, h65, S.zero]
  by_cases z : (ρ 28).f = 0
  · simp [z, CMOV]
  have π₀ : Power (ρ 9).f (ρ 33).f := ⟨_, sign_sq (E := E) z, by
    have := A.p_mod
    rw [h33, h31.1, h30, h29, mul_pow, ← pow_mul, mul_assoc, ← pow_succ, mul_comm]; congr 2; omega⟩
  obtain ⟨x₀, P₀⟩ := h38 h2 π₀ h34
  obtain ⟨x₁, P₁⟩ := h40 h10 ⟨1, by simp, by simp [h31.2]⟩ h36
  have i : (ρ 45).f * (ρ 28).f = 1 := by
    have := (h2.root C π₀ h34).2.2
    rw [h45, h44, h43, h42, ← this, h33]
    cases (ρ 35).m <;> simp [CNEG, CMOV] <;> ring
  have v : (ρ 53).f * ((ρ 38).f - (ρ 40).f) = 1 := by
    rw [x₀, x₁, h53, h52, h51, h50, h49, h48, h47, h46, ← i, h28, h27, h26, h25, h24, h23, h22, h21, h20, h19, h18]
    cases (ρ 35).m <;> cases (ρ 37).m <;> simp only [CMOV, reduceCtorEq, ite_true, ite_false] <;> field_simp
  rw [sswuTwice, P₀, P₁, chord v, h64, h63, h62, h61, h60, h59, h58, h57, h56, h55, h54]
  simp [z, CMOV]

end HashToGroup.Program
