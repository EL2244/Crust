import Vrf.Lattice.Spec.Walk
/-! # Pins: every parameter, against SPEC.md section 1, params.json and proofs.md section 9 -/
namespace Vrf.Lattice.Witness

/-- The fields in the order of params.json: category and T, ranks, weight, layers 1 and 2, q, log Δ, the last radix, binding rows, m, β,
log G, log Q, log of μ - 1, body, σ², κ and Z. Then the bytes of a cell, the longest claim, a coin and a stream. -/
def fields (P : Params) : List (List ℕ) := let l (M : Masked) := [M.logq, M.logB, M.ℓ, M.lam, M.step]
  [[P.cat, P.T], [P.n0, P.n1, P.n2, P.n6], [P.weight], l P.L1, l P.L2,
    [P.q, P.logΔ, P.r6, P.bind, P.m, P.β, P.logG, P.logQ, P.logμ, P.body, P.var, P.κ, P.Z], [P.cell, P.longest, P.coin, P.stream]]
/-- The rows fix all fields. -/
def Rows : Prop := Function.Injective fields ∧ [cat1, cat3, cat5, tight].map fields = [
  [[1, 128], [3, 4, 9, 36], [512], [15, 2, 6, 5, 24], [20, 4, 4, 10, 48],
    [281474305622017, 25, 2, 8, 4, 34, 13, 200, 7, 852, 1450, 230, 190], [3, 99, 16, 2097152]],
  [[3, 192], [4, 6, 14, 48], [512], [14, 2, 6, 4, 24], [22, 4, 4, 14, 84],
    [4503591574306817, 27, 4, 10, 8, 25, 15, 256, 8, 1256, 2188, 370, 234], [4, 254, 16, 16777216]],
  [[5, 256], [6, 8, 17, 63], [576], [16, 2, 7, 7, 36], [23, 5, 4, 19, 100],
    [4503591574306817, 27, 4, 13, 8, 33, 15, 328, 8, 1672, 1830, 322, 214], [4, 326, 16, 16777216]],
  [[1, 128], [3, 4, 9, 44], [512], [15, 2, 6, 5, 24], [20, 4, 4, 10, 48],
    [281474305622017, 25, 2, 8, 4, 34, 13, 224, 7, 852, 1450, 230, 190], [3, 111, 20, 2097152]]]
/-- What the algorithms derive: J; q_1, B, Λ_1, q_2, B, Λ_2, Δ, p, G, Q and S; μ; the unit 4 of the longest claim, and cells that hold q/Δ. -/
def Derived : Prop := J = 5 * 7 * 9 * 11 * 13 ∧
  [cat1, cat3, cat5, tight].map (fun P => [P.L1.q, P.L1.B, P.L1.Λ, P.L2.q, P.L2.B, P.L2.Λ, P.Δ, P.p, P.G, P.Q, P.S]) = [
    [32768, 4, 26, 1048576, 16, 101, 33554432, 8388588, 8192, 256 ^ 25, 3807700],
    [16384, 4, 17, 4194304, 16, 197, 134217728, 33554372, 32768, 256 ^ 32, 7327612],
    [65536, 4, 50, 8388608, 32, 362, 134217728, 33554372, 32768, 256 ^ 41, 33123000],
    [32768, 4, 26, 1048576, 16, 101, 33554432, 8388588, 8192, 256 ^ 28, 3807700]] ∧
  [cat1, cat3, cat5, tight].map Params.μ = [129 / 128, 257 / 256, 257 / 256, 129 / 128] ∧
  ∀ P ∈ [cat1, cat3, cat5, tight], P.unit P.longest = 4 ∧ P.q = P.p * P.Δ + 1 ∧ 256 ^ (P.cell - 1) ≤ P.p ∧ P.p < 256 ^ P.cell
def TableClaim : Prop := Rows ∧ Derived

theorem tableClaim : TableClaim := by
  refine ⟨⟨?_, by decide +kernel⟩, rfl, by decide +kernel, ?_, by decide +kernel⟩
  · rintro ⟨_, _, _, _, _, _, _, ⟨⟩, ⟨⟩⟩ ⟨_, _, _, _, _, _, _, ⟨⟩, ⟨⟩⟩ h
    simp only [fields, List.cons.injEq, and_true] at h
    simp only [h]
  · simp only [List.map, Params.μ, tight, cat1, cat3, cat5]; norm_num
end Vrf.Lattice.Witness
