import BlockCiphers.ShortWitnesses.Summation.CombiningSolvers
import BlockCiphers.ShortWitnesses.Summation.PseudorandomOneTimePads

/-! A solver of the hint problem with small advantage gives one that finds any single hidden bit with small error
(`each`), by a majority over slices of the stretched labels. Running these solvers in parallel finds all hidden bits
at once (`all`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm.Coord.Finds

variable {lam s₀ M t n s Z T b : ℕ} {ε : ℝ} (sec : Sec lam s₀ ε M t) (h : Notions.HintSolved n s Z)
  {I D : Type} [Fintype I] [Bits D] {E : Str} (hE : lam ≤ len E) {g : D → (I → F2) → I → E}
  (hg : HasCirc (fun p : D × _ => g p.1 p.2) T) (hI : Fintype.card I ≤ n)
  (hs : T + Fintype.card I * n * t + len D ≤ s) (hM : 2 ^ b * n ≤ M) (hs₀ : 2 ^ b * (Z + (b + 2) ^ 2) + 1 ≤ s₀)

include sec h hE hg hI hs hM hs₀

/-- A single coordinate is found by 2 ^ b - 1 runs of the solver, on slices of the pads of the entries. -/
theorem each (j : I) : (two I).Finds g (· j) (2 ^ b * (Z + (b + 2) ^ 2) + 2 * Fintype.card I * (2 ^ b * n) * t)
    ((1 - (1 / Z) ^ 2) ^ (2 ^ b - 1) + 2 * Fintype.card I * ε) := by
  have long : len (Fin (2 ^ b - 1) → Fin n → F2) ≤ 2 ^ b * n := by
    simpa using Nat.mul_le_mul_right n (Nat.sub_le _ 1)
  obtain ⟨pad, hpad, ht⟩ := sec.pads_of_le hE (.of (Fin (2 ^ b - 1) → Fin n → F2)) (long.trans hM)
  refine (unpad hpad ht (.majority (by positivity) fun r => ?_) (by simpa using hs₀)).mono (by gcongr) le_rfl
  have slice : LocalCirc (fun (G : I → E) a => pad (G a) r) t :=
    .pi fun a => (IsProj.apply r).comp_local (ht.comp_proj (.apply a))
  refine .of_hintSolved h (slice.hasCirc.comp hg) hI (le_trans (le_of_eq ?_) hs) j
  simp [add_comm]

/-- All coordinates are found by running the solvers for the single coordinates in parallel. -/
theorem all : (two I).Finds g (fun z => z)
    (Fintype.card I * (2 ^ b * (Z + (b + 2) ^ 2) + 2 * Fintype.card I * (2 ^ b * n) * t))
    (Fintype.card I * ((1 - (1 / Z) ^ 2) ^ (2 ^ b - 1) + 2 * Fintype.card I * ε)) :=
  .pi (each sec h hE hg hI hs hM hs₀)

end Pke.Kdm.Coord.Finds
