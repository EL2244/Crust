import DecodingToLWE.Attackers.Basic
import DecodingToLWE.Gaussians.IndependentSums
import DecodingToLWE.Samples.Bounds
import DecodingToLWE.SmallErrors.Statement

/-! # Changing the errors of LWE with a regular secret

An attacker can add noise of her own, and the errors may be replaced by statistically close ones. -/

namespace DecodingToLWE
open Complexity Cryptography Matrix
variable {𝒜 : Attackers} {q n m w l K : ℕ} [NeZero q] {ψ ψ' : Law (ZMod q)}

/-- The noise is random advice, so it may have any law. -/
theorem hard_with_more_noise (h : 𝒜.DecisionHard (regularLWEWith ψ n m w l) (K ^ 50) (1 / (K ^ 50 : ℕ)))
    (noise : Law (ZMod q)) (bounds : Bounds K q n) (hm : m ≤ K) (hl : l ≤ K) :
    𝒜.DecisionHard (regularLWEWith (convolve ψ noise) n m w l) K (1 / (K ^ 50 : ℕ)) := by
  have ⟨_, _, _, _⟩ := bounds
  have efficient (e : Fin m ⊕ Fin l → ZMod q) :
      HasCirc (fun s : Matrix (Fin m ⊕ Fin l) (Fin n) (ZMod q) × (Fin m ⊕ Fin l → ZMod q) => (s.1, s.2 + e)) (K ^ 10) :=
    ((IsProj.id.fst.hasCirc (s := 0)).prodMk
      (bounds.arithmetic.addVec (IsProj.id.snd.hasCirc (s := 0)) ((IsProj.const e).hasCirc (s := 0)))).mono (by poly)
  have noisier := Attackers.Indist.bind (noise.iid (Fin m)) fun e => Attackers.Indist.map (S' := K) h
    (efficient (Sum.elim e 0)) (by simp only [len_prod, len_matrix, len_fun, len_zmod]; poly)
  refine noisier.congr (Law.ext' fun F => ?real) (Law.ext' fun F => ?uniform)
  case real =>
    simp only [regularLWEWith, NoisyEquations.sample, NoisyEquations.planted, convolve, Law.iid, Law.pi_bind, Law.pi_map,
      Law.ex_bind, Law.ex_map]
    refine (Law.ex_comm ..).trans (Law.ex_congr _ fun A => (Law.ex_comm ..).trans (Law.ex_congr _ fun x =>
      (Law.ex_comm ..).trans (Law.ex_congr _ fun e => Law.ex_congr _ fun e' => ?_)))
    exact congrArg (fun y => F (A, y)) (funext fun i => by cases i <;> simp [add_assoc])
  case uniform =>
    simp only [Law.prod, Law.ex_bind, Law.ex_map]
    exact (Law.ex_congr _ fun e => Law.ex_congr _ fun A => ex_unif_comp (law_add_right _) fun y => F (A, y)).trans
      (Law.ex_const _ _)

theorem hard_with_close_errors (h : 𝒜.DecisionHard (regularLWEWith ψ n m w l) K (1 / (K ^ 50 : ℕ)))
    (close : Close (1 / (K ^ 50 : ℕ)) ψ ψ') (two : 2 ≤ K) (hm : m ≤ K) :
    𝒜.DecisionHard (regularLWEWith ψ' n m w l) K (1 / K) := by
  refine Attackers.Indist.mono (Attackers.DecisionHard.close_errors h ((close.iid (Fin m)).map _)) le_rfl ?_
  have total := mul_one_div_nat_le (F := m + 1) (S := K) (T := K ^ 50) (by omega) (by poly)
  rw [Nat.cast_succ] at total
  rw [Fintype.card_fin]
  linarith

end DecodingToLWE
