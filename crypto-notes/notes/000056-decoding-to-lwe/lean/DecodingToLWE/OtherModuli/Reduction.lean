import DecodingToLWE.OtherModuli.Switching
import DecodingToLWE.Samples.Reductions
import DecodingToLWE.Translation.RegularVectors

/-! # Modulus switching as a reduction

The old modulus is small. So for each entry of a sample the reduction is given a table with one rounding of every residue,
and no Gaussian has to be sampled, however large the new modulus is. -/

namespace DecodingToLWE
open Complexity Cryptography Real
variable {𝒜 : Attackers} {Q q n w K : ℕ} [NeZero Q] [NeZero q] {T t : ℝ}

/-- **Modulus switching.** The ratio of modulus to width falls by the factor √(w + 2). -/
theorem Attackers.CannotLearn.switch_modulus
    (h : 𝒜.CannotLearn (regular (ZMod Q) n w) (plusError (discreteGaussianMod Q (Q * t))) (K ^ 50))
    (bounds : Bounds K q n) (small : Q ≤ K) (pos : 0 < w) (le : w ≤ n) (hT : 1 ≤ T) (wide : T ≤ q * t) (wide' : 2 * T ≤ Q * t)
    (error : (n + (w + 1)) * (2 * exp (-T ^ 2)) ≤ 1 / (K ^ 4 : ℕ)) :
    ∃ secret : Law (Fin n → ZMod q), 𝒜.CannotLearn secret (plusError (discreteGaussianMod q (q * t * √(w + 2)))) K := by
  -- The new secret has its ones where the old one has.
  choose! ones spec using fun x (hx : x ∈ (regular (ZMod Q) n w).support) => exists_set_of_regular pos le hx
  let table : Law (ZMod Q → ZMod q) := Law.pi (switch q t)
  have lookup (s : Sample Q n (ZMod Q)) :
      (((table.iid (Fin n)).prod table).map fun ω => (fun j => ω.1 j (s.1 j), ω.2 s.2)) = switchSample q t s := by
    have entry (x : ZMod Q) : switch q t x = table.map (· x) := (Law.pi_map_apply (switch q t) x).symm
    simp only [switchSample, entry, Law.pi_map]
    rfl
  refine ⟨_, h.reduce bounds (bounds.len_le le_rfl) (.pure ()) ((table.iid (Fin n)).prod table)
    (fun _ ω s => (fun j => ω.1 j (s.1 j), ω.2 s.2)) (fun _ x j => if j ∈ ones x then 1 else 0)
    (fun _ ω => ?efficient) (.of_eq rfl (by positivity)) (fun _ x hx => ?real) fun _ => ?unrelated⟩
  case efficient =>
    have ⟨_, _, _, _⟩ := bounds
    exact ((HasCirc.pi_const fun j => bounds.table small (ω.1 j) ((IsProj.apply j).comp IsProj.id.fst)).prodMk
      (bounds.table small ω.2 IsProj.id.snd)).mono (by poly)
  case real =>
    have close := close_switch_real hT wide wide' (ones x)
    rw [← (spec x hx).2, (spec x hx).1] at close
    simp only [lookup]
    exact close.mono error
  case unrelated =>
    simp only [lookup]
    exact (close_switch_unrelated hT wide (by linarith) _ _).mono
      (le_trans (mul_le_mul_of_nonneg_right (by linarith [w.cast_nonneg (α := ℝ)]) (by positivity)) error)

end DecodingToLWE
