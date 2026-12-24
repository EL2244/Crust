import ShamirLeakage.Leakage.Cosets

/-!
# `shamir` is Shamir's scheme

No main theorem depends on this file. It answers the questions that a reader of the definitions might ask.
-/

namespace ShamirLeakage.Sanity

open Finset Polynomial

variable {F : Type} {n t : ℕ}

/-- There are evaluation points modulo every prime larger than the number of parties, and modulo no other. -/
theorem exists_validPoints_iff (p : ℕ) [Fact p.Prime] : (∃ z : Fin n → ZMod p, ValidPoints z) ↔ n < p := by
  refine ⟨fun ⟨z, hz⟩ => Resilience.lt_of_validPoints hz, fun h => ?_⟩
  have val (i : Fin n) : ((i + 1 : ℕ) : ZMod p).val = i + 1 := ZMod.val_cast_of_lt (by omega)
  refine ⟨fun i => (i + 1 : ℕ), fun i j same => ?_, fun i zero => ?_⟩
  · exact Fin.ext (Nat.succ_injective ((val i).symm.trans ((congrArg _ same).trans (val j))))
  · exact Nat.succ_ne_zero i ((val i).symm.trans ((congrArg _ zero).trans ZMod.val_zero))

/-- The small primes of `LowThresholdsFail` exist, by Bertrand's postulate. -/
theorem exists_small_prime (hn : n ≠ 0) :
    ∃ (p : ℕ) (_ : Fact p.Prime), p ≤ 2 * n ∧ ∃ z : Fin n → ZMod p, ValidPoints z :=
  let ⟨p, prime, lt, le⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
  ⟨p, ⟨prime⟩, le, (@exists_validPoints_iff n p ⟨prime⟩).2 lt⟩

/-- The shares are the values of a uniform polynomial of degree less than `t`, given that its value at `0` is `s`. -/
theorem shamir_eq_conditioned [Field F] [Finite F] (ht : 1 ≤ t) (z : Fin n → F) (s : F) :
    shamir t z s = ((randomPoly F t).cond fun P => P.eval 0 = s).map fun P i => P.eval (z i) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have possible : 0 < (unif F).pr (· = s) := pr_unif_pos ⟨s, rfl⟩
  have split : randomPoly F (k + 1) =
      ((unif F).prod (unif (Fin k → F))).map fun c => C c.1 + ∑ j, monomial (j.val + 1) (c.2 j) := by
    rw [randomPoly, law_finCons, unif_prod_unif, unif_map, law_prod]
    simp [Fin.sum_univ_succ]
  have constant : (unif F).cond (· = s) = Law.pure s := by
    rw [← Law.map_const ((unif F).cond (· = s)) s]
    exact (Law.map_id _).symm.trans (Law.map_congr_support _ fun a ha => ((Law.mem_support_cond possible).1 ha).2)
  have independent := Law.prod_cond (ν := unif (Fin k → F)) (G := fun _ => True) possible (by simp)
  simp only [and_true, constant, Law.cond_true] at independent
  rw [split, Law.cond_map]
  exact Law.ext' fun φ => by simp [eval_finsetSum, independent, shamir, ex_law, Law.ex_prod]

/-- Any `t - 1` shares are independent and uniform. That any `t` determine the secret is `power_relations`. -/
theorem shares_uniform [Field F] [Fintype F] (ht : 1 ≤ t) {z : Fin n → F} (hz : ValidPoints z) (s : F) :
    (shamir t z s).KWiseUniform (t - 1) := fun _ few => Resilience.shamir_restrict hz (by omega) s

/-- **Equation (3.1).** The relation among the squares of five shares at threshold three. -/
theorem five_parties [Field F] [Finite F] (s : F) : ∀ x ∈ (shamir 3 ![1, 2, 3, 4, 5] s).support,
    5 * x 0 ^ 2 - 10 * x 1 ^ 2 + 10 * x 2 ^ 2 - 5 * x 3 ^ 2 + x 4 ^ 2 = s ^ 2 := fun x hx => by
  obtain ⟨a, rfl⟩ : ∃ a : Fin 2 → F, _ = x := mem_support_law.1 hx
  simp [Fin.sum_univ_succ]
  ring

end ShamirLeakage.Sanity
