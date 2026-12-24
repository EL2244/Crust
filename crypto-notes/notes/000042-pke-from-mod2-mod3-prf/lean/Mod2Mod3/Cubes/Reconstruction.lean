import Mod2Mod3.Cubes.Interpolation
import Mod2Mod3.Cubes.Probes

/-! # The answers give away the function

This is the chosen-input attack, with one list of questions that works for every key. The answers give a list of candidates
that contains every row, and random examples then give the coefficients. -/

namespace Mod2Mod3
open Complexity Cryptography Finset

variable {n : ℕ}

/-- A sum of characters is a combination of any list that contains them all. -/
theorem exists_combination {J : Type} [Fintype J] (κ : J → Str n) (α : Str n → F3) {S : Finset (Str n)}
    (listed : ∀ κ' ∈ S, ∃ j, κ j = κ') : ∃ β, ∀ x, ∑ κ' ∈ S, α κ' * character κ' x = characters κ x ⬝ᵥ β := by
  classical
  choose place same using fun κ' : S => listed κ' κ'.2
  refine ⟨∑ κ' : S, Pi.single (place κ') (α κ'), fun x => ?_⟩
  simp only [dotProduct_sum, dotProduct_single, characters, same, ← sum_coe_sort S, mul_comm]

/-- The candidates of N probes, and the zero row, which survives no direction. -/
def candidates {N e : ℕ} (answers : Fin N × Fin n × Str e → F2) : Option (Fin N × Str e) → Str n
  | none => 0
  | some (i, τ) => candidate (fun q => answers (i, q)) τ

theorem hasCirc_candidates {N e : ℕ} : HasCirc (candidates (n := n) (N := N) (e := e)) ((N * 2 ^ e + 1) * (n * 2 ^ e)) := by
  refine (HasCirc.pi_const (s := n * 2 ^ e) fun j => ?_).mono (by simp)
  match j with
  | none => exact (IsProj.const 0).hasCirc
  | some (i, τ) => exact (hasCirc_candidate τ).comp_proj (f := fun (answers : _ → F2) q => answers (i, q)) (by fun_prop)

/-- If the probes catch every row, then every sparse function is a combination of the candidates that its answers give. -/
theorem Sparse.combination_of_candidates {r a e N : ℕ} {f : Str n → F3} (sparse : Sparse r f) {probe : Fin N → Probe n a e}
    (catches : ∀ S κ, #S ≤ r → κ ≠ 0 → ∃ i, Catches (probe i) S κ) :
    ∃ β, ∀ x, f x = characters (candidates fun q => answer f (question (probe q.1) q.2)) x ⬝ᵥ β := by
  obtain ⟨S, α, few, nonzero, eq⟩ := sparse.exists_support
  refine (exists_combination _ α (S := S) fun κ mem => ?_).imp fun β h x => (eq x).trans (h x)
  by_cases zero : κ = 0
  · exact ⟨none, zero.symm⟩
  · obtain ⟨i, caught⟩ := catches S κ few zero
    exact ⟨some (i, _), caught.is_candidate mem nonzero eq⟩

/-- **Reconstruction** (Lemma 8.2). Consider sums of r ≤ 2^a d characters, and cubes with a + 1 directions. There is a list z of
questions such that a circuit R, given the answers and random examples, evaluates the function everywhere, except with
probability 1/T. All sizes are polynomial in T, which need only exceed n, 2^a and 2^d. -/
theorem reconstruction : ∃ c, ∀ n r a d T : ℕ, r ≤ 2 ^ a * d → 2 ≤ T → n ≤ T → 2 ^ a ≤ T → 2 ^ d ≤ T →
    ∃ (N M : ℕ) (z : Fin N → Fin (a + 1) → Str n) (R : (Str N × (Fin M → Str n × F3)) × Str n → F3),
      N ≤ T ^ c ∧ M ≤ T ^ c ∧ HasCirc R (T ^ c) ∧ ∀ f : Str n → F3, Sparse r f →
        ((unif (Fin M → Str n)).pr fun x => ∃ x', R ((fun i => answer f (z i), examplesAt f x), x') ≠ f x') ≤ 1 / T := by
  refine ⟨42 * 24, fun n r a d T rows two short corners guesses => ?_⟩
  have d_le : d ≤ T := Nat.lt_two_pow_self.le.trans guesses
  have combinations : 2 ^ (2 * d + 2) ≤ T ^ 4 := by
    rw [pow_add, pow_mul']
    monomial_bound two
  -- The questions are those of the probes, in some order.
  obtain ⟨probe, catches⟩ := exists_probes n a d (N := T ^ 15) (by monomial_bound two)
  let number := Fintype.equivFin (Fin (T ^ 15) × Fin n × Str (2 * d + 2))
  -- The circuit interpolates over the candidates, of which there are at most T^20.
  have few : Fintype.card (Option (Fin (T ^ 15) × Str (2 * d + 2))) ≤ T ^ 20 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    monomial_bound two
  have larger : T ≤ T ^ 42 := Nat.le_self_pow (by decide) T
  have equations : 3 * T ^ 20 * T ^ 20 ≤ T ^ 42 := by monomial_bound two
  have interpolation := hasCirc_interpolate (two.trans larger) (short.trans larger) equations (few.trans (by monomial_bound two))
  have listing := (hasCirc_candidates (n := n) (N := T ^ 15) (e := 2 * d + 2)).mono (t := T ^ 42) (by monomial_bound two)
  have room : T ^ 42 ≤ (T ^ 42) ^ 24 := Nat.le_self_pow (by decide) _
  rw [pow_mul]
  refine ⟨_, 3 * T ^ 20 * T ^ 20, fun i => question (probe (number.symm i).1) (number.symm i).2,
    fun w => interpolate (candidates fun q => w.1.1 (number q)) w.1.2 w.2, room.trans' ?_, equations.trans room, ?_,
    fun f sparse => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    monomial_bound two
  · refine (HasCirc.comp₂ (φ := fun κ (rest : _ × _) => interpolate κ rest.1 rest.2) (g := fun w : (_ × _) × _ => (w.1.2, w.2))
      (t := 0) interpolation (listing.comp_proj (by fun_prop)) (IsProj.hasCirc (by fun_prop))).mono ?_
    generalize T ^ 42 = B at larger ⊢
    monomial_bound two.trans larger
  · obtain ⟨β, eq⟩ := (sparse.mono rows).combination_of_candidates catches
    simp only [Equiv.symm_apply_apply]
    calc _ ≤ (unif _).pr (Ambiguous _) :=
          Law.pr_mono _ fun x ⟨x', wrong⟩ => by_contra fun clear => wrong (interpolate_eq eq clear x')
      _ ≤ 1 / (T ^ 20 : ℕ) := pr_ambiguous_le (by positivity) few _
      _ ≤ 1 / T := by gcongr; monomial_bound two

end Mod2Mod3
