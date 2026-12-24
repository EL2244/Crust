import RingLPN.Programs.Compile
import RingLPN.Programs.Arithmetic
import RingLPN.Ring.Units
import RingLPN.Statements

/-!
# Sparse secrets (Remark 9.1)

If the first multiplier is a unit, the first sample eliminates the secret from the others, and its error becomes their
secret. Uniform pairs stay uniform. We prove this modulo any element `m` of the ring, so that it serves both over `R`,
where `m = 0`, and modulo `Φ`.
-/

noncomputable section
namespace RingLPN
open Complexity Cryptography

namespace Sparse

section
variable {n ℓ : ℕ} [NeZero n]

/-- The inverse of a unit, by Gaussian elimination. -/
def inverse (a : R n) : R n := solve fun j : ZMod n => (a, j, (1 : R n).coeff j)

theorem mul_inverse_iff {a : R n} : a * inverse a = 1 ↔ IsUnit a := by
  refine ⟨fun eq => isUnit_of_dvd_one ⟨_, eq.symm⟩, fun unit => ?_⟩
  obtain ⟨u, hu⟩ := unit.exists_right_inv
  exact R.ext <| holds_solve (E := fun j : ZMod n => (a, j, (1 : R n).coeff j)) (x := u) fun j =>
    congrArg (fun x : R n => x.coeff j) hu

/-- Eliminate the secret from the sample `p`, by means of a sample whose multiplier has the inverse `u` and whose right-hand
side is `b`. -/
def eliminate (u b : R n) (p : R n × R n) : R n × R n := (p.1 * u, p.2 + p.1 * u * b)

/-- Bring the samples into normal form and run `D`, or answer 0 if the first multiplier cannot be inverted. What is
inverted is its representative `rep a₀`. -/
def normalForm (rep : R n → R n) (D : Distinguisher n ℓ) : Distinguisher n (ℓ + 1) := fun S =>
  if rep (S 0).1 * inverse (rep (S 0).1) = 1 then D fun i => eliminate (inverse (rep (S 0).1)) (S 0).2 (S i.succ)
  else .pure 0

/-- `D` sees its input only modulo `m`. -/
def Modulo (m : R n) (D : Distinguisher n ℓ) : Prop :=
  ∀ ⦃S S' : Samples n ℓ⦄, (∀ i, m ∣ (S i).1 - (S' i).1 ∧ m ∣ (S i).2 - (S' i).2) → D S = D S'

variable {m u : R n} {D : Distinguisher n ℓ}

theorem law_mul_unit (unit : IsUnit u) : law (· * u) = unif (R n) :=
  law_bijective unit.unit.mulRight_bijective

/-- Uniform pairs stay uniform. -/
theorem uniform_eliminate (unit : IsUnit u) (b : R n) :
    (law fun (S : Samples n ℓ) i => eliminate u b (S i)) = unif (Samples n ℓ) := by
  have pair : law (eliminate u b) = unif _ :=
    law_pair_unif (X := (· * u)) (Y := fun a y => y + a * u * b) (law_mul_unit unit) fun _ => law_add_right _
  rw [law_pi_eq_pi fun _ => eliminate u b, pair, unif_fun]

/-- Samples become samples whose secret is the error `e` of the first sample `(a, a s + e)`. -/
theorem samples_eliminate (blind : Modulo m D) (unit : IsUnit u) {a : R n} (inverts : m ∣ 1 + u * a) (ψ : Law (R n))
    (s e : R n) :
    ((samples ℓ ψ s).bind fun S => D fun i => eliminate u (a * s + e) (S i)) = (samples ℓ ψ e).bind D := by
  have multipliers : (law fun (x : Fin ℓ → R n) i => x i * u) = unif _ := by
    rw [law_pi_eq_pi fun _ (x : R n) => x * u, law_mul_unit unit, unif_fun]
  simp only [samples, iid_sample, Law.bind_bind, law_bind]
  refine Law.bind_congr _ fun y => ?_
  conv_rhs => rw [← multipliers, law_bind]
  refine Law.bind_congr _ fun x => blind fun i => ⟨by simp [eliminate, samplesOf], inverts.trans ⟨x i * s, ?_⟩⟩
  simp only [eliminate, samplesOf]
  ring

/-- The advantage is multiplied by the probability that the first multiplier can be inverted. -/
theorem advantage_normalForm (blind : Modulo m D) {rep : R n → R n} (congruent : ∀ a, m ∣ rep a + a) (ψ : Law (R n)) :
    decisionAdvantage (normalForm rep D) ψ = ((unif (R n)).pr fun a => IsUnit (rep a)) * normalAdvantage D ψ := by
  classical
  have guarded (a b : R n) (μ ν : Law (Samples n ℓ))
      (h : ∀ u, rep a * u = 1 → (μ.bind fun S => D fun i => eliminate u b (S i)) = ν.bind D) :
      (μ.ex fun S => (normalForm rep D (Fin.cons (a, b) S)).pr (· = 1)) =
        if IsUnit (rep a) then (ν.bind D).pr (· = 1) else 0 := by
    simp only [normalForm, Fin.cons_zero, Fin.cons_succ, mul_inverse_iff]
    split_ifs with unit
    · exact congrArg (·.pr (· = 1)) (h _ (mul_inverse_iff.2 unit))
    · simp [Law.pr_pure]
  have unit {a u : R n} (eq : a * u = 1) : IsUnit u := isUnit_of_dvd_one ⟨a, by rw [mul_comm, eq]⟩
  have real (s a e : R n) := guarded a (a * s + e) (samples ℓ ψ s) (samples ℓ ψ e) fun u eq =>
    samples_eliminate blind (unit eq) ((congruent a).trans ⟨u, by linear_combination -eq⟩) ψ s e
  have random (a b : R n) := guarded a b (unif _) (unif _) fun u eq => congrArg (·.bind D) (uniform_eliminate (unit eq) b)
  have accepts_real (s : R n) : ((samples (ℓ + 1) ψ s).bind (normalForm rep D)).pr (· = 1) =
      (unif (R n)).ex fun a => if IsUnit (rep a) then ((ψ.bind (samples ℓ ψ)).bind D).pr (· = 1) else 0 := by
    rw [samples, Law.iid, Law.pi_finCons]
    refine (unif (R n)).ex_congr fun a => (ψ.ex_congr (real s a)).trans ?_
    split_ifs <;> simp
  have accepts_random : ((unif (Samples n (ℓ + 1))).bind (normalForm rep D)).pr (· = 1) =
      (unif (R n)).ex fun a => if IsUnit (rep a) then ((unif _).bind D).pr (· = 1) else 0 := by
    rw [unif_fun, Law.iid, Law.pi_finCons, ← unif_pi, unif_prod]
    exact (unif (R n)).ex_congr fun a => ((unif (R n)).ex_congr (random a)).trans (Law.ex_const ..)
  rw [decisionAdvantage, advantage, Law.bind_bind, Law.pr_bind, accepts_random]
  simp only [accepts_real, Law.ex_const, Law.ex_ite, mul_zero, add_zero]
  rw [← mul_sub, abs_mul, abs_of_nonneg (Law.pr_nonneg ..)]
  rfl

end

@[ptime] theorem oSample_normalForm {α : Type} {e : α → Tree} {Q : α → Type} [∀ a, Coded (Q a)] {O : ∀ a, Q a → Law F2}
    {n ℓ : α → ℕ} [∀ a, NeZero (n a)] {rep : ∀ a, R (n a) → R (n a)} {D : ∀ a, Distinguisher (n a) (ℓ a)}
    {S : ∀ a, Samples (n a) (ℓ a + 1)} (hn : PTime e n) (hℓ : PTime e ℓ) (hS : PTime e S)
    (hrep : PTime (ext e fun a => R (n a)) fun p => rep p.1 p.2)
    (hD : OSample (ext e fun a => Samples (n a) (ℓ a)) (fun p => D p.1 p.2) fun p => O p.1) :
    OSample e (fun a => normalForm (rep a) (D a) (S a)) O := by
  unfold normalForm eliminate inverse
  ptime

end Sparse

open Sparse in
/-- **Remark 9.1.** -/
theorem sparse_secrets : SparseSecrets := by
  have efficient : ExactlyImplementable fun (p : Nat.Primes × ℕ) (D : Distinguisher p.1 p.2) =>
      normalForm (fun a => a) D := by
    intro α e Q _ O p D S hp hD hS
    ptime
  obtain ⟨W, hW, runs⟩ := efficient.exists_program (by ptime)
  refine ⟨W, hW, fun n ℓ ψ D odd => ?_⟩
  have blind : Modulo 0 D := fun S S' h => congrArg D (funext fun i => by simpa [sub_eq_zero, Prod.ext_iff] using h i)
  rw [runs, advantage_normalForm blind (by simp), div_eq_inv_mul, ← one_div]
  exact mul_le_mul_of_nonneg_right (Cyclic.quarter_le_pr_isUnit (n.2.odd_of_ne_two odd.ne')) (abs_nonneg _)

end RingLPN
