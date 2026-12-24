import Mathlib
import CipherToDecoding.Cipher.Groups
import Shared.Cryptography.Noise.Elimination

/-!
# Looking for a linear relation

All the attacks of Section 16 end in the same way: Gaussian elimination decides whether some rows satisfy a common
linear relation. To exclude the trivial relation we ask that its value on a fixed vector `unit` be 1.
-/

noncomputable section
namespace CipherToDecoding.Attacks
open Complexity Cryptography Cryptography.Noise Matrix Fintype

variable {X Ω I K : Type} [Bits X] [Fintype I] [Fintype K] {N : ℕ}

/-- Some linear form that is 1 on `unit` vanishes on all the rows. -/
def HasRelation (unit : K → F2) (rows : I → K → F2) : Prop := ∃ v, unit ⬝ᵥ v = 1 ∧ ∀ i, rows i ⬝ᵥ v = 0

theorem ne_zero_of_dotProduct_eq_one {unit v : K → F2} (h : unit ⬝ᵥ v = 1) : v ≠ 0 :=
  fun zero => zero_ne_one (by rwa [zero, dotProduct_zero] at h)

/-- Gaussian elimination decides whether there is a relation. -/
theorem exists_circuit_hasRelation (unit : K → F2) {rows : X → I → K → F2} (entries : ∀ i j, HasCirc (rows · i j) N)
    (hI : card I < N) (hK : card K ≤ N) :
    ∃ D : X → F2, HasCirc D (28 * N ^ 5) ∧ ∀ x, D x = 1 ↔ HasRelation unit (rows x) := by
  classical
  let A (x : X) : Matrix (Option I) K F2 := .of fun o => o.elim unit (rows x)
  let b : Option I → F2 := fun o => o.elim 1 0
  have height : card (Option I) ≤ N := by rwa [card_option]
  have build : HasCirc A (card (Option I) * (card K * N)) := hasCirc_matrix fun o j => by
    cases o
    exacts [(IsProj.const (unit j)).hasCirc, entries _ j]
  have const : HasCirc (fun _ : Matrix (Option I) K F2 => b) 0 := (IsProj.const b).hasCirc
  have gate (φ : F2 → F2) : HasCirc φ 1 := IsProj.id.op (fun a _ => φ a) .id
  have solve := (ringCirc_F2.mulVec (IsProj.id.hasCirc (s := 0))
    (ringCirc_F2.mulVec (hasCirc_generalizedInverse (F := F2) ringCirc_F2 (gate _) height hK) const)).eqTest const
  refine ⟨_, (solve.comp build).mono ?_, fun x => ?_⟩
  · have power (k : ℕ) (hk : k ≤ 5) : N ^ k ≤ N ^ 5 := Nat.pow_le_pow_right (by omega) hk
    have area := Nat.mul_le_mul height hK
    rw [len_fun, len_F2]
    linarith [power 1 (by omega), power 2 (by omega), power 3 (by omega), Nat.mul_le_mul_right N area]
  · have solves (v) : A x *ᵥ v = b ↔ unit ⬝ᵥ v = 1 ∧ ∀ i, rows x i ⬝ᵥ v = 0 := funext_iff.trans Option.forall
    split_ifs with found
    · exact iff_of_true rfl ⟨_, (solves _).1 found⟩
    · refine iff_of_false zero_ne_one fun ⟨v, hv⟩ => found ?_
      rw [← (solves v).2 hv, mulVec_mulVec, mulVec_mulVec, mul_generalizedInverse_mul]

/-- A circuit can try every guess `g`. -/
theorem exists_circuit_some_guess {G : Type} [Fintype G] {P : G → X → Prop}
    (h : ∀ g, ∃ D : X → F2, HasCirc D N ∧ ∀ x, D x = 1 ↔ P g x) :
    ∃ D : X → F2, HasCirc D (card G * (N + 1) + 1) ∧ ∀ x, D x = 1 ↔ ∃ g, P g x := by
  choose D circuit accepts using h
  refine ⟨fun x => ∏ g, (D g x + 1) + 1, ?_, fun x => ?_⟩
  · exact (HasCirc.prod_unary Finset.univ (fun _ b => b + 1) fun g _ => circuit g).op (· + ·)
      ((IsProj.const 1).hasCirc (s := 0))
  · simp only [F2.add_one_eq_one_iff, F2.ne_one_iff, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      LinearBits.add_eq_zero, accepts]

/-- Many independent rows rarely satisfy a relation, if each relation fails on a row with probability `1 / N`. -/
theorem pr_hasRelation_le [Finite Ω] [Nonempty Ω] {unit : K → F2} (row : Ω → K → F2) (pos : 0 < N) {k : ℕ}
    (fails : ∀ v, unit ⬝ᵥ v = 1 → ((unif Ω).pr fun ω => row ω ⬝ᵥ v = 0) ≤ 1 - 1 / N)
    (enough : N * (card K + k) ≤ card I) :
    ((unif (I → Ω)).pr fun ω => HasRelation unit fun i => row (ω i)) ≤ 1 / 2 ^ k := by
  classical
  refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ (card K + k)) fun v => ?_).trans_eq ?_
  · by_cases hv : unit ⬝ᵥ v = 1
    swap
    · rw [Law.pr_eq_zero _ fun _ h => hv h.1]
      exact one_div_nonneg.2 (pow_nonneg zero_le_two _)
    refine (Law.pr_mono _ fun _ => And.right).trans ((pr_unif_forall fun ω => row ω ⬝ᵥ v = 0).trans_le ?_)
    exact (pow_le_pow_of_le_one (Law.pr_nonneg _ _) (Law.pr_le_one _ _) enough).trans
      ((pow_le_pow_left₀ (Law.pr_nonneg _ _) (fails v hv) _).trans (one_sub_inv_pow_le pos _))
  · rw [card_fun, ZMod.card, pow_add]
    generalize card K = m
    push_cast
    field_simp

end CipherToDecoding.Attacks
