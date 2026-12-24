import BeyondAlekhnovich.Shortening.ProductsOfPads
import BeyondAlekhnovich.Shortening.Telescope
import BeyondAlekhnovich.Shortening.Admissible
import BeyondAlekhnovich.Shortening.Polynomial

/-!
# The differences are admissible (Proposition 13.2, Steps 3 and 4)

Let `Γ` be a polynomial of degree `N` in a seed `u`, and attach one variable of each monomial to each of the `N` small
factors of `U_I(Γ)`. Encrypt each product `u c • U ν`, and evaluate the polynomial on the ciphertexts. The result, which
is public, differs from `U_I(Γ)` by an admissible family. Everything in this file is algebra.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

namespace Shortening
variable {κ J K M M' S X X' R C C' : Type} {N ρ ρ' : ℕ} {ε : ℝ} [Fintype J] [Fintype M]

/-- **Step 4.** A pad from the rewriting rule, multiplied by anything, is admissible: its noise shortens the family, and
its few Kronecker products give thin noise. The pad occupies the row digits `x` and the column digits `y`. -/
theorem admissible_pad_mul [Fintype K] [Fintype S] [Fintype X] [Fintype X'] [Fintype R] [Fintype C] [Fintype C']
    (hε : 0 ≤ ε) {G : Fam M J S} {P : J × S → S × K → F2} (pad : Rewritten G (ε * Fintype.card (J × S)) P)
    (x : X → S) (x' : X → X') (y : C → S) (y' : C → C') (rows : Fintype.card S * Fintype.card X' = Fintype.card X)
    (tall : Fintype.card M * Fintype.card C' ≤ ε * (Fintype.card X * Fintype.card R)) (Y : K → X' → R → C' → F2) :
    Admissible ε fun j (r : X × R) c => ∑ k, P (j, x r.1) (y c, k) * Y k (x' r.1) r.2 (y' c) := by
  obtain ⟨secret, E, narrow, eq⟩ := pad
  refine ⟨_, fun j r c => ∑ ν, (∑ k, secret ν (x r.1) k * Y k (x' r.1) r.2 (y' c)) * G ν j (y c),
    Narrow.kron narrow (fun p : J × X => (p.1, x p.2)) (fun p => x' p.2) (by simp [← rows, mul_assoc])
      (fun k (b : R × C) => (y b.2, k)) fun k a b => Y k a b.1 (y' b.2),
    .of_columns hε (RankLE.of_factors_along (fun _ => ()) (fun p : J × C => y' p.2)
      (fun (r : X × R) ν c' => ∑ k, secret ν (x r.1) k * Y k (x' r.1) r.2 c') (fun ν _ p => G ν p.1 (y p.2))
      (by simpa using tall) fun _ _ => rfl), fun j r c => ?_⟩
  simp only [eq, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [add_comm, add_right_inj, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [Fintype κ]

/-- The messages `u c • U ν`, each on the diagonal of an array whose rows and columns are numbered like the members. -/
def diagonal [DecidableEq J] (U : Fam M S S) (u : κ → F2) : J × S → S × J × M × κ → F2 :=
  fun a b => if a.1 = b.2.1 then U b.2.2.1 a.2 b.1 * u b.2.2.2 else 0

/-- The public family `X⁽ᴺ⁾`: the polynomial with the coefficients `coeff`, evaluated on the ciphertexts `Φ`. -/
def evaluation (I : Fin N ⊕ Fin ρ' ≃ Fin ρ) (coeff : (Fin N → κ) → Positioned ρ' (J × (Fin N → M)) S R C)
    (Φ : J × S → S × J × M × κ → F2) : Positioned ρ J S R C := fun j r c =>
  evaluate (fun (a : S × S) j p => Φ (j, a.1) (a.2, p)) N
    (fun b j' => coeff (fun t => (b t).2) (j', fun t => (b t).1) (fun o => r.1 (I (.inr o)), r.2)
      (fun o => c.1 (I (.inr o)), c.2))
    (fun t => (r.1 (I (.inl t)), c.1 (I (.inl t)))) j

variable [Fintype S] [Fintype R] [Fintype C]

theorem degLE_evaluation {α : Type} [Bits α] (I : Fin N ⊕ Fin ρ' ≃ Fin ρ)
    {coeff : α → (Fin N → κ) → Positioned ρ' (J × (Fin N → M)) S R C} {Φ : α → J × S → S × J × M × κ → F2}
    (hC : DegLE coeff 1) (hΦ : DegLE Φ 1) : DegLE (fun x => evaluation I (coeff x) (Φ x)) (N + 1) :=
  degLE_family fun j r c => by
    unfold evaluation
    exact degLE_evaluate (Φ := fun x (a : S × S) j p => Φ x (j, a.1) (a.2, p))
      (fun _ _ _ => degLE_apply (degLE_apply hΦ _) _) N _
      (fun _ _ => degLE_entry (degLE_apply hC _) _ _ _) _ _

/-- **Steps 3 and 4.** The true value and the public evaluation differ by an admissible family. -/
theorem admissible_difference [DecidableEq J] [Fintype M'] (hε : 0 ≤ ε) (I : Fin N ⊕ Fin ρ' ≃ Fin ρ) (U : Fam M S S)
    (coeff : (Fin N → κ) → Positioned ρ' (J × (Fin N → M)) S R C) (u : κ → F2) {G : Fam M' J S}
    {P : J × S → S × J × M × κ → F2} (pad : Rewritten G (ε * Fintype.card (J × S)) P)
    (tall : Fintype.card M' * Fintype.card C ≤ ε * (Fintype.card S * Fintype.card R)) :
    Admissible (N * ε) (smallFactors I U (polynomial coeff u) + evaluation I coeff (P + diagonal U u)) := by
  choose Y hY using fun r c => telescope (fun (a : S × S) j p => P (j, a.1) (a.2, p))
    (fun a (b : M × κ) => U b.1 a.1 a.2 * u b.2) N fun b j' => coeff (fun t => (b t).2) (j', fun t => (b t).1) r c
  -- The digits outside position `t`.
  let others (t : Fin N) (x : Fin ρ → S) : ({i // i ≠ t} → S) × (Fin ρ' → S) :=
    (fun i => x (I (.inl i)), fun o => x (I (.inr o)))
  have rows (t : Fin N) : Fintype.card S * Fintype.card (({i // i ≠ t} → S) × (Fin ρ' → S)) = Fintype.card (Fin ρ → S) := by
    have total : N + ρ' = ρ := by simpa using Fintype.card_congr I
    rw [Fintype.card_prod, ← mul_assoc, ← Fintype.card_prod S, ← Fintype.card_congr (Equiv.funSplitAt t S)]
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_add, total]
  have each (t : Fin N) := admissible_pad_mul (R := R) hε pad (fun x : Fin ρ → S => x (I (.inl t))) (others t)
    (fun c : (Fin ρ → S) × C => c.1 (I (.inl t))) (fun c => (others t c.1, c.2)) (rows t)
    (by
      rw [← rows t, Fintype.card_prod _ C, Nat.cast_mul, Nat.cast_mul]
      nlinarith [mul_le_mul_of_nonneg_left tall (Nat.cast_nonneg (Fintype.card (({i // i ≠ t} → S) × (Fin ρ' → S))))])
    fun k x r c => Y (x.2, r) (c.1.2, c.2) t k fun i => (x.1 i, c.1.1 i)
  refine ((Admissible.sum Finset.univ each).mono (by simp)).congr fun j r c => ?_
  have value : smallFactors I U (polynomial coeff u) j r c =
      ∑ b : Fin N → M × κ, (∏ t, U (b t).1 (r.1 (I (.inl t))) (c.1 (I (.inl t))) * u (b t).2) *
        coeff (fun t => (b t).2) (j, fun t => (b t).1) (fun o => r.1 (I (.inr o)), r.2) (fun o => c.1 (I (.inr o)), c.2) := by
    rw [← (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => M) fun _ => κ).symm.sum_comp, Fintype.sum_prod_type]
    simp only [smallFactors_apply, polynomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.prod_mul_distrib, mul_assoc]
    rfl
  have telescoped : evaluation I coeff (P + diagonal U u) j r c = _ :=
    hY (fun o => r.1 (I (.inr o)), r.2) (fun o => c.1 (I (.inr o)), c.2) (fun t => (r.1 (I (.inl t)), c.1 (I (.inl t)))) j
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [value, telescoped, ← add_assoc, F2.module_add_self, zero_add]

end Shortening

end BeyondAlekhnovich
