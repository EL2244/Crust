import NearLinearGoldreich.Identity.Views

/-! # Sharing a function in three steps (Lemma 13.3)

Alice holds a bit τ and Bob holds a vector η, and they want shares of τ π(η). In each step they get shares of bits of
Alice's times bits of η, with no control over how the products are shared.

After the first step they hold vectors z₁ and β₁ that differ by τ η. The second step extends these vectors to views. If
τ = 1, these are the two overlapping views of `Views`, and π(η) is the sum of a term of Alice's and a term of Bob's. If
τ = 0, the views are equal, and Alice cancels Bob's term. Either way her term is affine in η, and the third step shares it. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich
open Finset Pke Views

variable {K : Type} [Fintype K]

/-- The shares of the second step: a vector for each value of Alice's bit τ and of her vector z₁. -/
abbrev SecondShares (K : Type) : Type := F2 → (K → F2) → K → F2

/-- Alice's view, formed from z₁ and z₂. -/
def Views.alice (τ : F2) (z : (K → F2) × SecondShares K) : View K := (z.1, z.2 τ, z.2 (τ + 1))
/-- Bob's view, formed from η, β₁ and β₂. -/
def Views.bob (β : (K → F2) × (K → F2) × SecondShares K) : View K :=
  (β.2.1, fun w l => β.2.2 0 w l + (if w = β.2.1 then 1 else 0) * β.1 l, β.2.2 1)

theorem Views.degLE_bob {a : View K → F2} {d : ℕ} (ha : DegLE a d) : DegLE (fun β => a (bob β)) (d * (Fintype.card K + 1)) := by
  have coord {u : (K → F2) × (K → F2) × SecondShares K → F2} (hu : IsProj u) : DegLE u 1 := degLE_one_iff.2 hu.isAffine
  refine ha.comp ?_
  rintro (⟨l, -⟩ | ⟨w, l, -⟩ | ⟨w, l, -⟩)
  · exact (coord (u := fun β => β.2.1 l) (by fun_prop)).mono (by omega)
  · exact ((coord (u := fun β => β.2.2 0 w l) (by fun_prop)).mono (by omega)).add
      (((DegLE.of_card_le le_rfl fun x => if w = x then (1 : F2) else 0).comp_affine (IsProj.isAffine (by fun_prop))).mul
        (coord (u := fun β => β.1 l) (by fun_prop)))
  · exact (coord (u := fun β => β.2.2 1 w l) (by fun_prop)).mono (by omega)

theorem Views.IsTerm.degLE_bob {h : View K → (K → F2) → F2} (t : IsTerm (3 * Fintype.card K) h) :
    DegLE (fun β => h (bob β) (β.2.1 + β.1)) (3 * (Fintype.card K + 2) ^ 2) := by
  obtain ⟨a, b, ha, hb, affine⟩ := t
  have x (l : K) : DegLE (fun β : (K → F2) × (K → F2) × SecondShares K => β.2.1 l + β.1 l) 1 :=
    .add (degLE_one_iff.2 (IsProj.isAffine (by fun_prop))) (degLE_one_iff.2 (IsProj.isAffine (by fun_prop)))
  have low := ((Views.degLE_bob ha).mono (Nat.le_add_right _ 1)).add (.sum univ fun l _ => (Views.degLE_bob (hb l)).mul (x l))
  simp only [affine, Pi.add_apply]
  exact low.mono (Nat.le.intro (k := 9 * Fintype.card K + 11) (by ring))

/-- **Lemma 13.3.** After two steps, τ π(η) is a polynomial A in what Alice holds, plus a polynomial B in what Bob holds,
plus products σ η, which are shared in the third step. -/
theorem three_steps (π : (K → F2) → F2) :
    ∃ (A : F2 × (K → F2) × SecondShares K → F2) (σ : K → F2 × (K → F2) × SecondShares K → F2)
      (B : (K → F2) × (K → F2) × SecondShares K → F2),
      DegLE A (3 * Fintype.card K + 3) ∧ (∀ l, DegLE (σ l) (3 * Fintype.card K + 3)) ∧ DegLE B (3 * (Fintype.card K + 2) ^ 2) ∧
      ∀ (τ : F2) (η z₁ β₁ : K → F2) (z₂ β₂ : SecondShares K), (∀ l, β₁ l = z₁ l + τ * η l) →
        (∀ c w l, β₂ c w l = z₂ c w l + (if τ = c then 1 else 0) * (if z₁ = w then 1 else 0) * η l) →
        τ * π η = A (τ, z₁, z₂) + ∑ l, σ l (τ, z₁, z₂) * η l + B (η, β₁, β₂) := by
  obtain ⟨h₁, h₀, t₁, t₀, overlap⟩ := twoTerms π
  -- Alice uses the term for her bit τ. Bob does not know τ, and always uses h₀.
  have term (τ : F2) : IsTerm (3 * Fintype.card K) (if τ = 1 then h₁ else h₀) := by split_ifs <;> assumption
  choose a b ha hb affine using term
  have select {u : F2 → View K → F2} (hu : ∀ c, DegLE (u c) (3 * Fintype.card K)) :
      DegLE (fun z : F2 × (K → F2) × SecondShares K => u z.1 (alice z.1 z.2)) (1 + 3 * Fintype.card K) :=
    DegLE.select (f := fun c (z : F2 × (K → F2) × SecondShares K) => u c (alice c z.2)) (degLE_one_iff.2 (by fun_prop)) fun c =>
      (hu c).comp_affine (IsProj.isAffine (by unfold alice; fun_prop))
  refine ⟨fun z => a z.1 (alice z.1 z.2) + ∑ l, b z.1 l (alice z.1 z.2) * z.2.1 l, fun l z => b z.1 l (alice z.1 z.2),
    fun β => h₀ (bob β) (β.2.1 + β.1), ?_, fun l => (select (hb · l)).mono (by omega), t₀.degLE_bob,
    fun τ η z₁ β₁ z₂ β₂ first second => ?_⟩
  · exact ((select ha).mono (by omega)).add (.sum _ fun l _ =>
      ((select (hb · l)).mul (degLE_one_iff.2 (IsProj.isAffine (by fun_prop)))).mono (by omega))
  suffices τ * π η = (if τ = 1 then h₁ else h₀) (alice τ (z₁, z₂)) (z₁ + η) + h₀ (bob (η, β₁, β₂)) (β₁ + η) by
    simpa only [affine, Pi.add_apply, mul_add, sum_add_distrib, add_assoc] using this
  have twice := CharTwo.add_cancel_right (R := F2)
  rcases F2.eq_zero_or_one τ with rfl | rfl
  · obtain rfl : β₁ = z₁ := funext fun l => by simpa using first l
    have same : bob (η, β₁, β₂) = alice 0 (β₁, z₂) := Prod.ext rfl (Prod.ext
      (funext₂ fun w l => by simp [bob, alice, second, eq_comm (a := w), twice]) (funext₂ fun w l => by simp [bob, alice, second]))
    rw [same, ite_eq_right (by decide), CharTwo.add_self_eq_zero, zero_mul]
  · obtain rfl : β₁ = z₁ + η := funext fun l => by simpa using first l
    have differ : z₁ + (z₁ + η) = η := funext fun l => CharTwo.add_cancel_left (z₁ l) (η l)
    have left : view ((z₁, β₂ 1), z₁ + η, β₂ 0) = alice 1 (z₁, z₂) := Prod.ext rfl (Prod.ext
      (funext₂ fun w l => by by_cases e : w = z₁ <;> simp [view, alice, second, differ, e, eq_comm (a := z₁), twice])
      (funext₂ fun w l => by simp [view, alice, second, show (1 + 1 : F2) = 0 from rfl]))
    have right : view ((z₁ + η, β₂ 0), z₁, β₂ 1) = bob (η, z₁ + η, β₂) := Prod.ext rfl (Prod.ext
      (funext₂ fun w l => by by_cases e : w = z₁ + η <;> simp [view, bob, add_comm _ z₁, differ, e]) rfl)
    have main := overlap ((z₁, β₂ 1), z₁ + η, β₂ 0)
    simp only [Prod.swap, left, right, differ] at main
    rw [one_mul, ite_eq_left rfl, main, show z₁ + η + η = z₁ from funext fun l => twice _ _]

end NearLinearGoldreich
