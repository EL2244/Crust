import OneHardCode.Garbling.Degree

/-!
# A polynomial made of guarded pads

For each bit `i` of the input, each value `β` and each monomial `B`, take a pad. The *cover* is the polynomial
`∑ [xᵢ = β] · x^B · pad`. At an input `x` only the pads with `β = xᵢ` count. The other pads can make the cover any polynomial that
has the same value at `x`.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Fintype

variable {K V : Type} [Fintype K] [AddCommGroup V] [Module F2 V] {t : ℕ}

open Classical in
/-- The coefficients of the polynomial `[xᵢ = β] · x^B`. -/
def guardPolynomial (j : (K × F2) × Monomial K t) : Monomial K (t + 1) → F2 :=
  unit ⟨insert j.1.1 j.2.1, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ j.2.2)⟩ +
    (j.1.2 + 1) • unit ⟨j.2.1, j.2.2.trans t.le_succ⟩

/-- The coefficients of the cover. -/
def cover (pads : K × F2 → Monomial K t → V) (B : Monomial K (t + 1)) : V :=
  codeword (fun j : (K × F2) × Monomial K t => pads j.1 j.2) fun j => guardPolynomial j B

theorem cover_add (U U' : K × F2 → Monomial K t → V) : cover (U + U') = cover U + cover U' :=
  funext fun _ => codeword_plus _ _ _

theorem cover_value (pads : K × F2 → Monomial K t → V) (x : K → F2) : codeword (cover pads) (monomials x) =
    ∑ j : (K × F2) × Monomial K t, ((x j.1.1 + j.1.2 + 1) * monomials x j.2) • pads j.1 j.2 := by
  classical
  refine (codeword_transpose _ _ _).trans (Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_)
  simp only [guardPolynomial, codeword_add, codeword_smul, codeword_unit, monomials, Finset.insert_eq, F2.prod_union,
    Finset.prod_singleton, smul_eq_mul]
  ring

theorem cover_single (j : (K × F2) × Monomial K t) (v : V) :
    cover (fun q B => unit j (q, B) • v) = fun B => guardPolynomial j B • v :=
  funext fun B => (Finset.sum_congr rfl fun i _ => smul_comm _ _ _).trans (codeword_unit (fun j => guardPolynomial j B • v) j)

/-- The pads that do not count at `x` reach every polynomial, up to a constant. -/
theorem cover_onto_up_to_constant (x : K → F2) (C : Monomial K (t + 1) → V) :
    ∃ pads w, (∀ i, pads (i, x i) = 0) ∧ cover pads + constant w = C := by
  classical
  let reached : AddSubmonoid (Monomial K (t + 1) → V) :=
    { carrier := {C | ∃ pads w, (∀ i, pads (i, x i) = 0) ∧ cover pads + constant w = C}
      zero_mem' := ⟨0, 0, fun _ => rfl, funext fun _ => by simp [cover, constant, codeword_def]⟩
      add_mem' := by
        rintro _ _ ⟨U, w, h, rfl⟩ ⟨U', w', h', rfl⟩
        exact ⟨U + U', w + w', by simp [h, h'],
          funext fun B => by simp only [cover_add, constant, Pi.add_apply, smul_add]; abel⟩ }
  -- An idle pad reaches its own monomial, up to one of lower degree.
  have single (v : V) (B : Finset K) : ∀ h, (fun B' => unit (⟨B, h⟩ : Monomial K (t + 1)) B' • v) ∈ reached := by
    induction B using Finset.induction_on with
    | empty => exact fun _ => ⟨0, v, fun _ => rfl, funext fun _ => by simp [cover, constant, codeword_def, Monomial.one]⟩
    | insert i B new ih =>
      intro h
      have small : B.card ≤ t := by simpa [Finset.card_insert_of_notMem new] using h
      have step : (fun B' => guardPolynomial ((i, x i + 1), ⟨B, small⟩) B' • v) ∈ reached :=
        ⟨fun q B' => unit ((i, x i + 1), ⟨B, small⟩) (q, B') • v, 0,
          fun i' => funext fun _ => by by_cases e : i' = i <;> simp [unit_apply, e], funext fun _ => by simp [cover_single, constant]⟩
      rcases F2.eq_zero_or_one (x i + 1 + 1) with e | e
      · simpa [guardPolynomial, e] using step
      · simpa [guardPolynomial, e, Pi.add_def, add_smul, add_add_cancel_right] using reached.add_mem step (ih (by omega))
  have : C = ∑ B, fun B' => unit B B' • C B := funext fun B' => by simp [Finset.sum_apply, unit_apply]
  exact show C ∈ reached from this ▸ reached.sum_mem fun B _ => single _ _ _

/-- All the pads together reach the constants too, since `[xᵢ = 0] + [xᵢ = 1] = 1`. -/
theorem cover_onto [Nonempty K] : Function.Surjective (cover : (K × F2 → Monomial K t → V) → _) := fun C => by
  obtain ⟨pads, w, -, rfl⟩ := cover_onto_up_to_constant 0 C
  let both (β : F2) (q) (B : Monomial K t) := unit ((Classical.arbitrary K, β), Monomial.one) (q, B) • w
  refine ⟨pads + (both 0 + both 1), funext fun B => ?_⟩
  simp only [cover_add, both, cover_single, guardPolynomial, Pi.add_apply, zero_add, one_smul, show (1 + 1 : F2) = 0 from rfl,
    zero_smul, Pi.zero_apply, add_zero, add_smul, add_add_cancel_middle]
  rfl

end OneHardCode.Planting
