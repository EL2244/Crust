import SumsOfProducts.Gathering.Identity
import SumsOfProducts.Gathering.Rows
import SumsOfProducts.Splitting.Teams
import Shared.Algebra.Fields.Defs

/-!
# Labels for the rows (Step 1 of Lemma 10.3)

The views support too few labels for each row to have its own. So a row is written with `κ` coordinates, and it gets one
label for each small set of them. A label is a polynomial of constant degree over a field.
-/

noncomputable section

namespace SumsOfProducts.Gathering

open Finset Filter

/-- A constant number of labels for each row is enough when the number of rows is a power of the number of labels. -/
theorem exists_detectsRows {a : ℕ} (ha : 0 < a) : ∃ (κ n : ℕ) (G : Fin n → BoolFun (Fin n)), 0 < κ ∧
    ∀ (R S : Type) [Fintype R] [Fintype S] (D : ℕ), 0 < D → D ^ κ ≤ Fintype.card S → Fintype.card R ≤ (D ^ a) ^ κ →
      ∃ labels : R → Fin n → S, DetectsRows G labels := by
  classical
  obtain ⟨κ, G, κ_pos, identity⟩ := exists_shift_identity ha
  obtain ⟨n, ⟨set⟩⟩ : ∃ n, Nonempty (Fin n ≃ SmallSet κ a) := ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  refine ⟨κ, n, fun J z => G (set J) fun p => z (set.symm p), κ_pos, fun R S _ _ D D_pos many few => ?_⟩
  obtain ⟨coordinates⟩ : Nonempty (R ↪ (Fin κ → Fin (D ^ a))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using few)
  have encode (p : SmallSet κ a) : (p.1 → Fin (D ^ a)) ↪ S := by
    refine (Function.Embedding.nonempty_of_card_le ?_).some
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul]
    exact (Nat.pow_le_pow_right D_pos p.2).trans many
  let labels (τ : R) (p : Fin n) : S := encode (set p) fun i => coordinates τ i
  refine ⟨labels, fun τ τ' σ z => ?_⟩
  let α (i : Fin κ) : 𝔽₂ := if coordinates τ i = coordinates τ' i then 1 else 0
  have short (p) : sameLabel (labels τ) (labels τ') p = ∏ i ∈ (set p).1, α i := by
    rw [sameLabel, prod_boole]
    congr 1
    simp [labels, funext_iff]
  have long : ∏ i, α i = if τ = τ' then 1 else 0 := by simp [α, prod_boole, ← funext_iff]
  have := identity σ (fun p => z (set.symm p)) α
  rw [long, ← set.sum_comp, ← set.sum_comp, mul_ite, mul_one, mul_zero] at this
  simp only [combine, short, Equiv.apply_symm_apply]
  rw [← this, CharTwo.add_cancel_right]

/-- Step 1. Polynomially many rows can be labelled from a set of `u ^ (1 / b)` labels. The field is a fixed root of `u`
in size, and there are few questions and answers. -/
theorem exists_labelling (ρ b : ℕ) : ∃ n ν k : ℕ, ∀ᶠ u : ℕ in atTop, ∀ (R : Type) [Fintype R], Fintype.card R ≤ u ^ ρ →
    ∃ L : Labelling R n ν, (∀ j ≤ b + 1, Fintype.card L.Label ^ j ≤ u) ∧ Fintype.card L.Point ≤ u ∧
      u ≤ Fintype.card L.Point ^ k ∧ Fintype.card (L.Question × L.Answer) ≤ u ^ 3 := by
  obtain ⟨κ, n, G, κ_pos, label⟩ := exists_detectsRows (a := 2 * ρ * (b + 1) + 1) (Nat.succ_pos _)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (4 * n + 1) * κ := ⟨_, rfl⟩
  have ν_large : 4 * n + 1 ≤ ν := hν ▸ Nat.le_mul_of_pos_right _ κ_pos
  refine ⟨n, ν, 2 * (ν * (b + 1)), ?_⟩
  filter_upwards [eventually_exists_root (κ := ν * (b + 1)) (Nat.mul_pos (by omega) b.succ_pos)
    (eventually_ge_atTop 2), eventually_ge_atTop n] with u root n_le
  obtain ⟨t, t_large, ⟨e, he, power⟩, lower, upper⟩ := root
  intro R _ rows
  have t_pos : 0 < t := by omega
  obtain ⟨K, _, _, points⟩ : ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = t :=
    ⟨GaloisField 2 e, inferInstance, inferInstance, power ▸ GaloisField.fintype_card 2 e he⟩
  have polynomials : Fintype.card (Fin ν → K) = t ^ ν := by simp [points]
  obtain ⟨labels, detects⟩ : ∃ labels : R → Fin n → Fin ν → K, DetectsRows G labels := by
    refine label R _ (t ^ (4 * n + 1)) (by positivity) (by rw [polynomials, hν, pow_mul])
      (rows.trans ((Nat.pow_le_pow_left upper ρ).trans ?_))
    simp only [← pow_mul]
    exact Nat.pow_le_pow_right t_pos (Nat.le.intro (k := ν) (by rw [hν]; ring))
  have labels_le : t ^ ν ≤ u := (Nat.pow_le_pow_right t_pos (Nat.le_mul_of_pos_right ν b.succ_pos)).trans lower
  have picks : (t + 1) ^ (2 * n) ≤ u := calc
    _ ≤ (t ^ 2) ^ (2 * n) := Nat.pow_le_pow_left (by nlinarith) _
    _ ≤ u := by rw [← pow_mul]; exact (Nat.pow_le_pow_right t_pos (by omega)).trans labels_le
  refine ⟨⟨K, Fin ν → K, Splitting.value, fun _ _ => Splitting.ncard_agree_le, labels, G, detects⟩, ?_,
    points.trans_le ((Nat.le_self_pow (by omega) t).trans labels_le), upper.trans_eq (congrArg (· ^ _) points.symm), ?_⟩
  · intro j hj
    show Fintype.card (Fin ν → K) ^ j ≤ u
    rw [polynomials, ← pow_mul]
    exact (Nat.pow_le_pow_right t_pos (Nat.mul_le_mul_left ν hj)).trans lower
  · calc _ = n * t ^ ν * (t + 1) ^ (2 * n) := by
          simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, points, polynomials]
          ring
      _ ≤ u * u * u := Nat.mul_le_mul (Nat.mul_le_mul n_le labels_le) picks
      _ = u ^ 3 := by ring

end SumsOfProducts.Gathering
