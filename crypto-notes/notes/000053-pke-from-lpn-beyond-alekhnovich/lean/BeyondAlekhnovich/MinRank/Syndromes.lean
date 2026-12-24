import BeyondAlekhnovich.Conventions.Sums
import BeyondAlekhnovich.Conventions.Families
import Shared.Algebra.Counting.RandomMatrix

/-!
# From a noisy combination to equations with a planted solution

The paper draws equations that are orthogonal to the public list. We avoid the Gaussian elimination by making the secret
a part of the planted solution: for a uniform `H`, the vector `(⟨H, Y⟩, ⟨H, T₁⟩, …, ⟨H, T_K⟩, H)` is orthogonal to
`(1, s, E)`.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace BeyondAlekhnovich.MinRank
open Complexity Cryptography Filter Shared

variable {X Y κ Z : Type} [Fintype X] [Fintype Y] [Fintype κ] [Fintype Z] {q S T : ℕ} {ε : ℝ}

/-- There are `q` pseudorandom homogeneous equations in the unknowns `X` that always have a solution of the form
`Form`. -/
def Plantable (q : ℕ) (Form : (X → F2) → Prop) (S : ℕ) (ε : ℝ) : Prop :=
  ∃ P : Law (X → Str q), Pseudorandom P S ε ∧ ∀ H ∈ P.support, ∃ w, Form w ∧ combine H w = 0

/-- Further unknowns may be added, with uniform coefficients and the value 0. -/
theorem Plantable.extend [DecidableEq Y] {Form : (X → F2) → Prop} (h : Plantable q Form S ε) {e : X → Y} (inj : e.Injective) :
    Plantable q (fun W => ∃ w, Form w ∧ W = fun y => ∑ x, if e x = y then w x else 0) S ε := by
  obtain ⟨P, looks, solved⟩ := h
  refine ⟨(unif (Y → Str q)).bind fun U => P.map fun H => e.extend H U, ?_, fun H' hH' => ?_⟩
  · have uniform : (law fun p : (Y → Str q) × (X → Str q) => e.extend p.2 p.1) = unif (Y → Str q) := by
      refine law_of_surjective (.mk' (fun p : (Y → Str q) × (X → Str q) => e.extend p.2 p.1) fun p p' => funext fun y => ?_)
        fun U => ⟨(U, U ∘ e), funext fun y => show e.extend (U ∘ e) U y = U y from ?_⟩
      all_goals
        rcases em (∃ x, e x = y) with ⟨x, rfl⟩ | new
        · simp [inj.extend_apply]
        · simp [Function.extend_apply' _ _ _ new]
    have free (U : Y → Str q) : IsProj fun H : X → Str q => e.extend H U := .pi fun y => by
      rcases em (∃ x, e x = y) with ⟨x, rfl⟩ | new
      · simpa only [inj.extend_apply] using IsProj.apply (δ := fun _ => Str q) x
      · simpa only [Function.extend_apply' _ _ _ new] using IsProj.const (U y)
    have ideal : ((unif (Y → Str q)).bind fun U => (unif (X → Str q)).map fun H => e.extend H U) = unif _ :=
      (law_prod fun p : (Y → Str q) × (X → Str q) => e.extend p.2 p.1).symm.trans uniform
    have reduced := Indist.bind (unif (Y → Str q)) fun U => Indist.map_proj looks (free U)
    rwa [ideal] at reduced
  · simp only [Law.mem_support_bind, Law.mem_support_map] at hH'
    obtain ⟨U, -, H, hH, rfl⟩ := hH'
    obtain ⟨w, form, zero⟩ := solved H hH
    refine ⟨_, ⟨w, form, rfl⟩, Eq.trans ?_ zero⟩
    simp only [combine, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp [inj.extend_apply]

/-- The syndromes of uniform vectors are nearly uniform, since a uniform check matrix nearly always has full rank. -/
theorem close_syndromes : Close (2 ^ q / 2 ^ Fintype.card Z)
    ((unif (Z → Str q)).bind fun H => law fun A : κ → Z → F2 => Sum.elim (fun k => combine H (A k)) H)
    (unif (κ ⊕ Z → Str q)) := by
  have split : unif (κ ⊕ Z → Str q) = (unif (Z → Str q)).bind fun H => law fun U : κ → Str q => Sum.elim U H := by
    rw [unif_fun (κ ⊕ Z), Law.iid, Law.pi_sumElim, ← unif_pi fun _ : κ => Str q, ← unif_pi fun _ : Z => Str q]
    exact Law.bind_comm ..
  rw [split]
  refine (Close.of_bad _ (bad := fun H => Submodule.span F2 (Set.range H) ≠ ⊤) fun H full => ?_).mono
    ((pr_span_ne_top_le (K := F2) (V := Str q) (ι := Z)).trans (by simp))
  rw [not_not, ← Fintype.range_linearCombination, LinearMap.range_eq_top] at full
  exact law_comp (law_of_surjective ((Fintype.linearCombination F2 H).compLeft κ).toAddMonoidHom full.comp_left)
    fun U : κ → Str q => Sum.elim U H

/-- A combination of a pseudorandom list, together with its coefficients, can be planted. -/
theorem plantable_of_combination {ν : Law (κ → Z → F2)} (looks : Pseudorandom ν T ε) {Form : (κ ⊕ Z → F2) → Prop}
    (form : ∀ A ∈ ν.support, ∃ s, Form (Sum.elim s (combine A s))) {u : ℕ} (pos : 0 < u) (hκ : Fintype.card κ ≤ u)
    (hZ : Fintype.card Z ≤ u) (hq : q ≤ u) (size : S + 12 * u ^ 4 ≤ T) :
    Plantable q Form S (ε + 2 ^ q / 2 ^ Fintype.card Z) := by
  refine ⟨(unif (Z → Str q)).bind fun H => ν.map fun A => Sum.elim (fun k => combine H (A k)) H,
    Indist.trans (Indist.bind _ fun H => Indist.map looks (.mono (hasCirc_of_degLE (degLE_of_affine (.pi ?_))) ?_) size)
      close_syndromes.indist, fun H' hH' => ?_⟩
  · rintro (k | z)
    exacts [IsAffine.linearMap (Fintype.linearCombination F2 H) (.apply k), .const (H z)]
  · simp only [len_fun, len_F2, Fintype.card_sum, Fintype.card_fin, mul_one, pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add hκ hZ) hq)
      (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul hκ hZ) (Nat.mul_pos pos pos)))).trans_eq (by ring)
  · simp only [Law.mem_support_bind, Law.mem_support_map] at hH'
    obtain ⟨H, -, A, hA, rfl⟩ := hH'
    obtain ⟨s, form⟩ := form A hA
    have same : ∑ k, s k • Fintype.linearCombination F2 H (A k) = Fintype.linearCombination F2 H (∑ k, s k • A k) := by
      simp only [map_sum, map_smul]
    exact ⟨_, form, (Fintype.sum_sum_type _).trans ((congrArg (· + _) same).trans (F2.module_add_self _))⟩

/-- The solution is `(1, s, E)`, where the matrix `E` has rank at most `r`. -/
def SecretAndNoise {R : Type} [Fintype R] (r : ℝ) (w : Option κ ⊕ R × R → F2) : Prop :=
  w (.inl none) = 1 ∧ RankLE (fun x y => w (.inr (x, y))) r

theorem plantable_of_thin_noise {J R : Type} [Fintype J] [Fintype R] (j : J) {noise : Law (Fam J R R)} {w : ℝ}
    (looks : Pseudorandom (noisy (unif (κ → Fam J R R)) noise) T ε) (thin : ∀ E ∈ noise.support, Thin w E) {u : ℕ}
    (hκ : Fintype.card κ < u) (hR : Fintype.card R * Fintype.card R ≤ u) (hq : q ≤ u) (size : S + 12 * u ^ 4 ≤ T) :
    Plantable q (SecretAndNoise (κ := κ) (R := R) (2 * (w * Fintype.card R))) S
      (ε + 2 ^ q / 2 ^ (Fintype.card R * Fintype.card R)) := by
  let list (x : (κ → Fam J R R) × Fam J R R) (k : Option κ) (z : R × R) : F2 := k.elim x.2 x.1 j z.1 z.2
  have uniform : law list = unif _ := law_of_surjective (.mk' list fun _ _ => funext fun k => by cases k <;> rfl)
    fun A => ⟨(fun k _ x y => A (some k) (x, y), fun _ x y => A none (x, y)), funext fun k => by cases k <;> rfl⟩
  have free : IsProj list := .pi fun k => by cases k <;> simp only [Option.elim] <;> fun_prop
  rw [← Fintype.card_prod] at hR ⊢
  refine plantable_of_combination (ν := (noisy (unif (κ → Fam J R R)) noise).map list) ?_ (fun A hA => ?_)
    (Nat.zero_lt_of_lt hκ) (by rw [Fintype.card_option]; exact hκ) hR hq size
  · rw [Pseudorandom, ← uniform]
    exact Indist.map_proj looks free
  · simp only [noisy, Law.mem_support_bind, Law.mem_support_map] at hA
    obtain ⟨_, ⟨G, -, s, -, E, hE, rfl⟩, rfl⟩ := hA
    obtain ⟨A, B, hA, hB, arms⟩ := thin E hE
    refine ⟨fun k => k.elim 1 s, rfl, (((RankLE.submatrix hA id (j, ·)).add (RankLE.submatrix hB id (j, ·)).transpose).mono
      (two_mul _).ge).congr fun x y => Eq.trans ?_ (arms j x y)⟩
    simp only [Sum.elim_inr, combine, Finset.sum_apply, Fintype.sum_option, list, Option.elim, Pi.smul_apply, Pi.add_apply,
      one_smul, add_add_cancel_middle]

end BeyondAlekhnovich.MinRank
