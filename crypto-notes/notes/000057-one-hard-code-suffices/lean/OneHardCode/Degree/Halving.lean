import OneHardCode.Degree.Tables
import OneHardCode.Degree.Truncation
import OneHardCode.Degree.Mergeable

/-!
# Halving the degree (Lemmas 11.4 and 16.7)

A product of two polynomials of degree `d`, in two short secret strings, is replaced by one polynomial of degree `d` in a new
short string. The paper proves this twice, with different parameters. The steps are the same here:

1. Mask both strings by one syndrome. The product becomes a sum of few table entries, each addressed by the positions of `2d`
   errors.
2. Up to low rank, each table is a polynomial whose degree is a small fraction of the length of its address.
3. Such a polynomial has degree `d` in a short string of monomials in the positions.
-/

noncomputable section
namespace OneHardCode.Halving
open Complexity Cryptography Fintype Matrix
open scoped Kronecker

variable {S R 𝒯 Y M ι m V : Type} [Fintype R] [Fintype 𝒯] [Fintype Y] [Fintype ι] [Fintype V] [DecidableEq V]
  {d ω a : ℕ} {ε ρ : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem sum_kronecker (A : ι → Matrix m m F2) (B : Matrix V V F2) : (∑ i, A i) ⊗ₖ B = ∑ i, A i ⊗ₖ B :=
  map_sum (AddMonoidHom.mk' (fun A : Matrix m m F2 => A ⊗ₖ B) fun _ _ => add_kronecker _ _ _) A _

omit [Fintype V] [DecidableEq V] in
theorem kronecker_sum (A : Matrix m m F2) (B : ι → Matrix V V F2) : A ⊗ₖ (∑ i, B i) = ∑ i, A ⊗ₖ B i :=
  map_sum (AddMonoidHom.mk' (fun B : Matrix V V F2 => A ⊗ₖ B) fun _ _ => kronecker_add _ _ _) B _

/-- Step 2, for a sum of table entries. -/
theorem approximates_tables {T : Y → Y → Matrix V V F2} {θ : ℝ} (few : card 𝒯 * ρ ≤ θ)
    (low : ∀ (m : Type) [Fintype m] (f : Y → Matrix m m F2) (π),
      ((f π ⊗ₖ (1 : Matrix V V F2) + ∑ y, f y ⊗ₖ T π y).rank : ℝ) ≤ ρ * card m * card V)
    (table : 𝒯 → Y → ι → F2) (address : 𝒯 → Y) :
    Approximates θ (∑ t, table t (address t)) fun i => ∑ t, ∑ y, table t y i • T (address t) y := by
  intro m _ Γ
  have split : ∑ i, Γ i ⊗ₖ (∑ t, ∑ y, table t y i • T (address t) y) = ∑ t, ∑ y, codeword Γ (table t y) ⊗ₖ T (address t) y := by
    simp only [codeword_def, kronecker_sum, sum_kronecker, kronecker_smul, smul_kronecker]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  rw [split, codeword_sum, sum_kronecker, ← Finset.sum_add_distrib]
  refine (Nat.cast_le.2 (rank_sum_le _ _)).trans ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum fun t _ => low m (fun y => codeword Γ (table t y)) (address t)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  gcongr

/-- The three steps, for the set of the `d`-th tensor powers. -/
theorem mergeable {r : ℕ} {address : 𝒯 → S → Y} {T : Y → Y → Square ω} (pos : 0 < d)
    (tables : Hides ε fun (x : Option (Fin r ⊕ R) ⊕ Option (Fin r ⊕ R) → F2) (table : 𝒯 → Y → _ → F2) =>
      ∃ σ, tensorPow (Fin d ⊕ Fin d) x = ∑ t, table t (address t σ))
    (low : ∀ (m : Type) [Fintype m] (f : Y → Matrix m m F2) (π),
      ((f π ⊗ₖ (1 : Square ω) + ∑ y, f y ⊗ₖ T π y).rank : ℝ) ≤ ρ * card m * card (Fin (2 ^ ω)))
    (few : card 𝒯 * ρ ≤ 1 / 2 ^ a) {ξ : S → R → F2} (degree : ∀ t y u u', HasDegreeLEIn ξ (fun σ => T (address t σ) y u u') d) :
    Mergeable (Set.range (tensorPow (N := Option (Fin r ⊕ R)) (Fin d))) r ω a ε where
  linear := by
    choose L value using fun i => exists_form (v := fun (x : Str r) (o : Option (Fin r ⊕ R)) => o.elim 1 (Sum.elim x 0))
      ((HasDegreeLEIn.coord (some (.inl i))).mono pos) none fun _ => rfl
    exact ⟨fun κ i => L i κ, fun x => ⟨_, ⟨fun o => o.elim 1 (Sum.elim x 0), rfl⟩,
      funext fun i => (value i x).trans (by simp [codeword_def, Finset.sum_apply])⟩⟩
  merge := by
    let ξ' (σ : S) (o : Option (Fin r ⊕ R)) : F2 := o.elim 1 (Sum.elim 0 (ξ σ))
    have form (t y) : ∃ c : _ → Square ω, ∀ σ, T (address t σ) y = codeword c (tensorPow (Fin d) (ξ' σ)) := by
      choose c value using fun u u' => exists_form (v := ξ')
        ((degree t y u u').comp_affine (g := id) fun i => .coord (v := ξ') (some (.inr i))) none fun _ => rfl
      exact ⟨fun κ => of fun u u' => c u u' κ,
        fun σ => Matrix.ext fun u u' => (value u u' σ).trans (by simp [codeword_def, Matrix.sum_apply])⟩
    choose c value using form
    choose root power using fun ψ : Set.range (tensorPow (N := Option (Fin r ⊕ R)) (Fin d)) => ψ.2
    refine tables.map (fun ψ => Sum.elim (root ψ.1) (root ψ.2)) (fun table i κ => ∑ t, ∑ y, table t y (Sum.map i.1 i.2) • c t y κ)
      fun ψ table ⟨σ, eq⟩ => ⟨_, ⟨ξ' σ, rfl⟩, ?_⟩
    refine (congrArg₂ (Approximates _) (funext fun i => ?_) (funext fun i => ?_)).mp
      (approximates_tables few low (fun t y (i : (Fin d → _) × (Fin d → _)) => table t y (Sum.map i.1 i.2)) (address · σ))
    · have := congrFun eq (Sum.map i.1 i.2)
      rw [Finset.sum_apply] at this ⊢
      rw [← this, ← power ψ.1, ← power ψ.2]
      exact Fintype.prod_sum_type _
    · simp only [value, codeword_def, Finset.smul_sum]
      refine ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- Step 1 alone makes a tensor power sparse. -/
theorem sparsifiable {n u : ℕ} {address : 𝒯 → S → Y} (few : card 𝒯 ≤ u) (size : u * card Y ≤ n)
    (tables : Hides ε fun (x : M ⊕ M → F2) (table : 𝒯 → Y → _ → F2) =>
      ∃ σ, tensorPow (Fin d ⊕ Fin d) x = ∑ t, table t (address t σ)) :
    Sparsifiable (Set.range (tensorPow (N := M) (Fin d))) n u ε := by
  classical
  choose root power using fun ψ : Set.range (tensorPow (N := M) (Fin d)) => ψ.2
  refine ⟨𝒯 × Y, inferInstance, (card_prod _ _).trans_le ((Nat.mul_le_mul_right _ few).trans size),
    tables.map (fun ψ => Sum.elim (root ψ) 1) (fun table q κ => table q.1 q.2 (Sum.map κ κ))
      fun ψ table ⟨σ, eq⟩ => ⟨fun q => if address q.1 σ = q.2 then 1 else 0, ?_, funext fun κ => ?_⟩⟩
  · refine (Finset.card_le_card (t := Finset.univ.image fun t => (t, address t σ)) fun q hq => ?_).trans
      (Finset.card_image_le.trans few)
    exact Finset.mem_image.2 ⟨q.1, Finset.mem_univ _, Prod.ext rfl (by simpa using hq)⟩
  · simpa [← power ψ, tensorPow, Fintype.prod_sum_type, codeword_def, Finset.sum_apply, Fintype.sum_prod_type, ite_apply]
      using congrFun eq (Sum.map κ κ)

/-- The lemma at one size. There are `G` groups of `g` errors, the degree is `2G`, and a position has `3B` bits. -/
theorem exists_mergeable {G g B m k r S e : ℕ} (G0 : 0 < G) (g0 : 0 < g) (m0 : 0 < m) (B0 : 0 < B)
    (masks : Masks (2 ^ (2 * B)) (2 ^ B) (G * g) ε) (errors : G * g ≤ 2 ^ B)
    (truncates : Truncates ((Fin (2 * G) ⊕ Fin (2 * G)) × Fin (3 * B)) (Fin (2 ^ ω)) k 1 ρ) (low : k ≤ m * (4 * G)) (ρ0 : 0 ≤ ρ)
    (pieces : card (Small (Fin (3 * B)) m) ≤ 2 ^ S) (short : 2 * (r + G * (4 * (g * 2 ^ S)) ^ 8 + 1) ≤ 2 ^ B)
    (gain : ((4 * g) ^ (4 * G) : ℕ) * ρ ≤ 1 / 2 ^ a) (cost : 24 * (G * B) ≤ e) :
    ∃ (M : Type) (_ : Fintype M) (𝒮 : Set (M → F2)), card M ≤ 2 ^ e ∧ Mergeable 𝒮 r ω a (2 ^ e * ε) ∧
      Sparsifiable 𝒮 (2 ^ e) ((4 * g) ^ (4 * G)) (2 ^ e * ε) := by
  obtain ⟨T, degree, rank⟩ := truncates
  have factors : card (Fin (2 * G) ⊕ Fin (2 * G)) = 4 * G := by simp only [card_sum, card_fin]; omega
  have : Nonempty (Fin G × Fin g) := ⟨⟨0, G0⟩, ⟨0, g0⟩⟩
  -- There is one table for each set of `4G` errors.
  obtain ⟨𝒯, _, names, cover, few⟩ : ∃ (𝒯 : Type) (_ : Fintype 𝒯) (e : 𝒯 → Fin (2 * G) ⊕ Fin (2 * G) → Fin G × Fin g),
      CoversTuples e ∧ card 𝒯 ≤ (4 * g) ^ (4 * G) :=
    ⟨_, inferInstance, _, (exists_coversTuples _ _).choose_spec,
      (card_small_le_of_ratio g0 (by rw [factors, card_prod, card_fin, card_fin]; nlinarith)).trans_eq (congrArg _ factors)⟩
  -- The truncated tables have degree `2G` in the short string, and two such strings fit into one syndrome.
  obtain ⟨R, _, ξ, length, fewer⟩ : ∃ (R : Type) (_ : Fintype R) (ξ : (Fin G × Fin g → Fin (3 * B) → F2) → R → F2),
      card R ≤ G * (4 * (g * 2 ^ S)) ^ 8 ∧
      ∀ t y u u', HasDegreeLEIn ξ (fun σ => T (fun q => σ (names t q.1) q.2) y u u') (2 * G) := by
    refine ⟨_, inferInstance, shortString m, ?_, fun t y u u' => (degree_in_shortString (names t) (degree y u u') m0).mono ?_⟩
    · rw [card_prod, card_fin]
      refine Nat.mul_le_mul_left G (card_small_le_of_ratio (by positivity) ?_)
      rw [card_prod, card_fin]
      exact (Nat.mul_le_mul_left g pieces).trans (Nat.le_mul_of_pos_right _ (by norm_num))
    · have := Nat.div_le_of_le_mul low
      rw [factors, card_fin]
      omega
  have fits : card (Option (Fin r ⊕ R) ⊕ Option (Fin r ⊕ R)) ≤ 2 ^ B := by simp only [card_sum, card_option, card_fin]; omega
  have bound {x c : ℕ} (h : x ≤ 2 ^ c) (le : c ≤ 6 * B) : x ^ (4 * G) ≤ 2 ^ e :=
    (Nat.pow_le_pow_left h _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos (by nlinarith)))
  have tables := (Masks.tables (Bit := Fin (3 * B)) (masks.more_errors (w' := card (Fin G × Fin g)) (by simp)) fits
    (Nat.pow_lt_pow_right one_lt_two (by rw [card_fin]; omega)) cover).mono (ε' := 2 ^ e * ε) <| by
      refine mul_le_mul_of_nonneg_right (le_of_le_of_eq (Nat.cast_le.2 ?_) (show ((2 ^ e : ℕ) : ℝ) = _ by simp))
        (Hides.nonneg masks)
      rw [factors, card_prod, card_fin, card_fin, card_fin]
      refine Nat.succ_le_of_lt (lt_of_lt_of_le ?_
        (bound (x := 2 ^ B * (2 ^ (3 * B) * 2 ^ B) * 2) (c := 5 * B + 1) (le_of_eq (by ring)) (by omega)))
      rw [mul_pow _ 2]
      exact Nat.mul_lt_mul_of_le_of_lt (by gcongr) Nat.lt_two_pow_self (by positivity)
  refine ⟨_, inferInstance, _, ?_, mergeable (by omega) tables (fun m _ f π => rank m m f π (by simp))
    (le_trans (by gcongr) gain) fewer, sparsifiable few ?_ tables⟩
  · rw [card_fun, card_fin]
    rw [card_sum] at fits
    exact (Nat.pow_le_pow_right card_pos (by omega)).trans (bound (c := B) (by omega) (by omega))
  · rw [card_fun, card_prod, factors, card_fin, ZMod.card, mul_comm (4 * G), pow_mul 2, ← mul_pow]
    exact bound (c := 4 * B + 2) ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
      ((Nat.le_mul_of_pos_left g G0).trans errors))).trans_eq (by ring)) (by omega)

end OneHardCode.Halving
