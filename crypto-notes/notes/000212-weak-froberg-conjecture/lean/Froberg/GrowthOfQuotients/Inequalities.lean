import Froberg.GrowthOfQuotients.AdmissibleModules
/-!
# Easy inequalities for the infima

These relations hold for every admissible module, and so for h and β. They include (9.1) and (9.2).
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]

section
variable {n : ℕ} {Λ : Type}

theorem beta_nonneg (S : Finset Λ) (d : Λ → ℕ) (D j : ℕ) (μ : ℝ) : 0 ≤ beta F n S d D j μ :=
  Real.sInf_nonneg fun _ ⟨_, _, _, h⟩ => h.nonneg

theorem beta_congr {S S' : Finset Λ} {d d' : Λ → ℕ} {D : ℕ}
    (h : ∀ Z : Admissible F n Λ, Z.quotient S d D = Z.quotient S' d' D) (j : ℕ) (μ : ℝ) :
    beta F n S d D j μ = beta F n S' d' D j μ := by
  unfold beta Admissible.DefectLE
  simp only [h]

theorem beta_antitone (S : Finset Λ) (d : Λ → ℕ) (D j : ℕ) {μ μ' : ℝ} (h0 : 0 ≤ μ) (h : μ ≤ μ') :
    beta F n S d D j μ' ≤ beta F n S d D j μ := le_of_small 1 fun δ hδ => by
  obtain ⟨Z, σ, _, hc⟩ := exists_defectLE_beta F n S d D j h0 hδ
  rw [mul_one]
  exact beta_le (hc.mono h le_rfl)

/-- An inequality between dimensions that holds for every admissible module passes to the infima. -/
theorem hInf_le_mul {S S' : Finset Λ} {d d' : Λ → ℕ} {D D' : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ Z : Admissible F n Λ, dim (Z.quotient S d D) ≤ C * dim (Z.quotient S' d' D')) :
    hInf F n S d D ≤ C * hInf F n S' d' D' := le_of_small C fun δ hδ => by
  obtain ⟨Z, close⟩ := exists_dim_le_hInf F n S' d' D' hδ
  exact hInf_le Z ((h Z).trans ((mul_le_mul_of_nonneg_left close hC).trans_eq (by ring)))

/-! ## The quotients of one module -/

/-- The quotient by the powers is a module over all the variables. -/
theorem Admissible.quotient_map (Z : Admissible F n Λ) {f : End F Z.M} (hf : f ∈ Z.maps) {S : Finset Λ} {d : Λ → ℕ}
    {D : ℕ} {m : Z.M} (hm : m ∈ Z.quotient S d D) : f m ∈ Z.quotient S d (D - 1) :=
  moduloPowers_map (fun l _ => Z.commuting.commute f hf _ (Z.y_mem l)) hm ((Z.commuting.lowers f hf).mem
    (Z.quotient_le S d D hm))

theorem Admissible.quotient_lowerBy (Z : Admissible F n Λ) {σ : Type} {v : σ → End F Z.M} (hv : ∀ q, v q ∈ Z.maps)
    {S : Finset Λ} {d : Λ → ℕ} {e j : ℕ} {P : Submodule F Z.M} (hP : P ≤ Z.quotient S d (e + j)) :
    lowerBy v j P ≤ Z.quotient S d e := by
  have := lowerBy_le (v := v) (fun a => Z.quotient S d (e + j - a)) hP (fun a q m hm =>
    Z.quotient_map (hv q) hm) j
  rwa [Nat.add_sub_cancel] at this

/-- A module that is generated in degree zero grows by at most the factor `n` from one degree to the next. -/
theorem Admissible.dim_le_mul (Z : Admissible F n Λ) {P Q : Submodule F Z.M} {s : ℕ} (hP : P ≤ Z.G (s + 1))
    [FiniteDimensional F Q] (h : ∀ m ∈ P, ∀ j, Z.x j m ∈ Q) : dim P ≤ n * dim Q := by
  rw [← dim_vectors_fin]
  exact dim_le_of_injective (LinearMap.pi Z.x) (fun m hm => mem_vectors.2 (h m hm)) fun m hm h0 =>
    Z.free.isGenerated.generated s m (hP hm) fun j => congrFun h0 j

variable [DecidableEq Λ]

theorem Admissible.mem_quotient (Z : Admissible F n Λ) {S : Finset Λ} {d : Λ → ℕ} {D : ℕ} {i : Λ} {m : Z.M}
    (h : m ∈ Z.quotient (S.erase i) d D) (hi : (Z.y i ^ d i) m = 0) : m ∈ Z.quotient S d D :=
  mem_moduloPowers.2 ⟨(mem_moduloPowers.1 h).1, fun l hl => by
    by_cases hli : l = i
    · rw [hli]
      exact hi
    · exact (mem_moduloPowers.1 h).2 l (Finset.mem_erase.2 ⟨hli, hl⟩)⟩

theorem Admissible.quotient_erase (Z : Admissible F n Λ) (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) (i : Λ) :
    Z.quotient S d D ≤ Z.quotient (S.erase i) d D := fun _ h =>
  mem_moduloPowers.2 ⟨(mem_moduloPowers.1 h).1, fun l hl =>
    (mem_moduloPowers.1 h).2 l (Finset.mem_of_mem_erase hl)⟩

theorem Admissible.quotient_update (Z : Admissible F n Λ) (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) (i : Λ) (a : ℕ) :
    Z.quotient (S.erase i) (Function.update d i a) D = Z.quotient (S.erase i) d D :=
  moduloPowers_congr _ fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

/-! ## The infima -/

/-- **Inequality (9.2).** Raising dᵢ and the degree by one multiplies the infimum by at most n + 1. -/
theorem hInf_raise (S : Finset Λ) (d : Λ → ℕ) (i : Λ) (s j : ℕ) (hj : 1 ≤ j) :
    hInf F n S (Function.update d i (j + 1)) (s + 1) ≤ (n + 1) * hInf F n S (Function.update d i j) s := by
  refine hInf_le_mul (add_nonneg (Nat.cast_nonneg _) zero_le_one) fun Z => ?_
  have lands : ∀ f ∈ Z.maps, ∀ m ∈ Z.quotient S (Function.update d i (j + 1)) (s + 1),
      (i ∈ S → (Z.y i ^ j) (f m) = 0) → f m ∈ Z.quotient S (Function.update d i j) s := by
    intro f hf m hm h
    have others : f m ∈ Z.quotient (S.erase i) (Function.update d i (j + 1)) s :=
      Z.quotient_erase _ _ _ i (Z.quotient_map hf hm)
    rw [Z.quotient_update, ← Z.quotient_update S d s i j] at others
    by_cases hi : i ∈ S
    · exact Z.mem_quotient others (by rw [Function.update_self]; exact h hi)
    · rwa [Finset.erase_eq_of_notMem hi] at others
  let T := Z.quotient S (Function.update d i (j + 1)) (s + 1)
  -- Split off the multiples of yᵢ. What remains is generated under the n variables xⱼ.
  have multiples := dim_le_add T (T ⊓ LinearMap.ker (Z.y i)) (Z.quotient S (Function.update d i j) s) (Z.y i)
    (fun m hm h => ⟨hm, h⟩) fun m hm => lands _ (Z.y_mem i) m hm fun hi => by
      have := (mem_moduloPowers.1 hm).2 i hi
      rwa [Function.update_self, pow_succ, End.mul_apply] at this
  have rest : dim (T ⊓ LinearMap.ker (Z.y i)) ≤ n * dim (Z.quotient S (Function.update d i j) s) :=
    Z.dim_le_mul (inf_le_left.trans (Z.quotient_le _ _ _)) fun m hm a => lands _ (Z.x_mem a) m hm.1 fun _ =>
      End.pow_map_zero_of_le hj <| by
        rw [pow_one, (Z.commuting.commute _ (Z.y_mem i) _ (Z.x_mem a)).apply_comm, LinearMap.mem_ker.1 hm.2, map_zero]
  linarith

end

variable (F) (n : ℕ) {Λ : Type}

theorem hInf_nonneg (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) : 0 ≤ hInf F n S d D :=
  beta_nonneg S d D 0 0

/-- With no powers, every module has the dimensions of S. -/
theorem hInf_empty (d : Λ → ℕ) (D : ℕ) : hInf F n (∅ : Finset Λ) d D = n.multichoose D := by
  have all (Z : Admissible F n Λ) : dim (Z.quotient ∅ d D) = n.multichoose D * Z.rank := by
    have : Z.quotient ∅ d D = Z.G D := le_antisymm (Z.quotient_le _ _ _) fun m hm =>
      mem_moduloPowers.2 ⟨hm, fun l hl => (Finset.notMem_empty l hl).elim⟩
    rw [this, Z.free.dim_eq, mul_comm, Admissible.rank]
  refine le_antisymm (hInf_le (Admissible.base F n Λ) (all _).le) (le_of_forall_pos_le_add fun δ hδ => ?_)
  obtain ⟨Z, close⟩ := exists_dim_le_hInf F n ∅ d D hδ
  exact le_of_mul_le_mul_right (all Z ▸ close) Z.rank_pos

/-- Only the degrees with indices in `S` matter. -/
theorem beta_degrees (S : Finset Λ) (d d' : Λ → ℕ) (D j : ℕ) (μ : ℝ) (h : ∀ l ∈ S, d l = d' l) :
    beta F n S d D j μ = beta F n S d' D j μ :=
  beta_congr (fun Z => moduloPowers_congr _ fun l hl => by rw [h l hl]) j μ

/-- A power of degree greater than `D` has no effect in degree `D`. -/
theorem beta_drop [DecidableEq Λ] (S : Finset Λ) (d : Λ → ℕ) (i : Λ) (D j : ℕ) (μ : ℝ) (h : D < d i) :
    beta F n S d D j μ = beta F n (S.erase i) d D j μ :=
  beta_congr (fun Z => le_antisymm (Z.quotient_erase S d D i) fun m hm =>
    Z.mem_quotient hm ((Z.commuting.lowers _ (Z.y_mem i)).pow_eq_zero h (Z.quotient_le _ _ _ hm))) j μ

theorem hInf_drop [DecidableEq Λ] (S : Finset Λ) (d : Λ → ℕ) (i : Λ) (D : ℕ) (h : D < d i) :
    hInf F n S d D = hInf F n (S.erase i) d D :=
  beta_drop F n S d i D 0 0 h

/-- From a degree to itself, nothing grows. -/
theorem beta_same_degree (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) : beta F n S d D 0 1 = 0 :=
  le_antisymm
    (beta_le (Z := Admissible.base F n Λ) (σ := Empty) ⟨fun q => q.elim, fun q => q.elim, fun P _ => by
      rw [lowerBy_zero, one_mul, zero_mul, add_zero]⟩) (beta_nonneg _ _ _ _ _)

/-- One more power can only make the quotient smaller. -/
theorem hInf_le_erase [DecidableEq Λ] (S : Finset Λ) (d : Λ → ℕ) (i : Λ) (D : ℕ) :
    hInf F n S d D ≤ hInf F n (S.erase i) d D :=
  (hInf_le_mul zero_le_one fun Z =>
    (dim_mono (Z.quotient_erase S d D i)).trans (one_mul _).ge).trans (one_mul _).le

/-- **Inequality (9.1).** A quotient is generated in degree zero, so hₑ₊₁ ≤ n hₑ. -/
theorem hInf_succ_le (S : Finset Λ) (d : Λ → ℕ) (e : ℕ) : hInf F n S d (e + 1) ≤ n * hInf F n S d e :=
  hInf_le_mul (Nat.cast_nonneg _) fun Z =>
    Z.dim_le_mul (Z.quotient_le _ _ _) fun _ hm j => Z.quotient_map (Z.x_mem j) hm

end Froberg.Dual
