import PermutedCodes.FunctionField.Zeros

/-!
# Divisors and their Riemann–Roch spaces

Asking a function to vanish to one more order at a place `P` imposes at most `deg P` linear conditions. Since a function
with a zero also has a pole, it follows that `L(G)` has finite dimension (Stichtenoth, Section 1.4).
-/

noncomputable section

namespace PermutedCodes

open Finset Module

variable {K F : Type} [Field K] [Field F] [Algebra K F] {G H : Divisor K F} {f g : F}

/-! ## Degrees -/

@[simp] theorem deg_single (P : Place K F) (n : ℤ) : deg (Finsupp.single P n) = n * P.degree := Finsupp.weight_single ..

theorem deg_nonneg (h : 0 ≤ G) : 0 ≤ deg G := Finsupp.sum_nonneg fun P _ => mul_nonneg (h P) (Int.natCast_nonneg P.degree)

theorem deg_mono (h : G ≤ H) : deg G ≤ deg H := by simpa using deg_nonneg (sub_nonneg.2 h)

/-- One place contributes at most the whole degree of an effective divisor. -/
theorem mul_degree_le_deg (effective : 0 ≤ G) (P : Place K F) : G P * P.degree ≤ deg G :=
  deg_single P (G P) ▸ deg_mono fun Q => by by_cases same : P = Q <;> simp [same, show 0 ≤ G Q from effective Q]

/-! ## Riemann–Roch spaces -/

theorem mem_riemannRoch : f ∈ riemannRoch G ↔ ∀ P : Place K F, f ∈ P.atLeast (-G P) := Submodule.mem_iInf _

theorem riemannRoch_mono (h : G ≤ H) : riemannRoch G ≤ riemannRoch H := fun _ hf =>
  mem_riemannRoch.2 fun P => Place.mem_of_le (mem_riemannRoch.1 hf P) (neg_le_neg (h P))

/-- Degrees add under multiplication. -/
theorem mul_mem_riemannRoch (hf : f ∈ riemannRoch G) (hg : g ∈ riemannRoch H) : f * g ∈ riemannRoch (G + H) :=
  mem_riemannRoch.2 fun P => by
    rw [Finsupp.add_apply, neg_add]
    exact Place.mul_mem (mem_riemannRoch.1 hf P) (mem_riemannRoch.1 hg P)

/-! ## The cost of local conditions -/

variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]

theorem le_deg (effective : 0 ≤ G) (P : Place K F) : G P ≤ deg G :=
  (le_mul_of_one_le_right (effective P) (by have := P.degree_pos; omega)).trans (mul_degree_le_deg effective P)

theorem Place.finrank_le_one_more (P : Place K F) {M : Type} [AddCommGroup M] [Module K M] (V : Submodule K M)
    [FiniteDimensional K V] (φ : M →ₗ[K] F) {n : ℤ} (h : ∀ v ∈ V, φ v ∈ P.atLeast n) :
    finrank K V ≤ finrank K ↥(V ⊓ (P.atLeast (n + 1)).comap φ) + P.degree := by
  obtain ⟨t, t0, ht⟩ := P.exists_ord_eq (-n)
  let leading : V →ₗ[K] _ := P.residue ∘ₗ (LinearMap.mulLeft K t ∘ₗ φ).restrict (q := P.atLeast 0) fun v hv =>
    (mul_mem_iff t0).2 (by simpa [ht] using h v hv)
  have kernel : LinearMap.ker leading = ((P.atLeast (n + 1)).comap φ).comap V.subtype := by
    ext v
    exact P.residue_eq_zero.trans ((mul_mem_iff (g := φ v) t0).trans (by simp [ht, add_comm]))
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq, ← kernel,
    ← leading.finrank_range_add_finrank_ker, add_comm]
  exact Nat.add_le_add_left (Submodule.finrank_le _) _

/-- Raising the order of `φ P v` at each place `P` by `W P` imposes at most `deg W` linear conditions on `v`. -/
theorem finrank_le_local_conditions {M : Type} [AddCommGroup M] [Module K M] (V : Submodule K M) [FiniteDimensional K V]
    (φ : Place K F → M →ₗ[K] F) (n : Place K F → ℤ) (W : Divisor K F) (hW : 0 ≤ W)
    (h : ∀ v ∈ V, ∀ P, φ P v ∈ P.atLeast (n P)) :
    (finrank K V : ℤ) ≤ finrank K ↥(V ⊓ ⨅ P : Place K F, (P.atLeast (n P + W P)).comap (φ P)) + deg W := by
  classical
  let U (W : Divisor K F) := V ⊓ ⨅ P : Place K F, (P.atLeast (n P + W P)).comap (φ P)
  have mem {W v} : v ∈ U W ↔ v ∈ V ∧ ∀ P : Place K F, φ P v ∈ P.atLeast (n P + W P) := by simp [U, Submodule.mem_iInf]
  show (finrank K V : ℤ) ≤ finrank K (U W) + deg W
  induction W using (InvImage.wf (fun W : Divisor K F => (deg W).toNat) wellFounded_lt).induction with | _ W ih
  by_cases zero : W = 0
  · subst zero
    simpa using Submodule.finrank_mono (s := V) (t := U 0) fun v hv => mem.2 ⟨hv, by simpa using h v hv⟩
  obtain ⟨P, hP : W P ≠ 0⟩ := Finsupp.ne_iff.1 zero
  obtain ⟨W, effective, rfl⟩ : ∃ W' : Divisor K F, 0 ≤ W' ∧ W = W' + Finsupp.single P 1 := by
    refine ⟨W - Finsupp.single P 1, fun Q => ?_, (sub_add_cancel _ _).symm⟩
    have : 0 ≤ W Q := hW Q
    rw [Finsupp.zero_apply, Finsupp.sub_apply, Finsupp.single_apply]
    grind
  have before := ih W (by have := deg_nonneg effective; have := P.degree_pos; simp [InvImage]; omega) effective
  have step := P.finrank_le_one_more (U W) (φ P) fun v hv => (mem.1 hv).2 P
  have after : U W ⊓ (P.atLeast (n P + W P + 1)).comap (φ P) ≤ U (W + Finsupp.single P 1) := fun v ⟨hv, hP⟩ => by
    refine mem.2 ⟨(mem.1 hv).1, fun Q => ?_⟩
    obtain rfl | ne := eq_or_ne P Q
    · simpa [add_assoc] using hP
    · simpa [ne] using (mem.1 hv).2 Q
  have := Submodule.finrank_mono after
  rw [map_add, deg_single]
  omega

theorem finrank_le_inf_riemannRoch (V : Submodule K F) [FiniteDimensional K V] (hV : V ≤ riemannRoch G)
    (le : H ≤ G) : (finrank K V : ℤ) ≤ finrank K ↥(V ⊓ riemannRoch H) + (deg G - deg H) := by
  have eq : riemannRoch H = ⨅ P : Place K F, (P.atLeast (-G P + (G - H) P)).comap .id :=
    congrArg iInf (funext fun P => congrArg P.atLeast (by rw [Finsupp.sub_apply]; omega))
  rw [eq, ← map_sub]
  exact finrank_le_local_conditions V (fun _ => .id) _ _ (sub_nonneg.2 le) fun v hv => mem_riemannRoch.1 (hV hv)

/-! ## Finite dimension -/

theorem finrank_le_deg_add (P : Place K F) (V : Submodule K F) [FiniteDimensional K V] (hV : V ≤ riemannRoch G)
    (effective : 0 ≤ G) : (finrank K V : ℤ) ≤ deg G + P.degree := by
  classical
  have nonpos (Q) : Finsupp.single P (-1 : ℤ) Q ≤ 0 := by rw [Finsupp.single_apply]; split_ifs <;> omega
  -- A function that vanishes at `P` has a pole somewhere.
  have trivial : V ⊓ riemannRoch (Finsupp.single P (-1)) = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf => by
    by_contra f0
    have ord (Q) := Place.le_ord (mem_riemannRoch.1 hf.2 Q) f0
    obtain ⟨Q, pole⟩ :=
      exists_pole (P.transcendental (f := f) (by have := ord P; rw [Finsupp.single_eq_same] at this; omega))
    have := ord Q
    have := nonpos Q
    omega
  simpa [Submodule.finrank_eq_zero.2 trivial] using finrank_le_inf_riemannRoch V hV fun Q => (nonpos Q).trans (effective Q)

instance finiteDimensional_riemannRoch (G : Divisor K F) : FiniteDimensional K (riemannRoch G) := by
  obtain ⟨P⟩ : Nonempty (Place K F) := inferInstance
  refine finiteDimensional_of_bounded (deg G⁺ + P.degree).toNat fun d v hv => ?_
  have := FiniteDimensional.span_of_finite K (Set.finite_range ((riemannRoch G).subtype ∘ v))
  have := finrank_le_deg_add P (Submodule.span K (Set.range ((riemannRoch G).subtype ∘ v)))
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => riemannRoch_mono (le_posPart G) (v j).2)) (posPart_nonneg G)
  rw [finrank_span_eq_card (hv.map' _ (Submodule.ker_subtype _)), Fintype.card_fin] at this
  omega

end PermutedCodes
