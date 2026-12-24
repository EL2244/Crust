import RankBarrier.Background.Monomials
import RankBarrier.Tools.TwoOrders

/-!
# Tuples of forms, indexed by monomials in auxiliary variables

A *tuple* is a polynomial in auxiliary variables `y₁, …, y_m` that commute with everything. Its coefficients, the entries
of the tuple, lie in an algebra `A` that need not be commutative. The paper's space `Y_k ⊗ S` is `tuples m k S`, so that
`E_e = tuples m 4 S_e` and `E'_e = tuples m 2 S_e`.

The point of tuples is an imbalance. Exchanging the `y`-variables of two factors costs only `2m` in the rank ratio
(`Splitting.exchange_auxiliary`), whereas one tuple of degree four holds about `m²/12` tuples of degree two (`Packing`).
-/

noncomputable section

namespace RankBarrier

open AddMonoidAlgebra
open MvPolynomial (monomialsOfDegree card_monomialsOfDegree)

/-- Polynomials in `y₁, …, y_m` with coefficients in `A`. -/
abbrev Tuple (m : ℕ) (A : Type) [Ring A] := AddMonoidAlgebra A (Fin m →₀ ℕ)

variable {F A : Type} [Field F] [Ring A] [Algebra F A] {m k l : ℕ} {S S' S'' : Submodule F A} {P Q : Tuple m A}
  {μ ν : Fin m →₀ ℕ} {a : A}

/-- The space `Y_k ⊗ S` of forms of degree `k` in `y` with coefficients in `S`. -/
def tuples (m k : ℕ) (S : Submodule F A) : Submodule F (Tuple m A) where
  carrier := {P | (∀ μ, P.coeff μ ∈ S) ∧ ∀ μ ∉ monomialsOfDegree (Fin m) k, P.coeff μ = 0}
  zero_mem' := ⟨fun _ => S.zero_mem, fun _ _ => rfl⟩
  add_mem' {P Q} hP hQ := ⟨fun μ => S.add_mem (hP.1 μ) (hQ.1 μ), fun μ h => by simp [hP.2 μ h, hQ.2 μ h]⟩
  smul_mem' c P hP := ⟨fun μ => S.smul_mem c (hP.1 μ), fun μ h => by simp [hP.2 μ h]⟩

variable (F) in
/-- The entry of a tuple at the monomial `μ`, as a linear map. -/
def Tuple.entry (μ : Fin m →₀ ℕ) : Tuple m A →ₗ[F] A := Finsupp.lapply μ ∘ₗ (coeffLinearEquiv F).toLinearMap

@[simp] theorem Tuple.entry_apply : Tuple.entry F μ P = P.coeff μ := rfl

theorem coeff_mem_of_mem_tuples (h : P ∈ tuples m k S) (μ : Fin m →₀ ℕ) : P.coeff μ ∈ S := h.1 μ

theorem single_mem_tuples (hμ : μ ∈ monomialsOfDegree (Fin m) k) (ha : a ∈ S) : single μ a ∈ tuples m k S := by
  classical
  refine ⟨fun ν => ?_, fun ν hν => ?_⟩ <;> rw [coeff_single, Finsupp.single_apply]
  · split
    exacts [ha, S.zero_mem]
  · exact ite_eq_right fun e : μ = ν => hν (e ▸ hμ)

/-- A tuple is the sum of its entries, each with its monomial. -/
theorem sum_single_of_mem_tuples (h : P ∈ tuples m k S) : ∑ μ ∈ monomialsOfDegree (Fin m) k, single μ (P.coeff μ) = P := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
  rw [← Tuple.entry_apply (F := F), map_sum]
  simp only [Tuple.entry_apply, coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  exact ite_eq_left_iff.2 fun hν => (h.2 ν hν).symm

/-- `Y_k ⊗ S` is spanned by the monomials in `y` times the elements of a spanning set of `S`. -/
theorem tuples_le {s : Set A} (span : S ≤ .span F s) {T : Submodule F (Tuple m A)}
    (h : ∀ μ ∈ monomialsOfDegree (Fin m) k, ∀ a ∈ s, single μ a ∈ T) : tuples m k S ≤ T := fun _ hP =>
  sum_single_of_mem_tuples hP ▸ T.sum_mem fun μ hμ =>
    (Submodule.span_le (p := T.comap (lsingle μ))).2 (h μ hμ) (span (hP.1 μ))

/-- Two linear maps that agree on these spanning elements agree on `Y_k ⊗ S`. -/
theorem tuples_ext {V : Type} [AddCommGroup V] [Module F V] {s : Set A} (span : S ≤ .span F s) (φ ψ : Tuple m A →ₗ[F] V)
    (h : ∀ μ ∈ monomialsOfDegree (Fin m) k, ∀ a ∈ s, φ (single μ a) = ψ (single μ a)) (hP : P ∈ tuples m k S) : φ P = ψ P :=
  sub_eq_zero.1 (tuples_le span (T := LinearMap.ker (φ - ψ)) (fun μ hμ a ha => sub_eq_zero.2 (h μ hμ a ha)) hP)

instance [FiniteDimensional F S] : FiniteDimensional F (tuples m k S) := by
  obtain ⟨b, -, hb⟩ := S.exists_linearIndependent_span_eq rfl
  have := FiniteDimensional.span_of_finite F
    (Set.finite_range fun x : monomialsOfDegree (Fin m) k × Fin _ => (single x.1.1 (b x.2) : Tuple m A))
  refine Submodule.finiteDimensional_of_le (S₂ := .span F (Set.range
    fun x : monomialsOfDegree (Fin m) k × Fin _ => (single x.1.1 (b x.2) : Tuple m A))) (tuples_le hb.ge ?_)
  rintro μ hμ _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨(⟨μ, hμ⟩, i), rfl⟩

/-- The product of two tuples, entry by entry. -/
theorem mul_eq_sum_of_mem_tuples (hP : P ∈ tuples m k S) (hQ : Q ∈ tuples m l S') : P * Q =
    ∑ μ ∈ monomialsOfDegree (Fin m) k, ∑ ν ∈ monomialsOfDegree (Fin m) l, single (μ + ν) (P.coeff μ * Q.coeff ν) := by
  conv_lhs => rw [← sum_single_of_mem_tuples hP, ← sum_single_of_mem_tuples hQ, Finset.sum_mul_sum]
  simp only [single_mul_single]

theorem mul_mem_tuples (hP : P ∈ tuples m k S) (hQ : Q ∈ tuples m l S') (mul : ∀ a ∈ S, ∀ b ∈ S', a * b ∈ S'') :
    P * Q ∈ tuples m (k + l) S'' :=
  mul_eq_sum_of_mem_tuples hP hQ ▸ Submodule.sum_mem _ fun μ hμ => Submodule.sum_mem _ fun ν hν =>
    single_mem_tuples (add_mem_monomialsOfDegree hμ hν) (mul _ (hP.1 μ) _ (hQ.1 ν))

/-! ## Exchanging the auxiliary variables -/

/-- After a compression of cost `2mr`, each part of a splitting of `Ψ(PQ)` sees only the product of the two monomials in
`y`, and not how it is factored. -/
theorem Splitting.exchange_auxiliary [Infinite F] {p q r : ℕ} {Ψ : Tuple m A → Matrix (Fin p) (Fin q) F}
    (M : Splitting r (tuples m k S) (tuples m l S') fun P Q => Ψ (P * Q)) :
    ∃ Z, IsCompression (2 * m * r) Z ∧ ∀ s, ∀ a ∈ S, ∀ b ∈ S', ∀ μ ∈ monomialsOfDegree (Fin m) k,
      ∀ ν ∈ monomialsOfDegree (Fin m) l, ∀ μ' ∈ monomialsOfDegree (Fin m) k, ∀ ν', μ + ν = μ' + ν' →
        Z (M.part s (single μ a) (single ν b)) = Z (M.part s (single μ' a) (single ν' b)) := by
  let y (i : Fin m) : Tuple m A →ₗ[F] Tuple m A := LinearMap.mulRight F (single (.single i 1) 1)
  have y_single (i μ) (a : A) : y i (single μ a) = single (.single i 1 + μ) a := by
    simp [y, single_mul_single, add_comm]
  obtain ⟨Z, hZ, exchange⟩ := M.exchange (⨅ i, (tuples m k S).comap (y i)) y fun i g hg => Submodule.mem_iInf _ |>.1 hg i
  refine ⟨Z, by simpa using hZ, fun s a ha b hb μ hμ ν hν μ' hμ' ν' =>
    eq_of_exchange (fun μ ν => Z (M.part s (single μ a) (single ν b))) (fun i j μ ν hμ hν => ?_) hμ hν hμ'⟩
  rw [← y_single i μ, ← y_single j μ]
  refine exchange i j _ (single_mem_tuples hν hb) _ (single_mem_tuples (replace_mem_monomialsOfDegree hν i) hb)
    (fun g _ => congrArg Ψ ?_) s _ (Submodule.mem_iInf _ |>.2 fun i' => ?_)
  · simp only [y, LinearMap.mulRight_apply, mul_assoc, single_mul_single, add_left_comm]
  · rw [Submodule.mem_comap, y_single]
    exact single_mem_tuples (replace_mem_monomialsOfDegree hμ i') ha

/-! ## Many tuples of degree two inside one of degree four -/

/-- Disjoint sets of monomials of degree four, one for each `j : J`, each a copy of the monomials of degree two. -/
structure Packing (m : ℕ) (J : Type) where
  slot : J × monomialsOfDegree (Fin m) 2 ↪ monomialsOfDegree (Fin m) 4

theorem card_quadratic_monomials (m : ℕ) : 2 * (monomialsOfDegree (Fin m) 2).card = (m + 1) * m := by
  have := Nat.add_one_mul_choose_eq m 1
  simp_all [card_monomialsOfDegree, mul_comm]

/-- `dim Y₄ / dim Y₂ = (m + 2)(m + 3) / 12`. -/
theorem card_quartic_monomials (m : ℕ) :
    12 * (monomialsOfDegree (Fin m) 4).card = (m + 2) * (m + 3) * (monomialsOfDegree (Fin m) 2).card := by
  have three := Nat.add_one_mul_choose_eq (m + 1) 2
  have four := Nat.add_one_mul_choose_eq (m + 2) 3
  simp only [card_monomialsOfDegree, Fintype.card_fin]
  change 12 * (m + 3).choose 4 = (m + 2) * (m + 3) * (m + 1).choose 2
  change (m + 2) * (m + 1).choose 2 = (m + 2).choose 3 * 3 at three
  change (m + 3) * (m + 2).choose 3 = (m + 3).choose 4 * 4 at four
  grind

namespace Packing

variable {J : Type} (π : Packing m J)

theorem nonempty [Fintype J] (room : 12 * Fintype.card J ≤ (m + 2) * (m + 3)) : Nonempty (Packing m J) := by
  refine (Function.Embedding.nonempty_of_card_le ?_).map Packing.mk
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, ← Nat.mul_le_mul_left_iff (by omega : 0 < 12),
    card_quartic_monomials, ← mul_assoc]
  exact Nat.mul_le_mul_right _ room

variable (F) in
/-- The coordinate projection `π_j`. It discards the monomials outside the `j`-th set, and renames those inside it. -/
def proj (j : J) : Tuple m A →ₗ[F] Tuple m A :=
  ∑ μ : monomialsOfDegree (Fin m) 2, lsingle μ.1 ∘ₗ Tuple.entry F (π.slot (j, μ)).1

variable (F) in
/-- Store a tuple of degree two in the `j`-th set of monomials. -/
def store (j : J) : Tuple m A →ₗ[F] Tuple m A :=
  ∑ μ : monomialsOfDegree (Fin m) 2, lsingle (π.slot (j, μ)).1 ∘ₗ Tuple.entry F μ.1

theorem proj_apply (j : J) (P : Tuple m A) :
    π.proj F j P = ∑ μ : monomialsOfDegree (Fin m) 2, single μ.1 (P.coeff (π.slot (j, μ)).1) := by
  simp [proj, LinearMap.sum_apply]

theorem store_apply (j : J) (P : Tuple m A) :
    π.store F j P = ∑ μ : monomialsOfDegree (Fin m) 2, single (π.slot (j, μ)).1 (P.coeff μ.1) := by
  simp [store, LinearMap.sum_apply]

theorem proj_mem (j : J) (h : P ∈ tuples m k S) : π.proj F j P ∈ tuples m 2 S :=
  π.proj_apply (F := F) j P ▸ Submodule.sum_mem _ fun μ _ => single_mem_tuples μ.2 (h.1 _)

theorem store_mem (j : J) (h : P ∈ tuples m k S) : π.store F j P ∈ tuples m 4 S :=
  π.store_apply (F := F) j P ▸ Submodule.sum_mem _ fun μ _ => single_mem_tuples (π.slot (j, μ)).2 (h.1 _)

/-- Each projection reads what was stored in its own set, and nothing of what was stored in the others. -/
theorem proj_store [DecidableEq J] (j j' : J) (h : P ∈ tuples m 2 S) :
    π.proj F j (π.store F j' P) = if j = j' then P else 0 := by
  classical
  have read (μ : monomialsOfDegree (Fin m) 2) :
      (π.store F j' P).coeff (π.slot (j, μ)).1 = if j = j' then P.coeff μ.1 else 0 := by
    rw [← Tuple.entry_apply (F := F), store_apply, map_sum]
    simp only [Tuple.entry_apply, coeff_single, Finsupp.single_apply, Subtype.val_inj, π.slot.injective.eq_iff,
      Prod.mk.injEq, eq_comm (a := j')]
    by_cases e : j = j' <;> simp [e]
  simp only [proj_apply, read]
  split
  · exact (Finset.sum_coe_sort _ fun μ => single μ (P.coeff μ)).trans (sum_single_of_mem_tuples h)
  · simp

/-- The projections together map `Y₄ ⊗ S` onto all `J`-indexed families in `Y₂ ⊗ S`. -/
theorem exists_proj_eq [Fintype J] {Ps : J → Tuple m A} (h : ∀ j, Ps j ∈ tuples m 2 S) :
    ∃ P ∈ tuples m 4 S, ∀ j, π.proj F j P = Ps j := by
  classical
  refine ⟨∑ j, π.store F j (Ps j), Submodule.sum_mem _ fun j _ => π.store_mem j (h j), fun j => ?_⟩
  simp [map_sum, fun j' => π.proj_store j j' (h j')]

end Packing

end RankBarrier
