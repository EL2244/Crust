import TestableCodes.Construction.Labels
import TestableCodes.Explicit.Basis
import TestableCodes.Explicit.Group

/-!
# Computing the labels

An eigenspace of `ℬ` is defined by one constraint of constant size at each element of `G`, so linear algebra finds a
basis of it. There is only a constant number of eigenspaces. We compute them all, and take one that is large enough.
-/

noncomputable section

namespace TestableCodes
open Complexity Submodule

variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r : ℕ} {δ : ℝ} (Λ : LocalCodes F r δ)

/-- The constraint at `g` reads the windows at `g` and the conjugates of `g`. -/
private abbrev Place (F : Type) [Field F] := WindowType × (Fin 3 → F) ⊕ Torus F

private def around {ν : ℕ} (g : G F ν) : Place F → G F ν := Sum.elim (fun p => p.1.point g p.2) (· • g)

/-- The constraint is the same for all `g` and all `ν`. -/
private theorem exists_local_constraint (χ : Torus F →* F) : ∃ S : Submodule F₂ (Place F → F),
    ∀ ν (f : G F ν → F), f ∈ Λ.eigenspace ν χ ↔ ∀ g, (fun i => f (around g i)) ∈ S := by
  let onWindow (k t) := (Λ.code k).comap (LinearMap.funLeft F F fun x => (.inl (t, x) : Place F))
  let symmetric (τ : Torus F) : Submodule F (Place F → F) :=
    LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ => F) (Sum.inr τ) - χ τ • LinearMap.proj (Sum.inr 1))
  let S := (⨅ k, onWindow k (.left k) ⊓ onWindow k (.right k)) ⊓ ⨅ τ, symmetric τ
  refine ⟨S.restrictScalars F₂, fun ν f => ?_⟩
  have right (k) : f ∈ Λ.right ν k ↔ ∀ g, (fun x => f ((heis k x)⁻¹ * g)) ∈ Λ.code k := by
    rw [Λ.mem_right, Λ.mem_left, inv_surjective.forall]
    simp only [mul_inv_rev, inv_inv]
  have eigen (τ g) : (fun i => f (around g i)) ∈ symmetric τ ↔ f (τ • g) = χ τ * f g := by
    simp [symmetric, around, sub_eq_zero]
  simp only [S, Λ.mem_eigenspace, Λ.mem_twoSided, right, restrictScalars_mem, mem_inf, mem_iInf, eigen]
  exact ⟨fun h g => ⟨fun k => ⟨(h.1 k).1 g, (h.1 k).2 g⟩, fun τ => h.2 τ g⟩,
    fun h => ⟨fun k => ⟨fun g => ((h g).1 k).1, fun g => ((h g).1 k).2⟩, fun τ g => (h g).2 τ⟩⟩

/-- A list that spans all the labels has at least `n` members. -/
theorem Labels.le_of_spans {Λ : LocalCodes F r δ} {ν n m : ℕ} (Z : Labels Λ ν n) {list : Fin m → G F ν → F}
    (spans : ∀ z, Z.label z ∈ span F₂ (.range list)) : n ≤ m := by
  have injective : Function.Injective (Z.label.codRestrict _ spans) := fun _ _ same =>
    Z.injective (congrArg Subtype.val same)
  simpa using (LinearMap.finrank_le_finrank_of_injective injective).trans (finrank_range_le_card _)

variable [Coded F] {α : Type} {e : α → Complexity.Tree} {ν : α → ℕ} (hν : PTime e ν) (hG : Listed e fun a => G F (ν a))
include hν hG

/-- A basis of each eigenspace can be computed in polynomial time. -/
theorem exists_eigenspace_basis (χ : Torus F →* F) :
    ∃ (n : α → ℕ) (basis : ∀ a, Fin (n a) → G F (ν a) → F), PTime e basis ∧ ∀ a, LinearIndependent F₂ (basis a) ∧
      ∀ f, f ∈ span F₂ (.range (basis a)) ↔ f ∈ Λ.eigenspace (ν a) χ := by
  classical
  obtain ⟨S, hS⟩ := exists_local_constraint Λ χ
  simp only [hS]
  refine exists_basis_of_local S (around := fun _ => around) hG (.lam hG (.pi_const ?_))
  rintro (⟨t, x⟩ | τ)
  exacts [ptime_point hν.weaken (.const t) .var (.const x), ptime_smul τ hν.weaken .var]

/-- **The labels of the basis vectors can be computed** in polynomial time. -/
theorem exists_computed_labels : ∃ (n : α → ℕ) (Z : ∀ a, Labels Λ (ν a) (n a)),
    PTime e fun a j => (Z a).label (Pi.single j 1) := by
  have : Finite (Torus F →* F) := .of_injective _ DFunLike.coe_injective
  let _ := numbered (Torus F →* F)
  -- For each character χ, compute a basis of its eigenspace. Let n χ be the dimension.
  choose n basis computed spec using exists_eigenspace_basis Λ hν hG
  have dimension (χ) : PTime e (n χ) := .of_listed_fin (computed χ).listed
  have dimensions : PTime (Complexity.ext e fun _ => Torus F →* F) fun p => n p.2 p.1 :=
    .constCases (fun χ => (dimension χ).weaken) .var
  -- One of the dimensions is large, and we find it by trying all characters.
  have exists_large (a) : ∃ χ, Fintype.card (G F (ν a)) ≤ Fintype.card F ^ 27 * n χ a := by
    obtain ⟨m, ⟨Z⟩⟩ := Λ.exists_labels (ν a)
    have le : m ≤ n Z.χ a := Z.le_of_spans fun z => ((spec _ a).2 _).2 (Z.range_eq.le ⟨z, rfl⟩)
    exact ⟨Z.χ, Z.rate.trans (Nat.mul_le_mul_left _ le)⟩
  obtain ⟨χ, found, large⟩ := PDec.exists_ptime (e := e) (.const _) (by ptime) exists_large
  have chosen := PTime.constCases (f := fun χ a => (⟨n χ a, basis χ a⟩ : Σ n, Fin n → G F (ν a) → F))
    (fun χ => .sigmaMk (δ := fun a n => Fin n → G F (ν a) → F) (dimension χ) (computed χ)) found
  -- The label of a position is the corresponding combination of that basis.
  let Z (a) : Labels Λ (ν a) (n (χ a) a) :=
    { χ := χ a
      label := Fintype.linearCombination F₂ (basis (χ a) a)
      injective := (spec _ a).1.fintypeLinearCombination_injective
      range_eq := Set.ext fun f => (mem_span_range_iff_exists_fun F₂).symm.trans ((spec _ a).2 f)
      rate := large a }
  exact ⟨_, Z, chosen.sigmaSnd.congr fun a => funext fun j => by simp [Z]⟩

end TestableCodes
