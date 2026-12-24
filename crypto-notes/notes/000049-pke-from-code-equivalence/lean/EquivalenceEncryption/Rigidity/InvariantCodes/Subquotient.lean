import EquivalenceEncryption.Rigidity.Modules.CyclicQuotients
import Shared.Algebra.QuadraticSpaces.Basic

/-! # From `V` to `⟨v⟩ᗮ / ⟨v⟩` (Lemma 10.6)

Here `V` has a non-degenerate symmetric form, and the adjoint of the operator `A` is `ε A`. In the application `ε = ±1`. An
invariant self-dual subspace that contains `v` contains `⟨v⟩`, and so comes from an invariant self-dual subspace of
`⟨v⟩ᗮ / ⟨v⟩`. -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Module Polynomial Finset QuadraticSpace
open scoped Classical
variable {F U V Q : Type} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] [AddCommGroup Q] [Module F Q]
  {A A' : V →ₗ[F] V} {B : U →ₗ[F] U} {R : Q →ₗ[F] Q} {ι : U →ₗ[F] V} {q : U →ₗ[F] Q} {ε : F} {u : U} {v : V}

/-! ## Adjoints -/

theorem cyclic_smul (hε : ε ≠ 0) (A : V →ₗ[F] V) (v : V) : cyclic (ε • A) v = cyclic A v := by
  simp only [cyclic, End.mem_invtSubmodule_iff_forall_mem_of_mem, LinearMap.smul_apply, Submodule.smul_mem_iff _ hε]

theorem homImages_smul (hε : ε ≠ 0) (A : V →ₗ[F] V) (v : V) : homImages (ε • A) (ε • A) v = homImages A A v :=
  congrArg (Submodule.map _) <| Submodule.ext fun τ => by
    simp only [mem_Hom, LinearMap.smul_apply, map_smul, (smul_right_injective V hε).eq_iff]

variable [QuadraticSpace F V]

/-- The operator `A'` is the adjoint of `A`, for the form of the space. -/
abbrev AreAdjoint (A A' : V →ₗ[F] V) : Prop := LinearMap.IsAdjointPair form form A A'

protected theorem AreAdjoint.aeval (h : AreAdjoint A A') (f : F[X]) : AreAdjoint (aeval A f) (aeval A' f) := by
  induction f using Polynomial.induction_on with
  | C a => exact fun x y => by simp only [aeval_C_apply, map_smul, LinearMap.smul_apply]
  | add f g hf hg => exact fun x y => by simp [hf x y, hg x y]
  | monomial n a ih =>
    intro x y
    rw [pow_succ, ← mul_assoc, aeval_mul_apply, ih, aeval_X, h, mul_comm _ X, aeval_mul_apply X, aeval_X]

theorem AreAdjoint.ker_eq (h : AreAdjoint A A') : LinearMap.ker A = (LinearMap.range A').ortho := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_ortho']
  refine ⟨?_, fun zero => nondegenerate _ fun y => (h x y).trans (zero _ ⟨y, rfl⟩)⟩
  rintro zero _ ⟨y, rfl⟩
  simp [← h x y, zero]

theorem AreAdjoint.nullity_eq [FiniteDimensional F V] (h : AreAdjoint A A') (f : F[X]) : nullity A' f = nullity A f := by
  have sum := (LinearMap.range (aeval A' f)).finrank_add_finrank_ortho
  rw [← (h.aeval f).ker_eq] at sum
  exact Nat.add_left_cancel ((rank_add_nullity A' f).trans sum.symm)

/-! ## Invariant self-dual subspaces -/

/-- A self-dual subspace that `A` preserves. -/
structure IsInvariantCode (A : V →ₗ[F] V) (C : Submodule F V) : Prop where
  selfDual : C.SelfDual
  invariant : C ∈ End.invtSubmodule A

/-- The number of self-dual subspaces that `A` preserves. -/
def invariantCount (A : V →ₗ[F] V) : ℕ := Nat.card {C // IsInvariantCode A C}

theorem IsInvariantCode.le_ortho {C : Submodule F V} (h : IsInvariantCode A C) (mem : v ∈ C) : C ≤ (cyclic A v).ortho :=
  h.selfDual.le.trans (Submodule.ortho_anti (cyclic_le mem h.invariant))

/-! ## The submodule `⟨v⟩ᗮ` and its quotient -/

/-- The map `ι` presents `(U, B)` as the submodule `⟨v⟩ᗮ`. -/
structure IsComplement (A : V →ₗ[F] V) (v : V) (B : U →ₗ[F] U) (ι : U →ₗ[F] V) : Prop where
  injective : Function.Injective ι
  hom : ι ∈ Hom B A
  range : LinearMap.range ι = (cyclic A v).ortho

namespace IsComplement

theorem mem_cyclic_iff (h : IsComplement A v B ι) {x : U} : x ∈ cyclic B u ↔ ι x ∈ cyclic A (ι u) := by
  simp [← map_cyclic h.hom, h.injective.eq_iff]

theorem finrank_cyclic (h : IsComplement A v B ι) (u : U) : finrank F (cyclic B u) = finrank F (cyclic A (ι u)) := by
  rw [← map_cyclic h.hom, Submodule.finrank_map_of_injective h.injective]

/-- The invariant codes that contain `v = ι u` give distinct invariant codes in `⟨v⟩ᗮ / ⟨v⟩`. -/
theorem card_le [QuadraticSpace F Q] [Finite Q] (h : IsComplement A (ι u) B ι) (quotient : IsQuotient B u R q)
    (isometric : ∀ x y, form (q x) (q y) = form (ι x) (ι y)) :
    Nat.card {C // IsInvariantCode A C ∧ ι u ∈ C} ≤ invariantCount R := by
  let image (C : {C // IsInvariantCode A C ∧ ι u ∈ C}) : Submodule F Q := (C.val.comap ι).map q
  have mem (C) (x : U) : q x ∈ image C ↔ ι x ∈ C.val := SetLike.ext_iff.1 (Submodule.comap_map_eq_self (p := C.val.comap ι)
    fun y hy => cyclic_le C.2.2 C.2.1.invariant (h.mem_cyclic_iff.1 (quotient.eq_zero_iff.1 hy))) x
  have lift (C : {C // IsInvariantCode A C ∧ ι u ∈ C}) : C.val ≤ LinearMap.range ι := h.range ▸ C.2.1.le_ortho C.2.2
  have code (C) : IsInvariantCode R (image C) := by
    refine ⟨Submodule.ext (quotient.surjective.forall.2 fun x => ?_), quotient.surjective.forall.2 fun x => ?_⟩
    · rw [mem, Submodule.mem_ortho, quotient.surjective.forall, C.2.1.selfDual.mem_iff]
      simp only [mem, isometric]
      exact ⟨fun zero y hy => by obtain ⟨y, rfl⟩ := lift C hy; exact zero y hy, fun zero y => zero _⟩
    · rw [Submodule.mem_comap, ← quotient.hom x, mem, mem, h.hom x]
      exact fun hx => C.2.1.invariant hx
  have le (C D) (same : image C = image D) : C.val ≤ D.val := fun x hx => by
    obtain ⟨y, rfl⟩ := lift C hx
    rwa [← mem, ← same, mem]
  exact Nat.card_le_card_of_injective (fun C => ⟨_, code C⟩) fun C D same =>
    Subtype.ext ((le C D (Subtype.mk.inj same)).antisymm (le D C (Subtype.mk.inj same).symm))

variable [FiniteDimensional F V]

/-- The form passes to `⟨v⟩ᗮ / ⟨v⟩`. -/
theorem exists_form (h : IsComplement A (ι u) B ι) (quotient : IsQuotient B u R q) :
    ∃ _ : QuadraticSpace F Q, ∀ x y, form (q x) (q y) = form (ι x) (ι y) := by
  obtain ⟨s, hs⟩ := quotient.exists_section
  have radical {x : U} : x ∈ cyclic B u ↔ ∀ y, form (ι x) (ι y) = 0 := by
    rw [h.mem_cyclic_iff, ← (cyclic A (ι u)).ortho_ortho, ← h.range, Submodule.mem_ortho']
    simp
  have left (x y : U) : form (ι (s (q x))) (ι y) = form (ι x) (ι y) := sub_eq_zero.1 (by simpa using radical.1 (hs x) y)
  obtain ⟨β, value⟩ : ∃ β : Q →ₗ[F] Q →ₗ[F] F, ∀ x y, β (q x) (q y) = form (ι x) (ι y) :=
    ⟨(form : V →ₗ[F] V →ₗ[F] F).compl₁₂ (ι ∘ₗ s) (ι ∘ₗ s), fun x y => (left x _).trans (by rw [form_comm, left, form_comm])⟩
  exact ⟨⟨β, quotient.surjective.forall.2 fun x => quotient.surjective.forall.2 fun y => by rw [value, value, form_comm],
    quotient.surjective.forall.2 fun x zero => quotient.eq_zero_iff.2 (radical.2 fun y => by rw [← value, zero])⟩, value⟩

/-- Kernels in `⟨v⟩ᗮ` have the same dimensions as in `V / ⟨v⟩` with the adjoint operator. -/
theorem nullity_add (h : IsComplement A v B ι) (adjoint : AreAdjoint A A') (f : F[X]) :
    nullity B f + finrank F (cyclic A v) = nullity A f + finrank F ↥(LinearMap.range (aeval A' f) ⊓ cyclic A v) := by
  have kernel : (LinearMap.ker (aeval B f)).map ι = (LinearMap.range (aeval A' f) ⊔ cyclic A v).ortho := by
    rw [Submodule.ortho_sup, ← (adjoint.aeval f).ker_eq, ← h.range, inf_comm, ← Submodule.map_comap_eq]
    exact congrArg _ (Submodule.ext fun x => by simp [← map_aeval h.hom, map_eq_zero_iff ι h.injective])
  have sum := (LinearMap.range (aeval A' f) ⊔ cyclic A v).finrank_add_finrank_ortho
  rw [← kernel, Submodule.finrank_map_of_injective h.injective, ← nullity] at sum
  linarith [Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (aeval A' f)) (cyclic A v), rank_add_nullity A' f,
    adjoint.nullity_eq f]

variable [FiniteDimensional F U] [FiniteDimensional F Q]

/-- If `⟨v⟩` is a line and a kernel `Y` loses two dimensions, then `v` lies in `Y` and is not orthogonal to it. -/
theorem of_nullity_add_two_le (h : IsComplement A (ι u) B ι) (quotient : IsQuotient B u R q) (adjoint : AreAdjoint A A')
    (line : finrank F (cyclic A (ι u)) = 1) {f : F[X]} (loses : nullity R f + 2 ≤ nullity A f) :
    ι u ∈ LinearMap.ker (aeval A f) ∧ ι u ∉ (LinearMap.ker (aeval A f)).ortho := by
  have first := h.nullity_add adjoint f
  have second := quotient.nullity_add f
  rw [h.finrank_cyclic] at second
  constructor
  · have bot : LinearMap.range (aeval B f) ⊓ cyclic B u = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    have zero : aeval B f u = 0 := (Submodule.mem_bot F).1 (bot.le ⟨⟨u, rfl⟩, aeval_mem_cyclic B f u⟩)
    rw [LinearMap.mem_ker, ← map_aeval h.hom, zero, map_zero]
  · rw [(adjoint.aeval f).ker_eq, Submodule.ortho_ortho]
    intro mem
    have bot : LinearMap.range (aeval A' f) ⊓ cyclic A (ι u) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    have zero : cyclic A (ι u) ≤ ⊥ := cyclic_le (bot.le ⟨mem, self_mem_cyclic _ _⟩) (End.invtSubmodule.bot_mem A)
    exact absurd (Submodule.finrank_eq_zero.2 (le_bot_iff.1 zero)) (by omega)

/-- **Lemma 10.6(a).** The Weyr characteristic drops by `u₁ + u₂`. Each of these vectors has as many ones as `u(v)`, and a dot
product with `μ` that is at least as large. -/
theorem exists_drops (h : IsComplement A (ι u) B ι) (quotient : IsQuotient B u R q) (adjoint : AreAdjoint A (ε • A)) (hε : ε ≠ 0) :
    ∃ u₁ u₂ : Finset (Index F), (∀ ν, weyr A ν = weyr R ν + (if ν ∈ u₂ then 1 else 0) + if ν ∈ u₁ then 1 else 0) ∧
      #u₁ = #(weyrDrop A (ι u)) ∧ #u₂ = #(weyrDrop A (ι u)) ∧
      ∑ ν ∈ weyrDrop A (ι u), weyr A ν = ∑ ν ∈ u₁, weyr A ν ∧ ∑ ν ∈ weyrDrop A (ι u), weyr A ν ≤ ∑ ν ∈ u₂, weyr A ν := by
  -- The form identifies `V` with its dual, and `⟨v⟩ᗮ` with the dual of `V / ⟨v⟩`.
  have self : weyr (ε • A) = weyr A := weyr_congr adjoint.nullity_eq
  have dual : weyr (quotientOperator (ε • A) (ι u)) = weyr B := weyr_congr fun f => by
    have sum := h.nullity_add adjoint f
    rw [← cyclic_smul hε, ← adjoint.nullity_eq] at sum
    exact Nat.add_right_cancel (((isQuotient_mkQ (ε • A) (ι u)).nullity_add f).trans sum.symm)
  refine ⟨weyrDrop (ε • A) (ι u), weyrDrop B u, fun ν => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← quotient.weyr_eq, ← dual, ← (isQuotient_mkQ (ε • A) (ι u)).weyr_eq, self]
  · rw [card_weyrDrop, card_weyrDrop, cyclic_smul hε]
  · rw [card_weyrDrop, card_weyrDrop, h.finrank_cyclic]
  · rw [sum_weyrDrop A A, ← homImages_smul hε, ← sum_weyrDrop, self]
  · rw [sum_weyrDrop, sum_weyrDrop]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨τ, hom, rfl⟩
    exact ⟨τ ∘ₗ ι, fun x => by simp [h.hom x, hom _], rfl⟩

/-- **Lemma 10.6(b),** stated for the centralizer in place of `Δ`. -/
theorem homDim_le (h : IsComplement A (ι u) B ι) (quotient : IsQuotient B u R q) (adjoint : AreAdjoint A (ε • A)) (hε : ε ≠ 0) :
    homDim R R + 4 * ∑ ν ∈ weyrDrop A (ι u), weyr A ν ≤ homDim A A + 4 * #(weyrDrop A (ι u)) := by
  obtain ⟨u₁, u₂, drops, card₁, card₂, sum₁, sum₂⟩ := h.exists_drops quotient adjoint hε
  obtain ⟨Z, hA, hR, h₁, h₂⟩ : ∃ Z, (weyr A).support ⊆ Z ∧ (weyr R).support ⊆ Z ∧ u₁ ⊆ Z ∧ u₂ ⊆ Z :=
    ⟨(weyr A).support ∪ (weyr R).support ∪ u₁ ∪ u₂, by simp +contextual [subset_iff]⟩
  have each (ν : Index F) :
      weyr R ν * weyr R ν + 2 * ((if ν ∈ u₁ then weyr A ν else 0) + if ν ∈ u₂ then weyr A ν else 0) ≤
        weyr A ν * weyr A ν + 2 * ((if ν ∈ u₁ then 1 else 0) + if ν ∈ u₂ then 1 else 0) := by
    rw [drops ν]
    split_ifs <;> linarith
  have all := sum_le_sum (s := Z) fun ν _ => each ν
  simp only [sum_add_distrib, ← mul_sum, sum_ite_mem, inter_eq_right.2 h₁, inter_eq_right.2 h₂, ← card_eq_sum_ones,
    ← homDim_eq_sum hA, ← homDim_eq_sum hR] at all
  omega

end IsComplement

/-- What the induction needs to know about the operator `R` of `⟨v⟩ᗮ / ⟨v⟩`. -/
structure Descent [FiniteDimensional F V] [FiniteDimensional F Q] [QuadraticSpace F Q] (A : V →ₗ[F] V) (v : V)
    (R : Q →ₗ[F] Q) : Prop where
  card_le : Nat.card {C // IsInvariantCode A C ∧ v ∈ C} ≤ invariantCount R
  finrank_add : finrank F Q + 2 * #(weyrDrop A v) = finrank F V
  weyr_le : ∀ ν, weyr A ν ≤ weyr R ν + 2
  homDim_le : homDim R R + 4 * ∑ ν ∈ weyrDrop A v, weyr A ν ≤ homDim A A + 4 * #(weyrDrop A v)
  eigenvector : #(weyrDrop A v) = 1 → ∀ f, nullity R f + 2 ≤ nullity A f →
    v ∈ LinearMap.ker (aeval A f) ∧ v ∉ (LinearMap.ker (aeval A f)).ortho

/-- If `⟨v⟩` is totally isotropic, then `⟨v⟩ᗮ / ⟨v⟩` is again a space of the same kind. -/
theorem exists_descent [Finite F] [FiniteDimensional F V] (adjoint : AreAdjoint A (ε • A)) (hε : ε ≠ 0)
    (isotropic : v ∈ (cyclic A v).ortho) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module F Q) (_ : FiniteDimensional F Q) (_ : QuadraticSpace F Q) (R : Q →ₗ[F] Q),
      AreAdjoint R (ε • R) ∧ Descent A v R := by
  obtain ⟨U, _, _, _, B, ι, h⟩ : ∃ (U : Type) (_ : AddCommGroup U) (_ : Module F U) (_ : FiniteDimensional F U) (B : U →ₗ[F] U)
      (ι : U →ₗ[F] V), IsComplement A v B ι := by
    have invariant : (cyclic A v).ortho ∈ End.invtSubmodule A := fun x hx => Submodule.mem_ortho'.2 fun y hy =>
      (adjoint x y).trans (Submodule.mem_ortho'.1 hx _ (Submodule.smul_mem _ ε (invariant_cyclic A v hy)))
    exact ⟨(cyclic A v).ortho, inferInstance, inferInstance, inferInstance, A.restrict invariant, Submodule.subtype _,
      Subtype.val_injective, mem_Hom.2 fun _ => rfl, Submodule.range_subtype _⟩
  obtain ⟨u, rfl⟩ := h.range.ge isotropic
  obtain ⟨Q, _, _, _, R, q, quotient⟩ : ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module F Q) (_ : FiniteDimensional F Q)
      (R : Q →ₗ[F] Q) (q : U →ₗ[F] Q), IsQuotient B u R q := ⟨_, _, _, inferInstance, _, _, isQuotient_mkQ B u⟩
  obtain ⟨_, isometric⟩ := h.exists_form quotient
  have : Finite Q := Module.finite_of_finite F
  refine ⟨Q, _, _, inferInstance, inferInstance, R, ?_, h.card_le quotient isometric, ?_, fun ν => ?_,
    h.homDim_le quotient adjoint hε, fun line _ => h.of_nullity_add_two_le quotient adjoint (card_weyrDrop A _ ▸ line)⟩
  · refine quotient.surjective.forall.2 fun x => quotient.surjective.forall.2 fun y => ?_
    simpa [← quotient.hom _, isometric, h.hom _] using adjoint (ι x) (ι y)
  · have sum := (cyclic A (ι u)).finrank_add_finrank_ortho
    rw [← h.range, LinearMap.finrank_range_of_inj h.injective] at sum
    linarith [quotient.finrank_add, h.finrank_cyclic u, card_weyrDrop A (ι u)]
  · obtain ⟨u₁, u₂, drops, -⟩ := h.exists_drops quotient adjoint hε
    rw [drops ν]
    split_ifs <;> omega

end EquivalenceEncryption.Rigidity
