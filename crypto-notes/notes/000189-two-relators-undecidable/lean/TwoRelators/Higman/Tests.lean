import TwoRelators.Groups.WreathProducts
import TwoRelators.Higman.Rules

/-!
# Relations that test membership in a set

Add two free letters `t` and `k` to a group `Γ`, and read the relation `[t^γ, k] = 1` as the statement "`γ ∈ S`". A set
`S` is *testable* if these relations, for its members, are imposable.

An affine map `f`, which is a homomorphism followed by a translation, gives a substitution that turns the test of `γ` into
the test of `f γ`. So rules between relations become rules between elements: "if `f δ ∈ S`, then `g δ ∈ S`". A wreath
product shows that such a rule has no unintended consequences when `f` is injective. The outcome is a small programming
language: testable sets are closed under images, preimages and recursion.
-/

namespace TwoRelators.Higman

open Function Subgroup Monoid Monoid.Coprod
open Group (IsFinitelyPresented)

variable {ι Γ Δ P : Type} [Group Γ] [Group Δ] [Group P]

/-- The group `Γ` with two free letters added. -/
abbrev WithLetters (Γ : Type) [Group Γ] : Type := Γ ∗ FreeGroup Bool

/-- The letter that is moved by `Γ`. -/
def t : WithLetters Γ := inr (.of true)

/-- The letter that stays in place. -/
def k : WithLetters Γ := inr (.of false)

/-- The commutator `[t^γ, k]`. -/
def test (γ : Γ) : WithLetters Γ := comm (t ^ᶜ inl γ) k

/-- The consequences of the relations `[t^γ, k] = 1` for `γ ∈ S`. -/
abbrev tests (S : Set Γ) : Subgroup (WithLetters Γ) := normalClosure (test '' S)

theorem test_mem {S : Set Γ} {γ : Γ} (h : γ ∈ S) : test γ ∈ tests S := subset_normalClosure ⟨γ, h, rfl⟩

theorem tests_le {S : Set Γ} {N : Subgroup (WithLetters Γ)} [N.Normal] (h : ∀ γ ∈ S, test γ ∈ N) : tests S ≤ N :=
  normalClosure_le_normal (Set.image_subset_iff.2 h)

/-- The homomorphism that extends `φ` and gives `t` and `k` the values `x` and `y`. -/
def assign (φ : Γ →* P) (x y : P) : WithLetters Γ →* P := Coprod.lift φ (FreeGroup.lift (cond · x y))

@[simp] theorem assign_inl (φ : Γ →* P) (x y : P) (γ : Γ) : assign φ x y (inl γ) = φ γ := by simp [assign]
@[simp] theorem assign_t (φ : Γ →* P) (x y : P) : assign φ x y t = x := by simp [assign, t]
@[simp] theorem assign_k (φ : Γ →* P) (x y : P) : assign φ x y k = y := by simp [assign, k]

/-! ## Affine substitutions -/

/-- `f` is a homomorphism followed by a translation. -/
def IsAffine (f : Δ → Γ) : Prop := ∀ x y, f (x * y) = f x * (f 1)⁻¹ * f y

namespace IsAffine

variable {f : Δ → Γ} (hf : IsAffine f)

/-- The homomorphism behind an affine map. -/
def linear : Δ →* Γ := .mk' (fun δ => (f 1)⁻¹ * f δ) fun x y => by simp [hf x y, mul_assoc]

theorem mul_linear (x y : Δ) : f x * hf.linear y = f (x * y) := by rw [hf x y, mul_assoc]; rfl

/-- The substitution that turns the test of `δ` into the test of `f δ`. -/
def subst : WithLetters Δ →* WithLetters Γ := assign (inl.comp hf.linear) (t ^ᶜ inl (f 1)) k

@[simp] theorem subst_test (δ : Δ) : hf.subst (test δ) = test (f δ) := by
  simp [subst, test, conj_conj, ← map_mul, mul_linear]

theorem subst_mem {S : Set Δ} {T : Set Γ} (h : ∀ δ ∈ S, f δ ∈ T) : ∀ x ∈ tests S, hf.subst x ∈ tests T :=
  tests_le (N := (tests T).comap hf.subst) fun δ hδ => by simpa using test_mem (h δ hδ)

/-- **An injective substitution sees only the tests in its range.** -/
theorem comap_tests (inj : Injective f) (S : Set Γ) : (tests S).comap hf.subst = tests (f ⁻¹' S) := by
  refine le_antisymm (fun x hx => ?_) (hf.subst_mem fun _ => id)
  have inj' : Injective hf.linear := fun _ _ h => inj (mul_left_cancel h)
  -- We induce a model `π` of the tests of `f⁻¹ S` up to a model `μ` of the tests of `S`.
  let π := QuotientGroup.mk' (tests (f ⁻¹' S))
  let T := extend f (fun δ => π (t ^ᶜ inl δ)) 1
  let K := extend hf.linear (fun δ => π (k ^ᶜ inl δ)) 1
  have hT (δ) : T (f δ) = π (t ^ᶜ inl δ) := inj.extend_apply ..
  have hK (δ) : K (hf.linear δ) = π (k ^ᶜ inl δ) := inj'.extend_apply ..
  let μ : WithLetters Γ →* WreathProduct _ Γ Γ := assign SemidirectProduct.inr (.inl T) (.inl K)
  have commute (γ) (hγ : γ ∈ S) (y) : Commute (T (γ * y)) (K y) := by
    obtain ⟨δ, rfl⟩ | outside := em (∃ δ, hf.linear δ = y)
    swap; rw [show K y = 1 from extend_apply' _ _ _ outside]; exact .one_right _
    obtain ⟨δ', h⟩ | outside := em (∃ δ', f δ' = γ * hf.linear δ)
    swap; rw [show T _ = 1 from extend_apply' _ _ _ outside]; exact .one_left _
    obtain ⟨ε, rfl⟩ : ∃ ε, f ε = γ := ⟨δ' * δ⁻¹, by simp [← hf.mul_linear, h]⟩
    have : π (test ε) = 1 := (QuotientGroup.eq_one_iff _).2 (test_mem hγ)
    rw [mul_linear, hT, hK, map_mul, ← conj_conj, map_conj, map_conj π k, commute_conj]
    rwa [test, map_comm, comm_eq_one] at this
  have model : tests S ≤ μ.ker := tests_le fun γ hγ => by
    simpa [μ, test, comm_eq_one] using Commute.map (funext (commute γ hγ) : Commute (fun y => T (γ * y)) K)
      (SemidirectProduct.inl (φ := mulAutArrow (G := Γ)))
  -- The coordinates in the image of `Δ` remember `π`.
  have remembers (x : WithLetters Δ) : ∃ ε, (μ (hf.subst x)).right = hf.linear ε ∧
      ∀ δ, (μ (hf.subst x)).left (hf.linear δ) = π ((x * (inl ε)⁻¹) ^ᶜ inl δ) := by
    clear_value T K π
    induction x using Coprod.induction_on with
    | inl ε => exact ⟨ε, by simp [μ, subst]⟩
    | inr x =>
      refine ⟨1, ?_⟩
      induction x using FreeGroup.induction_on with
      | one => simp
      | of b =>
        cases b
        · rw [← k]; simp [μ, subst, hK]
        · rw [← t]; simp [μ, subst, mul_linear, hT]
      | inv_of b h => simp [h, inv_conj]
      | mul x y hx hy => simp [hx, hy, mul_conj]
    | mul x y hx hy =>
      obtain ⟨ε, hx, hx'⟩ := hx
      obtain ⟨ε', hy, hy'⟩ := hy
      refine ⟨ε * ε', by simp [hx, hy], fun δ => ?_⟩
      have := hy' (ε⁻¹ * δ)
      rw [map_mul, map_inv] at this
      simp [hx, hx', this, conj, mul_assoc]
  obtain ⟨ε, right, left⟩ := remembers x
  rw [MonoidHom.mem_ker.1 (model hx)] at right left
  obtain rfl : 1 = ε := inj' (by simpa using right)
  exact (QuotientGroup.eq_one_iff x).1 (show π x = 1 by simpa using (left 1).symm)

end IsAffine

/-! ## Testable sets -/

/-- The relations `[t^γ, k] = 1` for `γ ∈ S` are imposable. -/
def Testable (S : Set Γ) : Prop := Imposable (tests S)

theorem Testable.preimage {S : Set Γ} (h : Testable S) {f : Δ → Γ} (hf : IsAffine f) (inj : Injective f) :
    Testable (f ⁻¹' S) := by
  rw [Testable, ← hf.comap_tests inj]
  exact Imposable.comap h _

variable [IsFinitelyPresented Γ] [IsFinitelyPresented Δ]

theorem testable_singleton (γ : Γ) : Testable {γ} := imposable_of_finite ((Set.finite_singleton γ).image _)

theorem Testable.image {S : Set Δ} (h : Testable S) {f : Δ → Γ} (hf : IsAffine f) : Testable (f '' S) := by
  have : normalClosure (hf.subst '' tests S) = tests (f '' S) :=
    le_antisymm (normalClosure_le_normal (Set.image_subset_iff.2 (hf.subst_mem fun _ => Set.mem_image_of_mem f)))
      (tests_le (by rintro _ ⟨δ, hδ, rfl⟩; exact subset_normalClosure ⟨_, test_mem hδ, hf.subst_test δ⟩))
  rw [Testable, ← this]
  exact Imposable.map h _

/-- **Recursion.** What can be reached from a testable set by finitely many kinds of steps `f δ ↦ g δ` is testable. -/
theorem Testable.reach [Fintype ι] {S₀ S : Set Γ} (h : Testable S₀) (f g : ι → Γ → Γ) (hf : ∀ i, IsAffine (f i))
    (inj : ∀ i, Injective (f i)) (hg : ∀ i, IsAffine (g i))
    (least : IsLeast {S | S₀ ⊆ S ∧ ∀ i δ, f i δ ∈ S → g i δ ∈ S} S) : Testable S := by
  obtain ⟨⟨start, closed⟩, least⟩ := least
  refine Imposable.derive h (.id _) (fun i => (hf i).subst) (fun i => (hg i).subst) ⟨⟨inferInstance, ?_, ?_⟩, ?_⟩
  · exact tests_le (N := tests S) fun γ hγ => test_mem (start hγ)
  · exact fun i x hx => (hg i).subst_mem (closed i) x (((hf i).comap_tests (inj i) S).le hx)
  · rintro N ⟨_, start, rules⟩
    exact tests_le (@least {γ | test γ ∈ N}
      ⟨fun γ hγ => start _ (test_mem hγ), fun i δ => by simpa using rules i (test δ)⟩)

end TwoRelators.Higman
