import Shared.Probability.Basic

/-!
# Sums of independent random vectors

We write `μ + ν` for the law of the sum of independent samples of `μ` and `ν`. This makes the laws on a group a
commutative monoid, so `∑ i, μ i` and `n • μ` are also sums of independent samples. "The column has an independent
uniform summand" becomes an equation, and a uniform summand absorbs whatever is added to it.
-/

noncomputable section
namespace LpnToLwe

variable {G H Ξ ι : Type}

section Monoid
variable [AddCommMonoid G] [AddCommMonoid H]

scoped instance : Zero (Law G) := ⟨Law.pure 0⟩
scoped instance : Add (Law G) := ⟨fun μ ν => μ.bind fun a => ν.map (a + ·)⟩

theorem zero_law : (0 : Law G) = Law.pure 0 := rfl
theorem add_law (μ ν : Law G) : μ + ν = μ.bind fun a => ν.map (a + ·) := rfl
@[simp] theorem ex_zero_law (φ : G → ℝ) : (0 : Law G).ex φ = φ 0 := rfl
@[simp] theorem ex_add_law (μ ν : Law G) (φ : G → ℝ) : (μ + ν).ex φ = μ.ex fun a => ν.ex fun b => φ (a + b) := rfl

scoped instance : AddCommMonoid (Law G) where
  add_assoc μ ν ρ := by ext; simp [add_assoc]
  zero_add μ := by ext; simp
  add_zero μ := by ext; simp
  add_comm μ ν := by ext; rw [ex_add_law, Law.ex_comm]; simp [add_comm]
  nsmul := nsmulRec

/-- A homomorphism respects independent sums. -/
def pushforward (f : G →+ H) : Law G →+ Law H where
  toFun μ := μ.map f
  map_zero' := by ext; simp
  map_add' μ ν := by ext; simp

theorem map_add_law (f : G →+ H) (μ ν : Law G) : (μ + ν).map f = μ.map f + ν.map f := map_add (pushforward f) μ ν

theorem map_sum_law (f : G →+ H) (s : Finset ι) (μ : ι → Law G) : (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f :=
  map_sum (pushforward f) μ s

theorem bind_add_law (ρ : Law Ξ) (μ : Ξ → Law G) (ν : Law G) : ρ.bind μ + ν = ρ.bind fun ξ => μ ξ + ν := rfl

theorem add_bind_law (ρ : Law Ξ) (μ : Law G) (ν : Ξ → Law G) : μ + ρ.bind ν = ρ.bind fun ξ => μ + ν ξ := by
  simp only [add_comm μ, bind_add_law]

theorem add_pure_law (μ : Law G) (c : G) : μ + Law.pure c = μ.map (· + c) := rfl

theorem mem_support_add_law {μ ν : Law G} {c : G} :
    c ∈ (μ + ν).support ↔ ∃ a ∈ μ.support, ∃ b ∈ ν.support, a + b = c := by
  simp [add_law]

/-- A sum of functions of independent samples. -/
theorem pi_map_sum [Fintype ι] {A : ι → Type} (μ : ∀ i, Law (A i)) (f : ∀ i, A i → G) (s : Finset ι) :
    (Law.pi μ).map (fun x => ∑ i ∈ s, f i (x i)) = ∑ i ∈ s, (μ i).map (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_law]
  | insert i s hi ih =>
    ext φ
    rw [Finset.sum_insert hi, ← ih, Law.ex_map, Law.ex_pi_update μ i, Law.ex_comm]
    refine Law.ex_congr (μ i) fun a => Law.ex_congr (Law.pi μ) fun x => congrArg φ ?_
    rw [Finset.sum_insert hi, Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)])

/-- Vectors with independent entries are added entry by entry. -/
theorem pi_add_law [Finite ι] (μ ν : ι → Law G) : (Law.pi fun i => μ i + ν i) = Law.pi μ + Law.pi ν := by
  simp only [add_law]
  rw [Law.pi_bind]
  exact Law.bind_congr _ fun x => Law.pi_map _ _

/-- Taking independent copies respects independent sums. -/
def iidHom (ι : Type) [Finite ι] : Law G →+ Law (ι → G) where
  toFun χ := χ.iid ι
  map_zero' := Law.pi_pure _
  map_add' _ _ := pi_add_law _ _

theorem iid_add_law [Finite ι] (μ ν : Law G) : (μ + ν).iid ι = μ.iid ι + ν.iid ι := map_add (iidHom ι) μ ν

end Monoid

variable [AddCommGroup G] [AddCommGroup H] [Finite G]

/-- A uniform summand absorbs everything. -/
@[simp] theorem add_unif (μ : Law G) : μ + unif G = unif G := by simp [add_law, law_add_left]

@[simp] theorem unif_add (μ : Law G) : unif G + μ = unif G := by rw [add_comm, add_unif]

/-- A uniform element of a subgroup absorbs everything in that subgroup. -/
theorem law_add_of_mem_range (f : G →+ H) {μ : Law H} (h : ∀ a ∈ μ.support, ∃ g, f g = a) : law f + μ = law f := by
  rw [add_comm, add_law]
  refine (Law.bind_congr_support μ fun a ha => ?_).trans (Law.bind_const μ _)
  obtain ⟨g, rfl⟩ := h a ha
  simpa using law_comp (law_add_left g) f

end LpnToLwe
