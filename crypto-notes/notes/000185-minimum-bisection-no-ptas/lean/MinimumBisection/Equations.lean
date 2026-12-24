import MinimumBisection.Background.Explicit
import MinimumBisection.Definitions
import Shared.Probability.Fourier.Cube

/-!
# Parity equations whose pairs mix

The proof has two halves, which meet at the proposition `HardEquations` below. The folder `Parity` derives it from the
PCP, and the folder `Graphs` derives the theorems from it.
-/

noncomputable section

namespace MinimumBisection

open Complexity Finset

/-- **Definition 7.1.** The parity equation `var 0 + ⋯ + var (n - 1) = rhs`, whose variables need not be distinct. -/
structure Equation (n : ℕ) (U : Type) where
  var : Fin n → U
  rhs : ZMod 2

variable {n : ℕ} {U : Type}

instance [Coded U] : Coded (Equation n U) :=
  .comap (fun E => (E.var, E.rhs)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

/-- The assignment `A` violates the equation. -/
def Violates (A : U → ZMod 2) (E : Equation n U) : Prop := ∑ i, A (E.var i) ≠ E.rhs

/-- A system of equations of any arities, given as the distribution of a random one. -/
abbrev System (U : Type) : Type := Law (Σ n, Equation n U)

/-- The fraction of the equations that an assignment violates. -/
def violated (S : System U) (A : U → ZMod 2) : ℝ := S.pr fun E => Violates A E.2

/-- The pairs of positions in an equation. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := {p | p.1 < p.2}

variable [Fintype U]

/-- The assignment takes both values equally often. -/
def Balanced (A : U → ZMod 2) : Prop := #{u | A u = 0} = #{u | A u = 1}

/-- The mean `μ` of the signs `(-1) ^ A u`. -/
def mean (A : U → ZMod 2) : ℝ := (∑ u, bitSign (A u)) / Fintype.card U

/-- Under every assignment, the pairs of variables of a random equation agree as often as independent variables would,
up to an error `ε` in the total over all its pairs. -/
def PairsMix (S : System U) (ε : ℝ) : Prop := ∀ A : U → ZMod 2,
  |S.ex fun E => ∑ p ∈ pairs E.1, (bitSign (A (E.2.var p.1) + A (E.2.var p.2)) - mean A ^ 2)| ≤ ε

namespace Constants

/-- The largest arity, `22 · 255`. -/
def k : ℕ := 5610

/-- The fraction of the equations that the honest assignment violates. -/
def α : ℚ := 22 / 512

/-- The gap. -/
def g : ℚ := 1 / 2 ^ 63

theorem k_eq : (k : ℝ) = 5610 := by norm_num [k]
theorem α_eq : (α : ℝ) = 22 / 512 := by norm_num [α]
theorem g_eq : (g : ℝ) = 1 / 2 ^ 63 := by norm_num [g]

end Constants

open Constants

/-- What Proposition 7.2 says of the system that it makes from a circuit, where `ε` is the error of mixing. -/
structure Encodes (ε : ℝ) (S : System U) (satisfiable : Prop) : Prop where
  even_card : Even (Fintype.card U)
  arity : ∀ E ∈ S.support, Even E.1 ∧ 2 ≤ E.1 ∧ E.1 ≤ k
  mix : PairsMix S ε
  complete : satisfiable → ∃ A, Balanced A ∧ violated S A ≤ α
  sound : ¬satisfiable → ∀ A, α + g ≤ violated S A

/-- **Proposition 7.2.** There are hard systems of parity equations whose pairs mix with error `ε`. The paper states
this for `ε = g / 2`, which is what the graphs need. -/
def HardEquations (ε : ℝ) : Prop :=
  ∃ (m : BooleanCircuit → ℕ) (S : ∀ C, System (Fin (m C))),
    PolyTime m ∧ Explicit S ∧ ∀ C, Encodes ε (S C) (C ∈ CircuitSAT)

/-! ## Elementary facts -/

theorem sum_pairs_mul (s : Fin n → ℝ) : 2 * ∑ p ∈ pairs n, s p.1 * s p.2 = (∑ i, s i) ^ 2 - ∑ i, s i ^ 2 := by
  have split (i j : Fin n) : s i * s j =
      (if i < j then s i * s j else 0) + (if j < i then s j * s i else 0) + if i = j then s i ^ 2 else 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt, h.ne]
    · simp [sq]
    · simp [h, h.not_gt, h.ne', mul_comm]
  rw [sq, sum_mul_sum, sum_congr rfl fun i _ => sum_congr rfl fun j _ => split i j]
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, pairs, sum_filter, Fintype.sum_prod_type]
  rw [sum_comm (f := fun i j => if j < i then s j * s i else 0)]
  ring

theorem card_pairs (n : ℕ) : (#(pairs n) : ℝ) = n * (n - 1) / 2 := by
  rw [pairs, Fintype.card_product_filter_lt, Fintype.card_fin, Nat.cast_choose_two]

theorem card_pairs_le {m : ℕ} (h : n ≤ m) : (#(pairs n) : ℝ) ≤ m ^ 2 / 2 := by
  have : (n : ℝ) ^ 2 ≤ m ^ 2 := by exact_mod_cast Nat.pow_le_pow_left h 2
  linarith [card_pairs n, Nat.cast_nonneg (α := ℝ) n]

theorem card_zeros_add_card_ones (A : U → ZMod 2) : #{u | A u = 0} + #{u | A u = 1} = Fintype.card U := by
  simp only [card_filter, ← sum_add_distrib, Fintype.card_eq_sum_ones]
  exact sum_congr rfl fun u _ => by rcases F2.eq_zero_or_one (A u) with h | h <;> simp [h]

theorem mean_eq (A : U → ZMod 2) : mean A = ((#{u | A u = 0} : ℝ) - #{u | A u = 1}) / Fintype.card U := by
  simp only [mean, card_filter, Nat.cast_sum, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun u _ => by rcases F2.eq_zero_or_one (A u) with h | h <;> simp [h]

theorem card_eq_of_mean [Nonempty U] (A : U → ZMod 2) (b : ZMod 2) :
    (#{u | A u = b} : ℝ) = Fintype.card U * (1 + bitSign b * mean A) / 2 := by
  have total : (#{u | A u = 0} + #{u | A u = 1} : ℝ) = Fintype.card U := mod_cast card_zeros_add_card_ones A
  have difference := (eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 (mean_eq A)
  rcases F2.eq_zero_or_one b with rfl | rfl <;> simp only [bitSign_zero, bitSign_one] <;> linarith

theorem abs_mean_le [Nonempty U] (A : U → ZMod 2) : |mean A| ≤ 1 := by
  rw [mean, ← ex_unif]
  exact Law.abs_ex_le_const _ fun u => (abs_bitSign _).le

theorem Balanced.mean_eq_zero {A : U → ZMod 2} (h : Balanced A) : mean A = 0 := by
  rw [mean_eq, h, sub_self, zero_div]

theorem Balanced.even_card {A : U → ZMod 2} (h : Balanced A) : Even (Fintype.card U) :=
  ⟨_, by rw [← card_zeros_add_card_ones A, h]⟩

/-- The system with its variables renamed. -/
def rename {U U' : Type} (φ : U → U') (S : System U) : System U' := S.map fun E => ⟨E.1, fun i => φ (E.2.var i), E.2.rhs⟩

theorem Explicit.rename {I : Type} [Coded I] {U U' : I → Type} [∀ a, Coded (U a)] [∀ a, Finite (U a)] [∀ a, Coded (U' a)]
    {S : ∀ a, System (U a)} (h : Explicit S) {φ : ∀ a, U a → U' a} (hφ : PTime enc φ) :
    Explicit fun a => rename (φ a) (S a) :=
  h.map (fun a E => (⟨E.1, fun i => φ a (E.2.var i), E.2.rhs⟩ : Σ n, Equation n (U' a))) (by polytime)

/-- The names of the variables do not matter. -/
theorem Encodes.rename {U' : Type} [Fintype U'] {ε : ℝ} {S : System U} {satisfiable : Prop}
    (h : Encodes ε S satisfiable) (φ : U ≃ U') : Encodes ε (rename φ S) satisfiable where
  even_card := Fintype.card_congr φ ▸ h.even_card
  arity E hE := by
    obtain ⟨E, mem, rfl⟩ := Law.mem_support_map.1 hE
    exact h.arity E mem
  mix A := by
    have same : mean A = mean fun u => A (φ u) := by
      rw [mean, mean, Fintype.card_congr φ, φ.sum_comp fun u => bitSign (A u)]
    exact same ▸ h.mix fun u => A (φ u)
  complete sat := by
    obtain ⟨A, balanced, good⟩ := h.complete sat
    have same (b) : #{u | A u = b} = #{u | A (φ.symm u) = b} := card_equiv φ (by simp)
    exact ⟨fun u => A (φ.symm u), by rwa [Balanced, ← same, ← same],
      by simpa [violated, Violates, MinimumBisection.rename] using good⟩
  sound unsat A := h.sound unsat fun u => A (φ u)

end MinimumBisection
