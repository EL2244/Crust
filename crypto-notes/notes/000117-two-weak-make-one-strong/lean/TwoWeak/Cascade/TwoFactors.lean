import TwoWeak.Background.Factors
import TwoWeak.Cascade.Bound
import TwoWeak.Cascade.Dense
import TwoWeak.Circuits.Wiring

/-!
# Replacing two factors (Section 10.4)

Each factor is *good*, that is, drawn from its hard core, with probability `1 - ε`. We go through the cascade from the left, and
replace the first two good factors by dense parts of a family `ν` that stands in for a uniform permutation. If there are two,
the product then looks uniform. If there is only one, the advantage is at most `ε`. The members of `ν` have small circuits, so
the first of them can be built into the distinguisher while the second good factor is replaced.

The paper conditions on the set of good factors. Here there is one induction for each of the two replacements.
-/

noncomputable section
namespace TwoWeak.Cascade
variable {Name G : Type} [Group G] {A : Access Name G} {ν ν₁ : Law G} {μ : ℕ → Law G} {p : G → ℝ} {m c c' i S : ℕ} {u v : G}
  {mean δ ε γ θ : ℝ}

/-- The distinguisher `p` accepts `ν`, and the product of any two dense parts of `ν`, with probability at most `mean + θ`. -/
structure Mixes (p : G → ℝ) (mean ε θ : ℝ) (ν : Law G) : Prop where
  range : ∀ g, p g ∈ Set.Icc 0 1
  whole : ∀ u v, (ν.ex fun x => p (u * x * v)) ≤ mean + θ
  two : ∀ {ν₁ ν₂}, IsDensePart (1 - ε) ν₁ ν → IsDensePart (1 - ε) ν₂ ν → ∀ u v w,
    (ν₁.ex fun x => ν₂.ex fun y => p (u * x * v * y * w)) ≤ mean + θ

/-- `μ` has a hard core that can be replaced by a dense part of `ν` at a cost of `γ`, between any two words of size `S`. -/
def IsReplaceable (A : Access Name G) (δ : ℝ) (S : ℕ) (p : G → ℝ) (ε γ : ℝ) (ν μ : Law G) : Prop :=
  ∃ μ' ν', IsDensePart (1 - ε) μ' μ ∧ IsDensePart (1 - ε) ν' ν ∧
    ∀ u w, A.IsWord δ S u → A.IsWord δ S w → (μ'.ex fun g => p (u * g * w)) ≤ (ν'.ex fun x => p (u * x * w)) + γ

theorem isWord_factors (members : ∀ j < m, ∀ g ∈ (μ j).support, A.IsWord δ c g) :
    ∀ l ∈ (factors μ m).support, A.IsWord δ (m * c) l.prod := by
  induction m generalizing μ with
  | zero => simpa using Access.IsWord.one
  | succ m ih =>
    simp only [factors_succ, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨g, first, l, rest, rfl⟩
    exact ((members 0 m.succ_pos g first).mul (ih (fun j _ => members (j + 1) (by omega)) l rest)).mono (by linarith)

variable (nonneg : 0 ≤ ε) (lt_one : ε < 1) (γ_nonneg : 0 ≤ γ) (mixes : Mixes p mean ε θ ν)
include nonneg lt_one mixes

/-- One dense part of `ν` may be biased, but only by the probability `ε` that it leaves out. -/
theorem one_dense_part (dense : IsDensePart (1 - ε) ν₁ ν) (u v : G) : (ν₁.ex fun x => p (u * x * v)) ≤ mean + ε + θ := by
  linarith [dense.mul_ex_le (sub_pos.2 lt_one) fun x _ => (mixes.range (u * x * v)).1, mixes.whole u v,
    mul_le_of_le_one_right nonneg (ν₁.ex_le_const fun x => (mixes.range (u * x * v)).2)]

include γ_nonneg

/-- The same is true of a single factor. -/
theorem one_factor {μ : Law G} (replaceable : IsReplaceable A δ S p ε γ ν μ) (left : A.IsWord δ S u) :
    (μ.ex fun g => p (u * g * 1)) ≤ mean + ε + (γ + θ) := by
  obtain ⟨μ', ν₁, dense, dense₁, replace⟩ := replaceable
  linarith [dense.ex_le (sub_pos.2 lt_one) (replace u 1 left .one) fun _ _ => (mixes.range _).2,
    dense₁.mul_ex_le (sub_pos.2 lt_one) fun x _ => (mixes.range (u * x * 1)).1, mixes.whole u 1, mul_nonneg nonneg γ_nonneg]

/-- One good factor has been replaced by `ν₁`. An advantage remains only if all the `m` factors that are still to come are bad. -/
theorem after_one_good_factor (dense₁ : IsDensePart (1 - ε) ν₁ ν) (members : ∀ j < m, ∀ g ∈ (μ j).support, A.IsWord δ c g)
    (replaceable : ∀ j < m, IsReplaceable A δ S p ε γ ν (μ j)) (left : ∀ x ∈ ν₁.support, A.IsWord δ i (u * x * v))
    (room : i + m * c ≤ S) :
    ((factors μ m).ex fun l => ν₁.ex fun x => p (u * x * v * l.prod)) ≤ mean + ε ^ (m + 1) + (γ + θ) := by
  induction m generalizing μ i v with
  | zero =>
    simp only [factors_zero, Law.ex_pure, List.prod_nil, mul_one, zero_add, pow_one]
    linarith [one_dense_part nonneg lt_one mixes dense₁ u v]
  | succ m ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨first, later⟩ := Nat.forall_lt_succ_left.1 members
    obtain ⟨⟨μ', ν₂, dense, dense₂, replace⟩, replaceable⟩ := Nat.forall_lt_succ_left.1 replaceable
    let φ (g : G) := (factors (fun j => μ (j + 1)) m).ex fun l => ν₁.ex fun x => p (u * x * v * g * l.prod)
    have good : μ'.ex φ ≤ mean + θ + γ := by
      rw [Law.ex_comm]
      refine Law.ex_le_const_support _ fun l right => ?_
      calc _ = ν₁.ex fun x => μ'.ex fun g => p (u * x * v * g * l.prod) := Law.ex_comm _ _ _
        _ ≤ ν₁.ex fun x => (ν₂.ex fun y => p (u * x * v * y * l.prod)) + γ := ν₁.ex_mono_support fun x mem =>
          replace _ _ ((left x mem).mono (by omega)) ((isWord_factors later l right).mono (by omega))
        _ ≤ _ := by simpa only [Law.ex_add, Law.ex_const, add_le_add_iff_right] using mixes.two dense₁ dense₂ u v l.prod
    have bad (g : G) (mem : g ∈ (μ 0).support) : φ g ≤ mean + ε ^ (m + 1) + (γ + θ) := by
      simpa only [← mul_assoc] using
        ih (i := i + c) (v := v * g) later replaceable (fun x hx => mul_assoc _ v g ▸ (left x hx).mul (first g mem)) (by omega)
    simp only [factors_succ, Law.ex_bind, Law.ex_map, List.prod_cons, ← mul_assoc]
    exact (dense.ex_le (sub_pos.2 lt_one) good bad).trans_eq (by ring)

/-- No factor has been good so far, and `m + 1` factors are still to come. They obey Tessaro's bound, up to the cost of two
replacements and the error of mixing. -/
theorem before_any_good_factor (simulated : ∀ x ∈ ν.support, A.IsWord δ c' x)
    (members : ∀ j < m + 1, ∀ g ∈ (μ j).support, A.IsWord δ c g) (replaceable : ∀ j < m + 1, IsReplaceable A δ S p ε γ ν (μ j))
    (left : A.IsWord δ i u) (room : i + (m + 1) * c + c' ≤ S) :
    ((factors μ (m + 1)).ex fun l => p (u * l.prod)) ≤ mean + cascadeBound (m + 1) ε + (2 * γ + θ) := by
  induction m generalizing μ i u with
  | zero =>
    simp only [factors_succ, factors_zero, Law.ex_bind, Law.ex_map, Law.ex_pure, List.prod_cons, List.prod_nil, ← mul_assoc,
      zero_add, cascadeBound_one]
    linarith [one_factor nonneg lt_one γ_nonneg mixes (replaceable 0 one_pos) (left.mono (by omega))]
  | succ m ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨first, later⟩ := Nat.forall_lt_succ_left.1 members
    obtain ⟨⟨μ', ν₁, dense, dense₁, replace⟩, replaceable⟩ := Nat.forall_lt_succ_left.1 replaceable
    let rest := factors (fun j => μ (j + 1)) (m + 1)
    let φ (g : G) := rest.ex fun l => p (u * g * l.prod)
    have built_in (x : G) (mem : x ∈ ν₁.support) : A.IsWord δ (i + c' + 0) (u * x * 1) :=
      (left.mul (simulated x (dense₁.support_subset (sub_pos.2 lt_one) mem))).mul .one
    have good : μ'.ex φ ≤ mean + ε ^ (m + 2) + (γ + θ) + γ :=
      calc _ = rest.ex fun l => μ'.ex fun g => p (u * g * l.prod) := Law.ex_comm _ _ _
        _ ≤ rest.ex fun l => (ν₁.ex fun x => p (u * x * l.prod)) + γ := rest.ex_mono_support fun l right =>
          replace _ _ (left.mono (by omega)) ((isWord_factors later l right).mono (by omega))
        _ ≤ _ := by
          simpa only [Law.ex_add, Law.ex_const, add_le_add_iff_right, mul_one] using
            after_one_good_factor nonneg lt_one γ_nonneg mixes dense₁ later replaceable built_in (by omega)
    have bad (g : G) (mem : g ∈ (μ 0).support) : φ g ≤ _ := ih later replaceable (left.mul (first g mem)) (by omega)
    simp only [factors_succ μ, Law.ex_bind, Law.ex_map, List.prod_cons, ← mul_assoc]
    exact (dense.ex_le (sub_pos.2 lt_one) good bad).trans_eq (by rw [cascadeBound_succ (m + 1)]; ring)

end TwoWeak.Cascade
