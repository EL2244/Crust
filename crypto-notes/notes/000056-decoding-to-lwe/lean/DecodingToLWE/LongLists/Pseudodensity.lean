import DecodingToLWE.Preliminaries.Reductions.Indistinguishable

/-! # Laws that are dense in a pseudorandom law

Several steps of Section 9 produce the desired distribution only with constant probability. So the proof is a chain of
statements of the form "μ is dense in a law that cannot be told from ν". This file shows that such statements compose. -/

noncomputable section
namespace DecodingToLWE
open Classical
variable {X Y Ω : Type} {μ ν ρ τ Z : Law X} {γ γ' : ℝ}

/-- A non-negative quantity that is at least `q` with probability `p` has a mean of at least `p * q`. -/
theorem mul_le_ex {E : X → Prop} {f : X → ℝ} {p q : ℝ} (likely : p ≤ μ.pr E) (q0 : 0 ≤ q) (f0 : ∀ x, 0 ≤ f x)
    (large : ∀ x, E x → q ≤ f x) : p * q ≤ μ.ex f := by
  refine (mul_le_mul_of_nonneg_right likely q0).trans ?_
  rw [Law.pr, ← ex_mul_const]
  refine ex_mono fun x => ?_
  split
  · rw [one_mul]; exact large x ‹_›
  · rw [zero_mul]; exact f0 x

/-! ## Density -/

/-- `μ` is `γ`-dense in `Z`: with probability `γ`, a sample of `Z` is a sample of `μ`. -/
def DenseIn (γ : ℝ) (μ Z : Law X) : Prop := ∀ y, γ * μ.mass y ≤ Z.mass y

namespace DenseIn

theorem mono (h : DenseIn γ μ Z) (le : γ' ≤ γ) : DenseIn γ' μ Z := fun y =>
  (mul_le_mul_of_nonneg_right le (μ.mass_nonneg y)).trans (h y)

theorem congr {μ' Z' : Law X} (h : DenseIn γ μ Z) (left : μ = μ') (right : Z = Z') : DenseIn γ μ' Z' := left ▸ right ▸ h

theorem trans (h : DenseIn γ μ ν) (h' : DenseIn γ' ν Z) (pos : 0 ≤ γ') : DenseIn (γ' * γ) μ Z := fun y =>
  (mul_assoc _ _ _).le.trans ((mul_le_mul_of_nonneg_left (h y) pos).trans (h' y))

theorem mul_ex_le (h : DenseIn γ μ Z) {f : X → ℝ} (f0 : ∀ x, 0 ≤ f x) : γ * μ.ex f ≤ Z.ex f := by
  rw [μ.ex_eq_sum_of_subset (s := μ.support ∪ Z.support) Finset.subset_union_left,
    Z.ex_eq_sum_of_subset (s := μ.support ∪ Z.support) Finset.subset_union_right, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h x) (f0 x)

/-- The same map may be applied to both laws. -/
theorem bind (h : DenseIn γ μ Z) (f : X → Law Y) : DenseIn γ (μ >>= f) (Z >>= f) := fun y => by
  rw [mass_bind, mass_bind]
  exact h.mul_ex_le fun x => (f x).mass_nonneg y

/-- A law that is dense in every part of a mixture is dense in the mixture. -/
theorem mixture (ρ : Law Ω) {Z : Ω → Law X} (h : ∀ ω, DenseIn γ μ (Z ω)) : DenseIn γ μ (ρ >>= Z) := fun y => by
  rw [mass_bind]
  exact ρ.const_le_ex fun ω => h ω y

/-- It is enough that it is dense in the good parts, if these are likely. -/
theorem of_likely {ρ : Law Ω} {Z : Ω → Law X} {good : Ω → Prop} {p : ℝ} (likely : p ≤ ρ.pr good) (pos : 0 ≤ γ)
    (h : ∀ ω, good ω → DenseIn γ μ (Z ω)) : DenseIn (p * γ) μ (ρ >>= Z) := fun y => by
  rw [mass_bind, mul_assoc]
  exact mul_le_ex likely (mul_nonneg pos (μ.mass_nonneg y)) (fun ω => (Z ω).mass_nonneg y) fun ω ok => h ω ok y

/-- The part `μ` of `Z` can be exchanged for any law `ν`. This is no easier to notice than the difference of `μ` and `ν`. -/
theorem replace (h : DenseIn γ μ Z) (pos : 0 ≤ γ) (ν : Law X) :
    ∃ Z' : Law X, DenseIn γ ν Z' ∧ ∀ D, (Decision.mk Z' Z).adv D ≤ (Decision.mk ν μ).adv D := by
  have le_one : γ ≤ 1 := by simpa using h.mul_ex_le (f := fun _ => 1) fun _ => zero_le_one
  obtain ⟨s, hZ, hμ, hν⟩ : ∃ s : Finset X, Z.support ⊆ s ∧ μ.support ⊆ s ∧ ν.support ⊆ s :=
    ⟨Z.support ∪ μ.support ∪ ν.support, by grind⟩
  -- The new law is Z + γ (ν - μ).
  have low (y : X) : γ * ν.mass y ≤ Z.mass y + γ * (ν.mass y - μ.mass y) := by linarith [h y]
  have mean (f : X → ℝ) : ∑ y ∈ s, (Z.mass y + γ * (ν.mass y - μ.mass y)) * f y = Z.ex f + γ * (ν.ex f - μ.ex f) := by
    rw [Z.ex_eq_sum_of_subset hZ, μ.ex_eq_sum_of_subset hμ, ν.ex_eq_sum_of_subset hν, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  obtain ⟨Z', hZ'⟩ : ∃ Z' : Law X, ∀ f, Z'.ex f = Z.ex f + γ * (ν.ex f - μ.ex f) :=
    ⟨Law.ofFinset s (fun y => Z.mass y + γ * (ν.mass y - μ.mass y))
      (fun y _ => (mul_nonneg pos (ν.mass_nonneg y)).trans (low y)) (by simpa using mean fun _ => 1), mean⟩
  have mass (y : X) : Z'.mass y = Z.mass y + γ * (ν.mass y - μ.mass y) := hZ' _
  refine ⟨Z', fun y => (low y).trans (mass y).ge, fun D => ?_⟩
  rw [Decision.adv_eq, Decision.adv_eq]
  show |Z'.ex (acc D) - Z.ex (acc D)| ≤ |ν.ex (acc D) - μ.ex (acc D)|
  rw [hZ', add_sub_cancel_left, abs_mul, abs_of_nonneg pos]
  exact mul_le_of_le_one_left (abs_nonneg _) le_one

end DenseIn

/-! ## Density and indistinguishability together -/

variable [Subroutines] [Layout X] [Layout Y] {K L L' a b c : ℕ}

/-- `μ` is `γ`-dense in some law that is `L`-indistinguishable from `ν`. -/
def Pseudodense (γ : ℝ) (μ ν : Law X) (L : ℕ) : Prop := ∃ Z, DenseIn γ μ Z ∧ Alike Z ν L

theorem Alike.pseudodense (h : Alike μ ν L) : Pseudodense 1 μ ν L := ⟨μ, fun _ => (one_mul _).le, h⟩

namespace Pseudodense

theorem mono (h : Pseudodense γ μ ν L) (pos : 0 < L') (le : L' ≤ L) : Pseudodense γ μ ν L' :=
  let ⟨Z, dense, alike⟩ := h
  ⟨Z, dense, alike.mono pos le⟩

theorem less_dense (h : Pseudodense γ μ ν L) (le : γ' ≤ γ) : Pseudodense γ' μ ν L :=
  let ⟨Z, dense, alike⟩ := h
  ⟨Z, dense.mono le, alike⟩

theorem mixture (ρ : Law Ω) {μ ν : Ω → Law X} (h : ∀ ω, Pseudodense γ (μ ω) (ν ω) L) : Pseudodense γ (ρ >>= μ) (ρ >>= ν) L := by
  choose Z dense alike using h
  refine ⟨ρ >>= Z, fun y => ?_, .mixture ρ alike⟩
  rw [mass_bind, mass_bind, ← ex_const_mul]
  exact ex_mono fun ω => dense ω y

theorem bind (h : Pseudodense γ μ ν (K ^ b)) (two : 2 ≤ K) {f : X → Law Y} (hf : Prog (gates (K ^ 2)) f (K ^ c))
    (loss : a < b ∧ c + 1 < b) : Pseudodense γ (μ >>= f) (ν >>= f) (K ^ a) :=
  let ⟨Z, dense, alike⟩ := h
  ⟨Z >>= f, dense.bind f, alike.image two hf loss⟩

/-- **The relation is transitive.** The densities multiply and the advantages add. -/
theorem trans (h : Pseudodense γ μ ν (K ^ b)) (h' : Pseudodense γ' ν ρ (K ^ b)) (two : 2 ≤ K) (pos : 0 ≤ γ') (loss : a < b) :
    Pseudodense (γ' * γ) μ ρ (K ^ a) := by
  obtain ⟨Z, dense, alike⟩ := h
  obtain ⟨Z', dense', alike'⟩ := h'
  obtain ⟨Z'', dense'', close⟩ := dense'.replace pos Z
  refine ⟨Z'', dense.trans dense'' pos, fun D attacker => ?_⟩
  have le : K ^ a ≤ K ^ b := by poly
  have twice := mul_inv_le_inv (F := 2) (L := K ^ b) (L' := K ^ a) (Nat.pow_pos (by omega)) (by clear le; poly)
  replace attacker := ((attackOps_mono le).lift attacker).le le
  rw [Nat.cast_ofNat] at twice
  linarith only [twice, Decision.adv_triangle Z'' Z' ρ D, close D, alike D attacker, alike' D attacker]

/-- A chain of three steps. -/
theorem chain (h₁ : Pseudodense γ μ ν (K ^ (a + 2))) (h₂ : Pseudodense γ' ν ρ (K ^ (a + 2))) (h₃ : Alike ρ τ (K ^ (a + 1)))
    (two : 2 ≤ K) (pos : 0 ≤ γ') : Pseudodense (γ' * γ) μ τ (K ^ a) :=
  ((h₁.trans h₂ two pos (Nat.lt_succ_self _)).trans h₃.pseudodense two zero_le_one a.lt_succ_self).less_dense (one_mul _).ge

end Pseudodense
end DecodingToLWE
