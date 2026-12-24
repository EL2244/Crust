import FregeModP.SmallRank.OneGate
/-!
# Step 2: modulo its errors, an approximate gate obeys its truth table

From here on degrees are counted in units of Δ, and we calculate in the spaces J_r, which the equations and the error
functions generate. An event is *ruled out* if some member of J_r is 1 wherever it holds. Such events can be joined by
adding their degrees, and this takes the place of Lemma 7.5.
-/
noncomputable section
namespace FregeModP
open Finset Submodule Classical
variable {p : ℕ} {Ω : Type} {E : Equations p Ω}

/-- A set of error functions, to be added to the equations `E`, and the unit of degree. -/
structure Errors (E : Equations p Ω) where
  functions : Set (Ω → ZMod p)
  Δ : ℕ

namespace Errors
variable (𝓔 : Errors E)

/-- J_r = I_(rΔ) + ∑ B_(rΔ) e. -/
def J (r : ℕ) : Submodule (ZMod p) (Ω → ZMod p) := E.I (r * 𝓔.Δ) ⊔ E.multiples (r * 𝓔.Δ) 𝓔.functions

/-- Up to the errors, `Z` says that no function in `Γ` is true (7.5). -/
structure IsNor (Z : Ω → Bool) (Γ : Finset (Ω → Bool)) : Prop where
  degree : bit p Z ∈ E.B 𝓔.Δ
  combination : 1 - bit p Z ∈ E.multiples 𝓔.Δ (bit p '' Γ)
  errors : ∀ g ∈ Γ, bit p g * bit p Z ∈ 𝓔.J 0

/-- The equations and the errors rule out the event `P` in degree `r`. -/
def RulesOut (r : ℕ) (P : Ω → Prop) : Prop := ∃ f ∈ 𝓔.J r, f ∈ E.B (r * 𝓔.Δ) ∧ ∀ ω, P ω → f ω = 1

variable {𝓔} {a b r r' : ℕ} {f g : Ω → ZMod p} {P Q : Ω → Prop} {X Y Z : Ω → Bool} {Γ Γ' : Finset (Ω → Bool)}

theorem RulesOut.impossible (h : ∀ ω, ¬P ω) : 𝓔.RulesOut r P := ⟨0, zero_mem _, zero_mem _, fun ω hω => (h ω hω).elim⟩

variable [E.Filtered]

theorem mul_mem (hf : f ∈ E.B (a * 𝓔.Δ)) (hg : g ∈ 𝓔.J b) (le : a + b ≤ r) : f * g ∈ 𝓔.J r := by
  have degree : a * 𝓔.Δ + b * 𝓔.Δ ≤ r * 𝓔.Δ := by rw [← add_mul]; gcongr
  obtain ⟨test, htest, error, herror, rfl⟩ := mem_sup.1 hg
  rw [mul_add]
  exact add_mem_sup (E.mul_test hf htest degree) <| E.mul_multiples herror fun h hh e he =>
    mul_assoc f h e ▸ E.mem_multiples (E.mul_mem hf hh degree) he

theorem mul_mem_succ (hf : f ∈ E.B 𝓔.Δ) (hg : g ∈ 𝓔.J r) : f * g ∈ 𝓔.J (r + 1) :=
  mul_mem (a := 1) (by rwa [one_mul]) hg (by omega)

theorem mono (hg : g ∈ 𝓔.J r) (le : r ≤ r') : g ∈ 𝓔.J r' := by
  simpa using mul_mem (a := 0) (r := r') (E.one_mem _) hg (by omega)

theorem error_mem (he : f ∈ 𝓔.functions) : f ∈ 𝓔.J 0 :=
  mem_sup_right (mem_of_eq (E.mem_multiples (E.one_mem _) he) (one_mul f).symm)

/-- Suppose that 1 ∈ J_r. If all errors annihilate `f`, then `f` is a test, in a slightly higher degree. -/
theorem test_of_annihilated {k k' : ℕ} (one : 1 ∈ 𝓔.J r) (hf : f ∈ E.B k) (le : k ≤ k')
    (annihilated : ∀ e ∈ 𝓔.functions, e * f ∈ E.I k') : f ∈ E.I (k' + r * 𝓔.Δ) := by
  obtain ⟨test, htest, error, herror, eq⟩ := mem_sup.1 one
  rw [← mul_one f, ← eq, mul_add]
  exact add_mem (E.mul_test hf htest (by omega)) <| E.mul_multiples herror fun h hh e he =>
    mem_of_eq (E.mul_test hh (annihilated e he) (by omega)) (by ring)

/-! ## Events that are ruled out -/

theorem RulesOut.mono (h : 𝓔.RulesOut r P) (le : r ≤ r') (imp : ∀ ω, Q ω → P ω) : 𝓔.RulesOut r' Q := by
  obtain ⟨f, hJ, hB, one⟩ := h
  exact ⟨f, Errors.mono hJ le, E.mono_B hB (by gcongr), fun ω hω => one ω (imp ω hω)⟩

theorem RulesOut.or (h : 𝓔.RulesOut r P) (h' : 𝓔.RulesOut r' Q) : 𝓔.RulesOut (r + r') fun ω => P ω ∨ Q ω := by
  obtain ⟨f, fJ, fB, f1⟩ := h
  obtain ⟨g, gJ, gB, g1⟩ := h'
  refine ⟨f + (1 - f) * g, add_mem (Errors.mono fJ (by omega)) (mul_mem (E.one_sub_mem fB) gJ le_rfl), ?_, ?_⟩
  · rw [add_mul]
    exact add_mem (E.mono_B fB (by omega)) (E.mul_mem (E.one_sub_mem fB) gB le_rfl)
  · rintro ω (hω | hω)
    exacts [by simp [f1 ω hω], by simp [g1 ω hω]]

theorem RulesOut.any {α : Type} {l : List α} {size : α → ℕ} {P : α → Ω → Prop}
    (h : ∀ a ∈ l, 𝓔.RulesOut (r * size a) (P a)) : 𝓔.RulesOut (r * (l.map size).sum) fun ω => ∃ a ∈ l, P a ω := by
  induction l with
  | nil => exact .impossible (by simp)
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    exact (h.1.or (ih h.2)).mono (by simp [mul_add]) (by simp)

/-- An event of low degree that is ruled out has its own indicator in J. -/
theorem RulesOut.indicator_mem (h : 𝓔.RulesOut r P) (degree : indicator p P ∈ E.B (a * 𝓔.Δ)) :
    indicator p P ∈ 𝓔.J (r + a) := by
  obtain ⟨f, hJ, -, one⟩ := h
  refine mem_of_eq (mul_mem degree hJ (by omega)) (funext fun ω => ?_)
  by_cases hω : P ω <;> simp [hω, one]

/-! ## Approximate gates -/

/-- A gate with one input is exact. -/
theorem isNor_singleton (degree : bit p X ∈ E.B 𝓔.Δ) : 𝓔.IsNor (fun ω => !X ω) {X} where
  degree := bit_not (p := p) X ▸ E.one_sub_mem degree
  combination := mem_of_eq (E.mem_multiples (g := bit p X) (E.one_mem _) (by simp)) (by rw [bit_not]; ring)
  errors g hg := mem_of_eq (zero_mem _) <| funext fun ω => by cases h : X ω <;> simp [mem_singleton.1 hg, h]

/-- If `f` excludes each input, then it excludes that the gate sees a true input. -/
theorem IsNor.mul_one_sub (hZ : 𝓔.IsNor Z Γ) (excludes : ∀ g ∈ Γ, bit p g * f ∈ 𝓔.J r) :
    f * (1 - bit p Z) ∈ 𝓔.J (r + 1) := by
  refine E.mul_multiples hZ.combination ?_
  rintro h hh _ ⟨g, hg, rfl⟩
  exact mem_of_eq (mul_mem_succ hh (excludes g hg)) (by ring)

/-- **Binary connectives (7.4).** The gate on `Γ ∪ Γ'` is the conjunction of the gates on `Γ` and on `Γ'`, although
the three were approximated independently. -/
theorem IsNor.union (hZ : 𝓔.IsNor Z (Γ ∪ Γ')) (hX : 𝓔.IsNor X Γ) (hY : 𝓔.IsNor Y Γ') :
    bit p Z - bit p X * bit p Y ∈ 𝓔.J 2 := by
  have first := hX.mul_one_sub fun g hg => hZ.errors g (mem_union_left _ hg)
  have second := hY.mul_one_sub fun g hg => hZ.errors g (mem_union_right _ hg)
  have both : bit p X * bit p Y * (1 - bit p Z) ∈ 𝓔.J 2 := hZ.mul_one_sub fun g hg => by
    rcases mem_union.1 hg with hg | hg
    · exact mem_of_eq (mul_mem_succ hY.degree (hX.errors g hg)) (by ring)
    · exact mem_of_eq (mul_mem_succ hX.degree (hY.errors g hg)) (by ring)
  -- Z - X Y = Z (1 - X) + X Z (1 - Y) - X Y (1 - Z).
  exact mem_of_eq (sub_mem (add_mem (mono first (by omega)) (mul_mem_succ hX.degree second)) both) (by ring)

/-- The square of Z - X Y is 1 wherever the truth table is violated. -/
theorem IsNor.truth_table (hZ : 𝓔.IsNor Z (Γ ∪ Γ')) (hX : 𝓔.IsNor X Γ) (hY : 𝓔.IsNor Y Γ') :
    𝓔.RulesOut 4 fun ω => Z ω ≠ (X ω && Y ω) := by
  have degree : bit p Z - bit p X * bit p Y ∈ E.B (2 * 𝓔.Δ) :=
    sub_mem (E.mono_B hZ.degree (by omega)) (E.mul_mem hX.degree hY.degree (by omega))
  refine ⟨_, mul_mem degree (hZ.union hX hY) le_rfl, E.mul_mem degree degree (by omega), fun ω => ?_⟩
  simp only [Pi.mul_apply, Pi.sub_apply, bit_apply]
  cases Z ω <;> cases X ω <;> cases Y ω <;> simp

end Errors
end FregeModP
