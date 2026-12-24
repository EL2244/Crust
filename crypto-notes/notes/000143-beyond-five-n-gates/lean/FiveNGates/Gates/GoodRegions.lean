import FiveNGates.Conversation
import FiveNGates.Kernel.Contraction

/-!
# What the cut with shares has to deliver

Only an AND gate needs both shares in one place, so the two regions may overlap anywhere else. The paper's constants are
`ε = 10⁻⁹` for the rate of the decomposition, and `η = 10⁻⁶` for the hidden bits that we ask of each party.
-/

noncomputable section

namespace FiveNGates

open Finset Classical

variable {n : ℕ} {D : Drawing n}

namespace Circuit

variable (C : Circuit D)

/-- The vertex is a gate that is not affine. -/
@[simp] def IsAnd : D.Vertex → Prop
  | .gate g => ¬IsAffine (C.op g)
  | _ => False

variable {C} in
theorem IsAnd.exists_gate {v : D.Vertex} (h : C.IsAnd v) : ∃ g, v = .gate g ∧ C.IsAnd (.gate g) := by
  cases v <;> simp_all

/-- The function of a gate, with `a` as its argument number `i` and `b` as the other. -/
def opAt (g : D.Gate) (i : Bool) (a b : F2) : F2 := bif i then C.op g b a else C.op g a b

theorem val_gate_at (t : BitString n) (g : D.Gate) (i : Bool) :
    C.val t (.gate g) = C.opAt g i (C.val t (D.arg g i)) (C.val t (D.arg g (!i))) := by
  cases i <;> exact C.val_gate t g

/-- On nearly all inputs drawn from `μ`, what a party with the region `R` gives away fits into `n - η n + 1` bits. -/
def IsTerse (R : Set D.Vertex) (μ : Law (BitString n)) : Prop :=
  ∃ S : Finset (BitString n), μ.pr (· ∉ S) ≤ 2 ^ (-√n) / 4 ∧
    #(S.image (C.view (D.exposed R))) ≤ (2 : ℝ) ^ (n - n / 10 ^ 6 + 1 : ℝ)

end Circuit

namespace Snipping

variable (K : Snipping D)

/-- The wire leads from a snipped input to a gate. -/
def ReadOnce (w : D.Wire) : Prop := (D.head w).IsGate ∧ ∃ x ∈ K.inputs, w = .input x

/-- The inner gates and their inputs belong to both parties. -/
def shared : Set D.Vertex := {v | ∃ w, K.ReadOnce w ∧ (D.tail w = v ∨ D.head w = v)}

/-- In a *modified* circuit, every inner gate adds its snipped input to a function of its other argument. -/
def IsModified (C : Circuit D) : Prop := ∀ g i, K.ReadOnce (D.arg g i) → ∀ a b, C.opAt g i a b = a + C.opAt g i 0 b

/-- There are two terse regions that contain the inner gates and have no AND gate in common. -/
def HasGoodRegions (C : Circuit D) (μ : Law (BitString n)) : Prop :=
  ∃ R : Bool → Set D.Vertex, (∀ ς, K.shared ⊆ R ς) ∧ (∀ v, C.IsAnd v → ∃ ς, v ∉ R ς) ∧ ∀ ς, C.IsTerse (R ς) μ

variable {K} {g : D.Gate} {i : Bool} {C : Circuit D}

theorem readOnce_arg : K.ReadOnce (D.arg g i) ↔ ∃ x ∈ K.inputs, D.arg g i = .input x := by simp [ReadOnce]

/-- Only one snipped input hangs from a gate. -/
theorem ReadOnce.not_other (h : K.ReadOnce (D.arg g i)) : ¬K.ReadOnce (D.arg g (!i)) := by
  obtain ⟨-, x, hx, eq⟩ := h
  rintro ⟨-, y, hy, eq'⟩
  obtain rfl := K.injective x hx y hy (by simp [← eq, ← eq'])
  simpa using eq.trans eq'.symm

theorem IsModified.not_isAnd (h : K.IsModified C) {v : D.Vertex} (inner : K.IsInner v) : ¬C.IsAnd v := fun and => by
  obtain ⟨g, rfl, and⟩ := and.exists_gate
  obtain ⟨x, hx, head⟩ := inner
  obtain ⟨i, eq⟩ := Drawing.head_eq_gate.1 head
  have adds := h g i (readOnce_arg.2 ⟨x, hx, eq.symm⟩) 1
  refine and ?_
  cases i <;> simp only [Circuit.opAt, cond] at adds <;> rw [IsAffine, adds 0, adds 1]
  exacts [(by decide : ∀ a b : F2, a + b + (1 + a) + (1 + b) = 0) _ _,
    (by decide : ∀ a b : F2, a + (1 + a) + b + (1 + b) = 0) _ _]

theorem IsModified.shared_subset (h : K.IsModified C) : K.shared ⊆ {v | ¬C.IsAnd v} := by
  rintro v ⟨w, ⟨-, x, hx, rfl⟩, rfl | rfl⟩
  exacts [id, h.not_isAnd (K.isInner_head hx)]

end Snipping

end FiveNGates
