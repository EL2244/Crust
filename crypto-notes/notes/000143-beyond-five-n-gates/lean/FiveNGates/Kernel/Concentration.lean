import FiveNGates.Kernel.Contraction
import FiveNGates.RandomCuts.Regions

/-!
# The hidden bits of a random region are close to their mean

A region of the kernel gives a region of the drawing, in which each vertex goes with its home. The hidden bits are then
a sum of one bounded term for each wire, which looks only at the homes of its two ends.
-/

noncomputable section

namespace FiveNGates

open Finset Real Classical

variable {n : ℕ} {D : Drawing n} {k : ℝ}

theorem Drawing.ex_hiddenBits {Ω : Type} (μ : Law Ω) (R : Ω → Set D.Vertex) (ℓ : D.Wire → ℝ) :
    (μ.ex fun ω => D.hiddenBits (R ω) ℓ) =
      (∑ x, μ.pr fun ω => .input x ∈ R ω) - ∑ w, (μ.pr fun ω => D.Leaves (R ω) w) * ℓ w := by
  simp only [hiddenBits, Law.ex_sub, Law.ex_sum, Law.ex_mul_const, ex_ind]

namespace Snipping

variable (K : Snipping D)

/-- The vertices whose home is in `R`, together with the vertices in `shared`, which both parties hold. -/
def region (shared : Set D.Vertex) (R : Set K.Vertex) : Set D.Vertex := {v | v ∈ shared ∨ K.home v ∈ R}

@[simp] theorem mem_region {shared : Set D.Vertex} {R : Set K.Vertex} {v : D.Vertex} :
    v ∈ K.region shared R ↔ v ∈ shared ∨ K.home v ∈ R := Iff.rfl

/-- With at most `m` wires, the hidden bits fall `d` below their mean with probability at most
`exp (-d² / (352 k m))`. -/
theorem pr_hiddenBits_lt (X : RandomRegions K.Vertex k) (hk : 0 < k) (ς : Bool) (shared : Set D.Vertex) {ℓ : D.Wire → ℝ}
    (bounded : ∀ w, 0 ≤ ℓ w ∧ ℓ w ≤ 4) {h d m : ℝ} (hd : 0 ≤ d) (wires : Fintype.card D.Wire ≤ m)
    (mean : h + d ≤ X.law.ex fun R => D.hiddenBits (K.region shared (R ς)) ℓ) :
    (X.law.pr fun R => D.hiddenBits (K.region shared (R ς)) ℓ < h) ≤ exp (-(d ^ 2 / (352 * k * m))) := by
  let Y (w : D.Wire) (R : Set K.Vertex) :=
    ind ((∃ x, w = .input x) ∧ D.tail w ∈ K.region shared R) - ind (D.Leaves (K.region shared R) w) * ℓ w
  have sum (R) : ∑ w, Y w R = D.hiddenBits (K.region shared R) ℓ := by
    rw [sum_sub_distrib, D.sum_wire]
    simp [Drawing.hiddenBits]
  have := X.subGaussian ς Y (fun w z => K.home (D.tail w) = z ∨ K.home (D.head w) = z) (d := 11) (c := 4) hk
    (by norm_num)
    (fun w R R' same => by simp only [Y, Drawing.Leaves, mem_region, same _ (.inl rfl), same _ (.inr rfl)])
    (fun z => (sum_le_sum fun w _ => ind_le_add id).trans
      ((K.sum_wire_ends_le fun v => ind_nonneg (v = z)).trans_eq (by rw [sum_ind_eq, mul_one])))
    (fun w R => by
      have term (p q : Prop) : |ind p - ind q * ℓ w| ≤ 4 := by
        by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, ind_true, ind_false] <;>
          exact abs_le.2 ⟨by linarith [(bounded w).2], by linarith [(bounded w).1]⟩
      exact term ..)
  simp only [sum] at this
  have tail := (this.mono (w := 176 * k * m) (by linarith [mul_le_mul_of_nonneg_left wires hk.le])).lower hd
  exact (Law.pr_mono _ fun R lt => by linarith).trans (tail.trans_eq (by congr 3; ring))

end Snipping

end FiveNGates
