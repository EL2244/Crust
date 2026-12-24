import ThreeXors.Background.Library
import ThreeXors.ThreeObjects.HintProblem.GeneralizedHintProblem

/-! # Hard hint problems from indistinguishability

A generalized hint problem is hard if it has random instances with the answer 0 and random instances with the answer 1
that look alike (`not_solved`). Other papers apply this to a function whose output blocks serve as the labels of its own
input bits. The main theorem does not need this file. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs
open Pke.Keys

/-- Suppose that for each bit b the instance at a random pair `y b ξ` has the answer b, and that up to advantage ε it
looks like a distribution ν that does not depend on b. Then no solver has an advantage above ε, since on ν it would
output each of 0 and 1 with probability above 1/2. -/
theorem not_solved {R I P Ξ : Type} [Bits R] [Finite I] [Bits P] [Finite P] [Nonempty P] [Finite Ξ] [Nonempty Ξ]
    {φ : R × (I → F2) → I → P} {v₀ : I} {Z : ℕ} {η ε : ℝ}
    (y : F2 → Ξ → R × (I → F2)) (hy : ∀ b ξ, (y b ξ).2 v₀ = b) (ν : Law (R × (I → F2 → P)))
    (close : ∀ b, (law fun p : Ξ × (I → F2 → P) => ((y b p.1).1, plant₂ (φ (y b p.1)) (y b p.1).2 p.2)) ≈[Z, ε] ν)
    (lt : ε < η) : ¬Solved φ v₀ Z η := by
  rintro ⟨Ω, _, _, A, hA, solves⟩
  have often (b : F2) : 1 / 2 + η - ε ≤ (unif Ω).ex fun ω => ν.pr fun a => A ω a = b := by
    have same := (unif Ω).abs_ex_sub_le_const fun ω => (close b).accept (hA ω) b
    linarith [(abs_le.1 same).2, solves_random_instance solves (y b) (hy b)]
  have total : ((unif Ω).ex fun ω => (ν.pr fun a => A ω a = 0) + ν.pr fun a => A ω a = 1) ≤ 1 :=
    Law.ex_le_const _ fun ω => by simp only [← F2.ne_one_iff, Law.pr_not, sub_add_cancel, le_rfl]
  rw [Law.ex_add] at total
  linarith [often 0, often 1]

variable {m p : ℕ}

/-- The output block that is the label of hidden bit v. Bit 0 gets the extra block `none`, and bit i + 1 gets block
i. -/
def op (v : Fin (m + 1)) : Option (Fin m) := Fin.cases none some v

/-- The selected labels given by a function G with p public bits, m secret bits and m + 1 output blocks. The hidden bits
1, …, m are the secret input of G, and the labels are its output blocks. Hidden bit 0 has no effect on them. -/
def labels (G : (Fin p ⊕ Fin m → F2) → Option (Fin m) × Fin m → F2) (q : V p × V (m + 1)) (v : Fin (m + 1)) : V m :=
  fun j => G (Sum.elim q.1 fun i => q.2 i.succ) (op v, j)

end Pke.WeakPrfs
