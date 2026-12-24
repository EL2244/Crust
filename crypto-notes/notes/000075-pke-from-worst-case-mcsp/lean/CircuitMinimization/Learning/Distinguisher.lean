import CircuitMinimization.Definitions
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Uniform

/-! # A learner tells labels from random bits

Run the learner on the first examples and the next point, and compare its prediction with the next label. -/

namespace CircuitMinimization
open Complexity Cryptography
open BlockCiphers.Standard (Learner predictionError)

variable {n s T q : ℕ}

/-- Given more independent examples than A reads, one further gate tests whether A mispredicts a fresh one. -/
theorem exists_mistake_test {A : Learner (Str n) F2 T} (circuit : HasCirc A T) (more : T < q) :
    ∃ wrong : (Fin q → Str n × F2) → F2, HasCirc wrong q ∧ ∀ μ : Law (Str n × F2),
      (μ.iid (Fin q)).pr (wrong · = 1) = (μ.iid (Fin T)).ex fun known => μ.pr fun new => A (known, new.1) ≠ new.2 := by
  let wrong (e : Fin (T + 1) → Str n × F2) : F2 := A (fun i => e i.castSucc, (e (.last T)).1) + (e (.last T)).2
  have cheap : HasCirc wrong (T + 1) := HasCirc.op (· + ·) (circuit.comp_proj (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop))
  refine ⟨_, (cheap.comp_proj (f := fun (e : Fin q → _) i => e (i.castLE more)) (by fun_prop)).mono more, fun μ => ?_⟩
  refine (congrArg (·.pr (wrong · = 1)) (Law.pi_map_comp (fun _ => μ) (Fin.castLE_injective more))).trans ?_
  simp only [Law.pi_finSnoc, Law.pr_bind, Law.pr_map, wrong, Fin.snoc_castSucc, Fin.snoc_last, F2.add_eq_one_iff]

/-- The test finds a mistake at most a quarter of the time if the labels come from a small circuit, and half of the time if they are
uniform. -/
theorem Learnable.distinguish (h : Learnable n s T) (more : T < q) {F : Law (TruthTable n)} {D : Law (Str n)} {ε : ℝ}
    (small : ∀ f ∈ F.support, HasCirc f s)
    (secure : (F.bind fun f => (D.map fun x => (x, f x)).iid (Fin q)) ≈[q, ε] (D.prod (unif F2)).iid (Fin q)) : 1 / 4 ≤ ε := by
  obtain ⟨r, A, circuit, learns⟩ := h
  obtain ⟨j, typical⟩ := (unif (Fin (r + 1))).exists_le_ex fun j => F.ex fun f => predictionError (A j) f D
  rw [Law.ex_comm] at typical
  replace typical := typical.trans (F.ex_le_const_support fun f mem => learns f D (small f mem))
  obtain ⟨wrong, cheap, chance⟩ := exists_mistake_test (circuit j) more
  have real (f : TruthTable n) : ((D.map fun x => (x, f x)).iid (Fin q)).pr (wrong · = 1) = predictionError (A j) f D := by
    rw [chance, Law.iid, Law.pi_map]
    rfl
  have fair (b : F2) : (unif F2).pr (b ≠ ·) = 1 / 2 := by
    simp only [ne_comm (a := b), ne_eq, Law.pr_not, pr_unif_eq, ZMod.card]
    norm_num
  have ideal : ((D.prod (unif F2)).iid (Fin q)).pr (wrong · = 1) = 1 / 2 := by simp only [chance, Law.pr_prod, fair, Law.ex_const]
  have close := (abs_sub_le_iff.1 (secure wrong cheap)).2
  simp only [Law.pr_bind, real, ideal] at close
  linarith

end CircuitMinimization
