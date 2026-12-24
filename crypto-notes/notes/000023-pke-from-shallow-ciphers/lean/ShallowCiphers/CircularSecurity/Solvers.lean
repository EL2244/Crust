import ShallowCiphers.Background.Basic

/-! # Solvers and planted tables

A solver has to succeed on every instance. So it also succeeds on a mixture of instances with the same answer, and on
anything that looks like one. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Function

namespace Solved
variable {W W' X X' Ω : Type} [Bits X] [Bits X'] {problem : W → Law X} {answer : W → F2} {answer' : W' → F2}
  {Z Z' T : ℕ} {η η' ε : ℝ}

theorem mono (h : Solved problem answer Z η) (larger : Z ≤ Z') (less : η' ≤ η) : Solved problem answer Z' η' :=
  let ⟨solver, small, finds⟩ := h
  ⟨solver, fun A drawn => (small A drawn).mono larger, fun w => le_trans (by linarith) (finds w)⟩

/-- A reduction is a random circuit that turns each instance into one of another problem, with the same answer. -/
theorem of_reduction {problem' : W' → Law X'} (h : Solved problem' answer' Z η) (coins : Law Ω) (reduce : Ω → X → X')
    (size : ∀ ω, HasCirc (reduce ω) T) (pick : W → W') (same : ∀ w, answer' (pick w) = answer w)
    (reduces : ∀ w, (coins.bind fun ω => (problem w).map (reduce ω)) = problem' (pick w)) :
    Solved problem answer (Z + T) η := by
  obtain ⟨solver, small, finds⟩ := h
  refine ⟨solver.bind fun A => coins.map fun ω x => A (reduce ω x), ?_, fun w => ?_⟩
  · simp only [Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨A, drawn, ω, -, rfl⟩
    exact (small A drawn).comp (size ω)
  · simpa only [← reduces, same, Law.ex_bind, Law.ex_map, Law.pr_bind, Law.pr_map] using finds (pick w)

/-- If each instance looks like a mixture of instances of a solved problem, then the same solver does almost as well. -/
theorem of_mixture {problem' : W' → Law X} (h : Solved problem' answer' Z η) (coins : W → Law Ω) (pick : W → Ω → W')
    (same : ∀ w ω, answer' (pick w ω) = answer w)
    (close : ∀ w, ((coins w).bind fun ω => problem' (pick w ω)) ≈[Z, ε] problem w) : Solved problem answer Z (η - ε) := by
  obtain ⟨solver, small, finds⟩ := h
  refine ⟨solver, small, fun w => ?_⟩
  have mixture := ((coins w).const_le_ex fun ω => finds (pick w ω)).trans_eq (Law.ex_comm ..)
  have near := solver.ex_le_const_support fun A drawn => (abs_le.1 ((close w).accept (small A drawn) (answer w))).2
  simp only [same, Law.ex_sub, Law.pr_bind] at mixture near
  linarith

/-- Nobody finds a bit from something that is independent of it. -/
theorem advantage_nonpos {D : Law X} (h : Solved (fun _ => D) (fun b => b) Z η) : η ≤ 0 := by
  obtain ⟨solver, -, finds⟩ := h
  have zero := finds 0
  simp only [← F2.ne_one_iff, ne_eq, Law.pr_not, Law.ex_sub, Law.ex_const] at zero
  linarith [finds 1]

end Solved

/-! ## Planted tables -/

variable {I I' P P' α : Type}

/-- Writes the labels into a table, at the entries that the hidden bits select. -/
def plant (labels : I → P) (hidden : I → F2) (noise : I → F2 → P) : I → F2 → P :=
  fun q b => if b = hidden q then labels q else noise q b

variable [Finite I] [Finite I'] [Finite P] [Nonempty P] [Finite P'] [Nonempty P'] (labels : I → P) (hidden : I → F2)

theorem planted_eq_law : planted labels hidden = law (plant labels hidden) := rfl

/-- The entries are independent. -/
theorem planted_eq_pi :
    planted labels hidden = .pi fun q => .pi fun b => if b = hidden q then .pure (labels q) else unif P := by
  have entry (q : I) (b : F2) :
      (if b = hidden q then Law.pure (labels q) else unif P) = law fun y : P => if b = hidden q then labels q else y := by
    split_ifs <;> simp
  simp only [entry, ← law_pi_eq_pi, planted]

theorem planted_map {cut : P → P'} (uniform : law cut = unif P') :
    ((planted labels hidden).map fun Y q b => cut (Y q b)) = planted (fun q => cut (labels q)) hidden := by
  simp only [planted, law_map, apply_ite cut]
  exact law_comp (law_pi_unif fun _ => law_pi_unif fun _ => uniform) (plant (fun q => cut (labels q)) hidden)

/-- Further rows can be added by someone who knows their labels and hidden bits. -/
theorem planted_extend {e : I → I'} (distinct : Injective e) (labels' : I' → P) (hidden' : I' → F2) :
    planted (extend e labels labels') (extend e hidden hidden') =
      (unif _).bind fun noise => (planted labels hidden).map fun Y => extend e Y (plant labels' hidden' noise) := by
  rw [planted_eq_law, ← law_comp (law_extend distinct), law_prod]
  refine Law.bind_congr _ fun noise' => law_congr fun noise => funext₂ fun q b => ?_
  by_cases old : ∃ i, e i = q
  · obtain ⟨i, rfl⟩ := old
    simp only [plant, distinct.extend_apply]
  · simp only [plant, extend_apply' _ _ _ old]

theorem planted_cons {k : ℕ} (label : P) (labels : Fin k → P) (b : F2) (hidden : Str k) :
    planted (Fin.cons label labels) (Fin.cons b hidden) =
      (unif (F2 → P)).bind fun row => (planted labels hidden).map fun Y => Fin.cons (update row b label) Y := by
  rw [planted_eq_law, law_finCons]
  refine Law.bind_congr _ fun row => law_congr fun noise => funext₂ fun q b' => ?_
  cases q using Fin.cases <;> simp [plant, update_apply]

/-- If the labels are uniform, one may as well draw a uniform table and read them off. -/
theorem planted_uniform_labels (F : (I → P) → (I → F2 → P) → α) :
    ((unif (I → P)).bind fun labels => (planted labels hidden).map (F labels)) =
      law fun Y : I → F2 → P => F (fun q => Y q (hidden q)) Y := by
  let exchange (p : (I → P) × (I → F2 → P)) := (fun q => p.2 q (hidden q), plant p.1 hidden p.2)
  have involution : Involutive exchange := fun p =>
    Prod.ext (by simp [exchange, plant]) (funext₂ fun q b => by by_cases h : b = hidden q <;> simp [exchange, plant, h])
  rw [← law_snd (Ξ := I → P), ← law_comp (law_bijective involution.bijective), law_prod]
  simp [exchange, planted_eq_law, plant]

end ShallowCiphers
