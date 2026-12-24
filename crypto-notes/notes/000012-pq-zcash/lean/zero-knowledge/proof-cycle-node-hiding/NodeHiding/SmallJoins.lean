import NodeHiding.IopHiding
/-! Small joins. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F
attribute [local irreducible] tot dot hatK hatF ext oo ss ff W' GG sent runc
variable {P} {W W₂ : ℕ → ℕ → K} {x : Fin 8 → K}

theorem law_of' {Ω Ω' B C : Type} {μ : Law Ω} {ν : Law Ω'} {φ : Ω → B} {φ' : Ω' → B} (g : B → C)
    (a : μ.map φ = ν.map φ') : μ.map (fun μ => g (φ μ)) = ν.map fun μ => g (φ' μ) := by
  refine ext_E fun f => ?_
  simpa only [E_map] using congrArg (fun l => Law.E l fun v => f (g v)) a

theorem dot_one (a : ℕ → F) (b : F) :
    dot a (nat fun p : Fin k0 => if (p : ℕ) = 96 then b else 0) = a 96 * b := by
  rw [dot, sum_eq_single_of_mem 96 (mem_range.mpr (by norm_num))]
  · rw [nat_fun fun p => if p = 96 then b else 0, if_pos (by norm_num [k0]), if_pos rfl]
  · intro p _ e
    rw [nat_fun fun p => if p = 96 then b else 0, if_neg e, ite_self, mul_zero]

theorem run_cut [Finite K] [Finite F] (μ : Mask K F) (Γ : List (Option (Vw K F)) → Coin F) (n : ℕ) :
    let r := run ((iop S P).msg x W μ) Γ n
    let v := trace (InCut S) (prover S P W μ) (fun ms => Γ (ms.map some)) n
    r.1.reduceOption = v.1 ∧ ((r.1 = v.1.map some ∧ r.2 = v.2) ∨ (¬ InCut S r.2 ∧ ¬ InCut S v.2)) := by
  induction n with
  | zero => simp [run, trace]
  | succ n ih =>
    simp only [run, trace, iop_msg] at ih ⊢
    generalize run ((iop S P).msg x W μ) Γ n = r at ih ⊢
    generalize trace (InCut S) (prover S P W μ) (fun ms => Γ (ms.map some)) n = v at ih ⊢
    obtain ⟨a, ⟨b, d⟩ | ⟨b, d⟩⟩ := ih
    · rw [d]
      by_cases g : InCut S v.2
      · simp only [if_pos g, List.reduceOption_cons_of_some, a, true_and]
        exact .inl (by simp only [b, List.map_cons, and_self])
      · simp only [if_neg g, List.reduceOption_cons_of_none, a, true_and]
        exact .inr ⟨fun e => g (e.tail S), g⟩
    · simp only [if_neg b, if_neg d, List.reduceOption_cons_of_none, a, true_and]
      exact .inr ⟨fun e => b (e.tail S), d⟩
end NodeHiding
