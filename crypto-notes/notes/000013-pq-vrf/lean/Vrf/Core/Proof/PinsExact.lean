import Vrf.Core.Proof.PinsSystem
import Vrf.Core.Proof.Tables
import Vrf.Core.Statement.PinsExact
/-! # The hard problems and the ideal primitives as sums -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum Matrix Finset
variable {Q Ω : Type} {R : Q → Type}

theorem pr_tabled [Fintype Ω] [Nonempty Ω] (g : Ω → (x : Q) → R x) (p : Prog Q R Prop) :
    (table (unif Ω) g).Pr p = (∑ w, (Env.fixed (g w)).Pr p) / Fintype.card Ω := by
  have (w : Ω) : (Env.fixed (g w)).Pr p = (fixed (g w) p True).toReal := by rw [Env.Pr, Env.law_fixed]
  rw [Env.Pr, Proof.law_table, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp [this, PMF.uniformOfFintype_apply, div_eq_inv_mul, Finset.mul_sum]
theorem primitives : Primitives := fun K X _ _ => ⟨fun p => by
    rw [idealPerm, pr_tabled, Fintype.card_perm]
    congr 2; funext f; congr 2; funext ⟨b, x⟩; cases b <;> rfl, fun p => by
    rw [idealCipher, pr_tabled, Fintype.card_fun, Fintype.card_perm, Nat.cast_pow]
    congr 2; funext f; congr 2; funext ⟨k, b, x⟩; cases b <;> rfl⟩
theorem card_matrix (A : Type) [Fintype A] (m k : ℕ) : Fintype.card (Matrix (Fin m) (Fin k) A) = Fintype.card A ^ (m * k) := by
  rw [mul_comm, pow_mul]; exact Fintype.card_fun.trans (by simp)
theorem lattices : Lattices := by
  intro Q T A R E _ _ m k n times
  have one {α β : Type} (l : PMF α) (g : α → PMF β) : l >>= g = l.bind g := rfl
  have two {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
  refine ⟨fun χ ψ f D => ?_, fun short B => ?_⟩
  · simp only [mlweShown, Common.tell, one, two, pr_bound, pr_point, pr_unif, card_matrix]
    simp only [pr_sample E χ, pr_bound, pr_point, pr_sample E ψ, Finset.mul_sum, ← mul_assoc, ← Finset.sum_div, div_div, pow_add, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm (n ^ (m * k))]
    rfl
  · simp only [msis, pr_unif, card_matrix, Nat.cast_pow, ← bind_pure_comp, Function.ne_iff]
    rfl
theorem keyed : Keyed := fun Q R E => ⟨fun K X _ _ _ F D => by
    simp only [prp, pr_unif, Fintype.card_perm]; rfl, fun A S T _ _ ρ f χ B => by
    simp only [oneWay, pr_sample, pure_bind, Finset.mul_sum, ← mul_assoc, ← bind_pure_comp]⟩
theorem oneWayShares : OneWayShares := by
  refine ⟨?_, ?_⟩ <;> simp only [oneWay, pure_bind, pr_bit] <;> simp only [Env.Pr, Env.law_random, ← mean_ind_true] <;>
    simp [← bind_pure_comp]
  all_goals simp [← Prog.ask_eq, Prog.pure_eq, Prog.ask_seq, Prog.ret_seq, lazy, mean_unif, ind]
theorem freeRequests : FreeRequests := by
  refine ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun h => absurd (h ()).1 (by decide), ?_⟩
  simp only [System.chance, Env.Pr, Env.law_random, ← mean_ind_true]
  simp [System.game, Code.run, System.host, req, System.predicts, anyOf, System.Fresh, System.acts, System.Opened, ← bind_pure_comp]
  simp [← Prog.ask_eq, Prog.pure_eq, lazy, mean_unif, ind]
end Vrf.Core.Pins
