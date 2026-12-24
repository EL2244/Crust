import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Fourier.EfronStein
import RandomShortening.Basic.Subspaces

/-!
# The span of independent rows

Shortening sees a pool only through its span. This file has the rules for the distribution of that span, and the fact
that one row among many has little influence on it.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F V W ι : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

variable (F) in
/-- The distribution of the span of `b` independent rows. -/
def randomSpan (ν : Law V) (b : ℕ) : Law (Submodule F V) := (ν.iid (Fin b)).map (rowSpan F)

variable (ν : Law V)

/-- Any `b` rows of a longer list will do. -/
theorem randomSpan_card [Finite ι] (S : Finset ι) : randomSpan F ν #S = (ν.iid ι).map fun u => span F (u '' S) := by
  have inj : Function.Injective fun i => (S.equivFin.symm i : ι) := Subtype.val_injective.comp S.equivFin.symm.injective
  rw [randomSpan, Law.iid, ← Law.pi_map_comp (fun _ => ν) inj, Law.map_map]
  refine Law.map_congr _ fun u => congrArg (span F) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨i, rfl⟩
    exact ⟨_, (S.equivFin.symm i).2, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨S.equivFin ⟨i, hi⟩, by simp⟩

theorem randomSpan_fintypeCard [Fintype ι] : randomSpan F ν (Fintype.card ι) = (ν.iid ι).map (rowSpan F) := by
  simpa using randomSpan_card (F := F) ν (univ : Finset ι)

theorem randomSpan_zero : randomSpan F ν 0 = Law.pure ⊥ := by
  refine (Law.map_congr _ fun u => span_eq_bot.2 ?_).trans (Law.map_const _ _)
  rintro _ ⟨i, -⟩
  exact i.elim0

theorem randomSpan_add (b c : ℕ) :
    randomSpan F ν (b + c) = (randomSpan F ν b).bind fun U => (randomSpan F ν c).map (U ⊔ ·) := by
  rw [show b + c = Fintype.card (Fin b ⊕ Fin c) by simp, randomSpan_fintypeCard, Law.iid, Law.pi_sumElim]
  simp only [randomSpan, Law.bind_map, Law.map_bind, Law.map_map, rowSpan, Set.Sum.elim_range, span_union]

theorem randomSpan_succ (b : ℕ) :
    randomSpan F ν (b + 1) = (randomSpan F ν b).bind fun U => ν.map fun x => U ⊔ span F {x} := by
  have one : randomSpan F ν 1 = ν.map fun x => span F {x} := by
    conv_rhs => rw [← Law.pi_map_apply (fun _ : Fin 1 => ν) 0, Law.map_map]
    exact Law.map_congr _ fun u => congrArg (span F) Set.range_unique
  rw [randomSpan_add, one]
  rfl

theorem randomSpan_map (ψ : V →ₗ[F] W) (b : ℕ) : randomSpan F (ν.map ψ) b = (randomSpan F ν b).map (·.map ψ) := by
  rw [randomSpan, Law.iid, Law.pi_map, randomSpan, Law.map_map, Law.map_map]
  exact Law.map_congr _ fun u => by rw [rowSpan, rowSpan, map_span, ← Set.range_comp]; rfl

theorem finrank_le_of_mem_randomSpan {ν : Law V} {b : ℕ} {U : Submodule F V} (h : U ∈ (randomSpan F ν b).support) :
    finrank F U ≤ b := by
  obtain ⟨u, -, rfl⟩ := Law.mem_support_map.1 h
  exact (finrank_range_le_card u).trans (Fintype.card_fin b).le

/-- **One row has little influence.** The rows are interchangeable and their influences are orthogonal, so by Bessel's
inequality each of the `b + 1` rows accounts for a variance of at most `1 / (b + 1)` in the probability of an event. -/
theorem variance_one_row_le (E : Submodule F V → Prop) (b : ℕ) :
    ν.variance (fun x => (randomSpan F ν b).pr fun U => E (U ⊔ span F {x})) ≤ 1 / (b + 1) := by
  classical
  set given := fun x => (randomSpan F ν b).pr fun U => E (U ⊔ span F {x}) with hgiven
  let event (u : Fin (b + 1) → V) : ℝ := if E (rowSpan F u) then 1 else 0
  have split (i : Fin (b + 1)) (u : Fin (b + 1) → V) (x : V) :
      rowSpan F (Function.update u i x) = span F (u '' (univ.erase i : Finset _)) ⊔ span F {x} := by
    rw [← span_union]
    exact congrArg (span F) (Set.ext fun y => by simp [Function.exists_update_iff u fun _ z => z = y, eq_comm (a := y)])
  have each (i : Fin (b + 1)) :
      (Law.pi fun _ => ν).variance (EfronStein.condEx (fun _ => ν) event {i}) = ν.variance given := by
    have others := randomSpan_card (F := F) ν (univ.erase i)
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.add_sub_cancel] at others
    refine .trans (congrArg _ (funext fun u => ?_)) (congrArg (·.variance given) (Law.pi_map_apply (fun _ => ν) i))
    simp only [EfronStein.condEx, piecewise_singleton, hgiven, others, Law.pr_map, event, split]
    rfl
  have bessel := EfronStein.sum_variance_condEx_le (fun _ => ν) event
  simp only [each, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ] at bessel
  rw [le_div_iff₀' (by positivity)]
  exact bessel.trans <| (Law.variance_le_ex_sq ..).trans <| Law.ex_le_const _ fun u => by
    simp only [event]; split_ifs <;> norm_num

end RandomShortening
