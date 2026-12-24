import RandomFrege.Labeling.Circuit
/-!
# The chances on the front page

The front page tells the proof by three probabilities, with `n = 2ᵏ`. The proof itself keeps track of lists in their place.
This file derives the three probabilities from the lists. The theorems do not depend on it.
-/
namespace RandomFrege
open Finset
variable {κ : Constants}

/-- **An unnoticed clause is a guess.** Whatever measurable rule is used to name a clause, the chance that the clause is
violated, and would still be named after it is resampled, is at most `1 / n`. No variable is spared here. -/
theorem unnoticed_is_guess {Φ : SparseCNF κ} (name : Point Φ.Var → Φ.Clause) (measurable : ∀ C, Measurable (C = name ·)) :
    Pr (fun x => Violated x (name x) ∧ name x⟪name x⟫ = name x) ≤ 1 / 2 ^ Φ.k :=
  calc _ ≤ Pr fun x => ¬ Evades x fun y => {name y} :=
        Pr_mono fun x ⟨violated, same⟩ evades => evades _ violated (mem_singleton.2 same.symm)
    _ ≤ meanSize univ (fun x C => C ∈ ({name x} : Finset _)) / 2 ^ Φ.k := Pr_not_evades_le _
    _ ≤ _ := by
        gcongr
        exact_mod_cast meanSize_mem_le (measurable_finset_iff.2 (by simpa)) fun x => (card_singleton (name x)).le

/-- Sparing a few variables does not hide everything. An honest test of a clause notices that the clause is violated, if
the resampling changes more of its variables than may be spared. -/
theorem honest_test_notices {Φ : SparseCNF κ} {x : Point Φ.Var} {C : Φ.Clause} (violated : Violated x C)
    (many : κ.b < #{v ∈ Φ.vars C | x v 1 ≠ x v 0}) : ¬ NoticesNothing (Violated · C) 1 x := by
  intro quiet
  obtain ⟨B, small, same⟩ := quiet {C} (by simp) (allViolated_singleton.2 violated)
  have still : Violated x⟪{C}, B⟫ C := (same B subset_rfl (by omega)).mpr violated
  obtain ⟨v, hv, popped⟩ := exists_mem_notMem_of_card_lt_card (s := B) (lt_of_le_of_lt (by omega) many)
  obtain ⟨hv, changed⟩ := mem_filter.1 hv
  exact changed (by simpa [resampleSparing, pop, hv, popped, violated v hv] using still v hv)

variable {ι : Type*} {Φ : ι → SparseCNF κ} {G : ι → Type} [∀ i, Fintype (G i)] {Γ : ∀ i, OrCircuit (Φ i).Var (G i)}
  (bounded : ∀ i, (Γ i).Bounded (2 ^ (κ.γ * (Φ i).k)) (Φ i).fanIn κ.L)
include bounded

/-- **The repairs bring the chance of noticing back to `1 / n`**, up to logarithmic factors, on every level. -/
theorem noticing_rare (e : ∀ i, Wire (Φ i).Var (G i)) :
    Rare Φ (fun i => (Φ i).k) fun i x => ¬ NoticesNothing (fun y => ((Γ i).labeling y).value (e i)) κ.r x := by
  have tame := OrCircuit.tame κ.L (fun i => (bounded i).fanIn) e fun i => (bounded i).level_le _
  refine ((OrCircuit.exceptional_rare bounded).or tame.list.rare_lucky).mono fun i x => ?_
  contrapose!
  rintro ⟨usual, evades⟩
  simp only [OrCircuit.value_labeling]
  exact (Γ i).invariant usual (by unfold Constants.R; linarith) (e i) ((bounded i).level_le _) evades

/-- **Gates that make a repair are rare.** The chance that the long list of a gate calls for a repair, or that the gate
is incorrect, is at most `n ^ (1/4) / n`, up to logarithmic factors. -/
theorem repairs_rare (g : ∀ i, G i) : Rare Φ (fun i => (Φ i).k - (Φ i).k / 4) fun i x =>
    ¬ Evades x (longList ((Γ i).signalsInto (g i))) ∨ ¬ (Γ i).Correct ((Γ i).labeling x) (g i) := by
  have tame := OrCircuit.tameInputs bounded (fun i => (Γ i).inputs (g i)) fun i => (bounded i).fanIn _
  refine (((OrCircuit.exceptional_rare bounded).weaken fun _ => Nat.sub_le ..).or
    (tame.longList.union tame.shortList.long).rare_lucky).mono fun i x => ?_
  contrapose!
  rintro ⟨usual, evades⟩
  exact ⟨evades.left, ((Γ i).quiet_gate ((bounded i).levels _) usual evades).1⟩

end RandomFrege
