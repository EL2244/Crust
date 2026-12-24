import LovaszSchrijver.Circuits.ToNodes

/-!
# Input wires need not be counted (Section 7.1)

De Oliveira Oliveira and Pudlák measure a gate by its constraints and variables alone. Wires from one gate to another can
be merged, so this changes the least size of a circuit at most quadratically.
-/

noncomputable section

namespace LSLowerBound
open Finset Matrix
variable {ι : Type} {k k' m : ℕ}

/-- The size of a gate without its input wires. -/
def Gate.bulk : Gate ι m → ℕ
  | .maximize P _ | .minimize P _ => 1 + P.constraints + P.unknowns
  | _ => 1

/-- The size of a circuit without the input wires of its gates. -/
def Circuit.bulk : ∀ {m}, Circuit ι m → ℕ
  | _, .nil => 0
  | _, .snoc C g => C.bulk + g.bulk

/-- Add up the columns that have the same image under `φ`. -/
def mergeColumns {n : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (φ : Fin k → Fin k') : Matrix (Fin n) (Fin k') ℝ :=
  .of fun i g => ∑ l with φ l = g, B i l

theorem mergeColumns_nonneg {n : ℕ} {B : Matrix (Fin n) (Fin k) ℝ} (nonneg : ∀ i l, 0 ≤ B i l) (φ : Fin k → Fin k') (i g) :
    0 ≤ mergeColumns B φ i g := by
  rw [mergeColumns, of_apply]
  exact sum_nonneg fun l _ => nonneg i l

theorem mergeColumns_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (φ : Fin k → Fin k') (w : Fin k' → ℝ) :
    mergeColumns B φ *ᵥ w = B *ᵥ (w ∘ φ) := by
  funext i
  simp only [mergeColumns, mulVec, dotProduct, of_apply, sum_mul, Function.comp_apply]
  rw [← sum_fiberwise univ φ]
  exact sum_congr rfl fun g _ => sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2]

/-- The program in which the inputs with the same image under `φ` are one input. -/
def Program.merge (P : Program k) (φ : Fin k → Fin k') : Program k' :=
  ⟨_, _, P.A, P.b, P.c, mergeColumns P.B φ, mergeColumns P.C φ, mergeColumns_nonneg P.B_nonneg φ,
    mergeColumns_nonneg P.C_nonneg φ⟩

theorem exists_largest {φ : Fin k → Fin k'} (onto : φ.Surjective) (w : Fin k → ℝ) :
    ∃ ψ : Fin k' → Fin k, (∀ g, φ (ψ g) = g) ∧ w ≤ (w ∘ ψ) ∘ φ := by
  choose ψ mem largest using fun g => Set.exists_max_image {l | φ l = g} w (Set.toFinite _) (onto g)
  exact ⟨ψ, mem, fun l => largest (φ l) l rfl⟩

theorem Program.maximum_merge (P : Program k) {φ : Fin k → Fin k'} (onto : φ.Surjective) (input : Fin k' → EReal) :
    (P.merge φ).maximum input = P.maximum (input ∘ φ) := by
  refine le_antisymm (sSup_le_sSup ?_) (sSup_le ?_)
  · rintro _ ⟨w, p, below, nonneg, feasible, rfl⟩
    simp only [Program.merge, mergeColumns_mulVec] at feasible ⊢
    exact ⟨w ∘ φ, p, fun l => below (φ l), nonneg, feasible, rfl⟩
  · rintro _ ⟨w, p, below, nonneg, feasible, rfl⟩
    obtain ⟨ψ, back, le⟩ := exists_largest onto w
    refine (EReal.coe_le_coe_iff.2 (P.objective_mono nonneg le)).trans (le_sSup ⟨w ∘ ψ, p, fun g => ?_, nonneg, ?_, ?_⟩)
    · simpa [back] using below (ψ g)
    · simp only [Program.merge, mergeColumns_mulVec]
      exact (P.feasible_mono ⟨nonneg, feasible⟩ le).2
    · simp only [Program.merge, mergeColumns_mulVec]
      rfl

theorem Program.minimum_merge (P : Program k) {φ : Fin k → Fin k'} (onto : φ.Surjective) (input : Fin k' → EReal) :
    (P.merge φ).minimum input = P.minimum (input ∘ φ) := by
  have dual : (P.merge φ).dual = P.dual.merge φ := rfl
  rw [← neg_inj, ← maximum_dual, ← maximum_dual, dual, maximum_merge _ onto]
  rfl

/-- A gate needs at most one wire from each earlier gate. -/
theorem Gate.exists_few_wires (g : Gate ι m) :
    ∃ g' : Gate ι m, (∀ x earlier, g'.eval x earlier = g.eval x earlier) ∧ g'.size ≤ g.bulk + m := by
  have factor {k} (wires : Fin k → Fin m) :
      ∃ k' ≤ m, ∃ (φ : Fin k → Fin k') (e : Fin k' → Fin m), φ.Surjective ∧ e ∘ φ = wires := by
    classical
    let number := Fintype.equivFin (Set.range wires)
    exact ⟨_, (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin m), number ∘ Set.rangeFactorization wires,
      Subtype.val ∘ number.symm, number.surjective.comp Set.rangeFactorization_surjective, funext fun l => by simp⟩
  cases g with
  | maximize P wires =>
    obtain ⟨k', few, φ, e, onto, rfl⟩ := factor wires
    exact ⟨.maximize (P.merge φ) e, fun _ _ => P.maximum_merge onto _, by simp only [size, bulk, Program.merge]; omega⟩
  | minimize P wires =>
    obtain ⟨k', few, φ, e, onto, rfl⟩ := factor wires
    exact ⟨.minimize (P.merge φ) e, fun _ _ => P.minimum_merge onto _, by simp only [size, bulk, Program.merge]; omega⟩
  | _ => exact ⟨_, fun _ _ => rfl, Nat.le_add_right ..⟩

theorem Circuit.le_bulk (C : Circuit ι m) : m ≤ C.bulk := by
  induction C with
  | nil => exact le_rfl
  | snoc C g ih => cases g <;> simp only [bulk, Gate.bulk] <;> omega

/-- **Leaving the input wires uncounted changes the least size at most quadratically.** -/
theorem Circuit.exists_few_wires (C : Circuit ι m) :
    ∃ C' : Circuit ι m, (∀ x, C'.eval x = C.eval x) ∧ C'.size ≤ C.bulk * (C.bulk + 1) := by
  suffices ∃ C' : Circuit ι m, (∀ x, C'.eval x = C.eval x) ∧ C'.size ≤ C.bulk + m * m from
    this.imp fun _ h => ⟨h.1, h.2.trans (by nlinarith [C.le_bulk])⟩
  induction C with
  | nil => exact ⟨.nil, fun _ => rfl, le_rfl⟩
  | snoc C g ih =>
    obtain ⟨C', same, small⟩ := ih
    obtain ⟨g', same', small'⟩ := g.exists_few_wires
    exact ⟨C'.snoc g', fun x => by simp only [eval, same, same'], by simp only [size, bulk]; nlinarith⟩

end LSLowerBound
