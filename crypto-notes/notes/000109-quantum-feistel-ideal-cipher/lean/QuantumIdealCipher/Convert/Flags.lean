import QuantumIdealCipher.Convert.Undoing
import QuantumIdealCipher.Convert.Close

/-! # Recovering the database of either world from the strong closure

In the real world, what remains after stripping is the table. In the ideal world, what remains lies between the normal
form and the simulator's table, so it generates that table once the long chains are restored. -/

noncomputable section
namespace QuantumIdealCipher.Convert
open Classical Closure LinearMap Database
open Sim (Places ListsCycles grow)
variable {net : Network} {s : ℕ} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}
  {K U : Submodule F2 V}

/-- The world whose database is to be recovered. -/
inductive World : Type
  | real
  | ideal

/-- The arcs to which a cycle may be cut back. -/
def World.allowed : World → Arc net → Prop
  | .real => (¬ ·.Wraps)
  | .ideal => (·.Short (net.d + 3))

/-- From the outcomes of the tests: which cells hold entries of this world's database, and which cycles have their
cipher entry in it. -/
def World.flags (world : World) (occupied : Fin s → Bool) (place : Places net s)
    (passed : Fin s × Fin (net.r + net.d) → Bool) (useless : Fin s × Bool → Bool) : (Fin s → Bool) × (Fin s → Bool) :=
  let core (k : Fin s) : Bool := occupied k ∧ Remains place world.allowed passed useless k
  match world with
  | .real => (core, fun _ => false)
  | .ideal => ((grow place)^[s] core, fun j => (place j 0).isSome ∧
      (KeepsCipher place World.ideal.allowed passed j ∨ ∀ i k, place j i = some k → (grow place)^[s] core k))

/-- The true flags. -/
def flagsOf (A : Database net V) (cell : Fin s → Option (net.Round V)) (cycle : Fin s → Option (Cycle F)) :
    (Fin s → Bool) × (Fin s → Bool) :=
  (fun k => ∃ w ∈ A.rounds, cell k = some w, fun j => ∃ e ∈ A.ciphers, (cycle j).map (·.cipher) = some e)

/-- On a table that holds the strong closure of `A`, the tests of this world find `A`. -/
def World.Recovers (world : World) (F : Oracle net.roundShape V) (K : Submodule F2 V) (A : Database net V) (s : ℕ) :
    Prop :=
  ∀ (cell : Fin s → Option (net.Round V)) place (cycle : Fin s → Option (Cycle F))
    (passed : Fin s × Fin (net.r + net.d) → Bool) (useless : Fin s × Bool → Bool),
    ListsCycles cell place cycle → contents cell = strong F A →
    (∀ j c, passed (j, c) ↔ ∃ f, K ≤ ker f ∧ Shows cell f (pattern place j c)) →
    (∀ k back, useless (k, back) ↔ ∃ f, K ≤ ker f ∧ Shows cell f (leaf place world.allowed passed k back)) →
    world.flags (fun k => (cell k).isSome) place passed useless = flagsOf A cell cycle

/-! ## The real world -/

theorem recovers_real (fits : Fits F K ⟨U, F.held K, ∅⟩ s) : World.real.Recovers F K ⟨U, F.held K, ∅⟩ s := by
  intro cell place cycle passed useless lists full first second
  have stripped := stripped_of_reduced (F := F) (F.reduced_held K)
  have h : Undoing K ⟨U, F.held K, ∅⟩ cell place cycle World.real.allowed passed :=
    { lists
      grows := full ▸ fits.growsTo
      le := fits.le
      complete := fun _ he => he.elim
      undoable := fits.admissible.undoable fun _ he => he.elim
      within := fun Z α _ => stripped.cut Z α
      passed := first }
  refine Prod.ext (funext fun k => ?_) (funext fun j => by simp [World.flags, flagsOf])
  rcases holds : cell k with _ | w
  · simp [World.flags, flagsOf, holds]
  have remains : Remains place World.real.allowed passed useless k ↔ w ∈ F.held K :=
    ⟨h.mem_of_remains second holds, h.remains_of_stripped second stripped subset_rfl subset_rfl holds⟩
  simpa [World.flags, flagsOf, holds] using remains

/-! ## The ideal world -/

section Ideal
variable {cell : Fin s → Option (net.Round V)} {place : Places net s} {cycle : Fin s → Option (Cycle F)}
  {passed : Fin s × Fin (net.r + net.d) → Bool} {useless : Fin s × Bool → Bool} (hF : Generic F) (hK : K.FG)
  (h : Undoing K ((idealDatabase F K).withSpace U) cell place cycle World.ideal.allowed passed)
include hF hK h

/-- What remains generates the simulator's table. -/
theorem ideal_cell_flags (saturated : Saturated F (contents cell))
    (tests : ∀ k back, useless (k, back) ↔ ∃ f, K ≤ ker f ∧ Shows cell f (leaf place World.ideal.allowed passed k back))
    (k : Fin s) : (World.ideal.flags (fun k => (cell k).isSome) place passed useless).1 k ↔
      ∃ w ∈ ideal F K, cell k = some w := by
  obtain ⟨I, normal⟩ := hF.exists_normalForm hK
  have core : I.rounds ⊆ ideal F K := normal.ideal_eq ▸ subset_generated
  have core' : I.ciphers ⊆ idealCiphers F K := normal.idealCiphers_eq ▸ Set.subset_union_left
  let remaining := {w | ∃ k, cell k = some w ∧ Remains place World.ideal.allowed passed useless k}
  have lower : I.rounds ⊆ remaining := fun w mem => (h.grows.base (core mem)).imp fun k holds =>
    ⟨holds, h.remains_of_stripped tests normal.stripped core core' holds mem⟩
  have upper : remaining ⊆ ideal F K := fun w ⟨k, holds, remains⟩ => h.mem_of_remains tests holds remains
  rw [← Set.Subset.antisymm (generated_subset upper saturated_ideal) (normal.ideal_eq.le.trans (generated_mono lower))]
  refine h.lists.iterate_grow (upper.trans h.grows.base) saturated (fun k => ?_) k
  rw [decide_eq_true_iff, Option.isSome_iff_exists]
  exact ⟨fun ⟨⟨w, holds⟩, remains⟩ => ⟨w, ⟨k, holds, remains⟩, holds⟩,
    fun ⟨w, ⟨k', holds', remains⟩, holds⟩ => ⟨⟨w, holds⟩, h.lists.cell_once _ _ _ holds' holds ▸ remains⟩⟩

/-- A cipher entry of the ideal database survives every cut, or else its cycle is complete in the simulator's table. -/
theorem ideal_cipher_iff (closed : ((idealDatabase F K).withSpace U).Closed F) {j : Fin s} {Z : Cycle F}
    (listed : cycle j = some Z) :
    KeepsCipher place World.ideal.allowed passed j ∨ Z ∈ cycles F (ideal F K) ↔ Z.cipher ∈ idealCiphers F K := by
  obtain ⟨I, normal⟩ := hF.exists_normalForm hK
  have core : I.rounds ⊆ ideal F K := normal.ideal_eq ▸ subset_generated
  have core' : I.ciphers ⊆ idealCiphers F K := normal.idealCiphers_eq ▸ Set.subset_union_left
  refine ⟨fun kept => kept.elim (h.cipher_mem listed) (closed.cipher Z), fun mem => ?_⟩
  obtain old | ⟨Y, complete, same⟩ := normal.idealCiphers_eq.le mem
  · exact .inl fun α cut =>
      (normal.stripped.cut Z α cut.1 ((h.supports listed cut).mono ⟨le_rfl, core, core'⟩)).cipher old
  · rw [normal.ideal_eq, ← Cycle.eq_of_cipher same]
    exact .inr complete

end Ideal

theorem recovers_ideal (hF : Generic F) (hK : K.FG) (closed : ((idealDatabase F K).withSpace U).Closed F)
    (fits : Fits F K ((idealDatabase F K).withSpace U) s) :
    World.ideal.Recovers F K ((idealDatabase F K).withSpace U) s := by
  intro cell place cycle passed useless lists full first second
  have h : Undoing K ((idealDatabase F K).withSpace U) cell place cycle World.ideal.allowed passed :=
    { lists
      grows := full ▸ fits.growsTo
      le := fits.le
      complete := fun _ mem => full ▸ complete_of_cipher mem
      undoable := closed.undoable
      within := fun Z α new short supports => by
        obtain ⟨β, hβ, within⟩ := (closed.tame Z).resolve_left fun complete => new complete.rounds
        exact (hF.noUseless_ideal hK).within supports short hβ ⟨within.round, within.cipher⟩
      passed := first }
  have cells := ideal_cell_flags hF hK h (full ▸ saturated_generated) second
  refine Prod.ext (funext fun k => Bool.eq_iff_iff.2 ((cells k).trans decide_eq_true_iff.symm))
    (funext fun j => decide_eq_decide.2 ?_)
  rcases listed : cycle j with _ | Z
  · simp [Option.isSome_iff_exists, lists.place_eq, listed]
  have placed : (place j 0).isSome := Option.isSome_iff_exists.2 ((lists.exists_place listed 0).imp fun _ => And.left)
  have complete :
      (∀ i k, place j i = some k → (World.ideal.flags (fun k => (cell k).isSome) place passed useless).1 k) ↔
        Z ∈ cycles F (ideal F K) := by
    refine ⟨fun all i => ?_, fun complete i k placed => (cells k).2 ⟨_, complete i, (lists.place_iff listed).1 placed⟩⟩
    obtain ⟨k, placed, holds⟩ := lists.exists_place listed i
    simpa [holds] using (cells k).1 (all i k placed)
  refine (and_iff_right placed).trans ((or_congr_right complete).trans ?_)
  rw [ideal_cipher_iff hF hK h closed listed]
  exact ⟨fun mem => ⟨_, mem, rfl⟩, fun | ⟨_, mem, rfl⟩ => mem⟩

end QuantumIdealCipher.Convert
