import LpnToLwe.Circuits.Frames

/-!
# A machine with a finite control

A circuit *tracks* a machine with a control state `q` and a memory `σ` if it has a frame for each possible control
state. In one *round* it branches in all these frames at once, and so reads one more bit into the control state. At any
input exactly one of the branchings of a round is in use. This is why rounds preserve balance, and why few of their
gates are active.
-/

noncomputable section
namespace LpnToLwe
open Complexity Finset

variable {R Y B K K' ι : Type} [CommRing R] [DecidableEq B] {pub : Set (Y → F2)} {V V' : Submodule R (Y → R)}

theorem isCircuit_flatMap {f : ι → List (Gate Y)} (h : ∀ i, IsCircuit pub V (f i)) (l : List ι) :
    IsCircuit pub V (l.flatMap f) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact isCircuit_append.2 ⟨h i, ih.mono subset_rfl le_extend⟩

theorem failures_flatMap (f : ι → List (Gate Y)) (l : List ι) (y : Y) :
    failures (l.flatMap f) y = (l.map fun i => failures (f i) y).sum := by
  induction l <;> simp [*]

theorem extend_subset {gs gs' : List (Gate Y)} (h : gs ⊆ gs') : extend V gs ≤ extend V gs' :=
  extend_le.2 ⟨le_extend, fun _ hg => wire_mem_extend (h hg)⟩

namespace Reader
variable (ρ : Reader R B) {h j w m n : ℕ}

/-- The gates of at most `n` rounds with at most `w` branchings each. -/
structure Rounds (h j w n : ℕ) (gs : List (Gate Y)) : Prop where
  fits : ∀ g ∈ gs, g.Fits h j
  balanced : Balanced ρ.gates → Balanced gs
  length : gs.length ≤ n * (w * ρ.size)
  active : ∀ y, activeCount gs y ≤ n * ρ.size

/-- From the forms `V`, such rounds achieve the goal, whatever is appended later. -/
def Reaches (pub : Set (Y → F2)) (h j w : ℕ) (V : Submodule R (Y → R)) (n : ℕ) (Goal : Submodule R (Y → R) → Prop) :
    Prop :=
  ∃ gs, IsCircuit pub V gs ∧ ρ.Rounds h j w n gs ∧ ∀ V' ≥ extend V gs, Goal V'

/-- There is a frame for the memory `σ` in each control state. -/
def Tracks (V : Submodule R (Y → R)) (q : Y → K) (σ : Y → B → F2) : Prop := ∀ k, ρ.IsFrame V (q · = k) σ

variable {ρ}

theorem Rounds.append {gs gs' : List (Gate Y)} (a : ρ.Rounds h j w m gs) (b : ρ.Rounds h j w n gs') :
    ρ.Rounds h j w (m + n) (gs ++ gs') where
  fits := List.forall_mem_append.2 ⟨a.fits, b.fits⟩
  balanced bal := (a.balanced bal).append (b.balanced bal)
  length := by rw [List.length_append, add_mul]; exact add_le_add a.length b.length
  active y := by rw [activeCount, List.countP_append, add_mul]; exact add_le_add (a.active y) (b.active y)

namespace Reaches
variable {P Q : Submodule R (Y → R) → Prop}

theorem done (goal : ∀ V' ≥ V, P V') : ρ.Reaches pub h j w V n P :=
  ⟨[], trivial, ⟨by simp, fun _ _ _ => rfl, Nat.zero_le _, fun _ => Nat.zero_le _⟩, by simpa using goal⟩

theorem imp (a : ρ.Reaches pub h j w V n P) (hPQ : ∀ V', P V' → Q V') : ρ.Reaches pub h j w V n Q :=
  let ⟨gs, circuit, rounds, goal⟩ := a
  ⟨gs, circuit, rounds, fun V' le => hPQ V' (goal V' le)⟩

/-- Further rounds do not undo the first goal. -/
theorem and (a : ρ.Reaches pub h j w V m P) (b : ∀ V' ≥ V, P V' → ρ.Reaches pub h j w V' n Q) :
    ρ.Reaches pub h j w V (m + n) fun V' => P V' ∧ Q V' := by
  obtain ⟨gs, circuit, rounds, goal⟩ := a
  obtain ⟨gs', circuit', rounds', goal'⟩ := b _ le_extend (goal _ le_rfl)
  refine ⟨gs ++ gs', isCircuit_append.2 ⟨circuit, circuit'⟩, rounds.append rounds', fun V' le => ?_⟩
  rw [extend_append] at le
  exact ⟨goal V' (le_extend.trans le), goal' V' le⟩

theorem andThen (a : ρ.Reaches pub h j w V m P) (b : ∀ V', P V' → ρ.Reaches pub h j w V' n Q) :
    ρ.Reaches pub h j w V (m + n) Q := (a.and fun V' _ => b V').imp fun _ => And.right

theorem all [Fintype ι] {P : ι → Submodule R (Y → R) → Prop} (each : ∀ i, ∀ V' ≥ V, ρ.Reaches pub h j w V' n (P i)) :
    ρ.Reaches pub h j w V (Fintype.card ι * n) fun V' => ∀ i, P i V' := by
  classical
  suffices ∀ s : Finset ι, ρ.Reaches pub h j w V (#s * n) fun V' => ∀ i ∈ s, P i V' by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact done (by simp)
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul]
    exact (ih.and fun V' le _ => each i V' le).imp fun _ both => by simpa using both.symm

end Reaches

namespace Tracks
variable {q : Y → K} {σ : Y → B → F2}

theorem mono (tracks : ρ.Tracks V q σ) (le : V ≤ V') : ρ.Tracks V' q σ := fun k => (tracks k).mono le

theorem known (tracks : ρ.Tracks V q σ) : Known V q := fun k => (tracks k).condition

/-- Overwrite a register whose old and new contents are determined by the control state. -/
theorem write (tracks : ρ.Tracks V q σ) (r : B) (old new : K → F2) (h : ∀ y, σ y r = old (q y)) :
    ρ.Tracks V q fun y => Function.update (σ y) r (new (q y)) := fun k =>
  (tracks k).write r (β := old k) (β' := new k) fun y hy => by simp only [h, hy, and_self]

variable [Fintype K]

/-- The control state can be replaced by any function of it: add up the frames. -/
theorem merge (tracks : ρ.Tracks V q σ) (f : K → K') : ρ.Tracks V (fun y => f (q y)) σ := fun k' i => by
  classical
  convert V.sum_mem (t := univ) fun k _ => V.smul_mem 𝟙[f k = k'] (tracks k i) using 1
  funext y
  rw [Finset.sum_apply, sum_eq_single (q y) (fun k _ ne => by simp [ne.symm]) (by simp)]
  simp [ind_and]

/-- One round makes the frames free of public coefficients, and splits them on any register. -/
theorem round (tracks : ρ.Tracks (withPublic pub V) q σ) (fits : ρ.Fits h j) (width : Fintype.card K ≤ w) :
    ρ.Reaches pub h j w V 1 fun V' => ρ.Tracks V' q σ ∧ ∀ r, ρ.Tracks V' (fun y => (q y, σ y r)) σ := by
  classical
  refine ⟨univ.toList.flatMap fun k => ρ.branching h (q · = k) σ,
    isCircuit_flatMap (fun k => ρ.isCircuit_branching (tracks k)) _, ⟨?_, ?_, ?_, fun y => ?_⟩, fun V' le => ?_⟩
  · exact List.forall_mem_flatMap.2 fun _ _ => ρ.fits_branching fits
  · exact fun bal y y' => by simpa [failures_flatMap, failures_branching] using bal (σ y) (σ y')
  · simpa using Nat.mul_le_mul_right ρ.size width
  · calc _ = ∑ k, activeCount (ρ.branching h (q · = k) σ) y := by simp [activeCount, List.countP_flatMap]
      _ ≤ ∑ k, if q y = k then ρ.size else 0 := sum_le_sum fun k _ => ρ.activeCount_branching y
      _ = _ := by simp
  · have le (k : K) : extend V (ρ.branching h (q · = k) σ) ≤ V' := by
      refine le_trans (extend_subset fun g hg => ?_) le
      exact List.mem_flatMap.2 ⟨k, mem_toList.2 (mem_univ k), hg⟩
    refine ⟨fun k => (ρ.isFrame_inputGates (h := h)).mono (le_trans (extend_subset ?_) (le k)), fun r k => ?_⟩
    · exact List.map_subset _ (List.subset_append_left _ _)
    · exact ((ρ.isFrame_branching r k.2).mono (le k.1)).congr fun y => by simp [Prod.ext_iff]

/-- One round reads a register, a public bit or the constant 0 into the control state. -/
theorem read (tracks : ρ.Tracks (withPublic pub V) q σ) (fits : ρ.Fits h j) (width : Fintype.card K ≤ w) {a : Y → F2}
    (ha : a ∈ insert 0 (pub ∪ Set.range fun r y => σ y r)) :
    ρ.Reaches pub h j w V 1 fun V' => ρ.Tracks (withPublic pub V') (fun y => (q y, a y)) σ := by
  refine (tracks.round fits width).imp fun V' ⟨copied, split⟩ => ?_
  have of_affine (h : ∀ β, (fun y => 𝟙[a y = β]) ∈ affineIn pub R) :
      ρ.Tracks (withPublic pub V') (fun y => (q y, a y)) σ :=
    fun k => ((copied k.1).and_public (h k.2)).congr fun y => by simp [Prod.ext_iff]
  rcases ha with rfl | ha | ⟨r, rfl⟩
  · exact of_affine fun β => affineIn.const 𝟙[0 = β]
  · exact of_affine fun β => affineIn.of_bit ha fun x => 𝟙[x = β]
  · exact (split r).mono le_withPublic

end Tracks
end Reader
end LpnToLwe
