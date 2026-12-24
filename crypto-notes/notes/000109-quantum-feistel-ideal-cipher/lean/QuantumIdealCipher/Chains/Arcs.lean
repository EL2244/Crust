import QuantumIdealCipher.Chains.Cycles

/-! # Arcs of a cycle, and the rule for completing chains

A window is `d + 2` cyclically consecutive rounds: four Feistel rounds, or three Even–Mansour rounds. The simulator's
rule is that a cycle with a window in the table must be in the table as a whole. Applying the rule for as long as
possible gives the generated set of Definition 11.10.

The predicates on arcs are abbreviations for linear inequalities, so that `omega` can do all reasoning about
positions. -/

noncomputable section
namespace QuantumIdealCipher
variable {net : Network} {V : Type} [AddCommGroup V]

/-- The part of a cycle that leads from one level to another. It passes through the cipher entry if `last < first`. -/
structure Arc (net : Network) where
  first : Fin (net.r + 1)
  last : Fin (net.r + 1)
  deriving Fintype, Inhabited

namespace Arc
variable (α : Arc net)

/-- The cipher entry is on the arc. -/
abbrev Wraps : Prop := α.last.val < α.first.val

/-- The entry of round `j` is on the arc. -/
abbrev HasRound (j : ℕ) : Prop := (α.first.val ≤ j ∧ j < α.last.val) ∨ (α.Wraps ∧ (α.first.val ≤ j ∨ j < α.last.val))

/-- The coordinate `c` belongs to a vertex of the arc. -/
abbrev Has (c : ℕ) : Prop :=
  (α.first.val ≤ c ∧ c < α.last.val + net.d) ∨ (α.Wraps ∧ (α.first.val ≤ c ∨ c < α.last.val + net.d))

/-- The arc has at most `m` round entries. -/
abbrev Short (m : ℕ) : Prop :=
  (α.first.val ≤ α.last.val ∧ α.last.val ≤ α.first.val + m) ∨ (α.Wraps ∧ α.last.val + net.r ≤ α.first.val + m)

/-- Round `j` is on the arc or next to it. -/
abbrev NearRound (j : ℕ) : Prop := α.HasRound j ∨ j = α.last.val ∨ j + 1 = α.first.val

/-- The coordinate `c` is determined neither by the arc nor by the round entries next to it. -/
abbrev Interior (c : ℕ) : Prop := c < net.r + net.d ∧ ¬ α.Has c ∧ c ≠ α.last.val + net.d ∧ c + 1 ≠ α.first.val

/-- The arc `β` is `α` together with the round entries next to it, which the paper writes `P⁺`. -/
abbrev Prolongs (β α : Arc net) : Prop := β.first.val = α.first.val - 1 ∧ β.last.val = min (α.last.val + 1) net.r

theorem exists_prolonged : ∃ β : Arc net, β.Prolongs α :=
  ⟨⟨⟨α.first.val - 1, by omega⟩, ⟨min (α.last.val + 1) net.r, by omega⟩⟩, rfl, rfl⟩

end Arc

/-- Round `j` is in the window that begins with round `s`. -/
abbrev Network.InWindow (net : Network) (s j : ℕ) : Prop := (s ≤ j ∧ j < s + net.d + 2) ∨ j + net.r < s + net.d + 2

/-- Every window has two consecutive rounds that the cipher does not separate. -/
theorem Network.exists_pair_inWindow (s : Fin net.r) :
    ∃ i j : Fin net.r, j.val = i + 1 ∧ net.InWindow s i ∧ net.InWindow s j := by
  have := net.bounds
  by_cases room : s.val + 1 < net.r
  · exact ⟨s, ⟨s + 1, room⟩, by dsimp only; omega⟩
  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by dsimp only; omega⟩

variable {F : Oracle net.roundShape V} {Q R : Set (net.Round V)} {Z : Cycle F}

/-- The entries of `Z` in some window are all in `R`. -/
def Cycle.HasWindow (Z : Cycle F) (R : Set (net.Round V)) : Prop :=
  ∃ s : Fin net.r, ∀ j : Fin net.r, net.InWindow s j → Z.round j ∈ R

/-- The cycles all of whose round entries are in `R`. -/
def cycles (F : Oracle net.roundShape V) (R : Set (net.Round V)) : Set (Cycle F) := {Z | ∀ j, Z.round j ∈ R}

/-- The round entries on some cycles. -/
def roundsOf (𝒵 : Set (Cycle F)) : Set (net.Round V) := {w | ∃ Z ∈ 𝒵, ∃ j, Z.round j = w}

/-- Every cycle with a window in `R` is complete. -/
def Saturated (F : Oracle net.roundShape V) (R : Set (net.Round V)) : Prop :=
  ∀ Z : Cycle F, Z.HasWindow R → Z ∈ cycles F R

theorem Cycle.HasWindow.mono (h : Z.HasWindow Q) (sub : Q ⊆ R) : Z.HasWindow R := h.imp fun _ h j hj => sub (h j hj)

/-- The least saturated superset. It is what a table becomes when cycles with a window are completed for as long as
there are any. -/
def generated (F : Oracle net.roundShape V) : ClosureOperator (Set (net.Round V)) :=
  .ofCompletePred (Saturated F) fun _ all Z window j R hR => all R hR Z (window.mono (sInf_le hR)) j

theorem hasWindow_of_mem_cycles (h : Z ∈ cycles F R) : Z.HasWindow R := ⟨0, fun j _ => h j⟩

theorem cycles_mono (sub : Q ⊆ R) : cycles F Q ⊆ cycles F R := fun _ h j => sub (h j)

theorem roundsOf_subset {𝒵 : Set (Cycle F)} : roundsOf 𝒵 ⊆ R ↔ 𝒵 ⊆ cycles F R :=
  ⟨fun h Z hZ j => h ⟨Z, hZ, j, rfl⟩, fun h _ ⟨_, hZ, j, hj⟩ => hj ▸ h hZ j⟩

theorem subset_generated : Q ⊆ generated F Q := (generated F).le_closure Q

theorem generated_subset (sub : Q ⊆ R) (h : Saturated F R) : generated F Q ⊆ R := (generated F).closure_min sub h

theorem saturated_generated : Saturated F (generated F Q) := (generated F).isClosed_closure Q

theorem generated_mono (sub : Q ⊆ R) : generated F Q ⊆ generated F R := (generated F).monotone sub

theorem generated_union_eq (sub : R ⊆ generated F Q) : generated F (Q ∪ R) = generated F Q :=
  Set.Subset.antisymm (generated_subset (Set.union_subset subset_generated sub) saturated_generated)
    (generated_mono Set.subset_union_left)

theorem generated_subset_entries (sub : Q ⊆ F.entries) : generated F Q ⊆ F.entries :=
  generated_subset sub fun Z _ => Z.round_mem

/-- Every entry that is added lies on a complete cycle. -/
theorem generated_subset_union : generated F Q ⊆ Q ∪ roundsOf (cycles F (generated F Q)) := by
  have inside : Q ∪ roundsOf (cycles F (generated F Q)) ⊆ generated F Q :=
    Set.union_subset subset_generated (roundsOf_subset.2 subset_rfl)
  exact generated_subset Set.subset_union_left fun Z window j =>
    .inr ⟨Z, saturated_generated Z (window.mono inside), j, rfl⟩

/-- A complete cycle is determined by its first two entries, so a finite table has finitely many. -/
theorem cycles_finite [Module F2 V] (h : R.Finite) : (cycles F R).Finite := by
  have := net.bounds
  refine (h.prod h).of_injOn (f := fun Z : Cycle F => (Z.round ⟨0, by omega⟩, Z.round ⟨1, by omega⟩))
    (fun _ hZ => Set.mk_mem_prod (hZ _) (hZ _)) fun Z _ Z' _ e => ?_
  obtain ⟨first, second⟩ := Prod.mk.inj e
  exact Cycle.eq_of_rounds (.inl rfl) first second

end QuantumIdealCipher
