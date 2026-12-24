import MALowerBound.Learning.Design
import MALowerBound.Learning.ListRecovery
import MALowerBound.Learning.ShortLists

/-!
# The learner (Steps 1 and 5 of Proposition 8.4)

To get a list for a point `x`, the learner writes `x` into each place of each of `R` seeds, and pools the predictions.
To evaluate at `p`, it decodes these lists along `N` curves through `p`, and takes a majority vote. All the values that
it reads on the way are at sample points that depend on the coins alone.
-/

noncomputable section

namespace MALowerBound

open Complexity Finset Prediction

variable {𝔽 : BinaryFields} (A : Lang) (π : Parameters)

variable (𝔽) in
/-- The coins `ρ` of the learner: two seeds and `N` curves. -/
abbrev Coins : Type := (Seed 𝔽 π.M π.κ × Seed 𝔽 π.M π.κ) × (Fin π.N → Curve (𝔽 π.κ) π.M)

/-- The seeds that are tried lie on a line, so that they are pairwise independent. -/
def seed (line : Seed 𝔽 π.M π.κ × Seed 𝔽 π.M π.κ) (k : ℕ) : Seed 𝔽 π.M π.κ :=
  fun row i => line.1 row i + element 𝔽 π.κ k * line.2 row i

/-- The places of a batch have the numbers `0, …, T - 1`. -/
def placeNumber {S : ℕ} (s : Place S) : ℕ := Sum.elim (fun i => i.val) (fun i => S + 1 + i.val) s

/-- The list `𝓛ₛ(z)` for the value of `φ` at the point number `s` of the seed, from its values at the other points. -/
def predict (φ : Point 𝔽 π → 𝔽 π.κ) (z : Seed 𝔽 π.M π.κ) (s : Place π.S) : Finset (𝔽 π.κ) :=
  shortList A π (fun s => readPoint z (placeNumber s)) (fun s => φ (readPoint z (placeNumber s))) s

/-- The list `Λ(x)`, pooled over all seeds and all places. -/
def pooled (line : Seed 𝔽 π.M π.κ × Seed 𝔽 π.M π.κ) (φ : Point 𝔽 π → 𝔽 π.κ) (x : Point 𝔽 π) : Finset (𝔽 π.κ) :=
  univ.biUnion fun i : Fin π.R × Place π.S => predict A π φ (writePoint (seed π line i.1) (placeNumber i.2) x) i.2

/-- The values that one curve proposes for the point `p`. -/
def vote (line : Seed 𝔽 π.M π.κ × Seed 𝔽 π.M π.κ) (φ : Point 𝔽 π → 𝔽 π.κ) (p : Point 𝔽 π)
    (ω : Curve (𝔽 π.κ) π.M) : Finset (𝔽 π.κ) :=
  decode (π.D + 1) (2 * π.T) ω.1 (φ ω.2.1) fun t => pooled A π line φ (curve p ω t)

/-- The element that is the only proposal of more than half of the curves, or 0 if there is none. -/
def majority (votes : Fin π.N → Finset (𝔽 π.κ)) : 𝔽 π.κ := ∑ σ, if π.N < 2 * #{n | votes n = {σ}} then σ else 0

/-- The value that the learner computes at `p`, when it takes the values at its samples from `φ`. -/
def evaluate (ρ : Coins 𝔽 π) (φ : Point 𝔽 π → 𝔽 π.κ) (p : Point 𝔽 π) : 𝔽 π.κ :=
  majority π fun n => vote A π ρ.1 φ p (ρ.2 n)

/-- The sample points `W_ρ`. -/
def samples (ρ : Coins 𝔽 π) : List (Point 𝔽 π) :=
  ((List.range π.R).flatMap fun k => neighbors π.T (seed π ρ.1 k)) ++ (allOf (Fin π.N)).map fun n => (ρ.2 n).2.1

/-- The entry for `x` in a table, which lists the values of a function at the sample points. -/
def lookUp (ρ : Coins 𝔽 π) (table : List (𝔽 π.κ)) (x : Point 𝔽 π) : 𝔽 π.κ := table.getD ((samples π ρ).idxOf x) 0

/-- The algorithm Learn. -/
def learn (ρ : Coins 𝔽 π) (table : List (𝔽 π.κ)) (p : Point 𝔽 π) : 𝔽 π.κ := evaluate A π ρ (lookUp π ρ table) p

theorem getD_map_idxOf {X Y : Type} [BEq X] [LawfulBEq X] {l : List X} {x : X} (mem : x ∈ l) (f : X → Y) (y : Y) :
    (l.map f).getD (l.idxOf x) y = f x := by
  simp [List.idxOf_lt_length_of_mem mem]

/-- Only the values at the sample points are ever read. -/
theorem learn_eq_evaluate (ρ : Coins 𝔽 π) (f : Point 𝔽 π → 𝔽 π.κ) :
    learn A π ρ ((samples π ρ).map f) = evaluate A π ρ f := by
  suffices same : ∀ φ, (∀ x ∈ samples π ρ, φ x = f x) → evaluate A π ρ φ = evaluate A π ρ f from
    same (lookUp π ρ _) fun x mem => getD_map_idxOf mem f 0
  intro φ agree
  have small (s : Place π.S) : placeNumber s < π.T := by
    cases s <;> simp only [placeNumber, Parameters.T, Sum.elim_inl, Sum.elim_inr] <;> omega
  have injective : Function.Injective (placeNumber (S := π.S)) := by
    rintro (s | s) (s' | s') <;> simp [placeNumber, Fin.ext_iff] <;> omega
  have lists (x) : pooled A π ρ.1 φ x = pooled A π ρ.1 f x := by
    unfold pooled predict
    refine congrArg univ.biUnion (funext fun i => shortList_congr _ fun s ne => agree _ ?_)
    exact List.mem_append_left _ <| List.mem_flatMap.2
      ⟨i.1, List.mem_range.2 i.1.2, mem_neighbors (small i.2) (small s) (injective.ne ne.symm) _ x⟩
  have anchors (n) : φ (ρ.2 n).2.1 = f (ρ.2 n).2.1 :=
    agree _ (List.mem_append_right _ (List.mem_map.2 ⟨n, mem_allOf n, rfl⟩))
  funext p
  simp only [evaluate, vote, lists, anchors]

end MALowerBound
