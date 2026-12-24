import ThreeXors.Pads.Tree.SizesOfSegments
import ThreeXors.ThinTables.RunningTime.ComputingSetSystems
import ThreeXors.ThinTables.RunningTime.ListingTreePaths

/-! If the parameters of a tree are computable in polynomial time and its steps and paths are polynomially many
(`UShape`), then its nodes can be listed in polynomial time. Its set system is then computable in polynomial time
from the segments (`floor`), labels and columns of the coordinates (`UShape.system`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Finset Pke.Keys Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {τ : α → Shape}

/-- The numerical parameters of the trees are computed, and the time suffices to list steps and paths. -/
structure UShape (e : α → Unif.Tree) (τ : α → Shape) : Prop where
  half : PTime e fun a => (τ a).half
  h : PTime e fun a => (τ a).h
  steps : PTime e fun a => (τ a).steps
  t : PTime e fun a => (τ a).t
  cols : PTime e fun a => (τ a).cols
  sets : PBound (ext e fun a => (τ a).Floor) fun p => ((τ p.1).cols p.2 + 1) ^ (τ p.1).t
  paths : PBound e fun a => (Fintype.card (τ a).Step + 1) ^ (2 * (τ a).half * (τ a).steps)

namespace UShape

variable (hτ : UShape e τ)
include hτ

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UShape e' fun a => τ (φ a) :=
  ⟨hτ.half.pull φ hφ, hτ.h.pull φ hφ, hτ.steps.pull φ hφ, hτ.t.pull φ hφ, hτ.cols.pull φ hφ,
    hτ.sets.pull _ (hφ.ext_map _), hτ.paths.pull φ hφ⟩

theorem floors : Listed e fun a => (τ a).Floor := hτ.cols.listed

/-- Listing the sets of columns available to a step on a given floor. -/
theorem listed_sets :
    Listed (ext e fun a => (τ a).Floor) fun p => {T : Finset (Fin ((τ p.1).cols p.2)) // #T = (τ p.1).t} :=
  .of_range (φ := fun _ => Subtype.val) (fun _ _ => rfl)
    (PTime.powersetCard hτ.t.weaken (.univ (.fin hτ.cols.unlam)) (by simpa using hτ.sets)).sorted (by simp)

theorem listed_step : Listed e fun a => (τ a).Step := .sigma hτ.floors hτ.listed_sets

theorem nodes : Listed e fun a => (τ a).Node := by
  have := hτ.half
  have := hτ.steps
  have finite (a) : Finite (Subtype (τ a).Valid) := inferInstanceAs (Finite (τ a).Node)
  refine Listed.lists (p := fun a => (τ a).Valid) hτ.listed_step ?_ (by ptime) hτ.paths fun _ _ => Shape.Valid.length_le
  simp only [Shape.valid_iff]
  ptime

/-- The set systems built from computed floors, labels and columns. -/
theorem system {X : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] {C : α → Codes} [∀ a, (C a).IsCoded]
    (hC : UCodes e C) {floor : ∀ a, X a → (τ a).Floor} {label : ∀ a, X a → (C a).Label}
    {col : ∀ a, X a → (τ a).Node → ∀ φ, Fin ((τ a).cols φ)} (hfloor : PTime e floor) (hlabel : PTime e label)
    (hcol : PTime e col) : USystem e fun a => Shape.system (floor a) (label a) (col a) := by
  have := hτ.half
  have := hτ.steps
  have := hτ.nodes
  have := hfloor.listed
  have node : PTime (ext e fun a => (τ a).Node) fun p => p.2.1 := .var
  classical
  have last : PTime e fun a => 2 * (τ a).half * (τ a).steps := by ptime
  refine ⟨hC, hlabel, .finsetFilter (by ptime) (by ptime), .lam hτ.nodes (.finsetFilter (by ptime) ?_),
    .lam hτ.nodes (.finsetFilter (by ptime) ?_), .lam hτ.nodes node.length, PTime.nil (β := fun a => (τ a).Step),
    hτ.half.mulNat hτ.steps, last⟩
  · unfold Shape.Takes
    exact .ex (by ptime) (.ex hτ.listed_sets⟪fun p => ⟨p.1.1.1, floor _ p.1.2⟩⟫ (by ptime))
  · unfold Shape.Below
    ptime

/-- The floors delimited by computed end points. -/
theorem floorOf (half : ∀ a, 0 < (τ a).half) {S : α → ℕ → ℕ} {x : α → ℕ}
    (hS : PTime (ext e fun a => Fin (2 * (τ a).half * ((τ a).steps + (τ a).h))) fun p => S p.1 p.2) (hx : PTime e x) :
    PTime e fun a => (τ a).floorOf (half a) (S a) (x a) := by
  have := hτ.half
  have := hτ.steps
  have := hτ.h
  refine .finProdFinEquiv_symm (by ptime)
    (PTime.of_pdec_le ?_ (PBound.of_le (PTime.pbound (by ptime)) fun p => (Fin.is_lt _).le))
  simp only [intervalOf_le_iff]
  ptime

end UShape

end Pke.IndependentFactors
