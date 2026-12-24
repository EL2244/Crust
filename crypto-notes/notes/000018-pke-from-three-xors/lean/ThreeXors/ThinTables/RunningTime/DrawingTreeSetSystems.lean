import ThreeXors.Background.Library
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Circuits.UniversalTopology
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Compression.NoiseSpaces.CountingGridsAndAssignments
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.IndependentFactors.RunningTime.DataOfSharing
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.Pads.Tree.SizesOfSegments
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThinTables.RunningTime.DecidingRichLabels
import ThreeXors.ThinTables.RunningTime.DrawingCoordinateLabels
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import Foundations.Circuit.OnBits
import Foundations.Prob.Characters
import Foundations.Prob.Pairwise

/-! # Drawing the public windows

The algorithms have to find a good set system by themselves (Section 29). If the numbers of the tree are computable
(`VShape`), then so is its set system, as in Proposition 29.9(a). Random labels and columns are good with probability
1/2 and this can be checked, so rejection sampling finds a κ-wise w-intersecting system except with probability 2^(−J)
(`exists_drawn_system`). A universal list of labels is drawn in the same way (`drawn_labels`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.Schemes
open Finset Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {τ : α → Shape}

/-- The numbers that define the tree are computable in polynomial time, and there are only polynomially many sets of
columns of a segment (`sets`) and lists of steps no longer than a leaf (`paths`). -/
structure VShape (e : α → Unif.Tree) (τ : α → Shape) : Prop where
  half : PTime e fun a => (τ a).half
  h : PTime e fun a => (τ a).h
  steps : PTime e fun a => (τ a).steps
  t : PTime e fun a => (τ a).t
  cols : PTime e fun a => (τ a).cols
  sets : PBound (ext e fun a => (τ a).Floor) fun p => 2 ^ (τ p.1).cols p.2
  paths : PBound e fun a => (Fintype.card (τ a).Step + 1) ^ (2 * (τ a).half * (τ a).steps)

namespace VShape
variable (hτ : VShape e τ)
include hτ

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : VShape e' fun a => τ (φ a) :=
  ⟨hτ.half.pull φ hφ, hτ.h.pull φ hφ, hτ.steps.pull φ hφ, hτ.t.pull φ hφ, hτ.cols.pull φ hφ,
    hτ.sets.pull _ (hφ.ext_map _), hτ.paths.pull φ hφ⟩

/-- The segments can be listed. -/
theorem floors : Unif.Listed e fun a => (τ a).Floor := hτ.cols.listed

/-- The sets of t columns of a segment can be listed. -/
theorem listed_sets :
    Unif.Listed (ext e fun a => (τ a).Floor) fun p => {T : Finset (Fin ((τ p.1).cols p.2)) // #T = (τ p.1).t} :=
  have := hτ.t
  .subtype (.finset (.fin hτ.cols.unlam) (by simpa using hτ.sets)) (by ptime)

/-- The steps can be listed. -/
theorem listed_step : Unif.Listed e fun a => (τ a).Step := .sigma hτ.floors hτ.listed_sets

/-- The nodes can be listed. -/
theorem nodes : Unif.Listed e fun a => (τ a).Node := by
  have := hτ.half
  have := hτ.steps
  have finite (a) : Finite (Subtype (τ a).Valid) := inferInstanceAs (Finite (τ a).Node)
  refine Unif.Listed.lists (p := fun a => (τ a).Valid) hτ.listed_step ?_ (by ptime) hτ.paths
    fun _ _ => Shape.Valid.length_le
  simp only [Shape.valid_iff]
  ptime

/-- The set system of the tree is computable from the segment, the label and the columns of each coordinate. -/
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

/-- The segment of a coordinate is computable from the boundaries S of the segments. -/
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

variable {X : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] {C : α → Codes}

/-- The filtration of the tree is computable. -/
theorem uLevels {floor : ∀ a, X a → (τ a).Floor}
    (label : ∀ a, X a → (C a).Label) (col : ∀ a, X a → (τ a).Node → ∀ φ, Fin ((τ a).cols φ))
    (hfloor : PTime e floor) : ULevels e fun a => shapeLevels (floor a) (label a) (col a) := by
  have := hτ.half
  have := hτ.steps
  have := hfloor.listed
  refine ⟨?_, ?_, ?_⟩ <;> unfold shapeLevels <;> ptime

/-- A polynomial-time algorithm turns a uniform string y into labels and columns. Whenever the numbers satisfy the
hypotheses of `Shape.rare_not_meets`, the resulting system is κ-wise w-intersecting except with probability 2^(−J). -/
theorem exists_drawn_system [∀ a, (C a).IsCoded] (hC : UCodes e C) {floor : ∀ a, X a → (τ a).Floor}
    (hfloor : PTime e floor) (ka : ℕ) {w J : α → ℕ} (hw : PTime e w) (hJ : PTime e J) :
    ∃ (b : α → ℕ) (label : ∀ a, V (b a) → X a → (C a).Label)
      (col : ∀ a, V (b a) → X a → (τ a).Node → ∀ φ, Fin ((τ a).cols φ)), PTime e b ∧
      (USystem (ext e fun a => V (b a)) fun p => Shape.system (floor p.1) (label p.1 p.2) (col p.1 p.2)) ∧
      ∀ a T m, ka < (τ a).half → ka * (τ a).h + ka ^ 2 < (τ a).steps + (τ a).h → Fintype.card (C a).Area ≤ m →
        Fintype.card (C a).Cell < m →
        Fintype.card (τ a).Floor * (Fintype.card (Lit (τ a).Node (C a)) + 1) ^ ka ≤ 2 ^ T →
        (∀ φ, 8 * (T + w a + 2) * (4 * m ^ 2 * (τ a).cols φ) ^ (2 * ka) ≤ #{x | floor a x = φ} * (τ a).t ^ (2 * ka)) →
        Rare (J a) fun y => ¬(Shape.system (floor a) (label a y) (col a y)).Meets ka (w a) := by
  have points := hfloor.listed
  have nodes := hτ.nodes
  have floors := hτ.floors
  have cols := hτ.cols
  -- The labels and columns of all coordinates can be drawn almost uniformly.
  have coins : Drawable e fun a => X a → (τ a).Coins (C a) :=
    .pi points (.prod (hC.pull _ ptree_ext).drawable_coins
      (.pi (by ptime) (.pi (by ptime) (Unif.Listed.drawable (by ptime)))))
  -- The system is computable from them.
  have system {α' : Type} {e' : α' → Unif.Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a))
      {ω : ∀ a, X (φ a) → (τ (φ a)).Coins (C (φ a))} (hω : PTime e' ω) :
      USystem e' fun a => Shape.system (floor (φ a)) (fun x => (ω a x).1.label) fun x => (ω a x).2 := by
    have hC := hC.pull φ hφ
    have := hω.listed
    exact (hτ.pull φ hφ).system hC (hfloor.pull φ hφ) (.lam this ((hC.pull _ ptree_ext).label hω.unlam.fst))
      (by ptime)
  -- Rejection sampling picks a draw whose system passes the check.
  obtain ⟨b, pick, hb, hpick, rare⟩ := coins.exists_pick
    (P := fun a ω => (Shape.system (floor a) (fun x => (ω x).1.label) fun x => (ω x).2).Meets ka (w a))
    ((system _ ptree_ext .var).meets ka hw.weaken) hJ
  -- Under the hypotheses, at least half of all draws pass.
  exact ⟨b, _, _, hb, system _ ptree_ext hpick, fun a T m blocks floors area cell count big =>
    rare a (Shape.rare_not_meets _ blocks floors area cell count big)⟩

end VShape

/-- A polynomial-time algorithm turns a uniform string into bu labels that are M-universal except with probability
2^(−J). The constant b depends only on M, on the bound m for regions and parts, and on the exponent k in the number
2^(ku) of literals. -/
theorem drawn_labels (M m k : ℕ) : ∃ b : ℕ, ∀ {α : Type} {e : α → Unif.Tree} {Nd : α → Type} {C : α → Codes}
    [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)] {u J : α → ℕ}, UCodes e C → Unif.Listed e Nd →
    PTime e u → PTime e J →
    ∃ (r : α → ℕ) (ids : ∀ a, V (r a) → Fin (b * u a) → (C a).Label), PTime e r ∧
      PTime (ext e fun a => V (r a)) (fun q => ids q.1 q.2) ∧
      ∀ a, 0 < u a → Fintype.card (C a).Area ≤ m → Fintype.card (C a).Cell < m →
        Fintype.card (Lit (Nd a) (C a)) + 1 ≤ 2 ^ (k * u a) → Rare (J a) fun y =>
          ¬∀ t : Finset (Lit (Nd a) (C a)), NoClash t → #t ≤ M → ∃ i, ∀ l ∈ t, l.Holds (ids a y i) := by
  -- At least half of all lists are universal, and rejection sampling picks one that passes the check.
  obtain ⟨b, rare⟩ := exists_rare_labels M m k
  refine ⟨b, fun {α e Nd C _ _ _ u J} hC nodes hu hJ => ?_⟩
  have labels {α' : Type} {e' : α' → Unif.Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a))
      {ω : ∀ a, Fin (b * u (φ a)) → (C (φ a)).Coins} (hω : PTime e' ω) : PTime e' fun a i => (ω a i).label :=
    .lam hω.listed (((hC.pull φ hφ).pull _ ptree_ext).label hω.unlam)
  obtain ⟨r, pick, hr, hpick, good⟩ := (Drawable.pi (δ := fun a (_ : Fin (b * u a)) => (C a).Coins) (by ptime)
    (hC.pull _ ptree_ext).drawable_coins).exists_pick
    (P := fun a ω => ∀ t : Finset (Lit (Nd a) (C a)), NoClash t → #t ≤ M → ∃ i, ∀ l ∈ t, l.Holds (ω i).label)
    (pdec_rich ((hC.lit nodes).pull _ ptree_ext) (labels _ ptree_ext .var) M) hJ
  exact ⟨r, fun a y i => (pick a y i).label, hr, labels _ ptree_ext hpick, fun a pos area cell lits =>
    good a (rare _ _ _ pos area cell lits)⟩

end Pke.Schemes
