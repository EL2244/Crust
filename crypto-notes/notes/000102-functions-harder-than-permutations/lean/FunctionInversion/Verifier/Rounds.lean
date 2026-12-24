import FunctionInversion.Verifier.Tests

/-!
# The verifier

Section 8.1. The verifier is given some extra locations and a list of rounds. It queries the histories of the extra
locations, and then in each round it queries the history, the segment and the truncated runs. It tests the trials of the
good rounds, and counts those that pass.

Throughout, `Z` is the list of earlier rounds, `e 0` is the location of the present round, and `e 1, …, e m` are the
extra locations.
-/

noncomputable section
namespace FunctionInversion
open Finset

variable [Parameters] [Setting] {m : ℕ}

open Classical in
/-- The points queried in the rounds `Z` and in the histories of the locations `e`. -/
def known (Z : List Round) (e : Fin m → Location) (f : U → Y) : Finset U :=
  {x | (∃ R ∈ Z, x ∈ throughSegment R.location f) ∨ Covered Z f x ∨ ∃ a, x ∈ history (e a) f}

section
variable (Z : List Round) (e : Fin (m + 1) → Location) (f : U → Y)

/-- Phase 1: the partial assignment `ρ` of the round's configuration. -/
def revealed : Assignment U Y := .of (known Z e f) f

/-- Phase 2: the points that are known once the round's segment has been queried too. -/
def knownWithSegment : Finset U := known Z e f ∪ throughSegment (e 0) f

/-- The round is *good* if the runs for two points of its segment would rarely meet on a uniform extension. -/
def Good : Prop := γ (revealed Z e f) (e 0) f ≤ 1 / (P : ℝ) ^ 74

/-- The trees that the tests of the round run. -/
def roundTrees : Fin t → Tree U Y := offshoot (revealed Z e f) (e 0) f

/-- The number of trials of the round that pass. -/
def roundPasses (τs : List Trial) : ℝ := 𝟙[Good Z e f] * passCount (roundTrees Z e f) τs f

end

/-- The verifier's output: the number of trials that pass in all rounds. -/
def K (extra : Fin m → Location) (f : U → Y) : List Round → ℝ
  | [] => 0
  | R :: Z => K extra f Z + roundPasses Z (Fin.cons R.location extra) f R.trials

/-- The number `|ω|` of nonzero entries in the witness. -/
def witnessSize (Z : List Round) : ℝ := (Z.map fun R => entryCount R.trials).sum

/-! ## The verifier is a decision tree -/

variable {Z : List Round} {f g : U → Y}

theorem mem_known {e : Fin m → Location} {x : U} :
    x ∈ known Z e f ↔ (∃ R ∈ Z, x ∈ throughSegment R.location f) ∨ Covered Z f x ∨ ∃ a, x ∈ history (e a) f := by
  simp only [known, mem_filter, mem_univ, true_and]

theorem history_subset_known (e : Fin m → Location) (a : Fin m) : history (e a) f ⊆ known Z e f :=
  fun _ hx => mem_known.2 (.inr (.inr ⟨a, hx⟩))

theorem known_cons (e₀ : Location) (extra : Fin m → Location) :
    known Z (Fin.cons e₀ extra) f = known Z extra f ∪ history e₀ f := by
  ext x
  simp only [mem_union, mem_known, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, or_assoc,
    @or_comm (x ∈ history e₀ f)]

theorem knownWithSegment_cons (e₀ : Location) (extra : Fin m → Location) :
    knownWithSegment Z (Fin.cons e₀ extra) f = known Z extra f ∪ throughSegment e₀ f := by
  rw [knownWithSegment, known_cons, Fin.cons_zero, union_assoc, union_eq_right.2 (history_subset e₀ f)]

theorem Trial.covered_congr {e : Location} (τ : Trial) (segment : ∀ x ∈ throughSegment e f, g x = f x)
    (covered : ∀ x ∈ τ.covered e f, g x = f x) : τ.covered e g = τ.covered e f := by
  simp only [Trial.covered, pointAt_determined e τ.step f g segment] at covered ⊢
  cases h : pointAt e τ.step f with
  | none => rfl
  | some x =>
    simp only [h, segment x (mem_segment_of_pointAt h).1] at covered ⊢
    exact Tree.adaptive _ _ f g covered

theorem known_adaptive (Z : List Round) (e : Fin m → Location) : Adaptive (known Z e) := fun f g agree => by
  simp only [mem_known] at agree
  have segment R (hR : R ∈ Z) x hx := agree x (.inl ⟨R, hR, hx⟩)
  ext x
  simp only [mem_known]
  refine or_congr (exists_congr fun R => and_congr_right fun hR => ?_) (or_congr
    (exists_congr fun R => and_congr_right fun hR => exists_congr fun τ => and_congr_right fun hτ => ?_)
    (exists_congr fun a => ?_))
  · rw [throughSegment_adaptive _ f g (segment R hR)]
  · rw [τ.covered_congr (segment R hR) fun x hx => agree x (.inr (.inl ⟨R, hR, τ, hτ, hx⟩))]
  · rw [history_adaptive _ f g fun x hx => agree x (.inr (.inr ⟨a, hx⟩))]

variable (Z : List Round) (e : Fin (m + 1) → Location) (f : U → Y)

theorem knownWithSegment_adaptive : Adaptive (knownWithSegment Z e) :=
  (known_adaptive Z e).union (throughSegment_adaptive _)

/-! ## The configuration of a round -/

attribute [local simp] piecewise_same

@[simp] theorem extend_revealed (g : U → Y) : (revealed Z e f).extend g = (known Z e f).piecewise f g :=
  Assignment.extend_of _ _ _

@[simp] theorem domain_revealed : (revealed Z e f).domain = known Z e f := Assignment.domain_of _ _

theorem revealed_determined : DeterminedBy (known Z e) (revealed Z e) := (known_adaptive Z e).answers

theorem revealed_fixesHistory (a : Fin (m + 1)) : FixesHistory (revealed Z e f) (e a) := fun g => by
  rw [extend_revealed, domain_revealed, (history_adaptive _).on_piecewise (history_subset_known e a)]
  exact history_subset_known e a

theorem σ_revealed : σ (revealed Z e f) (e 0) f = throughSegment (e 0) f \ known Z e f := by
  simp [(revealed_fixesHistory Z e f 0).σ_eq]

/-- Conditioning on the transcript, on top of the configuration, fixes the values on `knownWithSegment`. -/
theorem piecewise_known_σ (g : U → Y) :
    (known Z e f).piecewise f ((σ (revealed Z e f) (e 0) f).piecewise f g) =
      (knownWithSegment Z e f).piecewise f g := by
  funext x
  by_cases hx : x ∈ known Z e f <;> simp [piecewise, σ_revealed, knownWithSegment, hx]

/-- After phase 2, the verifier knows whatever the configuration and the transcript determine. -/
theorem determined_after_segment {α : Type} {F : Assignment U Y → (U → Y) → α}
    (h : ∀ ρ, DeterminedBy (σ ρ (e 0)) (F ρ)) : DeterminedBy (knownWithSegment Z e) fun f => F (revealed Z e f) f :=
  fun f g agree => by
    simp only [revealed_determined Z e f g fun x hx => agree x (mem_union_left _ hx)]
    exact h _ f g fun x hx => agree x (mem_union_right _ (mem_sdiff.1 (σ_revealed Z e f ▸ hx)).1)

theorem roundTrees_determined : DeterminedBy (knownWithSegment Z e) (roundTrees Z e) :=
  determined_after_segment Z e (F := fun ρ => offshoot ρ (e 0)) fun ρ => offshoot_determined ρ _

/-! ## The tests and the truncated runs -/

/-- A test queries only points that its trial covers. -/
theorem roundTrees_subset_covered (τ : Trial) : (roundTrees Z e f τ.step).first τ.entry f ⊆ τ.covered (e 0) f := by
  rw [roundTrees, offshoot]
  cases h : (segmentTree (revealed Z e f) (e 0)).query τ.step f with
  | none => simp
  | some x =>
    have point := ((revealed_fixesHistory Z e f 0).query_eq_some.1 h).1
    rw [extend_revealed, piecewise_same] at point
    simpa [Trial.covered, point] using lightTree_subset (revealed Z e f) (f x) τ.entry f

/-- The tree that is tested for a free point follows the run for that point, as long as this has no heavy point. -/
theorem roundTrees_eq {s : Fin t} {x : U} {l : ℕ} (point : pointAt (e 0) s f = some x) (free : x ∉ known Z e f)
    (light : Disjoint ((tree (f x)).first l f) (heavy (revealed Z e f))) :
    (roundTrees Z e f s).first l f = (tree (f x)).first l f := by
  rw [roundTrees, offshoot, (revealed_fixesHistory Z e f 0).query_eq_some.2 ⟨by simpa using point, by simpa using free⟩]
  simpa using lightTree_eq (revealed Z e f) (g := f) (by simpa using light)

/-- The values known after phase 2 are built into the trees of the round. -/
theorem roundTrees_piecewise (s : Fin t) (i : ℕ) (g : U → Y) :
    (roundTrees Z e f s).first i ((knownWithSegment Z e f).piecewise f g) = (roundTrees Z e f s).first i g := by
  rw [roundTrees, offshoot]
  cases (segmentTree (revealed Z e f) (e 0)).query s f with
  | none => rfl
  | some x =>
    simp only [Tree.first_fix, Assignment.extend_of]
    refine Tree.stopBefore_congr _ fun j _ => ?_
    simp only [Tree.first_fix, extend_revealed, piecewise_known_σ]
    exact congrArg _ (funext fun z => by by_cases hz : z ∈ knownWithSegment Z e f <;> simp [piecewise, hz])

/-! ## Symmetry -/

theorem revealed_comp_perm (π : Equiv.Perm (Fin (m + 1))) : revealed Z (e ∘ π) f = revealed Z e f := by
  refine congrArg (Assignment.of · f) (Finset.ext fun x => ?_)
  rw [mem_known, mem_known, π.surjective.exists (p := fun a => x ∈ history (e a) f)]
  rfl

/-- **The symmetry (8.3).** The round's location is a random member of its configuration. -/
theorem ex_own_location_eq (φ : (Fin (m + 1) → Location) → Fin (m + 1) → ℝ)
    (symmetric : ∀ e (π : Equiv.Perm (Fin (m + 1))) a, φ (e ∘ π) a = φ e (π a)) :
    𝐄 e : Fin (m + 1) → Location, φ e 0 = 𝐄 e : Fin (m + 1) → Location, 𝐄 a : Fin (m + 1), φ e a := by
  rw [Law.ex_comm]
  refine ((Law.ex_congr _ fun a => ?_).trans (Law.ex_const _ _)).symm
  rw [← ex_involution (· ∘ Equiv.swap 0 a) (fun e => funext fun b => by simp)]
  simp only [symmetric, Equiv.swap_apply_right]

/-- The round's location is independent of the extra ones. -/
theorem ex_locations_cons (φ : (Fin (m + 1) → Location) → ℝ) :
    𝐄 e : Fin (m + 1) → Location, φ e = 𝐄 extra : Fin m → Location, 𝐄 e₀ : Location, φ (Fin.cons e₀ extra) := by
  rw [Law.ex_comm, unif_fun, unif_fun]
  exact congrArg (Law.ex · φ) (Law.pi_finCons fun _ => unif Location)

end FunctionInversion
