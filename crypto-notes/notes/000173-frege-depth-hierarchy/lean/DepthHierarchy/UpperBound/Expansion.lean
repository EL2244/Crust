import DepthHierarchy.UpperBound.Outlines
import DepthHierarchy.UpperBound.Derivations
/-!
# From an outline to a refutation in LK

A lemma `Δ` that was proved on the way to `Γ` becomes the line `Δ, Γ`. An outline of cost `n` then gives at most `4 n` lines of at
most `n + 2` formulas each. Renaming the variables afterwards changes neither size nor depth.
-/
namespace DepthHierarchy.Upper
open ProofSystems LK

section Expansion
variable {τ : ThreeCNF} {S : System τ.Var} {H : Set (Line τ.Var)} {given : List (Line τ.Var)} {Γ Δ : Line τ.Var} {n w : ℕ}

/-- An inference of LK whose conclusion consists of at most `w` allowed formulas. -/
def Step (S : System τ.Var) (w : ℕ) (ps : List (Line τ.Var)) (Γ : Line τ.Var) : Prop :=
  Infers τ.toCNF ps Γ ∧ (∀ φ ∈ Γ, S.Allowed φ) ∧ Γ.length ≤ w

/-- Each lemma `Δ` of `H` has been derived in the form `Δ, Γ`. -/
def Available (S : System τ.Var) (H : Set (Line τ.Var)) (Γ : Line τ.Var) (given : List (Line τ.Var)) : Prop :=
  ∀ Δ ∈ H, (∀ φ ∈ Δ, S.Allowed φ) ∧ ∃ L ∈ given, L ⊆ Δ ++ Γ

/-- Weaken lemmas to the premises of a rule, apply it, and weaken its conclusion. -/
theorem apply_rule {ps} (rule : Infers τ.toCNF ps Δ) (sub : Δ ⊆ Γ) (premises : ∀ p ∈ ps, ∃ θ, [θ] ∈ H ∧ θ :: Γ = p)
    (available : Available S H Γ given) (allowed : ∀ φ ∈ Γ, S.Allowed φ)
    (bounds : Δ.length ≤ w ∧ Γ.length < w ∧ ps.length + 2 ≤ n) : DerivableAtCost (Step S w) (fun _ => 1) given Γ n := by
  refine (derive_all (ps := ps) (a := 1) (b := 2) (fun p hp => ?_) ?_).mono (by omega)
  · obtain ⟨θ, hθ, rfl⟩ := premises p hp
    obtain ⟨ok, L, hL, weaker⟩ := available _ hθ
    exact .infer (ps := [L]) ⟨.weaken weaker, List.forall_mem_cons.2 ⟨ok θ (.head _), allowed⟩, bounds.2.1⟩ (by simpa using hL)
  · exact .infer₁ (p := Δ) (a := 1) ⟨.weaken sub, allowed, bounds.2.1.le⟩
      (.infer (ps := ps) ⟨rule, fun φ hφ => allowed φ (sub hφ), bounds.1⟩ (by simp))

theorem Proves.derivable (clauses : S.clauses = Set.range τ.lit) (h : Proves S H Γ n) (available : Available S H Γ given)
    (allowed : ∀ φ ∈ Γ, S.Allowed φ) (room : Γ.length + n + 2 ≤ w) :
    DerivableAtCost (Step S w) (fun _ => 1) given Γ (4 * n) := by
  induction h generalizing given with
  | @share H Γ a b n Δ ok _ _ cost ih₁ ih₂ =>
    refine ((ih₁ (fun E hE => ?_) (List.forall_mem_append.2 ⟨ok, allowed⟩) (by simp; omega)).cut
      (ih₂ (fun E hE => ?_) allowed (by omega))).mono (by omega)
    · obtain ⟨okE, L, hL, sub⟩ := available E hE
      exact ⟨okE, L, hL, fun φ hφ => by have := sub hφ; simp only [List.mem_append] at this ⊢; tauto⟩
    · obtain rfl | hE := Set.mem_insert_iff.1 hE
      · exact ⟨ok, _, .head _, fun _ => id⟩
      · obtain ⟨okE, L, hL, sub⟩ := available E hE
        exact ⟨okE, L, .tail _ hL, sub⟩
  | @earlier H Γ Δ n h sub pos =>
    obtain ⟨-, L, hL, weaker⟩ := available _ h
    have step : Step S w [L] Γ := ⟨.weaken (List.Subset.trans weaker (by simpa using sub)), allowed, by omega⟩
    exact (DerivableAtCost.infer step (by simpa using hL)).mono (by omega)
  | clause h sub pos =>
    obtain ⟨c, rfl⟩ := clauses ▸ h
    exact apply_rule (.clause (τ.clause_mem c)) (by simp [ThreeCNF.clause, sub]) (by simp) available allowed
      (by simp [ThreeCNF.clause]; omega)
  | excludedMiddle y sub pos => exact apply_rule (.excludedMiddle y) (by simp [sub]) (by simp) available allowed (by simp; omega)
  | cut φ h₁ h₂ pos => exact apply_rule (.cut φ _) (fun _ => id) (by simp [h₁, h₂]) available allowed (by simp; omega)
  | @or H Γ n θ Θ h hθ premise pos =>
    exact apply_rule (.or Γ hθ) (by simp [h]) (by simp [premise]) available allowed (by simp; omega)
  | @and H Γ n Θ h premises cost =>
    exact apply_rule (.and Θ Γ) (by simp [h]) (List.forall_mem_map.2 fun θ hθ => ⟨θ, premises θ hθ, rfl⟩) available allowed
      (by simp; omega)

/-- An outline gives a refutation of polynomial size. -/
theorem HasOutline.refutation {A} (h : HasOutline τ A n) : ∃ lines, Refutation A τ.toCNF lines ∧ size lines ≤ 16 * n ^ 3 := by
  obtain ⟨S, clauses, allowed, proof⟩ := h
  obtain ⟨lines, derivation, -, empty, count⟩ :=
    proof.derivable (given := []) (w := n + 2) clauses (by simp [Available]) (by simp) (by simp) [] .nil (by simp)
  have good := derivation.forall_mem (P := fun Γ => (∀ φ ∈ Γ, S.Allowed φ) ∧ Γ.length ≤ n + 2) fun _ _ step _ => step.2
  have small : ∀ Γ ∈ lines, Line.size Γ ≤ 4 * n ^ 2 := fun Γ hΓ => by
    have := (Complexity.sum_map_le_length_mul fun φ hφ => (allowed φ ((good Γ hΓ).1 φ hφ)).2).trans
      (Nat.mul_le_mul_right n (good Γ hΓ).2)
    have := proof.pos
    rw [Line.size]; nlinarith
  refine ⟨lines, ⟨derivation.mono fun _ _ step => step.1, empty, fun Γ hΓ φ hφ => (allowed φ ((good Γ hΓ).1 φ hφ)).1⟩, ?_⟩
  rw [sum_map_one, sum_map_one, List.length_nil, Nat.zero_add] at count
  calc size lines ≤ lines.length * (4 * n ^ 2) := Complexity.sum_map_le_length_mul small
    _ ≤ 4 * n * (4 * n ^ 2) := by gcongr
    _ = 16 * n ^ 3 := by ring

end Expansion

/-! ## Renaming the variables -/

variable {V W : Type} (f : V → W)

def rename : Formula V → Formula W
  | .lit l => .lit (f l.1, l.2)
  | .or Θ => .or (Θ.map rename)
  | .and Θ => .and (Θ.map rename)

theorem rename_neg (φ : Formula V) : rename f φ.neg = (rename f φ).neg := by
  induction φ with
  | lit l => simp [rename]
  | or Θ ih | and Θ ih => simpa [rename] using ih

theorem size_rename (φ : Formula V) : (rename f φ).size = φ.size := by
  induction φ with
  | lit l => simp [rename]
  | or Θ ih | and Θ ih => simp [rename, List.map_congr_left (f := Formula.size ∘ rename f) (g := Formula.size) ih]

theorem rename_lits (ls : List (Literal V)) :
    (ls.map Formula.lit).map (rename f) = (ls.map fun l => (f l.1, l.2)).map .lit := by
  simp [rename]

theorem depthFanIn_rename {d k} {φ : Formula V} (h : DepthFanIn d k φ) : DepthFanIn d k (rename f φ) := by
  induction h with
  | lit l => rw [rename]; exact .lit _
  | bottomOr h => rw [rename, rename_lits]; exact .bottomOr (by simpa using h)
  | bottomAnd h => rw [rename, rename_lits]; exact .bottomAnd (by simpa using h)
  | or _ ih => rw [rename]; exact .or (List.forall_mem_map.2 ih)
  | and _ ih => rw [rename]; exact .and (List.forall_mem_map.2 ih)

theorem infers_rename {τ : CNF V} {Φ : CNF W} (clauses : ∀ C ∈ τ, (C.map fun l => (f l.1, l.2)) ∈ Φ) {ps Γ}
    (h : Infers τ ps Γ) : Infers Φ (ps.map (List.map (rename f))) (Γ.map (rename f)) := by
  cases h with
  | clause h => rw [rename_lits]; exact .clause (clauses _ h)
  | excludedMiddle y => simpa [rename] using Infers.excludedMiddle (f y)
  | weaken h => exact .weaken (List.map_subset _ h)
  | cut φ => simpa [rename_neg] using Infers.cut (rename f φ) _
  | or Γ h => simpa [rename] using Infers.or _ (List.mem_map_of_mem h)
  | and Θ Γ => simpa [rename, Function.comp_def] using Infers.and (τ := Φ) (Θ.map (rename f)) (Γ.map (rename f))

theorem refutation_rename {τ : ThreeCNF} {name : τ.Var → W} {Φ d k lines} (renamed : τ.Renamed name Φ)
    (h : Refutation (DepthFanIn d k) τ.toCNF lines) :
    ∃ lines', Refutation (DepthFanIn d k) Φ lines' ∧ size lines' = size lines := by
  refine ⟨lines.map (List.map (rename name)), ⟨?_, List.mem_map.2 ⟨[], h.empty, rfl⟩, ?_⟩, ?_⟩
  · refine h.derivation.map _ fun ps Γ rule => ⟨_, infers_rename name (fun C hC => ?_) rule, fun _ => id⟩
    obtain ⟨c, rfl⟩ := ThreeCNF.mem_toCNF.1 hC
    exact (renamed.mem_iff _).2 ⟨c, rfl⟩
  · exact List.forall_mem_map.2 fun Γ hΓ => List.forall_mem_map.2 fun φ hφ => depthFanIn_rename name (h.allowed Γ hΓ φ hφ)
  · have same : ∀ Γ : Line τ.Var, Line.size (Γ.map (rename name)) = Line.size Γ := by
      simp [Line.size, Function.comp_def, size_rename]
    simp only [size, List.map_map, Function.comp_def, same]

end DepthHierarchy.Upper
