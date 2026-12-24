import DepthHierarchy.Main
/-!
# Other presentations of the sequent calculus

Some authors count the alternations of binary connectives, build a gate by merging smaller ones, or take `φ, ¬φ` as an axiom for
every formula. The lower bound holds for all of these at the same depth.
-/
namespace DepthHierarchy
open ProofSystems LK
variable {U : Type} {Φ : CNF U} {𝒟 : Formula U → Prop} {r : ℕ}

namespace LK

def Formula.disjuncts : Formula U → List (Formula U)
  | .or Θ => Θ
  | φ => [φ]

def Formula.conjuncts : Formula U → List (Formula U)
  | .and Θ => Θ
  | φ => [φ]

/-- Every run of gates of one kind becomes a single gate, so that the depth counts alternations. -/
def Formula.collapse : Formula U → Formula U
  | .lit l => .lit l
  | .or Θ => .or ((Θ.map collapse).flatMap disjuncts)
  | .and Θ => .and ((Θ.map collapse).flatMap conjuncts)

/-- The rules of LK, the axioms `φ, ¬φ`, and the rules that enlarge a disjunction and merge conjunctions. -/
inductive Merging (τ : CNF U) : List (Line U) → Line U → Prop
  | infers {premises Γ} : Infers τ premises Γ → Merging τ premises Γ
  | identity (φ) : Merging τ [] [φ, φ.neg]
  | or {θ Θ} (Γ) : θ.disjuncts ⊆ Θ → Merging τ [θ :: Γ] (.or Θ :: Γ)
  | and (Θ : List (Formula U)) (Γ) : Merging τ (Θ.map (· :: Γ)) (.and (Θ.flatMap Formula.conjuncts) :: Γ)

namespace Formula

@[simp] theorem collapse_lit (l : Literal U) : (lit l).collapse = lit l := by rw [collapse]
theorem collapse_or (Θ : List (Formula U)) : (or Θ).collapse = or ((Θ.map collapse).flatMap disjuncts) := by rw [collapse]
theorem collapse_and (Θ : List (Formula U)) : (and Θ).collapse = and ((Θ.map collapse).flatMap conjuncts) := by rw [collapse]

theorem conjuncts_neg (φ : Formula U) : φ.neg.conjuncts = φ.disjuncts.map neg := by cases φ <;> simp [conjuncts, disjuncts]
theorem disjuncts_neg (φ : Formula U) : φ.neg.disjuncts = φ.conjuncts.map neg := by cases φ <;> simp [conjuncts, disjuncts]

theorem collapse_neg (φ : Formula U) : φ.neg.collapse = φ.collapse.neg := by
  induction φ with
  | lit l => simp
  | or Θ ih | and Θ ih =>
    simp only [neg_or, neg_and, collapse_or, collapse_and, List.map_flatMap, List.flatMap_map]
    exact congrArg _ (List.flatMap_congr fun θ hθ => by simp only [ih θ hθ, conjuncts_neg, disjuncts_neg])

theorem disjuncts_collapse (φ : Formula U) : φ.collapse.disjuncts = (φ.disjuncts.map collapse).flatMap disjuncts := by
  cases φ <;> simp [disjuncts, collapse_or]

theorem conjuncts_collapse (φ : Formula U) : φ.collapse.conjuncts = (φ.conjuncts.map collapse).flatMap conjuncts := by
  cases φ <;> simp [conjuncts, collapse_and]

end Formula

/-- Collapsing does not raise the depth. -/
theorem DepthFanIn.collapse {d k} {φ : Formula U} (h : DepthFanIn d k φ) : DepthFanIn d k φ.collapse := by
  have flat (f : Formula U → List (Formula U)) (hf : ∀ l, f (.lit l) = [.lit l]) (ls : List (Literal U)) :
      ((ls.map .lit).map Formula.collapse).flatMap f = ls.map .lit := by
    simp [List.flatMap_map, hf, List.flatMap_singleton', ← List.map_eq_flatMap]
  induction h with
  | lit l => rw [Formula.collapse_lit]; exact .lit l
  | bottomOr h => rw [Formula.collapse_or, flat _ fun _ => rfl]; exact .bottomOr h
  | bottomAnd h => rw [Formula.collapse_and, flat _ fun _ => rfl]; exact .bottomAnd h
  | or _ ih | and _ ih =>
    first | rw [Formula.collapse_or]; refine .or fun ψ hψ => ?_ | rw [Formula.collapse_and]; refine .and fun ψ hψ => ?_
    obtain ⟨_, mem, hψ⟩ := List.mem_flatMap.1 hψ
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 mem
    have := ih θ hθ
    generalize θ.collapse = χ at this hψ
    cases χ <;> first | exact List.mem_singleton.1 hψ ▸ this | exact this.of_or hψ | exact this.of_and hψ

theorem Merging.collapse {premises Γ} (step : Merging Φ premises Γ) :
    Merging Φ (premises.map (·.map Formula.collapse)) (Γ.map Formula.collapse) := by
  have conjunction (Θ Γ : List (Formula U)) : Merging Φ ((Θ.map (· :: Γ)).map (·.map Formula.collapse))
      (.and ((Θ.map Formula.collapse).flatMap Formula.conjuncts) :: Γ.map Formula.collapse) := by
    simpa [Function.comp_def] using Merging.and (τ := Φ) (Θ.map Formula.collapse) (Γ.map Formula.collapse)
  cases step with
  | identity φ => simpa [← Formula.collapse_neg] using Merging.identity φ.collapse
  | @or θ Θ Γ sub =>
    rw [List.map_cons, List.map_cons, List.map_cons, Formula.collapse_or]
    exact .or _ (θ.disjuncts_collapse ▸ fun ψ hψ => by grind)
  | and Θ Γ =>
    have same : ((Θ.flatMap Formula.conjuncts).map Formula.collapse).flatMap Formula.conjuncts =
        (Θ.map Formula.collapse).flatMap Formula.conjuncts := by
      rw [List.map_flatMap, List.flatMap_assoc, List.flatMap_map]
      exact List.flatMap_congr fun θ _ => θ.conjuncts_collapse.symm
    rw [List.map_cons, Formula.collapse_and, same]
    exact conjunction Θ Γ
  | infers step =>
    cases step with
    | @clause C hC => simpa [Function.comp_def] using Merging.infers (.clause hC)
    | excludedMiddle y => simpa using Merging.infers (.excludedMiddle y)
    | weaken sub => exact .infers (.weaken (List.map_subset _ sub))
    | cut φ => simpa [Formula.collapse_neg] using Merging.infers (.cut φ.collapse _)
    | @or θ Θ Γ hθ =>
      rw [List.map_cons, List.map_cons, List.map_cons, Formula.collapse_or]
      exact .or _ fun ψ hψ => List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hθ, hψ⟩
    | and Θ Γ => simpa only [List.map_cons, Formula.collapse_and] using conjunction Θ Γ

end LK

theorem Defender.accepts_of_merging (A : Defender Φ 𝒟 r) (hr : 4 ≤ r) (hΦ : Φ.WidthAtMost 3) {premises Γ}
    (step : Merging Φ premises Γ) (lines : ∀ Δ ∈ Γ :: premises, 𝒟 (.or Δ)) (main : ∀ Δ ∈ Γ :: premises, 𝒟 (principal Δ))
    (accepted : ∀ Δ ∈ premises, A.Accepts Δ) : A.Accepts Γ := by
  have hΓ := lines _ (.head _)
  intro K hK no
  cases step with
  | infers step => exact A.accepts_of_infers hr hΦ step hΓ (main _ (.head _)) (fun Δ h => lines Δ (.tail _ h)) accepted K hK no
  | identity φ =>
    obtain ⟨K, hK, -, none, decided⟩ := A.ask_about hr hΓ hK no [φ]
    exact (decided _ (.head _)).elim (none _ (by simp)) (none _ (by simp))
  | @or θ Θ Γ sub =>
    obtain ⟨K, hK, -, none, decided⟩ := A.ask_about hr hΓ hK no [.or Θ, .or (θ :: Γ)]
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 none
    have wrong := A.or_false hK (main _ (.head _)) ((decided (.or Θ) (by simp)).resolve_left first)
    have yes := (accepted (θ :: Γ) (by simp)).head (lines _ (by simp)) hK (decided _ (by simp)) rest
    cases θ with
    | or Ψ =>
      obtain ⟨ψ, hψ, yes⟩ := A.or_true hK (main (.or Ψ :: Γ) (by simp)) yes
      exact wrong ψ (sub hψ) yes
    | _ => exact wrong _ (sub (.head _)) yes
  | and Θ Γ =>
    obtain ⟨K, hK, no, none, decided⟩ := A.ask_about hr hΓ hK no [.and (Θ.flatMap Formula.conjuncts)]
    have wrong := (decided _ (.head _)).resolve_left (none _ (.head _))
    have whole := main _ (.head _)
    rw [principal] at whole
    rw [Formula.neg_and] at wrong whole
    obtain ⟨_, member, blamed⟩ := A.or_true hK whole wrong
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 member
    obtain ⟨θ, hθ, hψ⟩ := List.mem_flatMap.1 hψ
    have premise : θ :: Γ ∈ Θ.map (· :: Γ) := List.mem_map.2 ⟨θ, hθ, rfl⟩
    obtain ⟨K, hK, kept, decided⟩ := A.move hK [_, ψ.neg] [.or (θ :: Γ)]
      (List.forall_mem_cons.2 ⟨no, List.forall_mem_singleton.2 blamed⟩) (by simp; omega)
    have rest := (List.forall_mem_cons.1 (A.or_false hK hΓ (kept _ (.head _)))).2
    have yes := (accepted _ premise).head (lines _ (.tail _ premise)) hK (decided _ (by simp)) rest
    cases θ with
    | and Ψ =>
      have part := main _ (.tail _ premise)
      rw [principal, Formula.neg_and] at part
      exact A.or_false hK part (by simpa using yes) _ (List.mem_map_of_mem hψ) (kept _ (by simp))
    | _ => exact A.one_value hK (List.mem_singleton.1 hψ ▸ yes) (kept _ (by simp))

/-- **The lower bound of Theorem 1.2 with the further rules, and with depth counted in alternations.** -/
theorem Separates.merging {τ c d k n} (h : Separates τ c d k n) (hn : 2 ≤ n) {lines} (derivation : Derivation (Merging τ) lines)
    (empty : [] ∈ lines) (allowed : ∀ Γ ∈ lines, ∀ φ ∈ Γ, DepthFanIn d k φ.collapse) : 2 ^ n ≤ lines.length := by
  rw [← List.length_map (f := fun Γ => Γ.map Formula.collapse)]
  replace derivation := derivation.map _ fun _ _ step => ⟨_, step.collapse, List.Subset.refl _⟩
  replace empty : [] ∈ lines.map fun Γ => Γ.map Formula.collapse := List.mem_map.2 ⟨[], empty, rfl⟩
  replace allowed : ∀ Γ ∈ lines.map fun Γ => Γ.map Formula.collapse, ∀ φ ∈ Γ, DepthFanIn d k φ :=
    List.forall_mem_map.2 fun Γ hΓ => List.forall_mem_map.2 (allowed Γ hΓ)
  generalize lines.map _ = lines at *
  by_contra! short
  obtain ⟨A⟩ := h.hard (lines.map .or ++ lines.map principal) (by simp; omega) (by
    refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun Γ hΓ => .or (allowed Γ hΓ), List.forall_mem_map.2 fun Γ hΓ => ?_⟩
    unfold principal
    split
    · exact (allowed _ hΓ _ (.head _)).mono d.le_succ le_rfl
    · exact (allowed _ hΓ _ (.head _)).neg.mono d.le_succ le_rfl
    · exact .or (by simp))
  refine A.not_accepts_nil (by omega) (.inl (List.mem_append_left _ (List.mem_map_of_mem empty)))
    (derivation.forall_mem_within (fun premises Γ step hΓ sub => ?_) _ empty)
  have sub := List.cons_subset.2 ⟨hΓ, sub⟩
  exact A.accepts_of_merging (by omega) h.three step (fun Δ hΔ => .inl (List.mem_append_left _ (List.mem_map_of_mem (sub hΔ))))
    fun Δ hΔ => .inl (List.mem_append_right _ (List.mem_map_of_mem (sub hΔ)))

end DepthHierarchy
