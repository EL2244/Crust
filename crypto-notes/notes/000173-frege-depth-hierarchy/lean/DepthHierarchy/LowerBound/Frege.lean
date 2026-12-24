import DepthHierarchy.LowerBound.Sequent
import DepthHierarchy.Definitions.OtherSystems
import Shared.ProofSystems.Frege.DerivedRules
/-!
# A short refutation by any sound rules would catch the defender (Theorem 16.1)

Asked about all the subformulas of an instance of a rule, the defender gives answers that obey the truth tables. The rule is
sound, so if the conclusion is called false then so is a premise.
-/
namespace DepthHierarchy
open ProofSystems LK
variable {U : Type} {Φ : CNF U} {𝒟 : Formula U → Prop} {r : ℕ}

namespace Defender

/-- The members of a disjunction. Any other formula is its own only member. -/
def members : Formula U → List (Formula U)
  | .or Θ => Θ
  | φ => [φ]

/-- A formula in 0, ¬ and ∨, with each run of disjunctions merged into one gate. -/
def merge : Frege.Formula U → Formula U
  | .var v => .lit (v, true)
  | .not B => (merge B).neg
  | .or B C => .or (members (merge B) ++ members (merge C))
  | _ => .or []

theorem merge_literal (l : Literal U) : merge (.literal l) = .lit l := by
  rcases l with ⟨v, _ | _⟩ <;> simp [merge, Frege.Formula.literal]

theorem members_disjunct {B C : Frege.Formula U} (h : C ∈ B.disjuncts) : members (merge C) ⊆ members (merge B) := by
  induction B with
  | or B B' ih ih' =>
    rcases List.mem_append.1 h with h | h
    · exact List.subset_append_of_subset_left _ (ih h)
    · exact List.subset_append_of_subset_right _ (ih' h)
  | _ => cases List.mem_singleton.1 h; exact List.Subset.refl _

theorem depth_pos {B : Frege.Formula U} (h : B.isOr) : 0 < B.depth := by
  induction B with
  | or _ C _ ih | imp _ C _ ih =>
    refine lt_max_of_lt_right ?_
    split
    · exact ih ‹_›
    · exact Nat.succ_pos _
  | _ => cases h

theorem depth_merge {B : Frege.Formula U} (basis : B.Over fregeBasis) {d : ℕ} (h : B.depth ≤ d) : DepthFanIn d 1 (merge B) := by
  induction B generalizing d with
  | var v => exact .lit _
  | not B ih => exact (ih basis.2 h).neg
  | or B C ihB ihC =>
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := depth_pos (B := B.or C) rfl; omega⟩
    have side : ∀ X : Frege.Formula U, X.Over fregeBasis → (∀ {d}, X.depth ≤ d → DepthFanIn d 1 (merge X)) →
        (if X.isOr then X.depth else X.depth + 1) ≤ d + 1 → ∀ θ ∈ members (merge X), DepthFanIn d 1 θ := by
      intro X basis ih h θ hθ
      split at h
      · rename_i isOr
        cases X with
        | or => exact (ih h).disjunct hθ
        | imp => exact absurd basis.1 (by decide)
        | _ => cases isOr
      · have low := ih (Nat.le_of_succ_le_succ h)
        generalize merge X = φ at low hθ
        cases φ with
        | or => exact low.of_or hθ
        | _ => cases List.mem_singleton.1 hθ; exact low
    exact .or (List.forall_mem_append.2
      ⟨side B basis.2.1 (ihB basis.2.1) (Nat.max_le.1 h).1, side C basis.2.2 (ihC basis.2.2) (Nat.max_le.1 h).2⟩)
  | _ => exact .bottomOr (ls := []) (Nat.zero_le 1)

variable (A : Defender Φ 𝒟 r) {K : Set (Formula U)}

theorem mem_iff_member (hK : A.Shows K) {φ} (hφ : 𝒟 φ) (decided : φ ∈ K ∨ φ.neg ∈ K) : φ ∈ K ↔ ∃ θ ∈ members φ, θ ∈ K := by
  cases φ with
  | or Θ => exact ⟨A.or_true hK hφ, fun ⟨θ, hθ, yes⟩ => decided.resolve_right fun no => A.or_false hK hφ no θ hθ yes⟩
  | _ => simp [members]

open Classical in
/-- The answers about the subformulas of a scheme `B`, under the substitution `σ`, obey the truth tables. -/
theorem truth_table (hK : A.Shows K) (σ : ℕ → Frege.Formula U) (B : Frege.Formula ℕ) (basis : (B.subst σ).Over fregeBasis)
    (respected : ∀ X ∈ (B.subst σ).subformulas, 𝒟 (merge X))
    (decided : ∀ C ∈ B.subformulas, merge (C.subst σ) ∈ K ∨ (merge (C.subst σ)).neg ∈ K) :
    merge (B.subst σ) ∈ K ↔ B.eval (fun v => merge (σ v) ∈ K) = true := by
  induction B with
  | var v => simp [Frege.Formula.subst, Frege.Formula.eval]
  | const b =>
    obtain rfl : b = false := by simpa [Frege.Formula.subst, Frege.Formula.Over, fregeBasis] using basis
    exact iff_of_false (fun yes => by simpa using A.or_true (Θ := []) hK (respected _ (.head _)) yes) Bool.false_ne_true
  | not B ih =>
    have ih := ih basis.2 (fun X hX => respected X (.tail _ hX)) fun C hC => decided C (.tail _ hC)
    rw [Frege.Formula.eval, Bool.not_eq_true', ← Bool.not_eq_true, ← ih]
    exact ⟨fun no yes => A.one_value hK yes no, (decided B (.tail _ B.mem_subformulas_self)).resolve_left⟩
  | or B C ihB ihC =>
    have rB := fun X hX => respected X (.tail _ (List.mem_append_left _ hX))
    have rC := fun X hX => respected X (.tail _ (List.mem_append_right _ hX))
    have dB := fun X hX => decided X (.tail _ (List.mem_append_left _ hX))
    have dC := fun X hX => decided X (.tail _ (List.mem_append_right _ hX))
    rw [Frege.Formula.eval, Bool.or_eq_true, ← ihB basis.2.1 rB dB, ← ihC basis.2.2 rC dC,
      A.mem_iff_member hK (respected _ (Frege.Formula.mem_subformulas_self _)) (decided _ (.head _)),
      A.mem_iff_member hK (rB _ (Frege.Formula.mem_subformulas_self _)) (dB _ B.mem_subformulas_self),
      A.mem_iff_member hK (rC _ (Frege.Formula.mem_subformulas_self _)) (dC _ C.mem_subformulas_self)]
    change (∃ θ ∈ members (merge (B.subst σ)) ++ members (merge (C.subst σ)), θ ∈ K) ↔ _
    simp only [List.mem_append, or_and_right, exists_or]
  | and | imp => exact absurd basis.1 (by decide)

/-- The subformulas of the premises and the conclusion of a rule. -/
def schemes (rule : Frege.Rule) : List (Frege.Formula ℕ) := (rule.conclusion :: rule.premises).flatMap (·.subformulas)

/-- The rules lead from lines that are never called false to such lines. -/
theorem never_false_of_infers {F : Frege.System} (hr : 4 ≤ r) (room : ∀ rule ∈ F, (schemes rule).length < r)
    (hΦ : Φ.WidthAtMost 3) {premises} {B : Frege.Formula U} (step : F.Infers (fun B => ∃ C ∈ Φ, B.IsClause C) premises B)
    (basis : ∀ X ∈ B :: premises, X.Over fregeBasis) (respected : ∀ X ∈ B :: premises, ∀ Y ∈ X.subformulas, 𝒟 (merge Y))
    (accepted : ∀ X ∈ premises, ∀ K, A.Shows K → (merge X).neg ∉ K) : ∀ K, A.Shows K → (merge B).neg ∉ K := by
  intro K hK no
  cases step with
  | hypothesis h =>
    obtain ⟨C, hC, isClause⟩ := h
    obtain ⟨K, hK, kept, decided⟩ := A.move hK [_] (C.map .lit) (List.forall_mem_singleton.2 no)
      (by have := hΦ C hC; simp; omega)
    have no := kept _ (.head _)
    obtain ⟨l, hl, safe⟩ := A.safe hK hC
    have yes := (decided _ (List.mem_map_of_mem hl)).resolve_right safe
    have disjunct := (isClause.resolve_left (fun h => by simp [h.1] at hl) _).2 (List.mem_map_of_mem hl)
    have member : .lit l ∈ members (merge B) := members_disjunct disjunct (by rw [merge_literal]; exact .head _)
    exact A.one_value hK ((A.mem_iff_member hK (respected B (.head _) B B.mem_subformulas_self) (.inr no)).2 ⟨_, member, yes⟩) no
  | @rule rule σ mem =>
    obtain ⟨K, hK, kept, decided⟩ := A.move hK [_] ((schemes rule).map fun C => merge (C.subst σ))
      (List.forall_mem_singleton.2 no) (by have := room rule mem; simp; omega)
    have decided := fun X hX C hC => List.forall_mem_map.1 decided C (List.mem_flatMap.2 ⟨X, hX, hC⟩)
    have table := fun X (hX : X ∈ rule.conclusion :: rule.premises) =>
      have line := List.mem_map_of_mem (f := Frege.Formula.subst σ) hX
      A.truth_table hK σ X (basis _ line) (respected _ line) (decided X hX)
    refine A.one_value hK ((table _ (.head _)).2 (rule.sound _ fun X hX => (table X (.tail _ hX)).1 ?_)) (kept _ (.head _))
    exact (decided X (.tail _ hX) X X.mem_subformulas_self).resolve_right (accepted _ (List.mem_map_of_mem hX) K hK)

end Defender

theorem Defensible.frege_size {d S : ℕ} {F : Frege.System} (h : Defensible Φ d 1 S r) (hr : 4 ≤ r)
    (room : ∀ rule ∈ F, (Defender.schemes rule).length < r) (hΦ : Φ.WidthAtMost 3) {lines} (R : FregeRefutation F d Φ lines) :
    S ≤ Frege.proofSize lines := by
  by_contra! short
  obtain ⟨A⟩ := h ((lines.flatMap (·.subformulas)).map Defender.merge)
    (by simpa [List.length_flatMap, Frege.proofSize] using short.le)
    (List.forall_mem_map.2 (List.forall_mem_flatMap.2 fun B hB X hX =>
      have ⟨basis, _, depth⟩ := Frege.Formula.Within.subformula ⟨R.basis B hB, le_rfl, R.depth B hB⟩ hX
      Defender.depth_merge basis depth))
  have respected := fun B (hB : B ∈ lines) X (hX : X ∈ B.subformulas) =>
    List.mem_map_of_mem (f := Defender.merge) (List.mem_flatMap.2 ⟨B, hB, hX⟩ : X ∈ lines.flatMap (·.subformulas))
  refine A.not_accepts_nil (by omega) (.inl (respected _ R.refutation.2 _ (.head _)))
    (R.refutation.1.forall_mem_within (P := fun B => ∀ K, A.Shows K → (Defender.merge B).neg ∉ K) ?_ _ R.refutation.2)
  intro premises B step hB sub
  have sub := List.cons_subset.2 ⟨hB, sub⟩
  exact A.never_false_of_infers hr room hΦ step (fun X hX => R.basis X (sub hX)) fun X hX Y hY => .inl (respected X (sub hX) Y hY)

end DepthHierarchy
