import DepthHierarchy.LowerBound.Sequent
import DepthHierarchy.Definitions.OtherSystems
/-!
# A short Res(k) refutation would catch the defender

The paper translates Res(k) into `LK_{0,k}`. Questioning the defender directly is as short, and loses nothing in the bound.
-/
namespace DepthHierarchy
open ProofSystems Complexity LK
variable {U : Type} {Φ : CNF U} {𝒟 : Formula U → Prop} {k r : ℕ}

namespace Defender

/-- A term, as a formula. -/
def term (t : List (Literal U)) : Formula U := .and (t.map .lit)

theorem neg_term (t : List (Literal U)) : (term t).neg = .or ((t.map negate).map .lit) := by
  rw [term, Formula.neg_and, map_neg_map_lit]

variable (A : Defender Φ 𝒟 r) (bottom : ∀ φ, DepthFanIn 0 k φ → 𝒟 φ) {K : Set (Formula U)} {t : List (Literal U)}
include bottom

theorem term_true (hK : A.Shows K) (short : t.length ≤ k) (yes : term t ∈ K) : ∀ l ∈ t, .lit (negate l) ∉ K := fun _ hl =>
  A.or_false hK (bottom _ (.bottomOr (ls := t.map negate) (by simpa using short))) (by rwa [← neg_term, Formula.neg_neg]) _
    (List.mem_map_of_mem (List.mem_map_of_mem hl))

theorem term_false (hK : A.Shows K) (short : t.length ≤ k) (no : (term t).neg ∈ K) : ∃ l ∈ t, .lit (negate l) ∈ K := by
  obtain ⟨_, hθ, yes⟩ := A.or_true hK (bottom _ (.bottomOr (ls := t.map negate) (by simpa using short))) (neg_term t ▸ no)
  rw [List.map_map] at hθ
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hθ
  exact ⟨l, hl, yes⟩

theorem accepts_of_res_infers (hr : 4 ≤ r) (hΦ : Φ.WidthAtMost 3) {premises} {F : DNF U} (step : Res.Infers Φ premises F)
    (narrow : ∀ G ∈ F :: premises, DNF.WidthAtMost G k) (lines : ∀ G ∈ F :: premises, 𝒟 (.or (G.map term)))
    (accepted : ∀ G ∈ premises, A.Accepts (G.map term)) : A.Accepts (F.map term) := by
  intro K hK no
  have hF := lines F (.head _)
  have false_term : ∀ K, A.Shows K → (∀ φ ∈ F.map term, φ ∉ K) → ∀ t ∈ F, term t ∈ K ∨ (term t).neg ∈ K →
      ∃ l ∈ t, .lit (negate l) ∈ K := fun K hK none t ht decided =>
    A.term_false bottom hK (narrow F (.head _) t ht) (decided.resolve_left (none _ (List.mem_map_of_mem ht)))
  cases step with
  | @clause C hC =>
    obtain ⟨K, hK, -, none, decided⟩ := A.ask_about hr hF hK no (C.map fun l => term [l]) (by simpa using hΦ C hC)
    obtain ⟨l, hl, safe⟩ := A.safe hK hC
    exact safe (by simpa using false_term K hK none [l] (List.mem_map.2 ⟨l, hl, rfl⟩) (decided _ (List.mem_map.2 ⟨l, hl, rfl⟩)))
  | excludedMiddle y =>
    obtain ⟨K, hK, -, none, decided⟩ := A.ask_about hr hF hK no [term [(y, true)], term [(y, false)]]
    exact A.one_value (φ := .lit (y, true)) hK (by simpa using false_term K hK none [(y, false)] (by simp) (decided _ (by simp)))
      (by simpa using false_term K hK none [(y, true)] (by simp) (decided _ (by simp)))
  | @weaken G _ sub =>
    obtain ⟨K, hK, -, none, decided⟩ := A.ask_about hr hF hK no [.or (G.map term)]
    obtain ⟨φ, hφ, yes⟩ := (accepted G (by simp)).member (lines _ (by simp)) hK (decided _ (by simp))
    exact none φ (List.map_subset _ sub hφ) yes
  | @and s t u F sub =>
    obtain ⟨K, hK, -, none, decided⟩ := A.ask_about hr hF hK no [term u, .or ((s :: F).map term), .or ((t :: F).map term)]
    obtain ⟨l, hl, wrong⟩ := false_term K hK none u (.head _) (decided _ (.head _))
    have rest := (List.forall_mem_cons.1 none).2
    rcases List.mem_append.1 (sub hl) with hl | hl
    · exact A.term_true bottom hK (narrow (s :: F) (by simp) s (.head _))
        (Accepts.head (accepted (s :: F) (by simp)) (lines (s :: F) (by simp)) hK (decided _ (by simp)) rest) l hl wrong
    · exact A.term_true bottom hK (narrow (t :: F) (by simp) t (.head _))
        (Accepts.head (accepted (t :: F) (by simp)) (lines (t :: F) (by simp)) hK (decided _ (by simp)) rest) l hl wrong
  | cut t =>
    let G : DNF U := (t.map fun l => [negate l]) ++ F
    obtain ⟨K, hK, -, none, decided⟩ := A.ask_about hr hF hK no [.or ((t :: F).map term), .or (G.map term)]
    have whole := Accepts.head (accepted (t :: F) (by simp)) (lines (t :: F) (by simp)) hK (decided _ (by simp)) none
    obtain ⟨_, hφ, part⟩ := (accepted G (by simp [G])).member (lines G (by simp [G])) hK (decided _ (by simp))
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hφ
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ((List.mem_append.1 hu).resolve_right fun h => none _ (List.mem_map_of_mem h) part)
    -- The defender calls both `t` and the negation of its literal `l` true. Ask about `l`.
    obtain ⟨K, hK, kept, decided⟩ := A.move hK [term t, term [negate l]] [.lit l]
      (List.forall_mem_cons.2 ⟨whole, List.forall_mem_singleton.2 part⟩) (by simp; omega)
    rcases decided _ (.head _) with yes | no
    · exact A.term_true bottom hK (narrow G (by simp [G]) _ hu) (kept _ (by simp)) _ (.head _) (by rwa [negate_negate])
    · exact A.term_true bottom hK (narrow (t :: F) (by simp) t (.head _)) (kept _ (by simp)) l hl (by simpa using no)

end Defender

theorem Defensible.res_lines {S : ℕ} (h : Defensible Φ 1 k S r) (hr : 4 ≤ r) (hΦ : Φ.WidthAtMost 3) {lines}
    (R : Res.Refutation k Φ lines) : S ≤ lines.length := by
  by_contra! short
  obtain ⟨A⟩ := h (lines.map fun F => .or (F.map Defender.term)) (by simpa using short.le)
    (List.forall_mem_map.2 fun F hF => .or (List.forall_mem_map.2 fun t ht => .bottomAnd (R.width F hF t ht)))
  refine A.not_accepts_nil (by omega) (.inl (List.mem_map.2 ⟨[], R.empty, rfl⟩))
    (R.derivation.forall_mem_within (P := fun F => A.Accepts (F.map Defender.term)) ?_ _ R.empty)
  intro premises F step hF sub
  have sub := List.cons_subset.2 ⟨hF, sub⟩
  exact A.accepts_of_res_infers (fun _ => .inr) hr hΦ step (fun G hG => R.width G (sub hG))
    fun G hG => .inl (List.mem_map.2 ⟨G, sub hG, rfl⟩)

end DepthHierarchy
