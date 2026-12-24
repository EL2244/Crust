import DepthHierarchy.LowerBound.Defender
import Shared.ProofSystems.Derivation.Basic
/-!
# A short refutation in the sequent calculus would catch the defender (Proposition 15.4)

If the defender calls a line false, then a few questions make it call a premise false. It never calls an initial line false, but
it has to call the empty line false. The bound is on the number of lines, which is a little stronger than the paper's.
-/
namespace DepthHierarchy
open ProofSystems LK
variable {U : Type} {Φ : CNF U} {𝒟 : Formula U → Prop} {r : ℕ}

namespace Defender
variable (A : Defender Φ 𝒟 r) {Γ Δ : Line U} {K : Set (Formula U)}

/-- The defender never calls the line `Γ` false. -/
def Accepts (Γ : Line U) : Prop := ∀ K, A.Shows K → (Formula.or Γ).neg ∉ K

theorem not_accepts_nil (hr : 1 ≤ r) (h : 𝒟 (.or [])) : ¬A.Accepts [] := by
  intro accepts
  obtain ⟨K, hK⟩ := A.start
  obtain ⟨K, hK, -, decided⟩ := A.move hK [] [.or []] (by simp) hr
  simpa using A.or_true hK h ((decided _ (.head _)).resolve_right (accepts K hK))

/-- Hold the defender to its claim that `Γ` is false, and ask about up to three formulas. -/
theorem ask_about (hr : 4 ≤ r) (hΓ : 𝒟 (.or Γ)) (hK : A.Shows K) (no : (Formula.or Γ).neg ∈ K) (asked : List (Formula U))
    (few : asked.length ≤ 3 := by simp) :
    ∃ K, A.Shows K ∧ (Formula.or Γ).neg ∈ K ∧ (∀ φ ∈ Γ, φ ∉ K) ∧ ∀ φ ∈ asked, φ ∈ K ∨ φ.neg ∈ K := by
  obtain ⟨K, hK, kept, decided⟩ := A.move hK [_] asked (List.forall_mem_singleton.2 no) (by rw [List.length_singleton]; omega)
  exact ⟨K, hK, kept _ (.head _), A.or_false hK hΓ (kept _ (.head _)), decided⟩

variable {A}

/-- Asked about a line that it accepts, the defender calls one of its members true. -/
theorem Accepts.member (h : A.Accepts Δ) (hΔ : 𝒟 (.or Δ)) (hK : A.Shows K) (decided : .or Δ ∈ K ∨ (Formula.or Δ).neg ∈ K) :
    ∃ φ ∈ Δ, φ ∈ K :=
  A.or_true hK hΔ (decided.resolve_right (h K hK))

theorem Accepts.head {φ} (h : A.Accepts (φ :: Γ)) (hΔ : 𝒟 (.or (φ :: Γ))) (hK : A.Shows K)
    (decided : .or (φ :: Γ) ∈ K ∨ (Formula.or (φ :: Γ)).neg ∈ K) (rest : ∀ ψ ∈ Γ, ψ ∉ K) : φ ∈ K := by
  obtain ⟨ψ, hψ, yes⟩ := h.member hΔ hK decided
  exact (List.mem_cons.1 hψ).elim (· ▸ yes) fun hψ => (rest ψ hψ yes).elim

end Defender

/-- The disjunction that a rule with the conclusion `Γ` may take apart. -/
def LK.principal : Line U → Formula U
  | .or Θ :: _ => .or Θ
  | .and Θ :: _ => (Formula.and Θ).neg
  | _ => .or []

/-- The rules lead from accepted lines to accepted lines. -/
theorem Defender.accepts_of_infers (A : Defender Φ 𝒟 r) (hr : 4 ≤ r) (hΦ : Φ.WidthAtMost 3) {premises Γ}
    (step : Infers Φ premises Γ) (hΓ : 𝒟 (.or Γ)) (main : 𝒟 (principal Γ)) (lines : ∀ Δ ∈ premises, 𝒟 (.or Δ))
    (accepted : ∀ Δ ∈ premises, A.Accepts Δ) : A.Accepts Γ := by
  intro K hK no
  cases step with
  | @clause C hC =>
    obtain ⟨K, hK, -, none, decided⟩ := A.ask_about hr hΓ hK no (C.map .lit) (by simpa using hΦ C hC)
    obtain ⟨l, hl, safe⟩ := A.safe hK hC
    exact (decided _ (List.mem_map_of_mem hl)).elim (none _ (List.mem_map_of_mem hl)) safe
  | excludedMiddle y =>
    obtain ⟨K, hK, -, none, decided⟩ := A.ask_about hr hΓ hK no [.lit (y, true)]
    exact (decided _ (.head _)).elim (none _ (by simp)) (none _ (by simp))
  | @weaken Δ _ sub =>
    obtain ⟨K, hK, -, none, decided⟩ := A.ask_about hr hΓ hK no [.or Δ]
    obtain ⟨φ, hφ, yes⟩ := (accepted Δ (by simp)).member (lines _ (by simp)) hK (decided _ (by simp))
    exact none φ (sub hφ) yes
  | cut φ =>
    obtain ⟨K, hK, -, none, decided⟩ := A.ask_about hr hΓ hK no [.or (φ :: Γ), .or (φ.neg :: Γ)]
    exact A.one_value hK ((accepted (φ :: Γ) (by simp)).head (lines _ (by simp)) hK (decided _ (by simp)) none)
      ((accepted (φ.neg :: Γ) (by simp)).head (lines _ (by simp)) hK (decided _ (by simp)) none)
  | @or θ Θ Γ hθ =>
    obtain ⟨K, hK, -, none, decided⟩ := A.ask_about hr hΓ hK no [.or Θ, .or (θ :: Γ)]
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 none
    exact A.or_false hK main ((decided (.or Θ) (by simp)).resolve_left first) θ hθ
      ((accepted (θ :: Γ) (by simp)).head (lines _ (by simp)) hK (decided _ (by simp)) rest)
  | and Θ Γ =>
    -- There are many premises. The conjunction is false, and the defender has to say which of its members is to blame.
    obtain ⟨K, hK, no, none, decided⟩ := A.ask_about hr hΓ hK no [.and Θ]
    have wrong := (decided (.and Θ) (by simp)).resolve_left (none _ (by simp))
    rw [principal] at main
    rw [Formula.neg_and] at wrong main
    obtain ⟨_, member, blamed⟩ := A.or_true hK main wrong
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 member
    have premise : θ :: Γ ∈ Θ.map (· :: Γ) := List.mem_map.2 ⟨θ, hθ, rfl⟩
    obtain ⟨K, hK, kept, decided⟩ := A.move hK [_, θ.neg] [.or (θ :: Γ)]
      (List.forall_mem_cons.2 ⟨no, List.forall_mem_singleton.2 blamed⟩) (by simp; omega)
    have rest := (List.forall_mem_cons.1 (A.or_false hK hΓ (kept _ (.head _)))).2
    exact A.one_value hK ((accepted _ premise).head (lines _ premise) hK (decided _ (by simp)) rest) (kept _ (by simp))

/-- **Proposition 15.4.** -/
theorem Defensible.lk_lines {d k S : ℕ} (h : Defensible Φ (d + 1) k (S * 2) r) (hr : 4 ≤ r) (hΦ : Φ.WidthAtMost 3) {lines}
    (R : Refutation (DepthFanIn d k) Φ lines) : S ≤ lines.length := by
  by_contra! short
  obtain ⟨A⟩ := h (lines.map .or ++ lines.map principal) (by simp; omega) (by
    refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun Γ hΓ => .or (R.allowed Γ hΓ), List.forall_mem_map.2 fun Γ hΓ => ?_⟩
    unfold principal
    split
    · exact (R.allowed _ hΓ _ (.head _)).mono d.le_succ le_rfl
    · exact (R.allowed _ hΓ _ (.head _)).neg.mono d.le_succ le_rfl
    · exact .or (by simp))
  have line : ∀ Γ ∈ lines, Formula.or Γ ∈ lines.map .or ++ lines.map principal ∨ DepthFanIn 0 k (.or Γ) :=
    fun Γ hΓ => .inl (List.mem_append_left _ (List.mem_map_of_mem hΓ))
  refine A.not_accepts_nil (by omega) (line _ R.empty) (R.derivation.forall_mem_within ?_ _ R.empty)
  exact fun premises Γ step hΓ sub => A.accepts_of_infers hr hΦ step (line Γ hΓ)
    (.inl (List.mem_append_right _ (List.mem_map_of_mem hΓ))) fun Δ hΔ => line Δ (sub hΔ)

end DepthHierarchy
