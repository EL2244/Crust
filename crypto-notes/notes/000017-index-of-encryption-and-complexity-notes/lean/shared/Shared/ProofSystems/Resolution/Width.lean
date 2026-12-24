import Shared.ProofSystems.Resolution
import Shared.ProofSystems.Consistency
import Shared.ProofSystems.Derivation.Basic
/-!
# Width is local consistency

The theorem of Atserias and Dalmau, `consistent_iff`: a CNF of width at most `w` has no resolution refutation of width `w`
exactly when it is `(w + 1)`-consistent. For wider CNFs the two directions are `not_narrow_of_consistent` and
`consistent_of_not_narrow`.
-/
namespace ProofSystems
variable {V : Type}

/-- Negate every literal. This takes a partial assignment to the widest clause that it falsifies, and back. -/
def negateAll (ls : List (Literal V)) : List (Literal V) := ls.map fun l => (l.1, !l.2)

@[simp] theorem length_negateAll (ls : List (Literal V)) : (negateAll ls).length = ls.length := List.length_map _

@[simp] theorem mem_negateAll {ls : List (Literal V)} {l : Literal V} : l ∈ negateAll ls ↔ (l.1, !l.2) ∈ ls := by
  rw [negateAll, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · exact fun h => ⟨_, h, by simp⟩

theorem PartialAssignment.falsifies_iff {π : PartialAssignment V} {C : Clause V} : π.Falsifies C ↔ C ⊆ negateAll π :=
  ⟨fun h l hl => mem_negateAll.2 (h l hl), fun h _ hl => mem_negateAll.1 (h hl)⟩

theorem CNF.Strategy.mono {Φ : CNF V} {s t : Nat} {H} (h : Φ.Strategy t H) (hs : s ≤ t) : Φ.Strategy s H :=
  { h with extend := fun π hπ hlen => h.extend π hπ (by omega) }

theorem CNF.Consistent.mono {Φ : CNF V} {s t : Nat} (h : Φ.Consistent t) (hs : s ≤ t) : Φ.Consistent s :=
  h.imp fun _ h => h.mono hs

/-- A satisfiable CNF is consistent: answer from a solution. -/
theorem CNF.Satisfiable.consistent {Φ : CNF V} (h : Φ.Satisfiable) (t : Nat) : Φ.Consistent t := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun π => ∀ l ∈ π, x l.1 = l.2, by simp, ?_, fun π π' h hs l hl => h l (hs hl), ?_, ?_⟩
  · rintro π h v ⟨h₁, h₀⟩
    exact Bool.noConfusion ((h (v, true) h₁).symm.trans (h (v, false) h₀))
  · exact fun π h _ v => ⟨x v, List.forall_mem_cons.2 ⟨rfl, h⟩⟩
  · intro π h C hC hf
    obtain ⟨l, hl, e⟩ := hx C hC
    simpa [e] using h _ (hf l hl)

namespace Resolution
variable {Φ : CNF V} {w : Nat}

/-- `C` has a derivation from `Φ` in which no line has more than `w` literals. -/
def DerivableInWidth (Φ : CNF V) (w : Nat) (C : Clause V) : Prop :=
  ∃ lines : CNF V, Derivation (Infers Φ) lines ∧ C ∈ lines ∧ lines.WidthAtMost w

theorem derivableInWidth_nil : DerivableInWidth Φ w [] ↔ ∃ lines, Refutation Φ lines ∧ lines.WidthAtMost w := by
  simp only [DerivableInWidth, Refutation, and_assoc]

theorem DerivableInWidth.step {premises : List (Clause V)} {C : Clause V} (h : Infers Φ premises C) (hC : C.length ≤ w)
    (hp : ∀ A ∈ premises, DerivableInWidth Φ w A) : DerivableInWidth Φ w C := by
  have ⟨lines, hd, hs, hw⟩ : ∃ lines : CNF V, Derivation (Infers Φ) lines ∧ premises ⊆ lines ∧ lines.WidthAtMost w := by
    clear h
    induction premises with
    | nil => exact ⟨[], .nil, by simp, by simp [CNF.WidthAtMost]⟩
    | cons A rest ih =>
      obtain ⟨l₁, d₁, m₁, w₁⟩ := hp A (by simp)
      obtain ⟨l₂, d₂, m₂, w₂⟩ := ih fun B hB => hp B (by simp [hB])
      exact ⟨l₁ ++ l₂, d₁.append d₂, List.cons_subset.2 ⟨List.mem_append_left _ m₁, List.subset_append_of_subset_right _ m₂⟩,
        List.forall_mem_append.2 ⟨w₁, w₂⟩⟩
  exact ⟨C :: lines, hd.cons h hs, by simp, List.forall_mem_cons.2 ⟨hC, hw⟩⟩

/-! ## From a strategy to a lower bound -/

/-- No position of a strategy falsifies a line of a narrow derivation. If it did, the examiner could remember just that
line, ask for the resolved variable, and move on to a false premise. -/
theorem not_falsifies_line {H} (hH : Φ.Strategy (w + 1) H) {lines : CNF V} (hd : Derivation (Infers Φ) lines)
    (hw : lines.WidthAtMost w) : ∀ C ∈ lines, ∀ π, H π → ¬π.Falsifies C := by
  induction hd with
  | nil => simp
  | @cons earlier premises C _ hstep hsub ih =>
    have ⟨hC, hw⟩ := List.forall_mem_cons.1 hw
    refine List.forall_mem_cons.2 ⟨fun π hπ hf => ?_, ih hw⟩
    cases hstep with
    | clause hA hs => exact hH.safe π hπ _ hA fun l hl => hf l (hs hl)
    | @weaken A _ hs => exact ih hw A (hsub (by simp)) π hπ fun l hl => hf l (hs hl)
    | @resolve A B _ v hA hB =>
      have remembered : H (negateAll C) := hH.forget π _ hπ fun l hl => by simpa using hf _ (mem_negateAll.1 hl)
      obtain ⟨b, hb⟩ := hH.extend _ remembered (by simp; omega) v
      have falsified {D : Clause V} (hD : D ⊆ (v, !b) :: C) : PartialAssignment.Falsifies ((v, b) :: negateAll C) D := by
        intro l hl
        rcases List.mem_cons.1 (hD hl) with rfl | h
        · simp
        · simp [h]
      cases b
      · exact ih hw A (hsub (by simp)) _ hb (falsified hA)
      · exact ih hw B (hsub (by simp)) _ hb (falsified hB)

/-- A `(w + 1)`-consistent CNF has no refutation of width `w`. -/
theorem not_narrow_of_consistent (h : Φ.Consistent (w + 1)) : ¬∃ lines, Refutation Φ lines ∧ lines.WidthAtMost w := by
  rintro ⟨lines, ⟨hd, hempty⟩, hw⟩
  obtain ⟨H, hH⟩ := h
  exact not_falsifies_line hH hd hw [] hempty [] hH.empty (by simp [PartialAssignment.Falsifies])

/-! ## From a lower bound to a strategy -/

/-- `π` gives no variable two values, and falsifies no clause that can be derived in width `w`. -/
def Unrefuted (Φ : CNF V) (w : Nat) (π : PartialAssignment V) : Prop :=
  (∀ v, ¬((v, true) ∈ π ∧ (v, false) ∈ π)) ∧ ∀ C, DerivableInWidth Φ w C → ¬π.Falsifies C

theorem Unrefuted.subset {π π' : PartialAssignment V} (h : Unrefuted Φ w π) (hs : π' ⊆ π) : Unrefuted Φ w π' :=
  ⟨fun v hv => h.1 v ⟨hs hv.1, hs hv.2⟩, fun C hC hf => h.2 C hC fun l hl => hs (hf l hl)⟩

/-- If both values of a new variable falsified derivable clauses, then `π` would falsify their resolvent. -/
theorem Unrefuted.extend {π : PartialAssignment V} (h : Unrefuted Φ w π) (hlen : π.length ≤ w) (v : V) :
    ∃ b, Unrefuted Φ w ((v, b) :: π) := by
  refine Classical.byContradiction fun stuck => ?_
  have fresh (b) : (v, b) ∉ π := fun hb => stuck ⟨b, h.subset (by simp [hb])⟩
  have refuted (b) : ∃ C, DerivableInWidth Φ w C ∧ C ⊆ (v, !b) :: negateAll π := by
    refine Classical.byContradiction fun none => stuck ⟨b, fun u => ?_, fun C hC hf => ?_⟩
    · have := h.1 u
      have := fresh true
      have := fresh false
      grind
    · exact none ⟨C, hC, PartialAssignment.falsifies_iff.1 hf⟩
  obtain ⟨A, dA, hA⟩ := refuted false
  obtain ⟨B, dB, hB⟩ := refuted true
  exact h.2 (negateAll π) (.step (.resolve v hA hB) (by simpa) (by simp [dA, dB]))
    (PartialAssignment.falsifies_iff.2 (List.Subset.refl _))

/-- The strategy is to stay within the unrefuted assignments of at most `t` variables. -/
theorem consistent_of_unrefuted {t : Nat} (ht : t ≤ w + 1) (h : ¬DerivableInWidth Φ w [])
    (safe : ∀ π : PartialAssignment V, π.length ≤ t → Unrefuted Φ w π → ∀ C ∈ Φ, ¬π.Falsifies C) : Φ.Consistent t := by
  refine ⟨fun π => ∃ ρ, π ⊆ ρ ∧ ρ.length ≤ t ∧ Unrefuted Φ w ρ, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨[], by simp, by simp, by simp, fun C hC hf => h ?_⟩
    rwa [List.subset_nil.1 (PartialAssignment.falsifies_iff.1 hf)] at hC
  · exact fun π ⟨ρ, hs, _, hρ⟩ => (hρ.subset hs).1
  · exact fun π π' ⟨ρ, hs, hρ⟩ hs' => ⟨ρ, List.Subset.trans hs' hs, hρ⟩
  · rintro π ⟨ρ, hs, _, hρ⟩ hlen v
    obtain ⟨b, hb⟩ := (hρ.subset hs).extend (by omega) v
    exact ⟨b, _, List.Subset.refl _, hlen, hb⟩
  · exact fun π ⟨ρ, hs, hlen, hρ⟩ C hC hf => safe ρ hlen hρ C hC fun l hl => hs (hf l hl)

/-- A CNF of any width that has no refutation of width `w` is `w`-consistent. -/
theorem consistent_of_not_narrow (h : ¬∃ lines, Refutation Φ lines ∧ lines.WidthAtMost w) : Φ.Consistent w :=
  consistent_of_unrefuted (Nat.le_succ w) (mt derivableInWidth_nil.1 h) fun π hlen hπ _ hC hf =>
    hπ.2 (negateAll π) (.step (.clause hC (PartialAssignment.falsifies_iff.1 hf)) (by simpa) (by simp))
      (PartialAssignment.falsifies_iff.2 (List.Subset.refl _))

/-- **Atserias and Dalmau.** -/
theorem consistent_iff (hΦ : Φ.WidthAtMost w) :
    Φ.Consistent (w + 1) ↔ ¬∃ lines, Refutation Φ lines ∧ lines.WidthAtMost w :=
  ⟨not_narrow_of_consistent, fun h =>
    consistent_of_unrefuted (Nat.le_refl _) (mt derivableInWidth_nil.1 h) fun _ _ hπ C hC =>
      hπ.2 C (.step (.clause hC (List.Subset.refl _)) (hΦ C hC) (by simp))⟩

end Resolution
end ProofSystems
