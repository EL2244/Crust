import TwoWayAutomata.Automata

/-!
# A deterministic automaton is a system of equations (Sections 3.2 and 3.3)

Label every configuration with a bit, so that each has the same label as its successor and the accepting ones have the
label `0`. The initial configuration can have the label `1` if and only if the word is not accepted.
-/

namespace TwoWayAutomata.TwoDFA

variable {α K : Type} (M : TwoDFA α K)

/-- **Equations (3.1),** for one cell that holds `σ`. Here `μ .stay p` is the label of the state `p` on this cell, and
`μ .left` and `μ .right` are the labels on its neighbors. -/
def cellEquations (σ : TapeSymbol α) : Submodule 𝔽₂ (Move → K → 𝔽₂) where
  carrier := {μ | (∀ p r d, M.δ p σ = .go r d → μ .stay p = μ d r) ∧ ∀ p, M.δ p σ = .accept → μ .stay p = 0}
  zero_mem' := by simp
  add_mem' hμ hν :=
    ⟨fun p r d h => by simp [hμ.1 p r d h, hν.1 p r d h], fun p h => by simp [hμ.2 p h, hν.2 p h]⟩
  smul_mem' c _ hμ := ⟨fun p r d h => by simp [hμ.1 p r d h], fun p h => by simp [hμ.2 p h]⟩

/-- A labeling is consistent if it satisfies the equations of every cell. -/
def Consistent (w : List α) (label : ℕ → K → 𝔽₂) : Prop :=
  ∀ i ≤ w.length + 1, (fun d : Move => label (d.apply i)) ∈ M.cellEquations (tape w i)

/-- **Lemma 3.1.** -/
theorem notMem_accepts_iff (w : List α) : w ∉ M.accepts ↔ ∃ label, M.Consistent w label ∧ label 0 M.start = 1 := by
  classical
  constructor
  · -- Put a `1` on exactly the configurations that do not lead to acceptance.
    refine fun rejected => ⟨fun i p => if M.AcceptsFrom w p i then 0 else 1, fun i _ => ⟨?_, ?_⟩, ite_eq_right rejected⟩
    · exact fun p r d h => if_congr (show M.AcceptsFrom w p i ↔ _ by rw [acceptsFrom_iff, h]) rfl rfl
    · exact fun p h => ite_eq_left (.accept h)
  · -- The label is `0` all along an accepting computation.
    rintro ⟨label, consistent, one⟩ accepted
    have zero {p i} (h : M.AcceptsFrom w p i) (hi : i ≤ w.length + 1) : label i p = 0 := by
      induction h with
      | accept h => exact (consistent _ hi).2 _ h
      | @go p _ r _ h _ ih =>
        exact ((consistent _ hi).1 _ _ _ h).trans
          (ih (apply_le hi fun last right => M.not_right p r (last ▸ right ▸ h)))
    exact one_ne_zero (one.symm.trans (zero accepted (Nat.zero_le _)))

/-- The labels of two adjacent cells. -/
abbrev Cut (K : Type) := (K → 𝔽₂) × (K → 𝔽₂)

theorem finrank_cut (s : ℕ) : Module.finrank 𝔽₂ (Cut (Fin s)) = 2 * s := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, two_mul]

/-- The vector at the left end of a cell. -/
def leftCut : (Move → K → 𝔽₂) →ₗ[𝔽₂] Cut K := .prod (.proj .left) (.proj .stay)

/-- The vector at the right end of a cell. -/
def rightCut : (Move → K → 𝔽₂) →ₗ[𝔽₂] Cut K := .prod (.proj .stay) (.proj .right)

/-- The label of the initial state on a cell. -/
def startLabel : (Move → K → 𝔽₂) →ₗ[𝔽₂] 𝔽₂ := LinearMap.proj M.start ∘ₗ LinearMap.proj (φ := fun _ => K → 𝔽₂) Move.stay

/-- **Definition 3.2.** The equations of a cell relate the vectors at its two ends. The given bit at the left end is the
label of the initial configuration. -/
def equations : LinearSystem 𝔽₂ α (Cut K) where
  leftEnd := (M.cellEquations .leftEnd).map (M.startLabel.prod rightCut)
  letter a := (M.cellEquations (.letter a)).map (leftCut.prod rightCut)
  rightEnd := (M.cellEquations .rightEnd).map leftCut

variable {M} in
/-- The equations of an end marker do not involve the labels beyond it. -/
theorem mem_cellEquations_of_agree {σ : TapeSymbol α} {μ ν : Move → K → 𝔽₂} (h : μ ∈ M.cellEquations σ)
    (left : σ ≠ .leftEnd → ν .left = μ .left) (stay : ν .stay = μ .stay) (right : σ ≠ .rightEnd → ν .right = μ .right) :
    ν ∈ M.cellEquations σ := by
  refine ⟨fun p r d step => ?_, stay ▸ h.2⟩
  rw [stay, h.1 p r d step]
  cases d
  · rw [left fun e => M.not_left p r (e ▸ step)]
  · rw [stay]
  · rw [right fun e => M.not_right p r (e ▸ step)]

/-- The system is solvable on exactly the words that are not accepted, because its solutions are the consistent
labelings, read two cells at a time. -/
theorem solvable_equations (w : List α) : M.equations.Solvable w ↔ w ∉ M.accepts := by
  rw [notMem_accepts_iff]
  constructor
  · rintro ⟨ξ, first, letters, last⟩
    let label : ℕ → K → 𝔽₂ | 0 => (ξ 0).1 | i + 1 => (ξ i).2
    have cuts : ∀ i ≤ w.length, ξ i = (label i, label (i + 1))
      | 0, _ => rfl
      | i + 1, hi => by
        obtain ⟨μ, -, hμ⟩ := letters i hi
        exact Prod.ext ((congrArg (·.2.1) hμ).symm.trans (congrArg (·.1.2) hμ)) rfl
    obtain ⟨μ, hμ, ends⟩ := first
    refine ⟨label, ?_, (congrFun (congrArg (·.2.1) ends) M.start).symm.trans (congrArg (·.1) ends)⟩
    rintro (_ | i) hi
    · exact mem_cellEquations_of_agree hμ (absurd rfl) (congrArg (·.2.1) ends.symm) fun _ => congrArg (·.2.2) ends.symm
    obtain hi | rfl := (Nat.le_of_succ_le_succ hi).lt_or_eq
    · obtain ⟨μ, hμ, ends⟩ := letters i hi
      rw [cuts i hi.le] at ends
      rw [tape_of_lt hi]
      exact mem_cellEquations_of_agree hμ (fun _ => congrArg (·.1.1) ends.symm) (congrArg (·.1.2) ends.symm)
        fun _ => congrArg (·.2.2) ends.symm
    · obtain ⟨μ, hμ, ends⟩ := last
      rw [cuts _ le_rfl] at ends
      rw [tape_of_ge le_rfl]
      exact mem_cellEquations_of_agree hμ (fun _ => congrArg (·.1) ends.symm) (congrArg (·.2) ends.symm) (absurd rfl)
  · rintro ⟨label, consistent, one⟩
    refine ⟨fun i => (label i, label (i + 1)), ?_, fun i hi => ?_, ?_⟩
    · exact ⟨_, consistent 0 (Nat.zero_le _), Prod.ext one rfl⟩
    · exact ⟨_, tape_of_lt hi ▸ consistent (i + 1) (Nat.le_succ_of_le hi), rfl⟩
    · exact ⟨_, tape_of_ge (w := w) le_rfl ▸ consistent (w.length + 1) le_rfl, rfl⟩

end TwoWayAutomata.TwoDFA
