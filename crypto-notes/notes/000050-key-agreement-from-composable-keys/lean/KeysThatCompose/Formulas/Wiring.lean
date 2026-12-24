import KeysThatCompose.Formulas.Shapes

/-!
# Rules inside a formula, and in parallel (Lemma 7.2)

Given two consecutive lines `A` and `B`, the parties go down both until they come to a place where a rule fits. If no
shape fits there and one of the two formulas is a literal, then the rule was one about literals.
-/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity Derivations Formula

variable {G X : Type} [Group G]

/-! ## Finding the rules -/

section
variable (r : ℕ) (A B : Formula G)

/-- A rule is applied at `π`, if the parties get that far. -/
def IsPlace (π : Position) : Prop :=
  (recognize r (A.part π) (B.part π)).isSome ∨ (A.part π).IsLiteral ∨ (B.part π).IsLiteral

open Classical in
/-- The gate of a rule about literals that is applied at `π`. -/
def gateAt (π : Position) : Gate G :=
  if (A.part π).IsLiteral then ⟨A.part π, B.part π, π, π, none⟩
  else ⟨A.part π, B.part π, π ++ [false], π ++ [true], none⟩

/-- The wiring of the whole new line. -/
def wiring : Wiring G :=
  .descend (IsPlace r A B) fun π o =>
    (recognize r (A.part π) (B.part π)).elim (some (gateAt A B π)) fun s => s.wiring A π (B.part π) o

/-- The literal at `σ` is the one premise of a rule about literals. -/
def IsPremise (σ : Position) : Prop :=
  firstStop (IsPlace r A B) σ = σ ∧ recognize r (A.part σ) (B.part σ) = none ∧ (A.part σ).IsLiteral

end

variable [DecidableEq G] [Finite G] [MulAction G X] (known : Finset (Literal G)) (H : ℕ → Subgroup G) (x : X)

open Classical in
/-- Bob's move at each position of the old line. -/
def moveAt (r : ℕ) (A B : Formula G) (σ : Position) : Move known G X :=
  if IsPremise r A B σ then chooseMove known H x (A.part σ).label (B.part σ) else .stay H (A.part σ).label

/-! ## What they find -/

variable {known H} {r : ℕ} {A B : Formula G} {π : Position} {c : Position → F2}

/-- A step is a rule with a shape, or a rule about literals, or a step in each half. -/
theorem Step.cases_on_root (h : Step H r A B) (isKnown : ∀ C ∈ B.literals, C ∈ known)
    (misfit : recognize r A B = none) : ChoiceWorks known H x r A B ∨ ∃ A₀ A₁ B₀ B₁, Step H r A₀ B₀ ∧ Step H r A₁ B₁ ∧
      (A = A₀ ⋏ A₁ ∧ B = B₀ ⋏ B₁ ∨ A = A₀ ⋎ A₁ ∧ B = B₀ ⋎ B₁) := by
  cases h with
  | rule rule le =>
    exact .inl ((rule.fits_or_choiceWorks le isKnown x).resolve_left (by simpa [recognize] using misfit))
  | inAnd left right => exact .inr ⟨_, _, _, _, left, right, .inl ⟨rfl, rfl⟩⟩
  | inOr left right => exact .inr ⟨_, _, _, _, left, right, .inr ⟨rfl, rfl⟩⟩

include x in
/-- Until they come to a place, the parties follow the step itself. -/
theorem Step.part (h : Step H r A B) (isKnown : ∀ C ∈ B.literals, C ∈ known) (reaches : Reaches (IsPlace r A B) π) :
    Step H r (A.part π) (B.part π) ∧ ∀ C ∈ (B.part π).literals, C ∈ known := by
  induction π generalizing A B with
  | nil => exact ⟨h, isKnown⟩
  | cons b π ih =>
    obtain ⟨go, further⟩ := reaches_cons.1 reaches
    simp only [IsPlace, part_nil, not_or, Option.not_isSome_iff_eq_none] at go
    rcases h.cases_on_root x isKnown go.1 with (_ | _) | ⟨_, _, _, _, left, right, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (go.2.1 trivial).elim
    · exact (go.2.2 trivial).elim
    all_goals
      simp only [literals_and, literals_or, List.forall_mem_append] at isKnown
      cases b
      exacts [ih left isKnown.1 further, ih right isKnown.2 further]

/-- **Bob's moves are valid.** -/
theorem Step.valid_moveAt (h : Step H r A B) (isKnown : ∀ C ∈ B.literals, C ∈ known) (σ : Position) :
    (moveAt known H x r A B σ).Valid H x (A.part σ).label := by
  rw [moveAt]
  split_ifs with premise
  · obtain ⟨reached, misfit, literal⟩ := premise
    obtain ⟨step, isKnown⟩ := h.part x isKnown (π := σ) (reached ▸ reaches_firstStop _ σ)
    generalize A.part σ = P, B.part σ = Q at *
    rcases step.cases_on_root x isKnown misfit with (⟨-, move, -⟩ | _) | ⟨_, _, _, _, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    exacts [move, literal.elim, literal.elim, literal.elim]
  · exact Move.valid_stay H x _

/-- He makes no move below a place. -/
theorem Reaches.moveAt_below (reaches : Reaches (IsPlace r A B) π) (place : IsPlace r A B π) {o : Position}
    (other : o = [] → ¬IsPremise r A B π) :
    (moveAt known H x r A B (π ++ o)).result = meaning H (A.part (π ++ o)).label := by
  refine congrArg Move.result (ite_eq_right fun premise => ?_)
  obtain rfl : o = [] := by simpa [reaches.firstStop_append place] using premise.1
  exact other rfl (List.append_nil π ▸ premise)

/-- A rule about literals is carried out by one gate. -/
theorem ChoiceWorks.wired {P Q : Formula G} (h : ChoiceWorks known H x r P Q) (hA : A.part π = P) (hB : B.part π = Q)
    (reaches : Reaches (IsPlace r A B) π) (misfit : recognize r (A.part π) (B.part π) = none) (shares : A.Shares c) :
    Wired (Gate.Valid known H x r (fun σ => (moveAt known H x r A B σ).result) A) c Q
      (fun o => wiring r A B (π ++ o)) (c π) := by
  have place : IsPlace r A B π := by cases h <;> simp [IsPlace, hA, hB]
  rw [wiring, reaches.descend place, misfit]
  cases h with
  | @unary P _ clause _ valid =>
    have premise : IsPremise r A B π := ⟨by simpa using reaches.firstStop_append place [], misfit, hA ▸ True.intro⟩
    exact (Wired.gate ⟨lit P, Q, π, π, none⟩ ⟨by simpa [moveAt, premise, hA, hB] using valid, fun _ _ _ => rfl,
      by simp [Gate.value]⟩ clause (by simp [gateAt, hA, hB])).of_eq (by simp [Gate.value])
  | @binary P Q R valid =>
    have below (b : Bool) := reaches.moveAt_below (known := known) (H := H) x place (o := [b]) nofun
    exact (Wired.gate ⟨lit P ⋏ lit Q, lit R, π ++ [false], π ++ [true], none⟩
      ⟨by simpa [chooseGadget, below, hA] using valid, fun _ _ shares => by simp [shares.and hA], by simp [Gate.value]⟩
      True.intro (by simp [gateAt, hA, hB])).of_eq (by simp [Gate.value, shares.and hA])

/-- **Every step is wired correctly.** Down to the places, each part of the new line gets the share that the same part
of the old line had. -/
theorem Step.wired (h : Step H r A B) (isKnown : ∀ C ∈ B.literals, C ∈ known) (shares : A.Shares c) (Q : Formula G)
    (π : Position) (hB : B.part π = Q) (reaches : Reaches (IsPlace r A B) π) :
    Wired (Gate.Valid known H x r (fun σ => (moveAt known H x r A B σ).result) A) c Q
      (fun o => wiring r A B (π ++ o)) (c π) := by
  rcases found : recognize r (A.part π) (B.part π) with _ | shape
  · obtain ⟨step, here⟩ := h.part x isKnown reaches
    rcases step.cases_on_root x here found with works | ⟨_, _, B₀, B₁, -, -, halves⟩
    · exact hB ▸ works.wired x rfl rfl reaches found shares
    have further := reaches.step (by rw [IsPlace, found]; rcases halves with h | h <;> simp [h])
    have ⟨_, _⟩ : sizeOf B₀ < sizeOf Q ∧ sizeOf B₁ < sizeOf Q := by rcases halves with h | h <;> simp +arith [← hB, h]
    have left := Step.wired h isKnown shares B₀ _ (by rcases halves with h | h <;> simp [h]) (further false)
    have right := Step.wired h isKnown shares B₁ _ (by rcases halves with h | h <;> simp [h]) (further true)
    simp only [List.append_assoc] at left right
    rcases halves with ⟨hA, eq⟩ | ⟨hA, eq⟩ <;> rw [← hB, eq]
    exacts [.and (left.of_eq (shares.and hA).1) (right.of_eq (shares.and hA).2), .or left right (shares.or hA)]
  · have place : IsPlace r A B π := .inl (by simp [found])
    have fits : shape.Fits r (A.part π) (B.part π) := by simpa using List.find?_some found
    rw [wiring, reaches.descend place, found, ← hB]
    exact fits.wired shares fun _ => reaches.moveAt_below x place fun _ premise => by simpa [found] using premise.2.1
termination_by sizeOf Q

end KeysThatCompose.Logic
