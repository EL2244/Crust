import KeysThatCompose.Formulas.Gates

/-!
# The rules that hold for any formulas (Lemma 7.2)

The structural rules, contract and distribute have no side condition. The parties recognize them by their shape, and may
use one wherever it fits. Every other rule is a rule about literals.
-/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity Derivations Formula

variable {G X : Type} [Group G]

inductive Shape
  | same | reorderAnd | reorderOr | regroupAnd | regroupOr | drop | copy | weaken | reflexive | contract | distribute
deriving DecidableEq

instance : Fintype Shape where
  elems := {.same, .reorderAnd, .reorderOr, .regroupAnd, .regroupOr, .drop, .copy, .weaken, .reflexive, .contract,
    .distribute}
  complete s := by cases s <;> simp

instance : Coded Shape := .ofFinite Shape

/-- With the formulas `A`, `B` and `C` filled in, the rule leads from `P` to `Q` within `r` rounds. -/
def Shape.Matches (r : ℕ) (P Q A B C : Formula G) : Shape → Prop
  | same => P = A ∧ Q = A
  | reorderAnd => P = A ⋏ B ∧ Q = B ⋏ A
  | reorderOr => P = A ⋎ B ∧ Q = B ⋎ A
  | regroupAnd => P = (A ⋏ B) ⋏ C ∧ Q = A ⋏ (B ⋏ C)
  | regroupOr => P = (A ⋎ B) ⋎ C ∧ Q = A ⋎ (B ⋎ C)
  | drop => P = A ⋏ B ∧ Q = A
  | copy => P = A ∧ Q = A ⋏ A
  | weaken => P = A ∧ Q = A ⋎ B
  | reflexive => P = A ∧ Q = A ⋏ lit (B.label.1, B.label.2.1, B.label.2.1)
  | contract => P = A ⋎ A ∧ Q = A ∧ 0 < r
  | distribute => P = A ⋏ B ∧ Q.disjuncts = B.disjuncts.map (A ⋏ ·) ∧ 0 < r

/-- The formulas that are worth filling in. -/
def pieces (P Q : Formula G) : List (Formula G) :=
  [P, P.child false, P.child true, (P.child false).child false, (P.child false).child true, Q.child true]

def Shape.Fits (r : ℕ) (P Q : Formula G) (s : Shape) : Prop :=
  ∃ A ∈ pieces P Q, ∃ B ∈ pieces P Q, ∃ C ∈ pieces P Q, s.Matches r P Q A B C

open Classical in
def recognize (r : ℕ) (P Q : Formula G) : Option Shape := (allOf Shape).find? fun s => s.Fits r P Q

/-- The wiring of a rule that makes `B` from the part at the position `π` of the line `A`. -/
def Shape.wiring (A : Formula G) (π : Position) (B : Formula G) : Shape → Wiring G
  | same => .copy A (π ++ []) none
  | reorderAnd | reorderOr => .both (.copy A (π ++ [true]) none) (.copy A (π ++ [false]) none)
  | regroupAnd | regroupOr => .both (.copy A (π ++ [false, false]) none)
    (.both (.copy A (π ++ [false, true]) none) (.copy A (π ++ [true]) none))
  | drop => .copy A (π ++ [false]) none
  | copy => .both (.copy A (π ++ []) none) (.copy A (π ++ []) none)
  | weaken | reflexive => .both (.copy A (π ++ []) none) fun _ => none
  | contract => .add A (π ++ [false]) (π ++ [true])
  | distribute => .distribute A π B

variable [DecidableEq G] [Finite G] [MulAction G X] {known : Finset (Literal G)} {H : ℕ → Subgroup G} {x : X} {r : ℕ}
  {held : Position → Derivations.Literal (Keys known G)} {A B : Formula G} {π : Position} {c : Position → F2}

/-- The conclusion gets the share that the premise had. -/
theorem Shape.Fits.wired {s : Shape} (fits : s.Fits r (A.part π) B) (shares : A.Shares c)
    (same : Untouched H held A π) : Wired (Gate.Valid known H x r held A) c B (s.wiring A π B) (c π) := by
  obtain ⟨A₁, -, A₂, -, A₃, -, filled⟩ := fits
  generalize premise : A.part π = P at filled
  have inside (σ : Position) : A.part (π ++ σ) = P.part σ := by rw [part_append, premise]
  have splits (σ : Position) : (P.part σ).Splits (c (π ++ σ)) (c (π ++ (σ ++ [false]))) (c (π ++ (σ ++ [true]))) := by
    simpa only [inside, List.append_assoc] using shares (π ++ σ)
  have copied (σ : Position) {v : F2} (eq : c (π ++ σ) = v) :=
    (wired_copy (x := x) (r := r) (scale := none) shares (same.below σ) (inside σ) fun _ => rfl).of_eq
      ((mul_one _).trans eq)
  refine Wired.of_eq (s := c (π ++ [])) ?_ (by rw [List.append_nil])
  cases s
  case contract =>
    obtain ⟨rfl, rfl, pos⟩ := filled
    exact (wired_add pos shares (same.below _) (same.below _) (inside [false]) (inside [true])).of_eq (splits [])
  case distribute =>
    obtain ⟨rfl, disjuncts, pos⟩ := filled
    exact (wired_distribute pos shares same premise disjuncts).of_eq (by rw [List.append_nil])
  all_goals obtain ⟨rfl, rfl⟩ := filled
  case same => exact copied [] rfl
  case reorderAnd => exact .and (copied [true] (splits []).2) (copied [false] (splits []).1)
  case reorderOr => exact .or (copied [true] rfl) (copied [false] rfl) ((add_comm ..).trans (splits []))
  case regroupAnd =>
    exact .and (copied [false, false] ((splits [false]).1.trans (splits []).1))
      (.and (copied [false, true] ((splits [false]).2.trans (splits []).1)) (copied [true] (splits []).2))
  case regroupOr =>
    refine .or (copied [false, false] rfl) (.or (copied [false, true] rfl) (copied [true] rfl) rfl) ?_
    exact (add_assoc ..).symm.trans ((congrArg (· + _) (splits [false])).trans (splits []))
  case drop => exact copied [false] (splits []).1
  case copy => exact .and (copied [] rfl) (copied [] rfl)
  case weaken => exact .or (copied [] rfl) .idle (add_zero _)
  case reflexive => exact .and (copied [] rfl) .trivial

/-- Every rule either has one of these shapes, or is carried out by the chosen move and gadget. -/
theorem Rule.fits_or_choiceWorks {s : ℕ} (h : Rule H s A B) (le : s ≤ r) (isKnown : ∀ C ∈ B.literals, C ∈ known)
    (x : X) : (∃ shape : Shape, shape.Fits r A B) ∨ ChoiceWorks known H x r A B := by
  have fits {P Q : Formula G} (shape : Shape) (A B C : Formula G) (h : shape.Matches r P Q A B C)
      (mem : A ∈ pieces P Q ∧ B ∈ pieces P Q ∧ C ∈ pieces P Q) :
      (∃ shape : Shape, shape.Fits r P Q) ∨ ChoiceWorks known H x r P Q :=
    .inl ⟨shape, A, mem.1, B, mem.2.1, C, mem.2.2, h⟩
  induction h with
  | @same A => exact fits .same A A A ⟨rfl, rfl⟩ (by simp [pieces])
  | @reorderAnd A B => exact fits .reorderAnd A B B ⟨rfl, rfl⟩ (by simp [pieces])
  | @reorderOr A B => exact fits .reorderOr A B B ⟨rfl, rfl⟩ (by simp [pieces])
  | @regroupAnd A B C => exact fits .regroupAnd A B C ⟨rfl, rfl⟩ (by simp [pieces])
  | @regroupOr A B C => exact fits .regroupOr A B C ⟨rfl, rfl⟩ (by simp [pieces])
  | @drop A B => exact fits .drop A B B ⟨rfl, rfl⟩ (by simp [pieces])
  | @copy A => exact fits .copy A A A ⟨rfl, rfl⟩ (by simp [pieces])
  | @weaken A B => exact fits .weaken A B B ⟨rfl, rfl⟩ (by simp [pieces])
  | @reflexive A i z => exact fits .reflexive A (lit (i, z, z)) A ⟨rfl, rfl⟩ (by simp [pieces])
  | @contract A => exact fits .contract A A A ⟨rfl, rfl, le⟩ (by simp [pieces])
  | @distribute A B _ disjuncts => exact fits .distribute A B B ⟨rfl, disjuncts, le⟩ (by simp [pieces])
  | swap => exact .inr .swap
  | shift g inside h₀ h₁ => exact .inr (.shift g inside h₀ h₁)
  | refine _ cover distinct disjuncts => exact .inr (.refine cover distinct disjuncts isKnown le)
  | chain => exact .inr (.binary (Gadget.valid_chain.mono le))
  | conjugate normal hc commute => exact .inr (.binary ((Gadget.valid_conjugate normal hc commute).mono le))
  | commutator _ normal ht hc commute central =>
    exact .inr <| .binary <|
      (Gadget.valid_commutator ⟨le_sup_left.trans normal, le_sup_right.trans normal, commute⟩ ht hc central).mono le

end KeysThatCompose.Logic
