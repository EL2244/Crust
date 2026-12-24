import KeysThatCompose.Background.Groups
import KeysThatCompose.Formulas.Positions

/-! # Formulas are built and taken apart in polynomial time -/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity Formula

/-! ## Listing positions level by level -/

namespace Formula
variable {G : Type} [Group G] (stop : Formula G → Prop) [DecidablePred stop] {A : Formula G}

/-- The first parts on the way down that satisfy `stop` or have depth `d`, from left to right. -/
def frontier : ℕ → Formula G → List Position
  | 0, _ => [[]]
  | d + 1, A => if stop A then [[]]
    else (frontier d (A.child false)).map (false :: ·) ++ (frontier d (A.child true)).map (true :: ·)

theorem frontier_succ (d : ℕ) (A : Formula G) : frontier stop (d + 1) A =
    (frontier stop d A).flatMap fun π => if stop (A.part π) then [π] else [π ++ [false], π ++ [true]] := by
  induction d generalizing A with
  | zero => by_cases here : stop A <;> simp [frontier, here]
  | succ d ih =>
    rw [frontier, ih, ih, frontier]
    split_ifs with here
    · simp [here]
    · simp only [List.flatMap_append, List.flatMap_map, List.map_flatMap, apply_ite (List.map _)]
      rfl

variable [Coded G]

theorem codeLength_children (h : ¬A.IsLiteral) :
    codeLength (A.child false) + codeLength (A.child true) < codeLength A := by
  have smaller (tag l r : Tree) : l.size + r.size < (tag.node (l.node r)).size := by simp +arith [Tree.size]
  simp only [codeLength_eq]
  cases A
  exacts [(h trivial).elim, smaller .., smaller ..]

theorem frontier_small (literal : ∀ A, A.IsLiteral → stop A) (d : ℕ) (A : Formula G) :
    (frontier stop d A).length ≤ codeLength A ∧ ∀ π ∈ frontier stop d A, π.length ≤ d := by
  induction d generalizing A with
  | zero => exact ⟨codeLength_pos A, by simp [frontier]⟩
  | succ d ih =>
    rw [frontier]
    split_ifs with here
    · exact ⟨codeLength_pos A, by simp⟩
    have := codeLength_children (mt (literal A) here)
    have := ih (A.child false)
    have := ih (A.child true)
    grind

end Formula

/-! ## The rules for the tactic `ptime` -/

variable {α : Type} {e : α → Tree} {G : α → Type} [∀ a, Coded (G a)] {A B : ∀ a, Formula (G a)} {π : α → Position}

theorem ptime_firstStop {stop : α → Position → Prop} (hstop : PDec (ext e fun _ => Position) fun p => stop p.1 p.2)
    (hπ : PTime e π) : PTime e fun a => firstStop (stop a) (π a) := by
  unfold firstStop
  ptime

namespace Formula

@[ptime] theorem ptime_lit {P : ∀ a, Literal (G a)} (h : PTime e P) : PTime e fun a => lit (P a) :=
  (PTime.const (0 : ℕ)).pair h

@[ptime] theorem ptime_and (hA : PTime e A) (hB : PTime e B) : PTime e fun a => A a ⋏ B a :=
  (PTime.const (1 : ℕ)).pair (hA.pair hB)

@[ptime] theorem ptime_or (hA : PTime e A) (hB : PTime e B) : PTime e fun a => A a ⋎ B a :=
  (PTime.const (2 : ℕ)).pair (hA.pair hB)

/-- The number with which the code of a formula begins. -/
theorem ptime_tag (h : PTime e A) : PTime e fun a => (match A a with | lit _ => 0 | _ ⋏ _ => 1 | _ ⋎ _ => 2 : ℕ) :=
  (PTree.fst h).congr fun a => by beta_reduce; cases A a <;> rfl

@[ptime] theorem pdec_isLiteral (h : PTime e A) : PDec e fun a => (A a).IsLiteral :=
  (PDec.eq (ptime_tag h) (.const 0)).congr fun a => by cases A a <;> simp

@[ptime] theorem ptime_either (h : PTime e A) : PTime e fun a => (A a).either :=
  (PTime.ite (PDec.eq (ptime_tag h) (.const 2)) (.const (1 : F2)) (.const 0)).congr fun a => by cases A a <;> rfl

variable [∀ a, Group (G a)] (hG : PGroup e G)
include hG

@[ptime] theorem ptime_blank : PTime e fun a => (blank : Literal (G a)) := by
  unfold blank
  ptime

@[ptime] theorem ptime_label (h : PTime e A) : PTime e fun a => (A a).label :=
  (PTree.cond (.fst h) (ptime_blank hG) (.snd h)).congr fun a => by beta_reduce; cases A a <;> rfl

@[ptime] theorem ptime_child {b : α → Bool} (h : PTime e A) (hb : PTime e b) : PTime e fun a => (A a).child (b a) :=
  (PTree.cond (.fst h) (.cond hb (.snd (.snd h)) (.fst (.snd h))) (ptime_lit (ptime_blank hG))).congr fun a => by
    beta_reduce
    cases A a <;> cases b a <;> rfl

@[ptime] theorem ptime_part (h : PTime e A) (hπ : PTime e π) : PTime e fun a => (A a).part (π a) := by
  refine .foldl_of_invariant (fun a _ B => codeLength B ≤ codeLength (A a) + codeLength (lit (blank : Literal (G a))))
    ⟨_, by ptime, fun a B ⟨_, _, le⟩ => (codeLength_eq B).ge.trans le⟩ (fun _ => Nat.le_add_right ..)
    (fun a _ B b _ le => ?_) hπ h (by ptime)
  by_cases literal : B.IsLiteral
  · cases B <;> simp_all
  · have := codeLength_children literal
    cases b <;> omega

/-- Recursion down to the first parts that satisfy `stop`. -/
theorem ptime_of_frontier (stop : ∀ a, Formula (G a) → Prop) (f : ∀ a, Formula (G a) → List Position)
    (hstop : PDec (ext e fun a => Formula (G a)) fun p => stop p.1 p.2) (literal : ∀ a A, A.IsLiteral → stop a A)
    (here : ∀ a A, stop a A → f a A = [[]])
    (below : ∀ a A, ¬stop a A → f a A = (f a (A.child false)).map (false :: ·) ++ (f a (A.child true)).map (true :: ·))
    (h : PTime e A) : PTime e fun a => f a (A a) := by
  classical
  have deep (a) (d : ℕ) (A : Formula (G a)) (le : codeLength A ≤ d) : f a A = frontier (stop a) d A := by
    induction d generalizing A with
    | zero => exact absurd le (codeLength_pos A).not_ge
    | succ d ih =>
      rw [frontier]
      split_ifs with stops
      · exact here a A stops
      have := codeLength_children (mt (literal a A) stops)
      rw [below a A stops, ih _ (by omega), ih _ (by omega)]
  have size := h.codeLength.pbound
  refine (PTime.recursion (σ := fun a d => frontier (stop a) d (A a))
    (fun a _ l => l.flatMap fun π => if stop a ((A a).part π) then [π] else [π ++ [false], π ++ [true]])
    (fun a d => frontier_succ ..) (.list size (.length_le size (.const Bool))) (fun a d le => ?_) h.codeLength
    (.const [[]]) (by ptime)).congr fun a => deep a _ _ le_rfl
  exact (frontier_small _ (literal a) d (A a)).imp_right fun short π mem => (short π mem).trans le

@[ptime] theorem ptime_leaves (h : PTime e A) : PTime e fun a => (A a).leaves :=
  ptime_of_frontier hG (fun _ A => A.IsLiteral) (fun _ => leaves) (by ptime) (fun _ _ => id)
    (fun _ A => by cases A <;> simp [leaves]) (fun _ _ => leaves_eq) h

@[ptime] theorem ptime_cases (h : PTime e A) : PTime e fun a => (A a).cases := by
  refine ptime_of_frontier hG (fun _ A => A.either = 0) (fun _ => cases) (by ptime) ?_ ?_ ?_ h <;>
    exact fun _ A => by cases A <;> simp [cases]

@[ptime] theorem ptime_literals (h : PTime e A) : PTime e fun a => (A a).literals := by
  unfold literals
  ptime

@[ptime] theorem ptime_disjuncts (h : PTime e A) : PTime e fun a => (A a).disjuncts :=
  PTime.congr (f := fun a => (A a).cases.map fun π => (A a).part π) (by ptime) fun _ => disjuncts_eq _

end Formula
end KeysThatCompose.Logic
