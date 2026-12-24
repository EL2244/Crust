import KeysThatCompose.Definitions.Logic

/-!
# How a formula shares a bit (Section 7.1)

Every position in a formula gets a share. Both halves of a conjunction get the share of the whole, and the two halves of
a disjunction get shares that add up to it. The share at the root is the secret. Only the shares at the leaves will be
held; the others are there for bookkeeping.
-/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity

/-- A position in a formula, as the way down from the root. The step `false` goes left. -/
abbrev Position : Type := List Bool

/-! ## Going down until a condition holds -/

section
variable (stop : Position → Prop)

/-- On the way down to `π` there is no earlier reason to stop. -/
def Reaches (π : Position) : Prop := ∀ k < π.length, ¬stop (π.take k)

open Classical in
/-- The first stop on the way down to `o`, or `o` itself if there is none. -/
def firstStop (o : Position) : Position := o.take ((List.range o.length).findIdx fun k => stop (o.take k))

theorem reaches_firstStop (o : Position) : Reaches stop (firstStop stop o) := fun k early => by
  rw [firstStop, List.length_take, lt_min_iff] at early
  simpa [firstStop, List.take_take, early.1.le] using List.not_of_lt_findIdx early.1

variable {stop} {π : Position}

@[simp] theorem reaches_nil : Reaches stop [] := nofun

theorem reaches_cons {b : Bool} : Reaches stop (b :: π) ↔ ¬stop [] ∧ Reaches (fun σ => stop (b :: σ)) π :=
  Nat.forall_lt_succ_left

theorem Reaches.step (h : Reaches stop π) (go : ¬stop π) (b : Bool) : Reaches stop (π ++ [b]) := by
  induction π generalizing stop with
  | nil => exact reaches_cons.2 ⟨go, reaches_nil⟩
  | cons d π ih => exact reaches_cons.2 ⟨(reaches_cons.1 h).1, ih (reaches_cons.1 h).2 go⟩

theorem Reaches.firstStop_append (h : Reaches stop π) (here : stop π) (o : Position) : firstStop stop (π ++ o) = π := by
  classical
  suffices (List.range (π ++ o).length).findIdx (fun k => stop ((π ++ o).take k)) = π.length by
    rw [firstStop, this, List.take_left]
  rw [List.length_append, List.range_add, List.findIdx_append, List.findIdx_eq_length.2 fun k hk => by
    simpa [List.take_append_of_le_length (List.mem_range.1 hk).le] using h k (List.mem_range.1 hk)]
  cases o <;> simp [List.range_succ_eq_map, List.findIdx_cons, here]

end

/-! ## The parts of a formula -/

namespace Formula
variable {G : Type}

def IsLiteral : Formula G → Prop
  | lit _ => True
  | _ => False

@[simp] theorem isLiteral_lit (P : Literal G) : (lit P).IsLiteral := trivial

@[simp] theorem not_isLiteral_and (A B : Formula G) : ¬(A ⋏ B).IsLiteral := id

@[simp] theorem not_isLiteral_or (A B : Formula G) : ¬(A ⋎ B).IsLiteral := id

/-- 1 for a disjunction, whose shares add up, and otherwise 0. -/
@[simp] def either : Formula G → F2
  | _ ⋎ _ => 1
  | _ => 0

/-- The positions of the disjuncts, from left to right. -/
def cases : Formula G → List Position
  | A ⋎ B => A.cases.map (false :: ·) ++ B.cases.map (true :: ·)
  | _ => [[]]

theorem nodup_cases (A : Formula G) : A.cases.Nodup := by
  induction A with
  | or A B left right =>
    exact List.nodup_append.2 ⟨left.map List.cons_injective, right.map List.cons_injective, by simp⟩
  | _ => exact List.nodup_singleton _

/-- The positions of the literals, from left to right. -/
def leaves : Formula G → List Position
  | lit _ => [[]]
  | A ⋏ B | A ⋎ B => A.leaves.map (false :: ·) ++ B.leaves.map (true :: ·)

theorem exists_leaf (A : Formula G) : ∃ o, o ∈ A.leaves := by
  induction A with
  | lit => exact ⟨[], by simp [leaves]⟩
  | and _ _ ih | or _ _ ih => exact ⟨false :: ih.choose, by simpa [leaves] using ih.choose_spec⟩

variable [Group G]

/-- A literal that is trivially true. It labels the positions that have no literal of their own. -/
def _root_.KeysThatCompose.Logic.blank : Literal G := (0, 1, 1)

def label : Formula G → Literal G
  | lit P => P
  | _ => blank

def child : Formula G → Bool → Formula G
  | lit _, _ => lit blank
  | A ⋏ B, b | A ⋎ B, b => if b then B else A

/-- The part of a formula at a position. It is blank outside the formula. -/
def part (A : Formula G) (π : Position) : Formula G := π.foldl child A

def literals (A : Formula G) : List (Literal G) := A.leaves.map fun π => (A.part π).label

attribute [simp] label child

variable {A B C : Formula G} {π : Position}

@[simp] theorem part_nil : A.part [] = A := rfl

@[simp] theorem part_cons (b : Bool) : A.part (b :: π) = (A.child b).part π := rfl

@[simp] theorem part_append (σ : Position) : A.part (π ++ σ) = (A.part π).part σ := List.foldl_append

@[simp] theorem literals_lit (P : Literal G) : (lit P).literals = [P] := rfl

@[simp] theorem literals_and : (A ⋏ B).literals = A.literals ++ B.literals := by
  simp [literals, leaves, Function.comp_def]

@[simp] theorem literals_or : (A ⋎ B).literals = A.literals ++ B.literals := by
  simp [literals, leaves, Function.comp_def]

theorem isLiteral_part_lit (P : Literal G) : ((lit P).part π).IsLiteral := by
  induction π generalizing P with
  | nil => trivial
  | cons b π ih => exact ih blank

theorem leaves_eq (h : ¬A.IsLiteral) :
    A.leaves = (A.child false).leaves.map (false :: ·) ++ (A.child true).leaves.map (true :: ·) := by
  cases A
  exacts [(h trivial).elim, rfl, rfl]

theorem label_eq_blank (h : π ∉ A.leaves) : (A.part π).label = blank := by
  induction π generalizing A with
  | nil => cases A <;> simp_all [leaves]
  | cons b π ih =>
    cases A with
    | lit => exact (em (π = [])).elim (fun eq => eq ▸ rfl) fun ne => ih (by simpa [leaves])
    | and | or => exact ih (by cases b <;> simpa [leaves] using h)

/-- Below each half of a conjunction or disjunction there is a leaf. -/
theorem exists_leaf_below (h : ¬(A.part π).IsLiteral) (b : Bool) : ∃ o ∈ A.leaves, π ++ [b] <+: o := by
  have up {A : Formula G} (h : ¬A.IsLiteral) {b o} (ho : o ∈ (A.child b).leaves) : b :: o ∈ A.leaves := by
    cases b <;> simpa [leaves_eq h] using ho
  induction π generalizing A with
  | nil =>
    obtain ⟨o, ho⟩ := (A.child b).exists_leaf
    exact ⟨b :: o, up h ho, by simp⟩
  | cons d π ih =>
    obtain ⟨o, ho, below⟩ := ih (A := A.child d) h
    refine ⟨d :: o, up (fun literal => ?_) ho, by simpa using below⟩
    cases A with
    | lit P => exact h (isLiteral_part_lit P)
    | and | or => exact literal

/-! ## Disjunctions -/

theorem disjuncts_eq (A : Formula G) : A.disjuncts = A.cases.map A.part := by
  induction A <;> simp_all [disjuncts, cases, Function.comp_def]

/-- A disjunct is the first part on the way down that is not a disjunction. -/
theorem reaches_of_mem_cases (h : π ∈ A.cases) :
    Reaches (fun σ => (A.part σ).either = 0) π ∧ (A.part π).either = 0 := by
  induction A generalizing π with
  | or A B left right =>
    simp only [cases, List.mem_append, List.mem_map] at h
    rcases h with ⟨σ, mem, rfl⟩ | ⟨σ, mem, rfl⟩
    exacts [(left mem).imp_left fun h => reaches_cons.2 ⟨one_ne_zero, h⟩,
      (right mem).imp_left fun h => reaches_cons.2 ⟨one_ne_zero, h⟩]
  | _ => exact List.mem_singleton.1 h ▸ ⟨reaches_nil, rfl⟩

/-- A disjunction of literals. -/
def IsClause : Formula G → Prop
  | lit _ => True
  | _ ⋏ _ => False
  | A ⋎ B => A.IsClause ∧ B.IsClause

theorem isClause_of_disjuncts {l : List (Literal G)} (h : A.disjuncts = l.map lit) : A.IsClause ∧ A.literals = l := by
  induction A generalizing l with
  | lit P =>
    obtain ⟨Q, rfl, ⟨⟩⟩ := List.map_eq_singleton_iff.1 h.symm
    exact ⟨trivial, rfl⟩
  | and => obtain ⟨Q, -, ⟨⟩⟩ := List.map_eq_singleton_iff.1 h.symm
  | or A B left right =>
    obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 h.symm
    exact ⟨⟨(left h₁.symm).1, (right h₂.symm).1⟩, by rw [literals_or, (left h₁.symm).2, (right h₂.symm).2]⟩

/-! ## Sharings -/

/-- A formula whose own share is `s` may give the shares `s₀` and `s₁` to its halves. -/
def Splits : Formula G → (s s₀ s₁ : F2) → Prop
  | lit _, _, _, _ => True
  | _ ⋏ _, s, s₀, s₁ => s₀ = s ∧ s₁ = s
  | _ ⋎ _, s, s₀, s₁ => s₀ + s₁ = s

/-- The bits `c π` are a sharing of `c []`. -/
def Shares (A : Formula G) (c : Position → F2) : Prop :=
  ∀ π, (A.part π).Splits (c π) (c (π ++ [false])) (c (π ++ [true]))

variable {c : Position → F2}

theorem Shares.and (h : A.Shares c) (eq : A.part π = B ⋏ C) : c (π ++ [false]) = c π ∧ c (π ++ [true]) = c π := by
  simpa only [eq, Splits] using h π

theorem Shares.or (h : A.Shares c) (eq : A.part π = B ⋎ C) : c (π ++ [false]) + c (π ++ [true]) = c π := by
  simpa only [eq, Splits] using h π

theorem Shares.sum_cases (h : A.Shares c) (eq : A.part π = B) : (B.cases.map fun σ => c (π ++ σ)).sum = c π := by
  induction B generalizing π with
  | or B C left right =>
    rw [← h.or eq, ← left (π := π ++ [false]) (by simp [eq]), ← right (π := π ++ [true]) (by simp [eq])]
    simp [cases, Function.comp_def]
  | _ => simp [cases]

theorem splits_of_isLiteral (h : A.IsLiteral) (s s₀ s₁ : F2) : A.Splits s s₀ s₁ := by
  cases A with
  | lit => trivial
  | and | or => exact h.elim

/-- A bit can be shared so that the share of each literal is allowed. Whether it is may depend on the position. -/
def CanShare : Formula G → (allowed : Position → Literal G → F2 → Prop) → F2 → Prop
  | lit P, allowed, s => allowed [] P s
  | A ⋏ B, allowed, s => A.CanShare (fun π => allowed (false :: π)) s ∧ B.CanShare (fun π => allowed (true :: π)) s
  | A ⋎ B, allowed, s => ∃ s₀ s₁, s₀ + s₁ = s ∧
      A.CanShare (fun π => allowed (false :: π)) s₀ ∧ B.CanShare (fun π => allowed (true :: π)) s₁

/-- The shares of the literals extend to all positions. -/
theorem CanShare.exists_shares {allowed : Position → Literal G → F2 → Prop} {s : F2} (h : A.CanShare allowed s) :
    ∃ c, c [] = s ∧ A.Shares c ∧ ∀ π ∈ A.leaves, allowed π (A.part π).label (c π) := by
  let Extends (A : Formula G) (allowed : Position → Literal G → F2 → Prop) (s : F2) : Prop :=
    ∃ c, c [] = s ∧ A.Shares c ∧ ∀ π ∈ A.leaves, allowed π (A.part π).label (c π)
  have join {A : Formula G} {allowed : Position → Literal G → F2 → Prop} {s s₀ s₁ : F2} (compound : ¬A.IsLiteral)
      (splits : A.Splits s s₀ s₁) (left : Extends (A.child false) (fun π => allowed (false :: π)) s₀)
      (right : Extends (A.child true) (fun π => allowed (true :: π)) s₁) : Extends A allowed s := by
    obtain ⟨c₀, rfl, shares₀, allowed₀⟩ := left
    obtain ⟨c₁, rfl, shares₁, allowed₁⟩ := right
    refine ⟨fun | [] => s | false :: π => c₀ π | true :: π => c₁ π, rfl, ?_, ?_⟩
    · rintro (_ | ⟨_ | _, π⟩)
      exacts [splits, shares₀ π, shares₁ π]
    · rw [leaves_eq compound, List.forall_mem_append, List.forall_mem_map, List.forall_mem_map]
      exact ⟨allowed₀, allowed₁⟩
  induction A generalizing allowed s with
  | lit P =>
    exact ⟨fun _ => s, rfl, fun _ => splits_of_isLiteral (isLiteral_part_lit P) .., List.forall_mem_singleton.2 h⟩
  | and A B left right => exact join (s₀ := s) (s₁ := s) id ⟨rfl, rfl⟩ (left h.1) (right h.2)
  | or A B left right =>
    obtain ⟨s₀, s₁, sum, h₀, h₁⟩ := h
    exact join (s₀ := s₀) (s₁ := s₁) id sum (left h₀) (right h₁)

omit [Group G] in
theorem Holds.mono {T T' : Literal G → Prop} (h : A.Holds T) (le : ∀ P, T P → T' P) : A.Holds T' := by
  induction A <;> grind [Holds]

/-- A formula that holds has a sharing of 1 that is supported on true literals. -/
theorem Holds.exists_shares {T : Literal G → Prop} (h : A.Holds T) (trivial : T blank) :
    ∃ c, c [] = 1 ∧ A.Shares c ∧ ∀ π, c π = 1 → T (A.part π).label := by
  have can (A : Formula G) (s : F2) (h : s = 1 → A.Holds T) : A.CanShare (fun _ P b => b = 1 → T P) s := by
    induction A generalizing s with
    | lit => exact h
    | and A B left right => exact ⟨left s fun one => (h one).1, right s fun one => (h one).2⟩
    | or A B left right =>
      by_cases holds : A.Holds T
      · exact ⟨s, 0, add_zero s, left s fun _ => holds, right 0 (absurd · zero_ne_one)⟩
      · exact ⟨0, s, zero_add s, left 0 (absurd · zero_ne_one), right s fun one => (h one).resolve_left holds⟩
  obtain ⟨c, root, shares, support⟩ := (can A 1 fun _ => h).exists_shares
  exact ⟨c, root, shares, fun π => (em _).elim (support π) fun inner _ => label_eq_blank inner ▸ trivial⟩

theorem exists_shares_one (A : Formula G) : ∃ c, c [] = 1 ∧ A.Shares c :=
  have holds : A.Holds fun _ => True := by induction A <;> simp [Holds, *]
  (holds.exists_shares trivial).imp fun _ h => ⟨h.1, h.2.1⟩

end Formula
end KeysThatCompose.Logic
