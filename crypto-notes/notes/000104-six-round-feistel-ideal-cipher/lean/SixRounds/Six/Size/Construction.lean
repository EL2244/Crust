import SixRounds.Six.Chains

/-!
# The chains that the closure rules can create

This is Section 15.1. Let `B` be the set of points that the real world uses. We list the chains that the rules (Length) and
(Meet) can create from it when nothing happens by accident. Their points, together with `B`, form the set `closure F B`.

Every definition has a direction `d` and a key `k`, and replacing `d` by `!d` gives its mirror image. A chain is given by its
two middle words `x₃` and `x₄`. The letter `bⱼ` stands for the input of a point of `B` in round `j`.
-/

noncomputable section
namespace SixRounds.Six.Size
open Cryptography Complexity

variable {K W : Type}

/-- The point with the key `k` and the input `x` in the `j`-th round, counted in the direction `d`. -/
def pt (d : Bool) (k : K) (j : ℕ) (x : W) : Point K W := (nthRound d j, k, x)

section
variable (d : Bool) (k : K) (x : W)

@[simp] theorem pt_not_one : pt (!d) k 1 x = pt d k 6 x := by cases d <;> rfl
@[simp] theorem pt_not_two : pt (!d) k 2 x = pt d k 5 x := by cases d <;> rfl
@[simp] theorem pt_not_three : pt (!d) k 3 x = pt d k 4 x := by cases d <;> rfl
@[simp] theorem pt_not_four : pt (!d) k 4 x = pt d k 3 x := by cases d <;> rfl
@[simp] theorem pt_not_five : pt (!d) k 5 x = pt d k 2 x := by cases d <;> rfl
@[simp] theorem pt_not_six : pt (!d) k 6 x = pt d k 1 x := by cases d <;> rfl

@[simp] theorem pt_inj {i j : ℕ} (y : W) (hi : 1 ≤ i ∧ i ≤ 6) (hj : 1 ≤ j ∧ j ≤ 6) : pt d k i x = pt d k j y ↔ i = j ∧ x = y := by
  simp [pt, nthRound_eq_iff hi hj]

end

variable [AddCommGroup W] (F : Point K W → W) (B : Set (Point K W)) (d : Bool) (k : K)

/-- The word `x` of round 3 leads, through the point `b` of `B` in the adjacent round `i`, to a word of round `j` that can be in
the table for another reason: it is in `B`, or another pair of points of `B` leads to it. -/
def Joins (i j : ℕ) (x b : W) : Prop :=
  pt d k i b ∈ B ∧ (pt d k j (x + F (pt d k i b)) ∈ B ∨
    ∃ b₃ b', pt d k 3 b₃ ∈ B ∧ pt d k i b' ∈ B ∧ b' ≠ b ∧ x + F (pt d k i b) = b₃ + F (pt d k i b'))

/-- A possible solution of the equations of the rule (Meet). These triples form the paper's set `𝒯₃`. -/
def Triple (x b₂ b₄ : W) : Prop := Joins F B d k 2 1 x b₂ ∧ Joins F B d k 4 5 x b₄

/-- The new inputs of round 3 that `B` determines, by the rule (Meet) or by a chain in the rounds 4, 5 and 6. -/
def Y₃ (x : W) : Prop :=
  pt d k 3 x ∉ B ∧ ((∃ b₂ b₄, Triple F B d k x b₂ b₄) ∨ ∃ b₄, pt d k 4 b₄ ∈ B ∧ Joins F B (!d) k 2 1 b₄ (x + F (pt d k 4 b₄)))

/-- Class 0: both middle points are in `B`, and the pair is not isolated. This takes the place of the paper's set `𝒢`. -/
def Class₀ (b₃ b₄ : W) : Prop := pt d k 3 b₃ ∈ B ∧ pt d k 4 b₄ ∈ B ∧ (Joins F B d k 4 5 b₃ b₄ ∨ Joins F B (!d) k 4 5 b₄ b₃)

/-- The inputs of round 5 that `B` determines. -/
def X₅ (x : W) : Prop := pt d k 5 x ∈ B ∨ ∃ b₃ b₄, Class₀ F B d k b₃ b₄ ∧ x = b₃ + F (pt d k 4 b₄)

/-- The inputs of round 1 that `B` determines. -/
def X₁ (x : W) : Prop :=
  pt d k 1 x ∈ B ∨ ∃ b₂ b₃, pt d k 2 b₂ ∈ B ∧ pt d k 3 b₃ ∈ B ∧
    (pt d k 4 (b₂ + F (pt d k 3 b₃)) ∈ B ∨ Y₃ F B (!d) k (b₂ + F (pt d k 3 b₃))) ∧ x = b₃ + F (pt d k 2 b₂)

/-- Class 1: a new point of round 3 makes three in a row with the rounds 4 and 5. -/
def Class₁ (x b₄ : W) : Prop := Y₃ F B d k x ∧ pt d k 4 b₄ ∈ B ∧ X₅ F B d k (x + F (pt d k 4 b₄))

/-- Class 2: a new point of round 3 makes three in a row with the rounds 2 and 1. -/
def Class₂ (x b₂ : W) : Prop := Y₃ F B d k x ∧ pt d k 2 b₂ ∈ B ∧ X₁ F B d k (x + F (pt d k 2 b₂))

/-- Class 3: a point of `B` joins round 2 of a chain of class 1 to round 4 of a chain of class 2. -/
def Class₃ (x b₂ b₃ b₄ : W) : Prop :=
  Class₁ F B d k x b₄ ∧ Class₂ F B d k x b₂ ∧ pt d k 3 b₃ ∈ B ∧ F (pt d k 3 b₃) = b₂ + b₄

/-- The chains of the classes 2 and 3, by their middle words. -/
def Class₂₃ (x₃ x₄ : W) : Prop :=
  ∃ x b₂, Class₂ F B d k x b₂ ∧ x₄ = b₂ + F (pt d k 3 x) ∧ (x₃ = x ∨ ∃ b₄, Class₃ F B d k x b₂ x₃ b₄)

/-- The chains of the classes 1, 2' and 3'. They bring the inputs of round 2 that `B` does not determine. -/
def Opens (x₃ x₄ : W) : Prop := Class₁ F B d k x₃ x₄ ∨ Class₂₃ F B (!d) k x₄ x₃

/-- The chains of all seven classes. -/
def Selected (x₃ x₄ : W) : Prop := Class₀ F B d k x₃ x₄ ∨ Opens F B d k x₃ x₄ ∨ Opens F B (!d) k x₄ x₃

/-- The inputs of the closure in round 3. -/
def In₃ (x : W) : Prop := (pt d k 3 x ∈ B ∨ Y₃ F B d k x) ∨ ∃ y b₅, Class₂ F B (!d) k y b₅ ∧ x = b₅ + F (pt d k 4 y)

/-- The inputs of the closure in round 2. -/
def In₂ (x : W) : Prop := X₅ F B (!d) k x ∨ ∃ x₃ x₄, Opens F B d k x₃ x₄ ∧ x = x₄ + F (pt d k 3 x₃)

/-- The inputs of the closure in round 1. -/
def In₁ (x : W) : Prop := pt d k 1 x ∈ B ∨ ∃ x₃ x₄, Selected F B d k x₃ x₄ ∧ x = x₃ + F (pt d k 2 (x₄ + F (pt d k 3 x₃)))

/-- The points of `B`, the new points of the middle rounds, and the points of the selected chains. -/
def closure : Set (Point K W) :=
  {p | ∃ d, p.1 = nthRound d 1 ∧ In₁ F B d p.2.1 p.input ∨ p.1 = nthRound d 2 ∧ In₂ F B d p.2.1 p.input ∨
    p.1 = nthRound d 3 ∧ In₃ F B d p.2.1 p.input}

variable {F B d k} {x x₃ x₄ b₂ b₃ b₄ : W}

theorem mem₁ : pt d k 1 x ∈ closure F B ↔ In₁ F B d k x := by cases d <;> simp [closure, pt, nthRound_eq_iff]
theorem mem₂ : pt d k 2 x ∈ closure F B ↔ In₂ F B d k x := by cases d <;> simp [closure, pt, nthRound_eq_iff]
theorem mem₃ : pt d k 3 x ∈ closure F B ↔ In₃ F B d k x := by cases d <;> simp [closure, pt, nthRound_eq_iff]

theorem subset_closure : B ⊆ closure F B := by
  rintro ⟨i, k, x⟩ h
  obtain ⟨d, rfl | rfl | rfl⟩ : ∃ d, i = nthRound d 1 ∨ i = nthRound d 2 ∨ i = nthRound d 3 := by clear h; revert i; decide
  exacts [mem₁.2 (.inl h), mem₂.2 (.inl (.inl (by rwa [pt_not_five]))), mem₃.2 (.inl (.inl h))]

theorem Class₀.mirror (h : Class₀ F B d k b₃ b₄) : Class₀ F B (!d) k b₄ b₃ := by
  simpa [Class₀] using And.intro h.2.1 (And.intro h.1 h.2.2.symm)

theorem Selected.mirror (h : Selected F B d k x₃ x₄) : Selected F B (!d) k x₄ x₃ :=
  h.imp Class₀.mirror fun h => by simpa using h.symm

theorem Selected.of_mirror (h : Selected F B (!d) k x₄ x₃) : Selected F B d k x₃ x₄ := by simpa using h.mirror

/-! ## Properties of the sets that `B` determines (Lemma 15.2) -/

/-- A pair of points of `B` that leads into `X₅` has class 0. -/
theorem X₅.class₀ (h : X₅ F B d k (b₃ + F (pt d k 4 b₄))) (h₃ : pt d k 3 b₃ ∈ B) (h₄ : pt d k 4 b₄ ∈ B) :
    Class₀ F B d k b₃ b₄ := by
  obtain h | ⟨b₃', b₄', h, eq⟩ := h
  · exact ⟨h₃, h₄, .inl ⟨h₄, .inl h⟩⟩
  obtain rfl | ne := eq_or_ne b₄' b₄
  · rwa [add_right_cancel eq]
  · exact ⟨h₃, h₄, .inl ⟨h₄, .inr ⟨b₃', b₄', h.1, h.2.1, ne, eq⟩⟩⟩

theorem X₅.joins (h : X₅ F B d k (x + F (pt d k 4 b₄))) (new : pt d k 3 x ∉ B) (h₄ : pt d k 4 b₄ ∈ B) :
    Joins F B d k 4 5 x b₄ := by
  refine ⟨h₄, h.imp_right fun ⟨b₃, b₄', h₀, eq⟩ => ⟨b₃, b₄', h₀.1, h₀.2.1, ?_, eq⟩⟩
  rintro rfl
  exact new (add_right_cancel eq ▸ h₀.1)

theorem X₁.joins (h : X₁ F B d k (x + F (pt d k 2 b₂))) (new : pt d k 3 x ∉ B) (h₂ : pt d k 2 b₂ ∈ B) :
    Joins F B d k 2 1 x b₂ := by
  refine ⟨h₂, h.imp_right fun ⟨b₂', b₃, h₂, h₃, _, eq⟩ => ⟨b₃, b₂', h₃, h₂, ?_, eq⟩⟩
  rintro rfl
  exact new (add_right_cancel eq ▸ h₃)

variable [Module F2 W]

attribute [scoped simp] add_add_cancel_right

/-- A pair of points of `B` that leads into `X₁` goes on into round 4. -/
theorem X₁.fourth (h : X₁ F B d k (b₃ + F (pt d k 2 b₂))) (h₂ : pt d k 2 b₂ ∈ B) (h₃ : pt d k 3 b₃ ∈ B) :
    pt d k 4 (b₂ + F (pt d k 3 b₃)) ∈ B ∨ Y₃ F B (!d) k (b₂ + F (pt d k 3 b₃)) := by
  by_cases joins : Joins F B d k 2 1 b₃ b₂
  · exact or_iff_not_imp_left.2 fun new => ⟨by simpa, .inr ⟨b₃, by simpa, by simpa⟩⟩
  obtain h | ⟨b₂', b₃', h₂', h₃', h, eq⟩ := h
  · exact absurd ⟨h₂, .inl h⟩ joins
  obtain rfl | ne := eq_or_ne b₂' b₂
  · rwa [add_right_cancel eq]
  · exact absurd ⟨h₂, .inr ⟨b₃', b₂', h₃', h₂', ne, eq⟩⟩ joins

/-! ## The selected chains lie in the closure -/

omit [Module F2 W] in
theorem Selected.mem₁ (h : Selected F B d k x₃ x₄) : pt d k 1 (x₃ + F (pt d k 2 (x₄ + F (pt d k 3 x₃)))) ∈ closure F B :=
  Size.mem₁.2 (.inr ⟨x₃, x₄, h, rfl⟩)

theorem Selected.mem₂ (h : Selected F B d k x₃ x₄) : pt d k 2 (x₄ + F (pt d k 3 x₃)) ∈ closure F B := by
  rw [Size.mem₂]
  obtain h | h | h | h := h
  · exact .inl (.inr ⟨x₄, x₃, h.mirror, by simp⟩)
  · exact .inr ⟨x₃, x₄, h, rfl⟩
  · exact .inl (by simpa using h.2.2)
  rw [Bool.not_not] at h
  obtain ⟨x, b₂, h₂, rfl, rfl | ⟨b₄, h₁, -, -, eq⟩⟩ := h
  · exact .inl (.inl (by simpa using h₂.2.1))
  · exact .inr ⟨x, b₄, .inl h₁, by xor [eq]⟩

omit [Module F2 W] in
theorem Selected.mem₃ (h : Selected F B d k x₃ x₄) : pt d k 3 x₃ ∈ closure F B := by
  rw [Size.mem₃]
  obtain h | (h | ⟨y, b₅, h, eq, -⟩) | h | h := h
  · exact .inl (.inl h.1)
  · exact .inl (.inr h.1)
  · exact .inr ⟨y, b₅, h, by simpa using eq⟩
  · exact .inl (.inl (by simpa using h.2.1))
  rw [Bool.not_not] at h
  obtain ⟨x, b₂, h₂, -, rfl | ⟨b₄, h₃⟩⟩ := h
  exacts [.inl (.inr h₂.1), .inl (.inl h₃.2.2.1)]

omit [Module F2 W] in
theorem Selected.mem₄ (h : Selected F B d k x₃ x₄) : pt d k 4 x₄ ∈ closure F B := by simpa using h.mirror.mem₃

end SixRounds.Six.Size
