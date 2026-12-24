import SixRounds.Six.Size.Closure
import SixRounds.Six.Hidden

/-!
# Barring coincidences, the closure is closed

The classes of chains depend only on the values of `F` on `B`. So once these values are revealed, every input in the closure
is given by an expression that is fixed in advance. If there is no coincidence among these expressions, then nothing in the
closure happens by accident.
-/

noncomputable section
namespace SixRounds.Six.Size
open Cryptography Complexity

open Classical

variable {K W : Type} [AddCommGroup W] {F F₀ : Point K W → W} {B : Set (Point K W)} {d : Bool} {k : K} {x₃ x₄ : W}

private theorem and_congr_eq {a a' b b' : Prop} (ha : a = a') (hb : a' → b = b') : (a ∧ b) = (a' ∧ b') := by grind

attribute [local congr] and_congr_eq in
/-- The sets that `B` determines depend only on the values on `B`. -/
theorem classes_congr (same : ∀ p ∈ B, F p = F₀ p) :
    Y₃ F B = Y₃ F₀ B ∧ X₅ F B = X₅ F₀ B ∧ Class₀ F B = Class₀ F₀ B ∧ Class₁ F B = Class₁ F₀ B ∧ Class₂ F B = Class₂ F₀ B ∧
      Class₃ F B = Class₃ F₀ B := by
  have joins : Joins F B = Joins F₀ B := by ext; simp +contextual only [Joins, same]
  have y₃ : Y₃ F B = Y₃ F₀ B := by ext; simp +contextual only [Y₃, Triple, joins, same]
  have c₀ : Class₀ F B = Class₀ F₀ B := by ext; simp only [Class₀, joins]
  have x₅ : X₅ F B = X₅ F₀ B := by ext; simp +contextual only [X₅, Class₀, joins, same]
  have x₁ : X₁ F B = X₁ F₀ B := by ext; simp +contextual only [X₁, y₃, same]
  have c₁ : Class₁ F B = Class₁ F₀ B := by ext; simp +contextual only [Class₁, y₃, x₅, same]
  have c₂ : Class₂ F B = Class₂ F₀ B := by ext; simp +contextual only [Class₂, y₃, x₁, same]
  exact ⟨y₃, x₅, c₀, c₁, c₂, by ext; simp +contextual only [Class₃, c₁, c₂, same]⟩

variable (F₀ B d k x₃ x₄) in
/-- The middle words of a chain are given by two expressions that select a chain whatever `F` is outside `B`. -/
def Expressible : Prop :=
  ∃ e₃ e₄ : Expr K W, e₃.val F₀ = x₃ ∧ e₄.val F₀ = x₄ ∧ ∀ F, (∀ p ∈ B, F p = F₀ p) →
    e₃.ReadsIn F (closure F B) ∧ e₄.ReadsIn F (closure F B) ∧ Selected F B d k (e₃.val F) (e₄.val F)

theorem Opens.expressible (h : Opens F₀ B d k x₃ x₄) : Expressible F₀ B d k x₃ x₄ := by
  obtain h | ⟨y, b₅, h₂, rfl, h⟩ := h
  · exact ⟨.word x₃, .word x₄, rfl, rfl, fun F same => ⟨trivial, trivial, .inr (.inl (.inl ((classes_congr same).2.2.2.1 ▸ h)))⟩⟩
  refine ⟨.add (.word b₅) (.call (nthRound (!d) 3) k (.word y)), .word x₄, rfl, rfl, fun F same => ?_⟩
  obtain ⟨-, -, -, -, c₂, c₃⟩ := classes_congr same
  rw [← c₂] at h₂
  rw [← c₃] at h
  exact ⟨⟨trivial, trivial, mem₃.2 (.inl (.inr h₂.1))⟩, trivial, .inr (.inl (.inr ⟨y, b₅, h₂, rfl, h⟩))⟩

theorem Selected.expressible (h : Selected F₀ B d k x₃ x₄) : Expressible F₀ B d k x₃ x₄ := by
  obtain h | h | h := h
  · exact ⟨.word x₃, .word x₄, rfl, rfl, fun F same => ⟨trivial, trivial, .inl ((classes_congr same).2.2.1 ▸ h)⟩⟩
  · exact h.expressible
  obtain ⟨e₄, e₃, v₄, v₃, h⟩ := h.expressible
  exact ⟨e₃, e₄, v₃, v₄, fun F same => ⟨(h F same).2.1, (h F same).1, (h F same).2.2.of_mirror⟩⟩

variable [Module F2 W]

/-- Every input in the closure is given by an expression, which is a word if `B` determines the input. -/
theorem exists_expr {u : Point K W} (hu : u ∈ closure F₀ B) : ∃ e : Expr K W, e.val F₀ = u.input ∧
    (∀ F, (∀ p ∈ B, F p = F₀ p) → (Expr.call u.1 u.2.1 e).ReadsIn F (closure F B)) ∧
    ((∀ F, (∀ p ∈ B, F p = F₀ p) → u ∈ closure F B) → e = .word u.input) := by
  by_cases fixed : ∀ F, (∀ p ∈ B, F p = F₀ p) → u ∈ closure F B
  · exact ⟨.word u.input, rfl, fun F same => ⟨trivial, fixed F same⟩, fun _ => rfl⟩
  have new : u ∉ B := fun h => fixed fun _ _ => subset_closure h
  obtain ⟨i, k, x⟩ := u
  obtain ⟨d, hu⟩ := hu
  dsimp only [Point.input] at hu
  obtain ⟨rfl, h | ⟨x₃, x₄, h, rfl⟩⟩ | ⟨rfl, h | ⟨x₃, x₄, h, rfl⟩⟩ | ⟨rfl, (h | h) | ⟨y, b₅, h, rfl⟩⟩ := hu
  · exact absurd h new
  · obtain ⟨e₃, e₄, rfl, rfl, always⟩ := h.expressible
    refine ⟨e₃.add (.call (nthRound d 2) k (e₄.add (.call (nthRound d 3) k e₃))), rfl, fun F same => ?_, (absurd · fixed)⟩
    obtain ⟨r₃, r₄, sel⟩ := always F same
    exact ⟨⟨r₃, ⟨r₄, r₃, sel.mem₃⟩, sel.mem₂⟩, sel.mem₁⟩
  · exact absurd (fun F same => mem₂.2 (.inl ((classes_congr same).2.1 ▸ h))) fixed
  · obtain ⟨e₃, e₄, rfl, rfl, always⟩ := h.expressible
    refine ⟨e₄.add (.call (nthRound d 3) k e₃), rfl, fun F same => ?_, (absurd · fixed)⟩
    obtain ⟨r₃, r₄, sel⟩ := always F same
    exact ⟨⟨r₄, r₃, sel.mem₃⟩, sel.mem₂⟩
  · exact absurd h new
  · exact absurd (fun F same => mem₃.2 (.inl (.inr ((classes_congr same).1 ▸ h)))) fixed
  · obtain ⟨e₃, e₄, v₃, -, h⟩ := Opens.expressible (.inr ⟨y, b₅, h, rfl, .inl rfl⟩)
    exact ⟨e₃, by simpa using v₃, fun F same => ⟨(h F same).1, (h F same).2.2.mem₃⟩, (absurd · fixed)⟩

variable (F₀ B) in
/-- The closure is closed if there is no coincidence among certain calls, which read only points of the closure. -/
theorem exists_calls [Finite K] [Finite W] : ∃ calls : Set (Point K (Expr K W)), calls.Finite ∧
    (∀ F, (∀ p ∈ B, F p = F₀ p) → ∀ p ∈ calls, (Expr.call p.1 p.2.1 p.input).ReadsIn F (closure F B)) ∧
    ∀ R more, (∀ δ : Point K W → F2, (∀ p ∈ B, δ p = 0) → Keeps F₀ R δ) → calls ⊆ more → NoCoincidence F₀ R more →
      Closed F₀ (closure F₀ B) := by
  have : Nonempty (Expr K W) := ⟨.word 0⟩
  choose! e val reads word using fun u => exists_expr (F₀ := F₀) (B := B) (u := u)
  refine ⟨(fun u => (u.1, u.2.1, e u)) '' closure F₀ B, (Set.toFinite _).image _,
    fun F same => Set.forall_mem_image.2 fun u hu => reads u hu F same, fun R more keeps sub rare => ?_⟩
  have rare (r) := rare (outVars B · r) (keeps _ fun p hp => congrFun (outVars_eq_zero.2 hp) r)
  have input {u} (hu : u ∈ closure F₀ B) : e u ∈ components more := .inr ⟨_, sub ⟨u, hu, rfl⟩, .inl rfl⟩
  have output {u} (hu : u ∈ closure F₀ B) : .call u.1 u.2.1 (e u) ∈ components more := .inr ⟨_, sub ⟨u, hu, rfl⟩, .inr rfl⟩
  have fixed {u} (h : ∀ F, (∀ p ∈ B, F p = F₀ p) → u ∈ closure F B) : (fun r => (e u).change F₀ (outVars B · r)) = 0 := by
    rw [word u (h F₀ fun _ _ => rfl) h]; rfl
  refine Generic.closed (vars := fun u r => (e u).change F₀ (outVars B · r))
    ⟨fun h => fixed fun _ _ => subset_closure h, fun h => fixed fun F same => mem₃.2 (.inl (.inr ((classes_congr same).1 ▸ h))),
      fun {u v w} hu hv hw eq => funext fun r => ?_, fun {u v u' v'} hu hv hu' hv' eq => funext fun r => ?_⟩
  · simpa [val v hv] using rare r _ (input hw) _ (.inl rfl) _ (input hu) _ (output hv)
      (by simpa [val u hu, val v hv, val w hw] using eq)
  · simpa [val v hv, val v' hv'] using rare r _ (input hu) _ (output hv) _ (input hu') _ (output hv')
      (by simpa [val u hu, val v hv, val u' hu', val v' hv'] using eq)

/-- Once the values on `B` and no others have been revealed, only a coincidence can keep the closure from being closed. -/
theorem atMost_not_closed [Finite K] [Finite W] {S : (Point K W → W) → Set (Point K W)} {R : List (Expr K W)}
    {X : (Point K W → W) → Prop} (same : ∀ F F', X F → X F' → ∀ p ∈ B, F p = F' p)
    (keeps : ∀ F, X F → ∀ δ : Point K W → F2, (∀ p ∈ B, δ p = 0) → Keeps F R δ) (within : ∀ F, X F → closure F B ⊆ S F)
    (bad : ∀ F, X F → ¬Closed F (closure F B)) : AtMost S R X 0 := by
  choose calls finite reads closed using fun F₀ => exists_calls F₀ B
  refine .generic (⋃ F ∈ {F | X F}, calls F) ((Set.toFinite _).biUnion fun F _ => finite F) (fun F hF p hp => ?_)
    (.trivial le_rfl fun F ⟨hF, rare⟩ => absurd (closed F R _ (keeps F hF) (Set.subset_biUnion_of_mem hF) rare) (bad F hF))
  obtain ⟨F₀, h₀, hp⟩ := Set.mem_iUnion₂.1 hp
  have mono (e : Expr K W) : e.ReadsIn F (closure F B) → e.ReadsIn F (S F) := by
    induction e with
    | word => exact id
    | add _ _ ha hb => exact And.imp ha hb
    | call _ _ _ ha => exact And.imp ha (within F hF ·)
  exact mono _ (reads F₀ F (same F F₀ hF h₀) p hp)

end SixRounds.Six.Size
