import FunctionInversion.Background.Probability

/-!
# Reading a random function adaptively

The elements of `U` are points and those of `Y` are values. Most facts about a decision tree use only one property of
the set `S f` of points that it queries on `f`: this set is determined by the values of `f` on it. We call such a set
*adaptive*.
-/

noncomputable section
namespace FunctionInversion
open Finset

variable {U Y α β : Type}

/-! ## Sets that meet -/

/-- The two sets have a point in common. -/
abbrev Meets (A B : Finset U) : Prop := ¬Disjoint A B

theorem meets_comm {A B : Finset U} : Meets A B ↔ Meets B A := disjoint_comm.not

theorem Meets.mono {A B A' B' : Finset U} (h : Meets A B) (left : A ⊆ A') (right : B ⊆ B') : Meets A' B' :=
  mt (Disjoint.mono left right) h

/-! ## Adaptive sets -/

/-- `F f` is determined by the values of `f` on `S f`. -/
def DeterminedBy (S : (U → Y) → Finset U) (F : (U → Y) → α) : Prop :=
  ∀ f g, (∀ x ∈ S f, g x = f x) → F g = F f

/-- The set `S f` is determined by the values of `f` on it. -/
abbrev Adaptive (S : (U → Y) → Finset U) : Prop := DeterminedBy S S

variable {S S' : (U → Y) → Finset U} {F : (U → Y) → α}

theorem DeterminedBy.mono (h : DeterminedBy S F) (sub : ∀ f, S f ⊆ S' f) : DeterminedBy S' F :=
  fun f g agree => h f g fun x hx => agree x (sub f hx)

theorem DeterminedBy.comp (h : DeterminedBy S F) (φ : α → β) : DeterminedBy S fun f => φ (F f) :=
  fun f g agree => congrArg φ (h f g agree)

/-- **Fact 4.1.** Whether a decision tree queries a point of `V` does not depend on the values on `V`. -/
theorem Adaptive.meets_iff (h : Adaptive S) {V : Finset U} {f g : U → Y} (agree : ∀ x, x ∉ V → g x = f x) :
    Meets (S g) V ↔ Meets (S f) V := by
  refine not_congr ⟨fun miss => ?_, fun miss => ?_⟩
  · rwa [h g f fun x hx => (agree x (disjoint_left.1 miss hx)).symm]
  · rwa [h f g fun x hx => agree x (disjoint_left.1 miss hx)]

variable [DecidableEq U]

theorem DeterminedBy.on_update (h : DeterminedBy S F) {f : U → Y} {x : U} (unread : x ∉ S f) (y : Y) :
    F (Function.update f x y) = F f :=
  h _ _ fun z hz => Function.update_of_ne (fun e : z = x => unread (e ▸ hz)) _ _

/-- Whether a point is queried does not depend on its value. -/
theorem Adaptive.mem_update (h : Adaptive S) (f : U → Y) (x : U) (y : Y) :
    x ∈ S (Function.update f x y) ↔ x ∈ S f := by
  simpa [Meets] using h.meets_iff (V := {x}) (f := f) (g := Function.update f x y) fun z hz =>
    Function.update_of_ne (by simpa using hz) _ _

/-- Read `S`, and then a set that is chosen in the light of the answers. -/
theorem Adaptive.andThen (h : Adaptive S) (choice : DeterminedBy S F) {next : α → (U → Y) → Finset U}
    (h' : ∀ a, Adaptive (next a)) : Adaptive fun f => S f ∪ next (F f) f := fun f g agree => by
  have first := fun x hx => agree x (mem_union_left _ hx)
  simp only [h f g first, choice f g first, h' (F f) f g fun x hx => agree x (mem_union_right _ hx)]

theorem Adaptive.union (h : Adaptive S) (h' : Adaptive S') : Adaptive fun f => S f ∪ S' f :=
  h.andThen (F := fun _ => ()) (next := fun _ => S') (fun _ _ _ => rfl) fun _ => h'

theorem Adaptive.biUnion (s : Finset α) {A : α → (U → Y) → Finset U} (h : ∀ a, Adaptive (A a)) :
    Adaptive fun f => s.biUnion fun a => A a f := fun f g agree =>
  biUnion_congr rfl fun a ha => h a f g fun x hx => agree x (mem_biUnion.2 ⟨a, ha, hx⟩)

/-! ## Fixing some of the values

The function `C.piecewise f g` equals `f` on `C` and `g` elsewhere. For a uniform `g`, it is a uniform extension of the
restriction of `f` to `C`. -/

theorem DeterminedBy.on_piecewise (h : DeterminedBy S F) {C : Finset U} {f : U → Y} (sub : S f ⊆ C) (g : U → Y) :
    F (C.piecewise f g) = F f :=
  h _ _ fun _ hx => C.piecewise_eq_of_mem f g (sub hx)

/-- A partial assignment gives values to some of the points. The others are *free*. -/
def Assignment (U Y : Type) := U → Option Y

namespace Assignment

/-- The restriction of `f` to `C`. -/
def of (C : Finset U) (f : U → Y) : Assignment U Y := fun x => if x ∈ C then some (f x) else none

/-- The extension of `ρ` that takes the values of the free points from `g`. -/
def extend (ρ : Assignment U Y) (g : U → Y) : U → Y := fun x => (ρ x).getD (g x)

/-- The points that are not free. -/
def domain [Fintype U] (ρ : Assignment U Y) : Finset U := univ.filter fun x => (ρ x).isSome

@[simp] theorem extend_of (C : Finset U) (f g : U → Y) : (of C f).extend g = C.piecewise f g := by
  funext x
  by_cases hx : x ∈ C <;> simp [extend, of, hx]

@[simp] theorem domain_of [Fintype U] (C : Finset U) (f : U → Y) : (of C f).domain = C := by
  ext x
  by_cases hx : x ∈ C <;> simp [domain, of, hx]

theorem of_congr {C : Finset U} {f g : U → Y} (h : ∀ x ∈ C, g x = f x) : of C g = of C f := by
  funext x
  by_cases hx : x ∈ C <;> simp [of, hx, h]

omit [DecidableEq U] in
theorem extend_congr [Fintype U] (ρ : Assignment U Y) {g g' : U → Y} {x : U} (h : x ∉ ρ.domain → g' x = g x) :
    ρ.extend g' x = ρ.extend g x := by
  cases hx : ρ x <;> simp_all [extend, domain]

omit [DecidableEq U] in
theorem extend_of_free [Fintype U] (ρ : Assignment U Y) {x : U} (free : x ∉ ρ.domain) (g : U → Y) :
    ρ.extend g x = g x := by
  cases h : ρ x <;> simp_all [extend, domain]

end Assignment

/-- The answers of a decision tree are determined by the values that it reads. -/
theorem Adaptive.answers (h : Adaptive S) : DeterminedBy S fun f => Assignment.of (S f) f := fun f g agree => by
  simp only [h f g agree, Assignment.of_congr agree]

/-! ## Conditioning on the answers -/

variable [Finite U] [Finite Y] [Nonempty Y]

/-- The expectation of `φ` on a uniform function, given that it agrees with `f` on `S f`. -/
def given (S : (U → Y) → Finset U) (φ : (U → Y) → ℝ) (f : U → Y) : ℝ := 𝐄 g : U → Y, φ ((S f).piecewise f g)

theorem Adaptive.given_determined (h : Adaptive S) (φ : (U → Y) → ℝ) : DeterminedBy S (given S φ) :=
  fun f g agree => Law.ex_congr _ fun _ => by rw [h f g agree, piecewise_congr _ agree fun _ _ => rfl]

/-- Two independent uniform functions may exchange their values outside the set that is read from the first. -/
theorem Adaptive.ex_exchange (h : Adaptive S) (φ : (U → Y) → (U → Y) → ℝ) :
    𝐄 f : U → Y, 𝐄 g : U → Y, φ ((S f).piecewise f g) ((S f).piecewise g f) = 𝐄 f : U → Y, 𝐄 g : U → Y, φ f g := by
  have swap := ex_involution (fun w : (U → Y) × (U → Y) => ((S w.1).piecewise w.1 w.2, (S w.1).piecewise w.2 w.1))
    (fun w => by
      ext x <;> by_cases hx : x ∈ S w.1 <;> simp [h.on_piecewise (Subset.refl (S w.1)), hx])
    fun w => φ w.1 w.2
  simpa only [ex_unif_pair] using swap

/-- **Given the answers of a decision tree, the values at the unread points are still independent and uniform.** -/
theorem Adaptive.ex_piecewise (h : Adaptive S) (φ : (U → Y) → ℝ) :
    𝐄 f : U → Y, 𝐄 g : U → Y, φ ((S f).piecewise f g) = 𝐄 f : U → Y, φ f := by
  simpa only [Law.ex_const] using h.ex_exchange fun f _ => φ f

/-- A factor that is determined by the answers can be taken out of the conditional expectation. -/
theorem Adaptive.ex_mul_given (h : Adaptive S) {ψ : (U → Y) → ℝ} (known : DeterminedBy S ψ) (φ : (U → Y) → ℝ) :
    𝐄 f : U → Y, ψ f * given S φ f = 𝐄 f : U → Y, ψ f * φ f := by
  rw [← h.ex_piecewise fun f => ψ f * φ f]
  simp only [known.on_piecewise (Subset.refl _), Law.ex_const_mul, given]

/-- One step of a supermartingale: a new factor whose conditional expectation is at most 1. -/
theorem Adaptive.ex_mul_le (h : Adaptive S) {ψ φ : (U → Y) → ℝ} (known : DeterminedBy S ψ) (nonneg : ∀ f, 0 ≤ ψ f)
    (fair : ∀ f, 𝐄 g : U → Y, φ ((S f).piecewise f g) ≤ 1) : 𝐄 f : U → Y, ψ f * φ f ≤ 𝐄 f : U → Y, ψ f :=
  (h.ex_mul_given known φ).ge.trans (Law.ex_mono _ fun f => mul_le_of_le_one_right (nonneg f) (fair f))

/-- Two decision trees meet with the same probability on one uniform function as on two independent ones. -/
theorem Adaptive.pr_meets (h : Adaptive S) (h' : Adaptive S') :
    Pr[f : U → Y | Meets (S' f) (S f)] = 𝐄 f : U → Y, Pr[g : U → Y | Meets (S' g) (S f)] := by
  rw [← ex_ind, ← h.ex_piecewise]
  refine Law.ex_congr _ fun f => Law.pr_congr _ fun g => ?_
  rw [h.on_piecewise (Subset.refl _), h'.meets_iff (f := g) fun _ => piecewise_eq_of_notMem _ _ _]

end FunctionInversion
