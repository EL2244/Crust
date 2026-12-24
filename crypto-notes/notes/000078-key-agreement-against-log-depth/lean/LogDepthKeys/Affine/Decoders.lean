import LogDepthKeys.Affine.Replacement

/-!
# Replacements with a decoder

After one message has been encoded, the next sender needs labels of everything that it takes to decode it. So from now
on we keep track of how many new labels a replacement has, and of how the old values are computed from them. This file
has the rules for putting such replacements in series and side by side.
-/

noncomputable section

namespace LogDepthKeys

open Complexity

variable {Y ι κ τ : Type} {S S' : Set (Y → F2)} {n n' : ℕ}

/-- The quantities of depth at most `d` in `A`. For `d = 0` these are the members of `A` and the constants. -/
def formulas (A : Set (Y → F2)) (d : ℕ) : Set (Y → F2) := {f | HasDepth A d f}

/-- The values that are sent at the state `y`, if the choice there is `a y`. Our states include all inputs and coins,
even those of later messages, so that the values sent are quantities like any other. -/
def sent (a : Y → ι → Y → F2) (y : Y) (i : ι) : F2 := a y i y

/-- After padding, the old values are among the new ones. -/
theorem sent_of_pad {A : ι → Submodule F2 (Y → F2)} {B : κ → Submodule F2 (Y → F2)} {e : ι ↪ κ}
    {he : ∀ i, A i ≤ B (e i)} {a : Y → ι → Y → F2} {b : Y → κ → Y → F2}
    (h : ∀ y, (Replacement.pad e he).rel (a y) (b y)) : sent a = fun y i => sent b y (e i) :=
  funext fun y => funext fun i => (congrFun ((h y).2.2 i) y).symm

/-- Replacements side by side, whose new lists may have different lengths. -/
def Replacement.sigma {κ : τ → Type} {A : τ → ι → Submodule F2 (Y → F2)} {B : ∀ t, κ t → Submodule F2 (Y → F2)}
    (R : ∀ t, Replacement (A t) (B t)) : Replacement (fun p : τ × ι => A p.1 p.2) fun p : Σ t, κ t => B p.1 p.2 where
  rel a b := ∀ t, (R t).rel (fun i => a (t, i)) fun j => b ⟨t, j⟩
  mem_old h p := (R p.1).mem_old (h p.1) p.2
  mem_new h p := (R p.1).mem_new (h p.1) p.2
  total a ha := by
    choose b h using fun t => (R t).total (fun i => a (t, i)) fun i => ha (t, i)
    exact ⟨fun p => b p.1 p.2, h⟩
  add h h' t := (R t).add (h t) (h' t)
  correct h y zero p := (R p.1).correct (h p.1) y (fun j => zero ⟨p.1, j⟩) p.2
  hides h y a' ha' same := by
    choose b' h' same using fun t =>
      (R t).hides (h t) y (fun i => a' (t, i)) (fun i => ha' (t, i)) fun i => same (t, i)
    exact ⟨fun p => b' p.1 p.2, h', fun p => same p.1 p.2⟩

/-- A choice of one function from each `A i` has a private replacement by at most `n` labels of members of `S`. However
the choices are made, `decodes new old` holds for the old values and for any set `new` that contains the new ones. -/
def ReplacedBy (A : ι → Submodule F2 (Y → F2)) (S : Set (Y → F2)) (n : ℕ)
    (decodes : Set (Y → F2) → (Y → ι → F2) → Prop) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (φ : κ → Y → F2) (R : Replacement A fun j => label (φ j)),
    Fintype.card κ ≤ n ∧ (∀ j, φ j ∈ S) ∧
      ∀ a b new, (∀ y, R.rel (a y) (b y)) → (∀ j, (fun y => sent b y j) ∈ new) → decodes new (sent a)

namespace ReplacedBy

variable {A : ι → Submodule F2 (Y → F2)} {decodes decodes' : Set (Y → F2) → (Y → ι → F2) → Prop}

theorem mono (h : ReplacedBy A S n decodes) (hS : S ⊆ S') (hn : n ≤ n')
    (weaker : ∀ new old, decodes new old → decodes' new old) : ReplacedBy A S' n' decodes' :=
  let ⟨κ, _, φ, R, few, mem, decode⟩ := h
  ⟨κ, _, φ, R, few.trans hn, fun j => hS (mem j), fun a b new hab hnew => weaker _ _ (decode a b new hab hnew)⟩

/-- Labels may be sent as they are. -/
theorem refl [Fintype ι] {ψ : ι → Y → F2} (h : ∀ i, ψ i ∈ S) :
    ReplacedBy (fun i => label (ψ i)) S (Fintype.card ι) fun new old => ∀ i, (fun y => old y i) ∈ new :=
  ⟨ι, _, ψ, .pad (.refl ι) fun _ => le_rfl, le_rfl, h, fun a b new hab hnew => by rwa [sent_of_pad hab]⟩

/-- A given replacement comes first. -/
theorem after {B : κ → Submodule F2 (Y → F2)} {inner : Set (Y → F2) → (Y → κ → F2) → Prop} (R : Replacement A B)
    (h : ReplacedBy B S n inner) (hn : n ≤ n')
    (outer : ∀ a b new, (∀ y, R.rel (a y) (b y)) → inner new (sent b) → decodes new (sent a)) :
    ReplacedBy A S n' decodes := by
  obtain ⟨μ, _, φ, R', few, mem, decode⟩ := h
  refine ⟨μ, _, φ, R.trans R', few.trans hn, mem, fun a c new (hac : ∀ y, ∃ b, _ ∧ _) hnew => ?_⟩
  choose b hab hbc using hac
  exact outer a b new hab (decode b c new hbc hnew)

/-- The new labels are replaced in turn. -/
theorem trans {yields : Set (Y → F2) → Set (Y → F2) → Prop} (h : ReplacedBy A S n decodes)
    (h' : ∀ (κ : Type) [Fintype κ] (φ : κ → Y → F2), Fintype.card κ ≤ n → (∀ j, φ j ∈ S) →
      ReplacedBy (fun j => label (φ j)) S' n' fun new middle => yields new (bitsOf middle)) :
    ReplacedBy A S' n' fun new old => ∃ middle, yields new middle ∧ decodes middle old :=
  let ⟨κ, _, φ, R, few, mem, decode⟩ := h
  (h' κ φ few mem).after R le_rfl fun a b _ hab hb => ⟨_, hb, decode a b _ hab (mem_bitsOf _)⟩

/-- Replacements side by side. -/
theorem pi [Fintype τ] {A : τ → ι → Submodule F2 (Y → F2)} {decodes : τ → Set (Y → F2) → (Y → ι → F2) → Prop}
    (h : ∀ t, ReplacedBy (A t) S n (decodes t)) :
    ReplacedBy (fun p : τ × ι => A p.1 p.2) S (Fintype.card τ * n) fun new old =>
      ∀ t, decodes t new fun y i => old y (t, i) := by
  choose κ _ φ R few mem decode using h
  refine ⟨Σ t, κ t, inferInstance, fun p => φ p.1 p.2, .sigma R, ?_, fun p => mem p.1 p.2, fun a b new hab hnew t =>
    decode t (fun y i => a y (t, i)) (fun y j => b y ⟨t, j⟩) new (fun y => hab y t) fun j => hnew ⟨t, j⟩⟩
  simpa using Finset.sum_le_sum (s := .univ) fun t _ => few t

/-- Each function is replaced on its own. -/
theorem each [Fintype ι] {decodes : ι → Set (Y → F2) → (Y → F2) → Prop}
    (h : ∀ i, ReplacedBy (fun _ : Unit => A i) S n fun new old => decodes i new fun y => old y ()) :
    ReplacedBy A S (Fintype.card ι * n) fun new old => ∀ i, decodes i new fun y => old y i :=
  (pi h).after (.pad (.sectL ι ()) fun _ => le_rfl) le_rfl fun a b _ hab hb => by rwa [sent_of_pad hab]

/-- Labels are sorted into classes and replaced in batches. One batch of each class may have to be padded. -/
theorem of_batches {Class Q : Type} [Fintype ι] [Fintype Class] [Fintype Q] [Nonempty Q] {ψ : ι → Y → F2}
    {decodes : Set (Y → F2) → (Y → F2) → Prop} {rate : ℕ} (members : Class → Set (Y → F2))
    (nonempty : ∀ v, (members v).Nonempty) (sorted : ∀ i, ∃ v, ψ i ∈ members v)
    (batch : ∀ v (φ : Q → Y → F2), (∀ o, φ o ∈ members v) →
      ReplacedBy (fun o => label (φ o)) S (Fintype.card Q * rate) fun new old => ∀ o, decodes new fun y => old y o) :
    ReplacedBy (fun i => label (ψ i)) S ((Fintype.card ι + Fintype.card Class * Fintype.card Q) * rate) fun new old =>
      ∀ i, decodes new fun y => old y i := by
  choose kind sorted using sorted
  obtain ⟨τ, _, v, e, few, hv⟩ := exists_batches kind Q
  let padded := Function.extend e ψ fun p => (nonempty (v p.1)).some
  have same (i) : padded (e i) = ψ i := e.injective.extend_apply _ _ i
  have mem (p) : padded p ∈ members (v p.1) := by
    by_cases hp : ∃ i, e i = p
    · obtain ⟨i, rfl⟩ := hp
      rw [same, hv]
      exact sorted i
    · simpa only [padded, Function.extend_apply' _ _ p hp] using (nonempty _).some_mem
  refine (pi fun t => batch (v t) (fun o => padded (t, o)) fun o => mem (t, o)).after
    (.pad e fun i => (congrArg label (same i)).ge) ?_ fun a b _ hab hb i => ?_
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right rate few
  · rw [sent_of_pad hab]
    exact hb (e i).1 (e i).2

end ReplacedBy

end LogDepthKeys
