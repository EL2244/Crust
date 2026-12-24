import KeysThatCompose.Counting.Parking
import KeysThatCompose.Counting.RunningTime.Tokens

/-! # The derivation of the parking lemma is written down in polynomial time -/

noncomputable section
namespace KeysThatCompose.Counting
open Complexity Cryptography Derivations

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {ι F G X S : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (F a)]
  [∀ a, Coded (G a)] [∀ a, Coded (X a)] [∀ a, Coded (S a)] [∀ a, Field (F a)] [∀ a, Fintype (F a)] {size t : α → ℕ}
  {x : ∀ a, X a} {i : ∀ a, ι a}

/-! ## Palettes -/

/-- The fields have polynomial size, and one can compute in them. -/
structure PPalette (e : α → Tree) (π : ∀ a, Palette (F a) (size a)) : Prop where
  listed : Listed e F
  field : PField e F
  color : PTime (ext e fun _ => ℕ) fun p => (π p.1).color p.2
  θ : PTime (ext e F) fun p => (π p.1).θ p.2

variable {π : ∀ a, Palette (F a) (size a)}

theorem PPalette.pull (h : PPalette e π) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PPalette e' fun a => π (φ a) :=
  ⟨h.listed.pull φ hφ, h.field.pull φ hφ, h.color.pull _ (hφ.ext_map fun _ => ℕ), h.θ.pull _ (hφ.ext_map F)⟩

@[ptime] theorem PPalette.ptime_color (h : PPalette e π) (ht : PTime e t) : PTime e fun a => (π a).color (t a) :=
  h.color.pull (fun a => ⟨a, t a⟩) (PTime.ptree_ext (ι := fun _ => ℕ) ht)

/-! ## Deductions -/

structure PDeduction (e : α → Tree) (d : ∀ a, Deduction (ι a) (G a) (X a) (S a)) : Prop where
  first : PInference e fun a => (d a).first
  middle : PLiteral e fun a => (d a).middle
  second : PInference e fun a => (d a).second
  target : PTime (ext e fun a => Option (S a)) fun p => (d p.1).target p.2

namespace PDeduction
variable {d d' : ∀ a, Deduction (ι a) (G a) (X a) (S a)}

attribute [ptime] first middle second

theorem pull (h : PDeduction e d) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PDeduction e' fun a => d (φ a) :=
  ⟨h.first.pull φ hφ, h.middle.pull φ hφ, h.second.pull φ hφ, h.target.pull _ (hφ.ext_map fun a => Option (S a))⟩

@[ptime] theorem ptime_target {τ : ∀ a, Option (S a)} (h : PDeduction e d) (hτ : PTime e τ) :
    PTime e fun a => (d a).target (τ a) :=
  h.target.pull (fun a => ⟨a, τ a⟩) hτ.ptree_ext

@[ptime] theorem of_parts {I J : ∀ a, Inference (G a) (X a) (Option (S a))} {P : ∀ a, Literal (G a)}
    {target : ∀ a, Option (S a) → ι a} (hI : PInference e I) (hP : PLiteral e P) (hJ : PInference e J)
    (htarget : PTime (ext e fun a => Option (S a)) fun p => target p.1 p.2) :
    PDeduction e fun a => Deduction.mk (I a) (P a) (J a) (target a) :=
  ⟨hI, hP, hJ, htarget⟩

@[ptime] theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (h : PDeduction e d) (h' : PDeduction e d') :
    PDeduction e fun a => if c a then d a else d' a where
  first := by simpa only [apply_ite Deduction.first] using h.first.ite hc h'.first
  middle := by simpa only [apply_ite Deduction.middle] using h.middle.ite hc h'.middle
  second := by simpa only [apply_ite Deduction.second] using h.second.ite hc h'.second
  target := (PTime.ite hc.weaken h.target h'.target).congr fun _ => by split_ifs <;> rfl

end PDeduction

/-! ## Streets -/

structure PStreet (e : α → Tree) (s : ∀ a, Street (ι a) (G a) (X a) (S a)) : Prop where
  literal : PLiteral (ext e ι) fun p => (s p.1).literal p.2
  rank : PTime (ext e ι) fun p => (s p.1).rank p.2
  spots : PTime e fun a => (s a).spots
  before : PTime (ext e ι) fun p => (s p.1).before p.2
  after : PTime (ext e ι) fun p => (s p.1).after p.2
  deduce : PDeduction (ext e fun a => ι a × ι a) fun p => (s p.1).deduce p.2.1 p.2.2
  look : PTime (ext e fun a => ι a × (F2 → X a)) fun p => (s p.1).look p.2.1 p.2.2

namespace PStreet
variable {s : ∀ a, Street (ι a) (G a) (X a) (S a)}

theorem pull (h : PStreet e s) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PStreet e' fun a => s (φ a) :=
  have entry := hφ.ext_map ι
  ⟨h.literal.pull _ entry, h.rank.pull _ entry, h.spots.pull φ hφ, h.before.pull _ entry, h.after.pull _ entry,
    h.deduce.pull _ (hφ.ext_map fun a => ι a × ι a), h.look.pull _ (hφ.ext_map fun a => ι a × (F2 → X a))⟩

@[ptime] theorem colorAt (h : PStreet e s) (ht : PTime e t) (hi : PTime e i) :
    PTime e fun a => (s a).colorAt (t a) (i a) := by
  obtain ⟨-, rank, -, before, after, -, -⟩ := h
  unfold Street.colorAt
  ptime

variable [∀ a, DecidableEq (ι a)] {p : ∀ a, ι a × ι a}

@[ptime] theorem colorDuring (h : PStreet e s) (ht : PTime e t) (hp : PTime e p) :
    PTime e fun a => (s a).colorDuring (t a) (p a) := by
  have ⟨_, rank, spots, before, after, _, _⟩ := h
  unfold Street.colorDuring
  ptime

theorem reweighingAt [∀ a, Fintype (ι a)] [∀ a, DecidableEq (F a)] (h : PStreet e s) (hι : Listed e ι)
    (hπ : PPalette e π) (ht : PTime e t) : PReweighing e fun a => (s a).reweighingAt (π a) (t a) := by
  have ⟨_, rank, spots, _, after, _, _⟩ := h
  exact .optionElim (by unfold Street.Parks; ptime) (.same hπ.field)
    (.recolor (hπ.listed.pull _ ptree_ext) (hπ.field.pull _ ptree_ext) (by ptime) .var (by ptime))

variable [∀ a, Group (G a)] [∀ a, MulAction (G a) (X a)]

@[ptime] theorem deductionAt (hG : PGroup e G) (hX : PAction e G X) (h : PStreet e s) (hx : PTime e x) (ht : PTime e t)
    (hp : PTime e p) : PDeduction e fun a => (s a).deductionAt (x a) (t a) (p a) := by
  have ⟨literal, rank, spots, before, after, deduce, _⟩ := h
  unfold Street.deductionAt Deduction.inOneRound
  ptime

variable [∀ a, Fintype (ι a)] [∀ a, DecidableEq (F a)] [∀ a, Algebra F2 (F a)] [∀ a, Fintype (S a)]
  [∀ a, DecidableEq (S a)]

theorem line (h : PStreet e s) (hG : PGroup e G) (hX : PAction e G X) (hι : Listed e ι) (hπ : PPalette e π)
    (hx : PTime e x) (ht : PTime e t) : PLine e fun a => ((s a).wide (π a) (x a)).line (t a) := by
  have ⟨literal, _, spots, _, _, _, _⟩ := h
  have add := hπ.field.add
  refine .ite (by ptime) ?_ ?_ <;> refine pline_threshold hπ.listed hπ.field (fun a => (π a).one) hπ.θ ?_ ?_ ?_ <;>
    (try dsimp +unfoldPartialApp only [diagonal, member]) <;> ptime

theorem round (h : PStreet e s) (hG : PGroup e G) (hX : PAction e G X) (hι : Listed e ι) (hS : Listed e S)
    (hπ : PPalette e π) (hx : PTime e x) (ht : PTime e t) :
    PWideRound e fun a => ((s a).wide (π a) (x a)).round (t a) := by
  refine .ite (by ptime) (pwide_reweigh hG hX hπ.listed hπ.field hπ.θ hx h.literal (h.reweighingAt hι hπ (by ptime)))
    (.ite (by ptime) ?_ ?_)
  all_goals refine pwide_rewrite hS hπ.field ?_ ?_ ?_ <;> ptime

theorem read (h : PStreet e s) (hι : Listed e ι) (hπ : PPalette e π) :
    PTime (ext e fun a => Holding (Token (ι a × ι a) (F a)) (X a))
      fun p => ((s p.1).wide (π p.1) (x p.1)).read p.2 := by
  obtain ⟨-, -, spots, -, after, -, look⟩ := h
  have ⟨listed, field, _, θ⟩ := hπ
  have add := field.add
  have mul := field.mul
  dsimp only [Street.wide]
  ptime

theorem derivation {D : α → ℕ} (h : PStreet e s) (hG : PGroup e G) (hX : PAction e G X) (hι : Listed e ι)
    (hS : Listed e S) (hπ : PPalette e π) (hx : PTime e x) (hD : PTime e D) (parts : PTime e fun a => 2 ^ D a) :
    PDerivation e fun a => ((s a).wide (π a) (x a)).narrow (D a) :=
  have listed := hπ.listed
  have add := hπ.field.add
  pderivation_narrow hG (by ptime) (by ptime) add.zero hD parts
    (line (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) .var)
    (round (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) .var) (h.read hι hπ)

end PStreet
end KeysThatCompose.Counting
