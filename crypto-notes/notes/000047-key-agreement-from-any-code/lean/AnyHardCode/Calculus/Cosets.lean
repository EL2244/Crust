import AnyHardCode.Calculus.Pairs

/-! # Claims about cosets

The line of a coset claims that the coset contains a symmetry of the object `x`. The symmetries form a group, and the rules
of this file draw the consequences: they are closed under quotients, conjugates and commutators (Lemma 13.2). -/

noncomputable section
namespace AnyHardCode
open Complexity

/-- A right coset of a group of masks, given by the data that the parties compute with. -/
structure Coset (G : Type) [Group G] [Finite G] [Coded G] : Type where
  group : Masking G
  rep : G

/-- The pairs `(h, k h)` with `h` in `H` and `k` in `K`. -/
def Masking.tied {G : Type} [Group G] (H K : Masking G) (normal : ∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K) : Masking (G × G) where
  carrier := {g | g.1 ∈ H ∧ g.2 * g.1⁻¹ ∈ K}
  one_mem' := by simp
  mul_mem' a b := ⟨H.mul_mem a.1 b.1, by simpa [mul_assoc] using K.mul_mem a.2 (normal _ a.1 _ b.2)⟩
  inv_mem' a := ⟨H.inv_mem a.1, by simpa [mul_assoc] using normal _ (H.inv_mem a.1) _ (K.inv_mem a.2)⟩

section
variable {α : Type} {α' : Type} {e : α → Tree} {e' : α' → Tree} {G : α → Type} [∀ a, Group (G a)] [∀ a, Finite (G a)]
  [∀ a, Coded (G a)] {H K : ∀ a, Masking (G a)}

/-- A representative and uniform masks are computed in polynomial time. -/
structure Coset.Efficient (e : α → Tree) (E : ∀ a, Coset (G a)) : Prop where
  group : Masking.Efficient e fun a => (E a).group
  rep : PTime e fun a => (E a).rep

attribute [ptime] Coset.Efficient.group Coset.Efficient.rep

theorem Coset.Efficient.pull {E : ∀ a, Coset (G a)} (h : Coset.Efficient e E) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Coset.Efficient e' fun a => E (φ a) := ⟨h.group.pull φ hφ, h.rep.pull φ hφ⟩

@[ptime] theorem Coset.Efficient.ofParts {z : ∀ a, G a} (hH : Masking.Efficient e H) (hz : PTime e z) :
    Coset.Efficient e fun a => Coset.mk (H a) (z a) := ⟨hH, hz⟩

@[ptime] theorem Masking.Efficient.bot (hG : PGroup e G) : Masking.Efficient e fun a => (⊥ : Subgroup (G a)) :=
  ⟨(Cryptography.PApprox.pure hG.one).congr fun _ =>
    (congrArg law (funext fun h => Subgroup.mem_bot.1 h.2)).trans (law_const 1)⟩

@[ptime] theorem Masking.Efficient.tied {normal : ∀ a, ∀ h ∈ H a, ∀ k ∈ K a, h * k * h⁻¹ ∈ K a} (hG : PGroup e G)
    (hH : Masking.Efficient e H) (hK : Masking.Efficient e K) : Masking.Efficient e fun a => (H a).tied (K a) (normal a) :=
  ⟨((hH.draw.prod hK.draw).map (f := fun _ g => (g.1, g.2 * g.1)) (by polytime)).congr fun a => by
    have onto : Function.Bijective fun g : H a × K a => (⟨(g.1, g.2 * g.1), g.1.2, by simp⟩ : (H a).tied (K a) (normal a)) :=
      Function.bijective_iff_has_inverse.2 ⟨fun g => (⟨_, g.2.1⟩, ⟨_, g.2.2⟩), fun _ => by simp, fun _ => by simp⟩
    exact Law.ext' fun φ => (ex_unif_comp (law_bijective onto) fun g => φ g.1).symm.trans (ex_unif_pair _)⟩

end

namespace Coset
variable {G G' X X' : Type} [Group G] [Finite G] [Coded G] [Group G'] [Finite G'] [Coded G'] [MulAction G X] [Finite X] [Coded X]
  [MulAction G' X'] [Finite X'] [Coded X']

instance : Membership G (Coset G) := ⟨fun E g => g * E.rep⁻¹ ∈ E.group⟩

section
variable {E E' : Coset G} {g g' h : G}

theorem mem_iff : g ∈ E ↔ g * E.rep⁻¹ ∈ E.group := Iff.rfl

theorem rep_mem (E : Coset G) : E.rep ∈ E := by simp [mem_iff]

theorem mul_mem (hh : h ∈ E.group) (hg : g ∈ E) : h * g ∈ E := by simpa [mem_iff, mul_assoc] using E.group.mul_mem hh hg

theorem div_mem (hg : g ∈ E) (hg' : g' ∈ E) : g * g'⁻¹ ∈ E.group := by
  simpa [mul_assoc] using E.group.mul_mem hg (E.group.inv_mem hg')

/-- Conjugation by the group of `E` preserves `E'`. -/
def Normalizes (E E' : Coset G) : Prop := ∀ h ∈ E.group, ∀ g ∈ E', h * g * h⁻¹ ∈ E'

theorem Normalizes.group (normal : E.Normalizes E') (h) (hh : h ∈ E.group) (k) (hk : k ∈ E'.group) : h * k * h⁻¹ ∈ E'.group := by
  simpa [mul_assoc] using div_mem (normal h hh _ (mul_mem hk E'.rep_mem)) (normal h hh _ E'.rep_mem)

/-- Two symmetries, the first in `E`, whose quotient is in `E'`. -/
@[efficient] def tied (E E' : Coset G) (normal : E.Normalizes E') : Coset (G × G) :=
  ⟨E.group.tied E'.group normal.group, (E.rep, E'.rep * E.rep)⟩

theorem mem_tied {normal : E.Normalizes E'} {g : G × G} : g ∈ E.tied E' normal ↔ g.1 ∈ E ∧ g.2 * g.1⁻¹ ∈ E' := by
  refine and_congr_right fun first => ?_
  have moved := normal _ first _ E'.rep_mem
  exact ⟨fun h => by simpa [tied, mul_assoc] using mul_mem h moved, fun h => by simpa [tied, mul_assoc] using div_mem h moved⟩

end

/-! ## The rules

Each use of `infer` gives the two letters that Alice makes from Bob's letter `y`, and the mask that Bob applies to her reply. It
then shows that her letters lie in one orbit if he sent letter 0, and become those of the conclusion if he sent letter 1. -/

/-- The claim that `E` contains a symmetry of `x`. -/
@[efficient] def line (E : Coset G) (x : X) : Line F2 := literal F2 E.group x (E.rep • x)

/-- Applying a homomorphism. -/
@[efficient] def map (E : Coset G) (E' : Coset G') (x : X) (f : G →* G') (ψ : X → X') (equivariant : ∀ g, ψ (g • x) = f g • ψ x)
    (maps : ∀ g ∈ E, f g ∈ E') : E.line x ⊢ E'.line (ψ x) :=
  infer E.group x (E.rep • x) E'.group (fun _ => ψ x) ψ E'.group (ψ x) (E'.rep • ψ x) (fun _ => 1)
    (fun h hh => ⟨⟨f h, by simpa using div_mem (maps _ (mul_mem hh E.rep_mem)) (maps _ E.rep_mem)⟩, (equivariant h).symm⟩)
    fun h hh k hk => ⟨⟨⟨k, hk⟩, by simp⟩, ⟨_, mul_mem hk (maps _ (mul_mem hh E.rep_mem))⟩, by simp [smul_smul, equivariant]⟩

/-- **Widen.** -/
@[efficient] def widen (E E' : Coset G) (x : X) (subset : ∀ g ∈ E, g ∈ E') : E.line x ⊢ E'.line x :=
  map E E' x (.id G) (fun y => y) (fun _ => rfl) subset

/-- **Divide** one symmetry by another. This is the relay for transitivity of Section 3.2. -/
@[efficient] def divide (E E' E'' : Coset G) (x : X) (maps : ∀ g ∈ E, ∀ g' ∈ E', g⁻¹ * g' ∈ E'') :
    E.line x ⋏ E'.line x ⊢ E''.line x :=
  pairLiterals E.group E'.group x (E.rep • x) x (E'.rep • x) ≫
  infer _ _ _ E''.group (fun y => E.rep⁻¹ • y.1) (fun y => E.rep⁻¹ • y.2) E''.group x (E''.rep • x) (fun _ => 1)
    (fun h hh => ⟨⟨_, div_mem (maps _ E.rep_mem _ (mul_mem hh.2 E'.rep_mem))
      (maps _ (mul_mem (E.group.inv_mem hh.1) E.rep_mem) _ E'.rep_mem)⟩, by simp [mul_smul]⟩)
    fun h hh k hk =>
      ⟨⟨⟨_, E''.group.mul_mem hk (div_mem (maps _ (mul_mem (E.group.inv_mem hh.1) E.rep_mem) _ E'.rep_mem)
        (maps _ E.rep_mem _ E'.rep_mem))⟩, by simp [mul_smul]⟩,
      ⟨_, mul_mem hk (maps _ E.rep_mem _ (mul_mem hh.2 E'.rep_mem))⟩, by simp [mul_smul]⟩

/-- Multiplying a second copy of one symmetry by another, in such a way that the two copies stay tied. -/
@[efficient] def tie (E E' : Coset G) (x : X) (normal : E.Normalizes E') :
    E.line x ⋏ E'.line x ⊢ (E.tied E' normal).line (x, x) :=
  inAnd (.refl (E.line x)) (infer E'.group x (E'.rep • x) E'.group (fun y => y) (fun _ => x) E'.group (E'.rep • x) x (fun _ => 1)
    (fun h hh => ⟨⟨h⁻¹, E'.group.inv_mem hh⟩, by simp⟩)
    fun h hh k hk => ⟨⟨⟨k * h, E'.group.mul_mem hk hh⟩, by simp [mul_smul]⟩, ⟨k, hk⟩, by simp⟩) ≫
  pairLiterals E.group E'.group x (E.rep • x) (E'.rep • x) x ≫
  infer _ _ _ (E.tied E' normal).group (fun y => (x, y.2)) (fun y => (y.1, E'.rep • y.1)) (E.tied E' normal).group (x, x)
    ((E.tied E' normal).rep • (x, x)) (fun _ => 1)
    (fun h hh => ⟨⟨(h.1, E'.rep * h.1 * E'.rep⁻¹ * h.2⁻¹),
      hh.1, by simpa [mul_assoc] using div_mem E'.rep_mem (normal _ hh.1 _ (mul_mem hh.2 E'.rep_mem))⟩,
      by simp [Subgroup.smul_def, mul_smul]⟩)
    fun h hh k hk =>
      ⟨⟨⟨k * (1, h.2), Subgroup.mul_mem _ hk ⟨E.group.one_mem, by simpa using hh.2⟩⟩, by simp [mul_smul]⟩,
      ⟨k * (h.1, E'.rep * h.1 * E'.rep⁻¹),
      Subgroup.mul_mem _ hk ⟨hh.1, by simpa [mul_assoc] using div_mem E'.rep_mem (normal _ hh.1 _ E'.rep_mem)⟩⟩,
      by simp [↓Subgroup.smul_def, tied, mul_smul]⟩

/-- Dividing two tied symmetries. Their common unknown factor cancels, because Bob knows it and takes it off the reply. -/
@[efficient] def untie (E E' E'' : Coset G) (x : X) (normal : E.Normalizes E') (maps : ∀ g ∈ E, ∀ g' ∈ E', g⁻¹ * g' * g ∈ E'') :
    (E.tied E' normal).line (x, x) ⊢ E''.line x :=
  infer (E.tied E' normal).group (x, x) ((E.tied E' normal).rep • (x, x)) E'.group (fun y => y.1) (fun y => y.2) E''.group x
    (E''.rep • x) (fun h => (h.1 * E.rep)⁻¹) (fun h hh => ⟨⟨h.2 * h.1⁻¹, hh.2⟩, by simp [mul_smul]⟩) fun h hh k hk =>
      have first : h.1 * E.rep ∈ E := mul_mem hh.1 E.rep_mem
      ⟨⟨⟨_, div_mem (maps _ first _ (mul_mem hk E'.rep_mem)) (maps _ first _ E'.rep_mem)⟩, by simp [tied, mul_smul]⟩,
      ⟨_, maps _ first _ (mul_mem hk (mem_tied.1 (mul_mem hh (rep_mem _))).2)⟩, by simp [tied, mul_smul]⟩

/-- **Conjugate** one symmetry by another. -/
@[efficient] def conjugate (E E' E'' : Coset G) (x : X) (normal : E.Normalizes E')
    (maps : ∀ g ∈ E, ∀ g' ∈ E', g⁻¹ * g' * g ∈ E'') : E.line x ⋏ E'.line x ⊢ E''.line x :=
  tie E E' x normal ≫ untie E E' E'' x normal maps

theorem Normalizes.subgroup {E C : Coset G} (normal : E.Normalizes C) : E.Normalizes ⟨C.group, 1⟩ := by
  simpa [Normalizes, mem_iff] using normal.group

/-- **The commutator rule (Lemma 13.2).** Take two tied copies of the first symmetry, conjugate one of them by the second,
and divide. The two ways of dividing give the cosets `C` and `C'`. -/
@[efficient] def commutator (E E' C C' : Coset G) (x : X) (normal : E.Normalizes C)
    (commute : ∀ n ∈ E'.group, ∀ g ∈ E, ∀ k, k * g⁻¹ ∈ C.group → n * k * n⁻¹ * g⁻¹ ∈ C.group)
    (known : ∀ g' ∈ E', ∀ g ∈ E, ∀ k, k * g⁻¹ ∈ C.group → g'⁻¹ * k * g' * g⁻¹ ∈ C)
    (maps : ∀ g ∈ E, ∀ c ∈ C, g⁻¹ * c * g ∈ C') : E'.line x ⋏ E.line x ⊢ C'.line x :=
  inAnd
    (map E' ⟨Subgroup.prod ⊥ E'.group, (1, E'.rep)⟩ x (.inr G G) (fun y => (x, y)) (by simp) fun g hg => ⟨by simp, hg⟩)
    (map E (E.tied ⟨C.group, 1⟩ normal.subgroup) x (.prod (.id G) (.id G)) (fun y => (y, y)) (fun _ => rfl) fun g hg =>
      mem_tied.2 ⟨hg, by simp [mem_iff]⟩) ≫
  conjugate ⟨Subgroup.prod ⊥ E'.group, (1, E'.rep)⟩ (E.tied ⟨C.group, 1⟩ normal.subgroup) (E.tied C normal) (x, x)
    (fun n hn g hg => by
      obtain ⟨first, quotient⟩ := mem_tied.1 hg
      have one : n.1 = 1 := Subgroup.mem_bot.1 hn.1
      exact mem_tied.2 ⟨by simpa [one] using first,
        by simpa [one, mem_iff] using commute _ hn.2 _ first g.2 (by simpa [mem_iff] using quotient)⟩)
    (fun n hn g hg => by
      obtain ⟨first, quotient⟩ := mem_tied.1 hg
      have one : n.1 = 1 := by simpa using Subgroup.mem_bot.1 hn.1
      exact mem_tied.2 ⟨by simpa [one] using first,
        by simpa [one] using known n.2 hn.2 _ first g.2 (by simpa [mem_iff] using quotient)⟩) ≫
  untie E C C' x normal maps

end Coset

end AnyHardCode
