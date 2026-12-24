import PolynomialFactoring.Mixing.Mixing

/-!
# Generic elements and new sorts, as Sections 12 and 13 use them

The construction of the group keeps choosing an element with some invariant property that is generic over everything
so far, and keeps making new sorts: subsets, quotients and families of sets.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω A B C D : Type} [Fintype Ω] [Coding Ω A] [Coding Ω B] [Coding Ω C] [Coding Ω D] (M : Coloring Ω)
  [M.Short 220 A] [M.Short 220 B] [M.Short 220 C] [M.Short 220 D] {a : A} {b : B}

theorem rank_point_le_one (x : Ω) : M.rank x ≤ 1 := M.rk_point_le x ()

/-- If a property that is invariant over `b` holds of `a`, it holds of an element that is as generic over `c` too. -/
theorem exists_generic_with (P : A → Prop) (b : B) (c : C) (a : A) (h : P a) (hP : M.Invariant b P := by invariant) :
    ∃ a', P a' ∧ M.rk a' (b, c) = M.rk a b :=
  let ⟨a', same, generic⟩ := M.exists_generic a b c
  ⟨a', (hP same).mp h, generic⟩

/-- The only object with an invariant property is definable. -/
theorem determines_the_only (P : A → Prop) (b : B) (a : A) (h : P a) (only : ∀ a', P a' → a = a')
    (hP : M.Invariant b P := by invariant) : M.Determines b a := ⟨fun _ same => only _ ((hP same).mp h)⟩

/-- Mixing, for two properties: if each holds on a large part of one type of rank one, and their parameters are
independent, then both hold at a generic element. -/
theorem mix (deep : 2 * rounds Ω ≤ M.depth) (P Q : A → Prop) (base : B) (b : C) (c : D) (x y : A) (px : P x) (qy : Q y)
    (same : M.Same (x, base) (y, base))
    (dims : M.rk x base = 1 ∧ M.rk x (base, b) = 1 ∧ M.rk y (base, c) = 1 ∧ M.rk b (base, c) = M.rk b base)
    (hP : M.Invariant (base, b) P := by invariant) (hQ : M.Invariant (base, c) Q := by invariant) :
    ∃ z, P z ∧ Q z ∧ M.rk z (base, b, c) = 1 :=
  let ⟨z, left, right, generic⟩ := mixing deep same dims.1 dims.2.1 dims.2.2.1 dims.2.2.2
  ⟨z, (hP left).mp px, (hQ right).mp qy, generic⟩

variable {M}

theorem InvariantMap.determines_argument {f : A → C} (hf : M.InvariantMap () f) (injective : f.Injective) (a : A) :
    M.Determines (f a) a := M.determines_the_only (fun x => f x = f a) _ _ rfl fun _ e => injective e.symm

/-- A map on a quotient is invariant if it is so on representatives. -/
theorem InvariantMap.descend {π : A → C} {g : C → D} (hπ : M.InvariantMap () π) (onto : π.Surjective)
    (h : M.InvariantMap b fun a => g (π a)) : M.InvariantMap b g :=
  ⟨Invariant.congr (f := fun p : C × D => ∃ a, π a = p.1 ∧ g (π a) = p.2) (by invariant) fun p =>
    let ⟨a, e⟩ := onto p.1
    propext ⟨fun k => ⟨a, e, by rw [e, k]⟩, fun ⟨_, e, k⟩ => by rw [← e, k]⟩⟩

variable (M)

/-- An invariant subset of a sort is a sort. -/
theorem exists_subsort (h : ℕ) [M.Short h A] (P : A → Prop) (hP : M.Invariant () P := by invariant) :
    ∃ (T : Type) (_ : Coding Ω T) (_ : M.Short h T) (val : T → A),
      val.Injective ∧ M.InvariantMap () val ∧ ∀ a, (∃ t, val t = a) ↔ P a := by
  have range (a : A) : (∃ t : Subtype P, t.val = a) ↔ P a := ⟨fun ⟨t, e⟩ => e ▸ t.2, fun p => ⟨⟨a, p⟩, rfl⟩⟩
  obtain ⟨coding, short, map⟩ := exists_coding_of_injective (M := M) h (f := (Subtype.val : Subtype P → A))
    Subtype.val_injective (hP.congr fun a => propext (range a))
  exact ⟨_, coding, short, _, Subtype.val_injective, map, range⟩

/-- The connected components of an invariant graph are a sort. -/
theorem exists_components (h : ℕ) [M.Short h A] (R : A → A → Prop) (symm : ∀ {a a'}, R a a' → R a' a)
    (hR : M.Invariant () fun p : A × A => R p.1 p.2) :
    ∃ (Q : Type) (_ : Coding Ω Q) (_ : M.Short h Q) (π : A → Q),
      π.Surjective ∧ M.InvariantMap () π ∧ ∀ {a a'}, π a = π a' ↔ Relation.ReflTransGen R a a' := by
  have : Std.Symm R := ⟨fun _ _ => symm⟩
  let s : Setoid A := ⟨Relation.ReflTransGen R, fun _ => .refl, Std.Symm.symm _ _, .trans⟩
  have paths := Invariant.reflTransGen (M := M) (b := ()) (R := fun _ : Unit => R) (by invariant)
  obtain ⟨coding, short, map⟩ := exists_coding_of_surjective (M := M) h (Quotient.mk_surjective (s := s))
    ((paths.comp (f := fun p : A × A => ((), p)) (by invariant)).congr fun _ => propext Quotient.eq)
  exact ⟨_, coding, short, _, Quotient.mk_surjective, map, Quotient.eq⟩

/-- The sets `F b` of an invariant family, for those `b` that satisfy `P`, are a sort. -/
theorem exists_sets (h : ℕ) [M.Short h B] (room : 220 ≤ h) (P : B → Prop) (F : B → A → Prop) (hP : M.Invariant () P)
    (hF : M.Invariant () fun p : B × A => F p.1 p.2) :
    ∃ (S : Type) (_ : Coding Ω S) (_ : M.Short h S) (Has : S → A → Prop),
      Has.Injective ∧ M.Invariant () (fun p : S × A => Has p.1 p.2) ∧
      (∀ s, ∃ b, P b ∧ Has s = F b) ∧ ∀ b, P b → ∃ s, Has s = F b := by
  obtain ⟨S, Has, injective, onto, all⟩ : ∃ (S : Type) (Has : S → A → Prop),
      Has.Injective ∧ (∀ s, ∃ b, P b ∧ Has s = F b) ∧ ∀ b, P b → ∃ s, Has s = F b :=
    ⟨{s // ∃ b, P b ∧ s = F b}, Subtype.val, Subtype.val_injective, (·.2), fun b p => ⟨⟨_, b, p, rfl⟩, rfl⟩⟩
  obtain ⟨R, hR⟩ : ∃ R : B → S → Prop, ∀ b s, R b s ↔ P b ∧ Has s = F b := ⟨_, fun _ _ => Iff.rfl⟩
  have kernel : M.Invariant () fun p : B × B => P p.1 ∧ P p.2 ∧ ∀ a, F p.1 a = F p.2 a := by invariant
  obtain ⟨coding, short, graph⟩ := exists_coding (M := M) h R (by simpa only [hR] using onto)
    (fun _ _ _ r r' => injective (((hR _ _).1 r).2.trans ((hR _ _).1 r').2.symm)) <| kernel.congr fun p => by
      rw [← funext_iff]
      simp only [hR, eq_iff_iff]
      exact ⟨fun ⟨_, r, r'⟩ => ⟨r.1, r'.1, r.2.symm.trans r'.2⟩,
        fun ⟨k, k', e⟩ => (all _ k).imp fun _ hs => ⟨⟨k, hs⟩, k', hs.trans e⟩⟩
  refine ⟨S, coding, short, Has, injective, ?_, onto, all⟩
  have := short.of_le room
  refine Invariant.congr (f := fun p : S × A => ∃ b, R b p.1 ∧ F b p.2) (by invariant) fun p => ?_
  simp only [hR, eq_iff_iff]
  exact ⟨fun k => (onto p.1).imp fun _ r => ⟨r, r.2 ▸ k⟩, fun ⟨_, r, k⟩ => r.2 ▸ k⟩

end PolynomialFactoring.Coloring
