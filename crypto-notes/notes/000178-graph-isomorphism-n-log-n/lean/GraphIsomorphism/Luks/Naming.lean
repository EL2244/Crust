import GraphIsomorphism.Groups.CameronGroups
import GraphIsomorphism.Luks.Johnson

/-!
# The geometry of a Cameron group

The points of a Cameron group are named by tuples of subsets. A fork is a point together with two neighbors that arise
from it by removing the same element. These are the three points from which Lemma 11.5 starts. The forks form a single
orbit, so an algorithm can list them once it has guessed one.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv Finset Johnson MulAction PermGroups Pointwise

variable {A Y : Type} [Group A] [MulAction A Y] {H : Subgroup A} {B : Finset Y} {k j r : ℕ}

/-- In terms of the names, `g` applies `σ i` to coordinate `i` and moves it to position `π i`. -/
def Renames (B : Finset Y) (name : Y → Fin r → Finset (Fin k)) (g : A) (σ : Fin r → Perm (Fin k)) (π : Perm (Fin r)) :
    Prop :=
  ∀ ω ∈ B, ∀ i x, σ i x ∈ name (g • ω) (π i) ↔ x ∈ name ω i

/-- Names for the points of `B` that show `H` to induce a primitive Cameron group with `k ≥ 8`. -/
structure Naming (H : Subgroup A) (B : Finset Y) (k j r : ℕ) where
  name : Y → Fin r → Finset (Fin k)
  invariant : Invariant H B
  bounds : 8 ≤ k ∧ 1 ≤ r ∧ 1 ≤ j ∧ 2 * j ≤ k
  size : #B = k.choose j ^ r
  card : ∀ ω ∈ B, ∀ i, #(name ω i) = j
  inj : ∀ ω ∈ B, ∀ ν ∈ B, name ω = name ν → ω = ν
  surj : ∀ s : Fin r → Finset (Fin k), (∀ i, #(s i) = j) → ∃ ω ∈ B, name ω = s
  acts : ∀ g ∈ H, ∃ σ π, Renames B name g σ π
  even : ∀ σ, (∀ i, σ i ∈ alternatingGroup (Fin k)) → ∃ g ∈ H, Renames B name g σ 1
  primitive : IsPreprimitive (induced H B) {ω // ω ∈ B}

/-- Definition 5.4, in terms of the group `H` that acts. -/
theorem IsCameron.nonempty_naming (h : IsCameron k j r (induced H B)) (inv : Invariant H B) (large : 8 ≤ k)
    (primitive : IsPreprimitive (induced H B) {ω // ω ∈ B}) : Nonempty (Naming H B k j r) := by
  classical
  have size := (Nat.card_eq_finsetCard B).symm.trans h.degree_eq
  obtain ⟨hr, hj, half, φ, acts, even⟩ := h
  obtain ⟨name, eq⟩ : ∃ name : Y → Fin r → Finset (Fin k), ∀ ω h i, name ω i = (φ ⟨ω, h⟩ i).1 :=
    ⟨fun ω i => if h : ω ∈ B then (φ ⟨ω, h⟩ i).1 else ∅, fun _ h _ => dite_eq_left h⟩
  have renames {g : A} {τ σ π} (hτ : ∀ ω, (τ ω).1 = g • ω.1) (h : ActsAs φ τ σ π) : Renames B name g σ π := by
    intro ω hω i x
    rw [← hτ ⟨ω, hω⟩, eq _ (τ ⟨ω, hω⟩).2, eq ω hω, h ⟨ω, hω⟩ i]
    exact smul_mem_smul_finset_iff (σ i)
  refine ⟨name, inv, ⟨large, hr, hj, half⟩, size, fun ω h i => eq ω h i ▸ (φ _ i).2,
    fun ω h ν h' e => ?_, fun s hs => ?_, fun g hg => ?_, fun σ hσ => ?_, primitive⟩
  · exact congrArg Subtype.val (φ.injective (a₁ := ⟨ω, h⟩) (a₂ := ⟨ν, h'⟩)
      (funext fun i => Subtype.ext (by rw [← eq, ← eq, e])))
  · obtain ⟨⟨ω, h⟩, e⟩ := φ.surjective fun i => ⟨s i, hs i⟩
    exact ⟨ω, h, funext fun i => by rw [eq ω h, e]⟩
  · obtain ⟨σ, π, h⟩ := acts (Perm.subtypePerm (toPerm g) fun _ => inv.smul_mem_iff hg) ⟨g, hg, fun _ => rfl⟩
    exact ⟨σ, π, renames (fun _ => rfl) h⟩
  · obtain ⟨τ, ⟨g, hg, hτ⟩, h⟩ := even σ hσ
    exact ⟨g, hg, renames hτ h⟩

namespace Naming

variable (N : Naming H B k j r) {ω ν ν' : Y} {i : Fin r} {a b : Fin k} {g : A} {σ : Fin r → Perm (Fin k)}
  {π : Perm (Fin r)}

/-- The name of `ν` is obtained from that of `ω` by replacing `a` with `b` in coordinate `i`. -/
def Arc (ω ν : Y) (i : Fin r) (a b : Fin k) : Prop := ω ∈ B ∧ ν ∈ B ∧ Move (N.name ω) (N.name ν) i a b

/-- A point with two neighbors that have lost the same element. -/
def IsFork (t : Y × Y × Y) : Prop := ∃ i a b c, b ≠ c ∧ N.Arc t.1 t.2.1 i a b ∧ N.Arc t.1 t.2.2 i a c

theorem exists_arc_from (hω : ω ∈ B) (old : a ∈ N.name ω i) (new : b ∉ N.name ω i) : ∃ ν, N.Arc ω ν i a b := by
  obtain ⟨t, move, card⟩ := exists_move old new
  obtain ⟨ν, hν, rfl⟩ := N.surj t fun l => (card l).trans (N.card ω hω l)
  exact ⟨ν, hω, hν, move⟩

theorem exists_arc (i : Fin r) (ne : a ≠ b) : ∃ ω ν, N.Arc ω ν i a b := by
  have := N.bounds
  obtain ⟨⟨S, card⟩, old : a ∈ S, new : b ∉ S⟩ :=
    Set.powersetCard.exists_mem_notMem (n := j) (by omega) (by simpa using (by omega : j < k)) ne
  obtain ⟨ω, hω, eq⟩ := N.surj (fun _ => S) fun _ => card
  exact ⟨ω, N.exists_arc_from hω (eq ▸ old) (eq ▸ new)⟩

theorem exists_arc_removing (i : Fin r) (a : Fin k) : ∃ b ω ν, N.Arc ω ν i a b := by
  obtain ⟨b, -, ne⟩ := exists_outside (S := ∅) [a] (by have := N.bounds; simp; omega)
  exact ⟨b, N.exists_arc i (by grind)⟩

variable {N}

theorem Arc.exists_other (h : N.Arc ω ν i a b) : ∃ c ν', b ≠ c ∧ N.Arc ω ν' i a c := by
  obtain ⟨c, new, ne⟩ := exists_outside (S := N.name ω i) [b] (by have := N.bounds; simp [N.card ω h.1]; omega)
  obtain ⟨ν', h'⟩ := N.exists_arc_from h.1 h.2.2.old new
  exact ⟨c, ν', by grind, h'⟩

theorem Arc.unique (h : N.Arc ω ν i a b) (h' : N.Arc ω ν' i a b) : ν = ν' :=
  N.inj _ h.2.1 _ h'.2.1 (h.2.2.unique h'.2.2)

theorem Arc.symm (h : N.Arc ω ν i a b) : N.Arc ν ω i b a := by
  obtain ⟨hω, hν, old, new, mem⟩ := h
  exact ⟨hν, hω, by simp [mem], by rw [mem]; grind, fun l x => by rw [mem]; grind⟩

theorem Arc.smul (h : N.Arc ω ν i a b) (hg : g ∈ H) (acts : Renames B N.name g σ π) :
    N.Arc (g • ω) (g • ν) (π i) (σ i a) (σ i b) := by
  obtain ⟨hω, hν, old, new, mem⟩ := h
  refine ⟨N.invariant g hg ω hω, N.invariant g hg ν hν, (acts ω hω ..).2 old, mt (acts ω hω ..).1 new, fun l x => ?_⟩
  obtain ⟨l, rfl⟩ := π.surjective l
  obtain ⟨x, rfl⟩ := (σ l).surjective x
  rw [acts ω hω, acts ν hν, mem]
  by_cases h : l = i <;> simp [h]

variable (N)

/-- A primitive group moves every coordinate to every other. -/
theorem exists_moving (i i' : Fin r) : ∃ g ∈ H, ∃ σ π, Renames B N.name g σ π ∧ π i = i' := by
  by_contra no
  have := N.primitive
  have a : Fin k := ⟨0, by have := N.bounds; omega⟩
  have differ {ω ν l b} (h : N.Arc ω ν l a b) : N.name ω l ≠ N.name ν l := fun eq => h.symm.2.2.new (eq ▸ h.2.2.old)
  obtain ⟨b, ω, ν, h⟩ := N.exists_arc_removing i a
  obtain ⟨b', ω', ν', h'⟩ := N.exists_arc_removing i' a
  -- Otherwise, agreeing in all the images of coordinate `i'` is an invariant equivalence relation that is not trivial.
  have all := IsPreprimitive.rel_of_ne (G := induced H B)
    (r := fun ω ν : {ω // ω ∈ B} => ∀ g ∈ H, N.name (g • ω.1) i' = N.name (g • ν.1) i')
    ⟨fun _ _ _ => rfl, fun h g hg => (h g hg).symm, fun h h' g hg => (h g hg).trans (h' g hg)⟩ ?_
    (a := ⟨ω, h.1⟩) (b := ⟨ν, h.2.1⟩) (fun eq => differ h (by rw [Subtype.mk.inj eq])) ?_ ⟨ω', h'.1⟩ ⟨ν', h'.2.1⟩
  · exact differ h' (by simpa using all 1 H.one_mem)
  · rintro ⟨τ, g', hg', eq⟩ ω ν h g hg
    change N.name (g • (τ ω).1) i' = N.name (g • (τ ν).1) i'
    simpa only [eq, mul_smul] using h _ (H.mul_mem hg hg')
  · intro g hg
    obtain ⟨σ, π, acts⟩ := N.acts g hg
    obtain ⟨l, rfl⟩ := π.surjective i'
    have ne : l ≠ i := fun eq => no ⟨g, hg, σ, π, acts, by rw [eq]⟩
    ext x
    obtain ⟨x, rfl⟩ := (σ l).surjective x
    rw [acts ω h.1, acts ν h.2.1, h.2.2.mem]
    simp [ne]

variable {N}

/-- The forks form one orbit. -/
theorem IsFork.orbit {t₀ : Y × Y × Y} (h : N.IsFork t₀) (t : Y × Y × Y) : (∃ g ∈ H, g • t₀ = t) ↔ N.IsFork t := by
  obtain ⟨i₀, a, b, c, ne, h₁, h₂⟩ := h
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨σ, π, acts⟩ := N.acts g hg
    exact ⟨_, _, _, _, (σ i₀).injective.ne ne, h₁.smul hg acts, h₂.smul hg acts⟩
  rintro ⟨i, a', b', c', ne', h₁', h₂'⟩
  -- Bring the fork into the right coordinate, and then apply an even permutation in each coordinate.
  obtain ⟨g, hg, σ, π, acts, rfl⟩ := N.exists_moving i₀ i
  replace h₁ := h₁.smul hg acts
  replace h₂ := h₂.smul hg acts
  have bounds := N.bounds
  have marks {ω} (hω : ω ∈ B) (l) : ∃ a b c, a ∈ N.name ω l ∧ b ∉ N.name ω l ∧ c ∉ N.name ω l ∧ b ≠ c := by
    have card := N.card ω hω l
    obtain ⟨a, ha⟩ := card_pos.1 (show 0 < #(N.name ω l) by omega)
    obtain ⟨b, hb, -⟩ := exists_outside (S := N.name ω l) [] (by simp; omega)
    obtain ⟨c, hc, ne⟩ := exists_outside (S := N.name ω l) [b] (by simp; omega)
    exact ⟨a, b, c, ha, hb, hc, fun eq => ne (by simp [eq])⟩
  have each (l) : ∃ τ ∈ alternatingGroup (Fin k), (∀ x, τ x ∈ N.name t.1 l ↔ x ∈ N.name (g • t₀.1) l) ∧
      (l = π i₀ → τ (σ i₀ a) = a' ∧ τ (σ i₀ b) = b' ∧ τ (σ i₀ c) = c') := by
    have same := (N.card _ h₁'.1 l).trans (N.card _ h₁.1 l).symm
    have room : #(N.name t.1 l) + 4 ≤ k := by rw [N.card _ h₁'.1]; omega
    obtain rfl | other := eq_or_ne l (π i₀)
    · obtain ⟨τ, even, h, eq⟩ := exists_even same room h₁.2.2.old h₁.2.2.new h₂.2.2.new ((σ i₀).injective.ne ne)
        h₁'.2.2.old h₁'.2.2.new h₂'.2.2.new ne'
      exact ⟨τ, even, h, fun _ => eq⟩
    · obtain ⟨_, _, _, ha, hb, hc, ne⟩ := marks h₁.1 l
      obtain ⟨_, _, _, ha', hb', hc', ne'⟩ := marks h₁'.1 l
      obtain ⟨τ, even, h, -⟩ := exists_even same room ha hb hc ne ha' hb' hc' ne'
      exact ⟨τ, even, h, fun eq => absurd eq other⟩
  choose τ even maps marked using each
  obtain ⟨g', hg', acts'⟩ := N.even τ even
  replace h₁ := h₁.smul hg' acts'
  replace h₂ := h₂.smul hg' acts'
  have first : g' • g • t₀.1 = t.1 := N.inj _ h₁.1 _ h₁'.1 <| funext fun l => Finset.ext fun x => by
    obtain ⟨x, rfl⟩ := (τ l).surjective x
    exact (acts' _ ((N.invariant.smul_mem_iff hg').1 h₁.1) l x).trans (maps l x).symm
  obtain ⟨rfl, rfl, rfl⟩ := marked _ rfl
  rw [first] at h₁ h₂
  exact ⟨g' * g, H.mul_mem hg' hg, (mul_smul ..).trans (Prod.ext first (Prod.ext (h₁.unique h₁') (h₂.unique h₂')))⟩

end Naming

end GraphIsomorphism
