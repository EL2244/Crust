import MappingClasses.Graphs.Iso
import MappingClasses.Trees.Orbits

/-!
# The core of the dual graph

The paper finds the core by deleting vertices of degree one. We describe it by walks in the dual graph, which leave each
piece through an end, never turn back, and stop if that end is a puncture. A curve belongs to the *core* if equally long
walks begin on its two sides. Then they are endless, or the graph is a tree and the curve is its centre. Every other
curve has an *inward* side, where the longer walks begin. A piece has at most one inward end, so these curves form
trees.

We prove that the core is connected, and that if the first Betti number is `b`, then at most `6b` of its ends lie on
pieces where it branches.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Finset

namespace Diagram

variable (Δ : Diagram)

/-- A walk that leaves through the end `x` can leave the next piece through `y`. -/
def Leads (x y : Fin Δ.size) : Prop := Δ.opp x ≠ x ∧ Δ.piece y = Δ.piece (Δ.opp x) ∧ y ≠ Δ.opp x

open Classical in
/-- The ends at which a walk can begin that goes on through `k` further ends. -/
def long (k : ℕ) : Finset (Fin Δ.size) := (fun s => univ.filter fun x => ∃ y ∈ s, Δ.Leads x y)^[k] univ

/-- The ends at which an endless walk begins. -/
def endless : Finset (Fin Δ.size) := Δ.long Δ.size

/-- `x` is a side of a curve of the core. -/
def IsCore (x : Fin Δ.size) : Prop := Δ.opp x ≠ x ∧ ∀ k, x ∈ Δ.long k ↔ Δ.opp x ∈ Δ.long k

/-- The way from the piece of `x` to the core goes through `x`. -/
def Inward (x : Fin Δ.size) : Prop := ∃ k, x ∈ Δ.long k ∧ Δ.opp x ∉ Δ.long k

/-- The ends of the core, in the first or in the second class, that lie on a piece where the core branches. -/
def branches (first : Bool) : Finset (Fin Δ.size) :=
  Δ.endless.filter fun x => Δ.first x = first ∧ 3 ≤ #(Δ.endless.filter fun y => Δ.piece y = Δ.piece x)

/-- `η` is an automorphism of the two dual graphs, taken together. -/
structure IsSymmetry (η : Perm (Fin Δ.size)) : Prop where
  opp : ∀ x, Δ.opp (η x) = η (Δ.opp x)
  piece : ∀ x y, Δ.piece (η x) = Δ.piece (η y) ↔ Δ.piece x = Δ.piece y

@[ptime] theorem ptime_endless {A : Type} {e : A → Tree} {Δ : A → Diagram} (hΔ : PTime e Δ) :
    PTime e fun a => (Δ a).endless := by
  unfold endless long Leads
  polytime

variable {Δ} {x y : Fin Δ.size} {j k : ℕ} {η : Perm (Fin Δ.size)}

/-! ## Long walks -/

theorem mem_long_zero : x ∈ Δ.long 0 := mem_univ x

theorem mem_long_succ : x ∈ Δ.long (k + 1) ↔ ∃ y ∈ Δ.long k, Δ.Leads x y := by
  rw [long, Function.iterate_succ_apply']
  simp [long]

theorem mem_long_of_le (le : j ≤ k) (mem : x ∈ Δ.long k) : x ∈ Δ.long j := by
  induction j generalizing k x with
  | zero => exact mem_long_zero
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact mem_long_succ.2 ((mem_long_succ.1 mem).imp fun _ => .imp_left (ih (by omega)))

theorem mem_endless : x ∈ Δ.endless ↔ ∃ y ∈ Δ.endless, Δ.Leads x y := by
  have stops : Δ.long (Δ.size + 1) = Δ.long Δ.size := (Function.iterate_succ_apply' ..).trans <|
    iterate_stops _ (by simp) fun k x hx => mem_long_of_le k.le_succ (by rwa [long, Function.iterate_succ_apply'])
  rw [endless, ← mem_long_succ, stops]

theorem mem_long_of_endless (mem : x ∈ Δ.endless) (k : ℕ) : x ∈ Δ.long k := by
  induction k generalizing x with
  | zero => exact mem_long_zero
  | succ k ih => exact mem_long_succ.2 ((mem_endless.1 mem).imp fun _ => .imp_left ih)

theorem IsSymmetry.long (s : Δ.IsSymmetry η) : η x ∈ Δ.long k ↔ x ∈ Δ.long k := by
  induction k generalizing x with
  | zero => simp only [mem_long_zero]
  | succ k ih =>
    rw [mem_long_succ, mem_long_succ, η.surjective.exists]
    simp only [ih, Leads, s.opp, s.piece, Ne, η.injective.eq_iff]

theorem IsSymmetry.endless (s : Δ.IsSymmetry η) : η x ∈ Δ.endless ↔ x ∈ Δ.endless := s.long

theorem IsSymmetry.inward (s : Δ.IsSymmetry η) : Δ.Inward (η x) ↔ Δ.Inward x := by simp only [Inward, s.opp, s.long]

theorem IsSymmetry.branches (s : Δ.IsSymmetry η) (first : Δ.first (η x) = !Δ.first x) :
    η x ∈ Δ.branches false ↔ x ∈ Δ.branches true := by
  have degree : #(Δ.endless.filter fun y => Δ.piece y = Δ.piece x) =
      #(Δ.endless.filter fun y => Δ.piece y = Δ.piece (η x)) := card_equiv η (by simp [s.endless, s.piece])
  simp [Diagram.branches, s.endless, first, degree]

theorem Inward.opp_ne : Δ.Inward x → Δ.opp x ≠ x := fun ⟨_, mem, notMem⟩ eq => notMem (eq.symm ▸ mem)

theorem Inward.not_opp : Δ.Inward x → Δ.opp (Δ.opp x) = x → ¬ Δ.Inward (Δ.opp x) := fun ⟨j, mem, notMem⟩ eq ⟨k, a, b⟩ =>
  (le_total j k).elim (fun le => notMem (mem_long_of_le le a)) fun le => b (eq.symm ▸ mem_long_of_le le mem)

theorem Inward.opp_notMem_endless : Δ.Inward x → Δ.opp x ∉ Δ.endless :=
  fun ⟨k, _, notMem⟩ mem => notMem (mem_long_of_endless mem k)

theorem IsCore.not_inward (core : Δ.IsCore x) : ¬ Δ.Inward x := fun ⟨k, mem, notMem⟩ => notMem ((core.2 k).1 mem)

/-- The piece hangs in a tree whose root has an end of the core with the property `P`. -/
private inductive Hangs (P : Fin Δ.size → Prop) : ℕ → Prop
  | root {x : Fin Δ.size} : Δ.IsCore x → P x → Hangs P (Δ.piece x)
  | child {x : Fin Δ.size} : Δ.Inward x → Hangs P (Δ.piece (Δ.opp x)) → Hangs P (Δ.piece x)

namespace Valid

variable (h : Δ.Valid)
include h

theorem isSymmetry_act : Δ.IsSymmetry Δ.act := ⟨h.opp_act, h.piece_act⟩

/-- A property of pieces that spreads across every curve holds on all pieces of a class, if it holds on one. -/
theorem spread (P : ℕ → Prop) (across : ∀ x, P (Δ.piece x) → P (Δ.piece (Δ.opp x))) (same : Δ.first x = Δ.first y)
    (start : P (Δ.piece x)) : P (Δ.piece y) := by
  have path := h.connected x y same
  clear same
  induction path with
  | refl => exact start
  | tail _ step ih => exact step.elim (· ▸ ih) (· ▸ across _ ih)

theorem leads_opp (ne : Δ.opp x ≠ x) (same : Δ.piece y = Δ.piece x) (other : y ≠ x) : Δ.Leads (Δ.opp x) y := by
  rw [Leads, h.opp_opp]
  exact ⟨ne.symm, same, other⟩

/-! ## The trees and the core -/

/-- An end is a puncture, belongs to the core, or points inward or outward. -/
theorem end_cases (x : Fin Δ.size) : Δ.opp x = x ∨ Δ.IsCore x ∨ Δ.Inward x ∨ Δ.Inward (Δ.opp x) := by
  simp only [IsCore, Inward, h.opp_opp]
  grind

/-- If one end of a piece points inward, then its other curves lead outward. -/
theorem inward_opp (inward : Δ.Inward x) (same : Δ.piece y = Δ.piece x) (other : y ≠ x) (ne : Δ.opp y ≠ y) :
    Δ.Inward (Δ.opp y) := by
  have leads := h.leads_opp inward.opp_ne same other
  obtain ⟨k, mem, notMem⟩ := inward
  refine ⟨k, mem_long_of_le k.le_succ (mem_long_succ.2 ⟨x, mem, h.leads_opp ne same.symm other.symm⟩), fun hy => ?_⟩
  exact notMem (mem_long_of_le k.le_succ (mem_long_succ.2 ⟨y, h.opp_opp y ▸ hy, leads⟩))

/-- A piece has at most one inward end. -/
theorem inward_unique (hx : Δ.Inward x) (hy : Δ.Inward y) (same : Δ.piece y = Δ.piece x) : y = x :=
  by_contra fun other => hy.not_opp (h.opp_opp y) (h.inward_opp hx same other hy.opp_ne)

theorem isCore_opp (core : Δ.IsCore x) : Δ.IsCore (Δ.opp x) := by
  rw [IsCore, h.opp_opp]
  exact ⟨core.1.symm, fun k => (core.2 k).symm⟩

theorem piece_ne_of_isCore (inward : Δ.Inward x) (core : Δ.IsCore y) : Δ.piece y ≠ Δ.piece x := fun same =>
  (h.isCore_opp core).not_inward (h.inward_opp inward same (fun eq => core.not_inward (eq ▸ inward)) core.1)

/-- If the core passes through a piece, then its walks are endless. -/
theorem endless_of_isCore (hx : Δ.IsCore x) (hy : Δ.IsCore y) (same : Δ.piece y = Δ.piece x) (other : y ≠ x) :
    x ∈ Δ.endless ∧ y ∈ Δ.endless := by
  suffices ∀ k, x ∈ Δ.long k ∧ y ∈ Δ.long k from this _
  intro k
  induction k with
  | zero => exact ⟨mem_long_zero, mem_long_zero⟩
  | succ k ih => exact ⟨(hx.2 _).2 (mem_long_succ.2 ⟨y, ih.2, h.leads_opp hx.1 same other⟩),
      (hy.2 _).2 (mem_long_succ.2 ⟨x, ih.1, h.leads_opp hy.1 same.symm other.symm⟩)⟩

/-- **The core is connected.** A property of its ends that passes across curves and through pieces holds on the whole
core of a class, if it holds at one end. -/
theorem core_induction {P : Fin Δ.size → Prop} (across : ∀ x, P x → P (Δ.opp x))
    (through : ∀ x y, Δ.IsCore x → Δ.IsCore y → Δ.piece y = Δ.piece x → P x → P y) (hx : Δ.IsCore x) (hy : Δ.IsCore y)
    (same : Δ.first x = Δ.first y) (start : P x) : P y := by
  have of_hangs {p y} (hangs : Hangs P p) (eq : Δ.piece y = p) (core : Δ.IsCore y) : P y := by
    cases hangs with
    | root hz holds => exact through _ y hz core eq holds
    | child inward _ => exact (h.piece_ne_of_isCore inward core eq).elim
  have parent {p z} (hangs : Hangs P p) (eq : Δ.piece z = p) (inward : Δ.Inward z) : Hangs P (Δ.piece (Δ.opp z)) := by
    cases hangs with
    | root core _ => exact (h.piece_ne_of_isCore inward core eq.symm).elim
    | child inward' above => rwa [h.inward_unique inward' inward eq]
  refine of_hangs (h.spread (Hangs P) (fun z hangs => ?_) same (.root hx start)) rfl hy
  obtain fixed | core | inward | outward := h.end_cases z
  · rwa [fixed]
  · exact .root (h.isCore_opp core) (across z (of_hangs hangs rfl core))
  · exact parent hangs rfl inward
  · exact .child outward (by rwa [h.opp_opp])

/-! ## Counting the branches -/

/-- If there is an endless walk, then one begins on every piece. -/
theorem exists_endless (mem : x ∈ Δ.endless) (same : Δ.first x = Δ.first y) :
    ∃ z ∈ Δ.endless, Δ.piece z = Δ.piece y := by
  refine h.spread (fun p => ∃ z ∈ Δ.endless, Δ.piece z = p) (fun w ⟨z, hz, eq⟩ => ?_) same ⟨x, mem, rfl⟩
  by_cases fixed : Δ.opp w = w
  · exact ⟨z, hz, by rwa [fixed]⟩
  obtain rfl | other := eq_or_ne z w
  · exact (mem_endless.1 hz).imp fun _ k => ⟨k.1, k.2.2.1⟩
  · exact ⟨_, mem_endless.2 ⟨z, hz, h.leads_opp fixed eq other⟩, rfl⟩

/-- **The core has at most `6b` ends at its branch points.** Remove the trees, which have as many pieces as curves.
Every piece that is left has at least two ends of the core, and if it has `d ≥ 3` of them then `d ≤ 3 (d - 2)`. -/
theorem card_branches_le {b : ℕ} (betti : Δ.BettiLE b) : #(Δ.branches true) ≤ 6 * b := by
  classical
  obtain empty | ⟨a, ha⟩ := (Δ.branches true).eq_empty_or_nonempty
  · simp [empty]
  let pieces := (univ.filter fun x => Δ.first x).image Δ.piece
  let sides := univ.filter fun x => Δ.first x ∧ Δ.opp x ≠ x
  let inward := univ.filter fun x => Δ.first x ∧ Δ.Inward x
  let outward := univ.filter fun x => Δ.first x ∧ Δ.Inward (Δ.opp x)
  let part (s : Finset (Fin Δ.size)) (p : ℕ) := s.filter fun x => Δ.piece x = p
  -- The count on one piece. It has an inward end, or at least two endless ones.
  have each (p) (hp : p ∈ pieces) :
      6 + 3 * #(part outward p) + #(part (Δ.branches true) p) ≤ 3 * #(part sides p) + 3 * #(part inward p) := by
    obtain ⟨y, first, rfl⟩ : ∃ y, Δ.first y = true ∧ Δ.piece y = p := by simpa [pieces] using hp
    obtain ⟨x, hx, same⟩ := h.exists_endless (mem_filter.1 ha).1 ((mem_filter.1 ha).2.1.trans first.symm)
    have mem : x ∈ part Δ.endless (Δ.piece y) := mem_filter.2 ⟨hx, same⟩
    have side {x} (hx : x ∈ Δ.endless) : Δ.opp x ≠ x := (mem_endless.1 hx).elim fun _ k => k.2.1
    have sum : #(part outward (Δ.piece y)) + #(part Δ.endless (Δ.piece y)) ≤ #(part sides (Δ.piece y)) := by
      rw [← card_union_of_disjoint (disjoint_left.2 fun z hz hz' =>
        (mem_filter.1 (mem_filter.1 hz).1).2.2.opp_notMem_endless ((h.opp_opp z).symm ▸ (mem_filter.1 hz').1))]
      refine card_le_card fun z hz => ?_
      simp only [part, outward, sides, mem_union, mem_filter, mem_univ, true_and] at hz ⊢
      obtain ⟨⟨first, out⟩, eq⟩ | ⟨hz, eq⟩ := hz
      · exact ⟨⟨first, fun fixed => out.opp_ne (congrArg _ fixed)⟩, eq⟩
      · exact ⟨⟨(h.first_eq eq).trans first, side hz⟩, eq⟩
    have two : 0 < #(part inward (Δ.piece y)) ∨ 1 < #(part Δ.endless (Δ.piece y)) := by
      by_cases back : Δ.opp x ∈ Δ.endless
      · obtain ⟨z, hz, -, eq, other⟩ := mem_endless.1 back
        rw [h.opp_opp] at eq other
        exact .inr (one_lt_card.2 ⟨z, mem_filter.2 ⟨hz, eq.trans same⟩, x, mem, other⟩)
      · exact .inl (card_pos.2
          ⟨x, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ x, (h.first_eq same).trans first, _, hx, back⟩, same⟩⟩)
    have few : #(part (Δ.branches true) (Δ.piece y)) ≤ #(part Δ.endless (Δ.piece y)) :=
      card_le_card (filter_subset_filter _ (filter_subset ..))
    have three (pos : 0 < #(part (Δ.branches true) (Δ.piece y))) : 3 ≤ #(part Δ.endless (Δ.piece y)) := by
      obtain ⟨z, hz⟩ := card_pos.1 pos
      exact (mem_filter.1 hz).2 ▸ (mem_filter.1 (mem_filter.1 hz).1).2.2
    have := card_pos.2 ⟨x, mem⟩
    omega
  -- In the sum over all pieces, the inward ends cancel against the outward ones.
  have total {s : Finset (Fin Δ.size)} (hs : ∀ x ∈ s, Δ.first x) : ∑ p ∈ pieces, #(part s p) = #s :=
    (card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem _ (mem_filter.2 ⟨mem_univ x, hs x hx⟩)).symm
  have paired : #inward ≤ #outward :=
    card_le_card_of_injOn Δ.opp (fun x => by simp [inward, outward, h.first_opp, h.opp_opp])
      (Function.Involutive.injective h.opp_opp).injOn
  have sum := sum_le_sum each
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at sum
  rw [total (s := outward) fun x hx => (mem_filter.1 hx).2.1, total (s := sides) fun x hx => (mem_filter.1 hx).2.1,
    total (s := inward) fun x hx => (mem_filter.1 hx).2.1,
    total (s := Δ.branches true) fun x hx => (mem_filter.1 hx).2.1] at sum
  have : #sides + 2 ≤ 2 * (#pieces + b) := betti
  omega

end Valid

end Diagram

end MappingClasses
