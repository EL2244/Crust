import MappingClasses.Closed.Realization.Folded
import MappingClasses.Closed.Realization.Presentations
import MappingClasses.Periodic.ConePoints
import MappingClasses.Periodic.Rank

/-!
# Standard generators on punctured surfaces

The lifts of the powers of a periodic class preserve a tiling by ideal polygons (`Periodic/Realization`), so they have a
standard presentation. For the identity this is the usual presentation of the deck group, and its genus is that of
Euler's formula. Conversely, every shape with a puncture and negative Euler characteristic belongs to a surface.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Orbifold

/-- `S` is a standard system of generators of the deck group. The holes are the punctures, and the generator of the hole
`j` is the loop around `cusp j`. -/
structure IsStandard (Q : Triangulation) (σ : Shape) (S : Letter → Q.deck) (cusp : ℕ → Cusp) : Prop
    extends σ.Presents S where
  loop : ∀ j ∈ σ.holes, (S (.x j)).1 = Q.loop (cusp j)
  existsUnique : ∀ p, ∃! j, j ∈ σ.holes ∧ Q.puncture (cusp j) = Q.puncture p

/-- The members of a finite list can be numbered, beginning with any one of them. -/
private theorem exists_names {ι : Type} {L : List ι} (nodup : L.Nodup) (all : ∀ i, i ∈ L) (i : ι) :
    ∃ (first : ℕ) (l : List ℕ) (named : ℕ → ι), (first :: l).Nodup ∧ named first = i ∧
      ∀ i, ∃! j, j ∈ first :: l ∧ named j = i := by
  classical
  have perm := List.perm_cons_erase (all i)
  generalize L.erase i = rest at perm
  refine ⟨0, (List.range rest.length).map Nat.succ, ((i :: rest).getD · i), ?_, rfl, fun k => ?_⟩ <;>
    rw [← List.range_succ_eq_map]
  · exact List.nodup_range
  obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem (perm.mem_iff.1 (all k))
  refine ⟨j, ⟨List.mem_range.2 lt, (List.getElem_eq_getD _).symm⟩, fun j' ⟨lt', eq⟩ => ?_⟩
  exact (perm.nodup nodup).getElem_inj_iff.1 ((List.getElem_eq_getD (h := List.mem_range.1 lt') _).trans eq)

private theorem isRootOfLoop_conj {T : Triangulation} {G : Subgroup (Perm Cusp)} {p : Cusp} {τ γ : G}
    (h : T.IsRootOfLoop p τ) (hγ : IsLift T T γ.1) : T.IsRootOfLoop (γ.1 p) (γ * τ * γ⁻¹) where
  apply_eq := by simp [h.apply_eq]
  generates δ fixed :=
    (h.generates (γ⁻¹ * δ * γ) (by simp [fixed])).imp fun i eq => by rw [conj_zpow, ← eq]; simp [mul_assoc]
  exists_pow := h.exists_pow.imp fun n eq => by rw [hγ.loop_apply, ← eq]; exact conj_pow
  orderOf_eq := .trans (orderOf_eq_orderOf_iff.2 fun n => by simp) h.orderOf_eq

/-- The lifts of the powers of a periodic class have a standard presentation. The holes are the cone points and the
punctures of the quotient, and the first hole is a puncture. -/
theorem exists_presents_overgroup {T : Triangulation} {g : Perm Cusp} (hg : IsLift T T g) (periodic : T.IsPeriodic g) :
    ∃ (σ : Shape) (S : Letter → T.overgroup g), σ.Presents S ∧
      (∀ j ∈ σ.holes, S (.x j) ≠ 1 ∧ (IsOfFinOrder (S (.x j)) ∨ ∃ p, T.IsRootOfLoop p (S (.x j)))) ∧
      (∀ p, ∃! j, j ∈ σ.holes ∧ ∃ γ ∈ T.overgroup g, T.IsRootOfLoop (γ p) (S (.x j))) ∧
      ∃ j ∈ σ.holes.head?, ∃ p, T.IsRootOfLoop p (S (.x j)) := by
  obtain ⟨C⟩ := periodic.nonempty_cellulation hg
  obtain ⟨κ, d, orbits⟩ := C.exists_darts_over_punctures
  obtain ⟨below, under⟩ : ∃ below : Cusp → κ, ∀ {x k}, (∃ γ : T.overgroup g, γ.1 x = (d k).tail) ↔ k = below x :=
    ⟨fun x => (orbits x).choose, fun {x k} => ⟨(orbits x).choose_spec.2 k, (· ▸ (orbits x).choose_spec.1)⟩⟩
  have marks := C.marks d orbits
  obtain ⟨L, distinct, all, -⟩ := marks.isOrbifold
  obtain ⟨first, l, named, nodup, start, once⟩ := exists_names distinct all (.inr (below ⊤))
  obtain ⟨genus, S, presents, conj⟩ := marks.exists_presents nodup once (start ▸ (C.isRootOfLoop_mark _).orderOf_eq)
  choose path conj using fun j => isConj_iff.1 (conj j)
  have root {j k} (eq : named j = .inr k) : T.IsRootOfLoop ((path j).1 (d k).tail) (S (.x j)) :=
    conj j ▸ eq ▸ isRootOfLoop_conj (C.isRootOfLoop_mark _) (isLift_of_mem_overgroup hg (path j).2)
  have cone {j i} (eq : named j = .inl i) : S (.x j) ≠ 1 ∧ IsOfFinOrder (S (.x j)) := by
    simpa [← conj, eq, isOfFinOrder_iff_pow_eq_one] using And.intro (a := i.rotation ≠ 1) i.mark_ne i.isOfFinOrder
  refine ⟨_, S, presents, fun j _ => ?_,
    fun p => (existsUnique_congr fun j => and_congr_right' ?_).1 (once (.inr (below p))), first, rfl, _, root start⟩
  · cases eq : named j
    exacts [(cone eq).imp_right .inl, ⟨fun one => by simpa [one] using (root eq).orderOf_eq, .inr ⟨_, root eq⟩⟩]
  refine ⟨fun eq => ?_, fun ⟨γ, hγ, h⟩ => ?_⟩
  · obtain ⟨γ, moves⟩ := (under (x := p)).2 rfl
    exact ⟨_, (path j * γ).2, by simpa [moves] using root eq⟩
  cases eq : named j
  · exact (orderOf_eq_zero_iff.1 h.orderOf_eq (cone eq).2).elim
  obtain ⟨n, pow⟩ := h.exists_pow
  have fixed := pow ▸ Perm.pow_apply_eq_self_of_apply_eq_self (root eq).apply_eq n
  have same := ((T.zpow_loop_apply_eq_iff (i := 1)).1 fixed).resolve_right one_ne_zero
  exact congrArg _ (under.1 ⟨(path j)⁻¹ * ⟨γ, hγ⟩, by simp [← same]⟩)

variable {Q : Triangulation} {σ : Shape} {S : Letter → Q.deck} {cusp : ℕ → Cusp}

/-- The deck group has a standard system in which the punctures have any given names, in any given order. -/
theorem exists_isStandard_of_cusps {holes : List ℕ} (nodup : holes.Nodup) {p : ℕ → Cusp}
    (once : ∀ x, ∃! j, j ∈ holes ∧ Q.puncture (p j) = Q.puncture x) :
    ∃ g S cusp, IsStandard Q ⟨g, holes, nodup⟩ S cusp ∧ ∀ j, ∃ γ ∈ Q.deck, γ (p j) = cusp j := by
  obtain ⟨first, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (once ⊤).choose_spec.1.1)
  have trivial : Q.overgroup 1 = Q.deck := by simp [overgroup, Subgroup.zpowers_one_eq_bot]
  obtain ⟨C⟩ := trivial ▸ IsPeriodic.nonempty_cellulation ⟨1, one_pos, one_mem _⟩ (.one Q)
  choose d tail using fun j : {j // j ∈ first :: l} => C.exists_tail_eq (p j)
  have loop (j) : (C.mark 2 (d j)).1 = Q.loop (p j) := by
    have root := tail j ▸ C.isRootOfLoop_mark (d j)
    obtain ⟨k, eq⟩ := exists_eq_zpow_loop (C.mark 2 (d j)).2 root.apply_eq
    obtain ⟨n, pow⟩ := root.exists_pow
    have one : k * n = 1 := (Q.zpow_loop_inj (p := p j)).1 (by rwa [zpow_mul, ← eq, zpow_one, zpow_natCast])
    rw [← pow, ← zpow_natCast, Int.eq_one_of_mul_eq_one_left (by omega) one, zpow_one]
  have smooth (i : C.ConePoint) : False :=
    let ⟨_, pos, one⟩ := isOfFinOrder_iff_pow_eq_one.1 i.isOfFinOrder
    i.mark_ne (Subtype.ext (Q.eq_one_of_pow_eq_one i.rotation.2 pos (congrArg Subtype.val one)))
  have marks := C.marks d fun x => by
    obtain ⟨j, ⟨hj, same⟩, only⟩ := once x
    obtain ⟨γ, hγ, eq⟩ := puncture_eq_iff.1 same.symm
    exact ⟨⟨j, hj⟩, ⟨⟨γ, hγ⟩, eq.trans (tail ⟨j, hj⟩).symm⟩, fun i ⟨δ, eq⟩ =>
      Subtype.ext (only i ⟨i.2, by rw [← tail, ← eq, puncture_deck_apply δ.2]⟩)⟩
  obtain ⟨named, name⟩ : ∃ named : ℕ → C.ConePoint ⊕ {j // j ∈ first :: l}, ∀ j hj, named j = .inr ⟨j, hj⟩ :=
    ⟨fun j => if hj : j ∈ first :: l then .inr ⟨j, hj⟩ else .inr ⟨first, .head _⟩, fun _ hj => dite_eq_left hj⟩
  obtain ⟨g, S, presents, conj⟩ := marks.exists_presents (named := named) nodup
    (Sum.rec (fun i => (smooth i).elim) fun j => ⟨j, ⟨j.2, name j j.2⟩, fun i ⟨hi, eq⟩ => by
      cases (name i hi).symm.trans eq; rfl⟩) (name first (.head _) ▸ (C.isRootOfLoop_mark _).orderOf_eq)
  choose path conj using fun j => isConj_iff.1 (conj j)
  refine ⟨g, S, fun j => (path j).1 (p j), ⟨presents, fun j hj => ?_, ?_⟩, fun j => ⟨_, (path j).2, rfl⟩⟩
  · rw [← conj, name j hj, loop_deck_apply (path j).2, ← loop ⟨j, hj⟩]
    rfl
  · simpa only [puncture_deck_apply (path _).2] using once

/-- Every surface has a standard system of generators. -/
theorem exists_isStandard (Q : Triangulation) : ∃ σ S cusp, IsStandard Q σ S cusp := by
  classical
  obtain ⟨_, S, cusp, h, -⟩ := exists_isStandard_of_cusps (Q := Q) (p := Function.invFun Q.puncture)
    ((List.nodup_range (n := Q.size)).filter fun j => ∃ x, Q.puncture x = j) fun x =>
      ⟨Q.puncture x, ⟨by simp [Q.puncture_lt], Function.invFun_eq ⟨x, rfl⟩⟩, fun j ⟨hj, eq⟩ =>
        (Function.invFun_eq (of_decide_eq_true (List.mem_filter.1 hj).2)).symm.trans eq⟩
  exact ⟨_, S, cusp, h⟩

namespace IsStandard

theorem orderOf_hole (h : IsStandard Q σ S cusp) {j : ℕ} (hj : j ∈ σ.holes) : orderOf (S (.x j)) = 0 :=
  orderOf_eq_zero_iff'.2 fun _ pos one =>
    Q.loop_ne_one _ (h.loop j hj ▸ Q.eq_one_of_pow_eq_one (S (.x j)).2 pos (congrArg Subtype.val one))

/-- The relator is the only relation. -/
theorem exists_hom_of_relator (h : IsStandard Q σ S cusp) {H : Type} [Group H] {Y : Letter → H}
    (relator : σ.relator Y = 1) : ∃ f : Q.deck →* H, ∀ l ∈ σ.letters, f (S l) = Y l :=
  h.exists_hom Y relator fun j hj => by rw [h.orderOf_hole hj, pow_zero]

theorem vertices_eq_length (h : IsStandard Q σ S cusp) : Q.vertices = σ.holes.length := by
  have range : Set.range Q.puncture = (fun j => Q.puncture (cusp j)) '' σ.holes.toFinset :=
    Set.ext fun _ => ⟨fun ⟨x, eq⟩ => by simpa [← eq] using (h.existsUnique x).exists, fun ⟨_, _, eq⟩ => ⟨_, eq⟩⟩
  rw [← ncard_range_puncture, range, Set.InjOn.ncard_image fun i hi j hj eq =>
    (h.existsUnique _).unique ⟨List.mem_toFinset.1 hi, eq⟩ ⟨List.mem_toFinset.1 hj, rfl⟩,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup σ.nodup]

/-- Euler's formula. Both sides exceed the rank of the deck group by one. -/
theorem euler_formula (h : IsStandard Q σ S cusp) : Q.size / 6 + 2 = 2 * σ.genus + σ.holes.length := by
  have rank := Nat.pow_right_injective le_rfl (Q.card_hom_deck.symm.trans (h.card_hom fun _ => h.orderOf_hole))
  have := List.length_pos_of_mem (h.existsUnique ⊤).choose_spec.1.1
  omega

/-- The genus that `Definitions` computes from Euler's formula is the number of handles. -/
theorem genus_eq_genus (h : IsStandard Q σ S cusp) : Q.genus = σ.genus := by
  have := h.euler_formula
  rw [Triangulation.genus, h.vertices_eq_length]
  omega

end IsStandard

/-- There is a surface of every shape that has a puncture and negative Euler characteristic. Just one edge begins at
each puncture but the first. -/
theorem Shape.exists_triangulation (σ : Shape) (punctured : σ.holes ≠ [])
    (negative : 2 < 2 * σ.genus + σ.holes.length) :
    ∃ Q S cusp, IsStandard Q σ S cusp ∧ ∀ j ∈ σ.holes.tail, Q.HasValenceOne (cusp j) := by
  obtain ⟨g, _ | ⟨first, l⟩, nodup⟩ := σ
  · exact (punctured rfl).elim
  obtain ⟨Q, p, size, once, valence⟩ := exists_folded_surface g l.length (Nat.le_of_lt_succ negative)
  obtain ⟨g', S, cusp, h, lies⟩ := exists_isStandard_of_cusps (Q := Q) (p := fun j => p ((first :: l).idxOf j)) nodup
    fun x => by
      obtain ⟨i, ⟨le, same⟩, only⟩ := once x
      refine ⟨(first :: l)[i]'(Nat.lt_succ_of_le le), ⟨List.getElem_mem _, by rwa [nodup.idxOf_getElem]⟩, fun j h => ?_⟩
      simp only [← only _ ⟨Nat.le_of_lt_succ (List.idxOf_lt_length_of_mem h.1), h.2⟩, List.getElem_idxOf]
  obtain rfl : g' = g := by have : _ = 2 * g' + (l.length + 1) := h.euler_formula; omega
  refine ⟨Q, S, cusp, h, fun j (hj : j ∈ l) => ?_⟩
  obtain ⟨y, e, edge, alone⟩ := valence _ (List.idxOf_lt_length_of_mem hj)
  obtain ⟨γ, hγ, eq⟩ := lies j
  rw [List.idxOf_cons_ne _ (ne_of_mem_of_not_mem hj (List.nodup_cons.1 nodup).1).symm] at eq
  exact ⟨_, e, eq ▸ edge.map hγ, alone⟩

end Orbifold

end MappingClasses
