import Shared.Complexity.PermGroups.SimsFilter
import Shared.Complexity.PermGroups.Transversals

/-!
# The Schreier–Sims algorithm

Coset representatives are found by breadth-first search, Schreier's lemma turns them into generators of the subgroup,
and Sims's filter keeps these few. So we can go down a chain of point stabilizers, and thereby pass from any generators
of a coset to the canonical ones.
-/

noncomputable section

namespace PermGroups

open Complexity Equiv Finset MulAction Pointwise

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {S : ∀ a, Finset (Perm (V a))} {H : ∀ a, Subgroup (Perm (V a))} {b : ∀ a, Perm (V a)}

/-- The search for coset representatives, broken off when there are more than `n`. -/
theorem exists_representatives {n : α → ℕ} (hV : Listed e V) (hS : PTime e S) (hn : PTime e n)
    (hH : PDec (ext e fun a => Perm (V a)) fun p => p.2 ∈ H p.1) :
    ∃ R : ∀ a, Finset (Perm (V a)), PTime e R ∧ ∀ a, 1 ∈ R a ∧ IsPartialTransversal (.closure ↑(S a)) (H a) (R a) ∧
      (#(R a) ≤ n a → IsTransversal (.closure ↑(S a)) (H a) (R a)) := by
  classical
  have small : SmallIf e fun a (R : Finset (Perm (V a))) =>
      #R ≤ n a + 1 ∧ 1 ∈ R ∧ IsPartialTransversal (.closure ↑(S a)) (H a) R :=
    (SmallIf.finset_card_le hn.succ.pbound (.permutations hV)).mono fun _ _ h => h.1
  obtain ⟨R, hR, done⟩ := small.local_search (fun _ => {1})
    (fun a R => (((S a ∪ (S a).image (·⁻¹)) ×ˢ R).filter fun p => #R ≤ n a ∧ ∀ r ∈ R, ¬r⁻¹ * (p.1 * p.2) ∈ H a).image
      fun p => insert (p.1 * p.2) R)
    (fun a R => n a + 1 - #R) (by polytime) (by polytime) (by polytime)
    (fun _ => ⟨by simp, by simp, by simp, by simp⟩) fun a R ⟨_, one, inv⟩ R' move => by
      obtain ⟨⟨s, r⟩, h, rfl⟩ := mem_image.1 move
      simp only [mem_filter, mem_product, mem_union, mem_image] at h
      obtain ⟨⟨hs, hr⟩, few, new⟩ := h
      have hs : s ∈ Subgroup.closure (S a : Set (Perm (V a))) := by
        obtain hs | ⟨s, hs, rfl⟩ := hs
        exacts [Subgroup.subset_closure hs, inv_mem (Subgroup.subset_closure hs)]
      have := card_insert_of_notMem (s := R) (a := s * r) fun h => new _ h (by rw [inv_mul_cancel]; exact one_mem _)
      dsimp only
      exact ⟨⟨by omega, mem_insert_of_mem one, inv.insert (mul_mem hs (inv.mem r hr)) new⟩, by omega⟩
  refine ⟨R, hR, fun a => ?_⟩
  obtain ⟨⟨-, one, inv⟩, stuck⟩ := done a
  refine ⟨one, inv, fun few => ⟨inv, covers_of_generators one fun s hs r hr => ?_⟩⟩
  have hs : s ∈ S a ∪ (S a).image (·⁻¹) := mem_union.2 (hs.imp id fun h => mem_image.2 ⟨_, h, inv_inv s⟩)
  by_contra new
  exact filter_eq_empty_iff.1 (image_eq_empty.1 stuck) (mem_product.2 ⟨hs, hr⟩ : (s, r) ∈ _)
    ⟨few, fun r' hr' h => new ⟨r', hr', h⟩⟩

/-- For a subgroup of polynomial index with a membership test, coset representatives and generators can be computed. -/
theorem exists_schreier_generators (hV : Listed e V) (hS : PTime e S)
    (hH : PDec (ext e fun a => Perm (V a)) fun p => p.2 ∈ H p.1)
    (index : PBound e fun a => (H a).relIndex (.closure ↑(S a))) :
    ∃ R T : ∀ a, Finset (Perm (V a)), PTime e R ∧ PTime e T ∧
      ∀ a, IsTransversal (.closure ↑(S a)) (H a) (R a) ∧ Subgroup.closure ↑(T a) = .closure ↑(S a) ⊓ H a := by
  classical
  obtain ⟨n, hn, le⟩ := index.exists_ptime
  obtain ⟨R, hR, found⟩ := exists_representatives hV hS hn hH
  refine ⟨R, fun a => ((S a ∪ (S a).image (·⁻¹)).biUnion fun s => (R a).biUnion fun r =>
    (R a).image fun r' => r'⁻¹ * (s * r)).filter (· ∈ H a), hR, by polytime, fun a => ?_⟩
  obtain ⟨one, part, full⟩ := found a
  have full := full (part.card_le.trans (le a))
  refine ⟨full, full.closure_eq one fun t => ?_⟩
  simp only [mem_coe, mem_filter, mem_biUnion, mem_union, mem_image, inv_eq_iff_eq_inv, exists_eq_right]
  exact and_comm

/-- The coset given by an element and generators of the group. -/
def spanned {A : Type} [Group A] (s : A × Finset A) : Set A := s.1 • (Subgroup.closure (s.2 : Set A) : Set A)

/-- One step down the chain of stabilizers. -/
theorem exists_grant {s : ∀ a, Perm (V a) × Finset (Perm (V a))} {p : ∀ a, V a × V a} (hV : Listed e V) (hs : PTime e s)
    (hp : PTime e p) : ∃ t : ∀ a, Perm (V a) × Finset (Perm (V a)), PTime e t ∧
      ∀ a, spanned (t a) = grant (spanned (s a)) (p a) := by
  obtain ⟨R, T, hR, hT, spec⟩ := exists_schreier_generators (H := fun a => stabilizer (Perm (V a)) (p a).1) hV hs.snd
    (show PDec (ext e fun a => Perm (V a)) fun q => q.2 (p q.1).1 = (p q.1).1 by polytime)
    ((PTime.fintypeCard hV).pbound.of_le fun _ => relIndex_stabilizer_le 1 fun _ _ => mem_univ _)
  refine ⟨fun a => ((sorted (R a)).find? fun r => decide (((s a).1 * r) • (p a).1 = (p a).2)).elim (s a)
    fun r => ((s a).1 * r, T a), by polytime, fun a => ?_⟩
  obtain ⟨reps, gens⟩ := spec a
  dsimp only
  cases found : (sorted (R a)).find? fun r => decide (((s a).1 * r) • (p a).1 = (p a).2) with
  | none =>
    refine (ite_eq_right fun ⟨g, hg, sends⟩ => ?_).symm
    obtain ⟨r, hr, same⟩ := reps.covers _ (mem_smul_iff.1 hg)
    refine List.find?_eq_none.1 found r (mem_sorted.2 hr) (decide_eq_true ?_)
    rw [mul_smul, ← inv_mul_mem_stabilizer.1 same, mul_smul, smul_inv_smul, sends]
  | some r =>
    have hr := reps.mem r (mem_sorted.1 (List.mem_of_find?_eq_some found))
    have sends : ((s a).1 * r) • (p a).1 = (p a).2 := by simpa only [decide_eq_true_eq] using List.find?_some found
    have eq : spanned ((s a).1 * r, T a) = sending (spanned (s a)) (p a).1 (p a).2 := by
      ext g
      rw [mem_sending, spanned, spanned, mem_smul_iff, mem_smul_iff, SetLike.mem_coe, SetLike.mem_coe, gens,
        Subgroup.mem_inf, inv_mul_mem_stabilizer, sends, mul_inv_rev, mul_assoc, mul_mem_cancel_left (inv_mem hr)]
    exact eq.trans (ite_eq_left (eq ▸ ⟨_, 1, SetLike.mem_coe.2 (one_mem _), rfl⟩)).symm

/-- The permutation that is left after a list of wishes can be computed. -/
theorem exists_foldl_grant {s : ∀ a, Perm (V a) × Finset (Perm (V a))} {l : ∀ a, List (V a × V a)} (hV : Listed e V)
    (hs : PTime e s) (hl : PTime e l) :
    ∃ g : ∀ a, Perm (V a), PTime e g ∧ ∀ a, g a ∈ (l a).foldl grant (spanned (s a)) := by
  obtain ⟨t, ht, granted⟩ := exists_grant
    (e := ext (ext e fun a => Perm (V a) × Finset (Perm (V a))) fun q => V q.1 × V q.1) (V := fun q => V q.1.1)
    (s := fun q => q.1.2) (p := fun q => q.2) (by polytime) (by polytime) (by polytime)
  obtain ⟨T, hT, filtered⟩ := exists_few_generators ht.fst.equivCoe.listed ht.snd
  let next (a s p) := ((t ⟨⟨a, s⟩, p⟩).1, T ⟨⟨a, s⟩, p⟩)
  have small := (SmallIf.of_bounded (P := fun _ _ => True) (.permutations hV)).prod (.finset_card_le
    (n := fun a => #(s a).2 + (Fintype.card (V a) * Fintype.card (V a) + 1)) (by polytime) (.permutations hV))
  refine ⟨_, (PTime.foldl_of_invariant (f := next)
    (fun a _ y => #y.2 ≤ #(s a).2 + (Fintype.card (V a) * Fintype.card (V a) + 1))
    (small.mono fun _ _ ⟨_, _, h⟩ => ⟨trivial, h⟩) (fun _ => Nat.le_add_right ..)
    (fun a _ y p _ _ => (filtered ⟨⟨a, y⟩, p⟩).1.trans (Nat.le_add_left ..)) hl hs (ht.fst.pair hT)).fst, fun a => ?_⟩
  rw [List.foldl_hom spanned (g₁ := next a) fun y p =>
    (granted ⟨⟨a, y⟩, p⟩).symm.trans (by simp only [spanned, next, (filtered _).2])]
  exact ⟨1, SetLike.mem_coe.2 (one_mem _), mul_one _⟩

/-- **From any generators to the canonical ones.** -/
theorem ptime_spanned {s : ∀ a, Perm (V a) × Finset (Perm (V a))} (hV : Listed e V) (hs : PTime e s) :
    PTime e fun a => spanned (s a) := by
  classical
  obtain ⟨g, hg, left⟩ := exists_foldl_grant (e := ext e fun a => List (V a × V a)) (V := fun q => V q.1)
    (s := fun q => s q.1) (l := fun q => q.2) (by polytime) (by polytime) (by polytime)
  have coset (a) : IsCoset (spanned (s a)) := (isCoset_coe _).smul _
  have only (a l σ) (all : ∀ p, p ∈ l) : σ ∈ l.foldl grant (spanned (s a)) ↔ g ⟨a, l⟩ = σ :=
    ⟨fun h => foldl_grant_subsingleton all (left ⟨a, l⟩) h, fun h => h ▸ left ⟨a, l⟩⟩
  have lists : PTime e fun a => insert (allOf (V a × V a))
      ((range ((allOf (V a × V a)).length + 1) ×ˢ (univ : Finset (V a × V a))).image fun q => wishes q.1 q.2) := by
    polytime
  have gens : PTime e fun a => generators (spanned (s a)) :=
    (lists.image (f := fun a l => g ⟨a, l⟩) hg).congr fun a => Finset.ext fun σ => by
      have wish (i p) := only a (wishes i p) σ fun _ => by simp [wishes]
      simp only [(coset a).mem_generators, only a _ σ mem_allOf, wish, image_insert, mem_insert, image_image, mem_image,
        mem_product, mem_range, mem_univ, and_true, Nat.lt_succ_iff]
      exact or_congr eq_comm ⟨fun ⟨i, hi, p, h⟩ => ⟨(i, p), hi, h⟩, fun ⟨q, hi, h⟩ => ⟨q.1, hi, q.2, h⟩⟩
  have code : PTime e fun a => setCode (spanned (s a)) :=
    ((PTime.allOf hV).pair ((PTime.const true).pair gens)).congr fun a => by simp [setCode, coset a]
  exact code

end PermGroups
