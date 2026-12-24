import BraidConjugacy.Rotation.Generator
import BraidConjugacy.Rotation.Tubular

/-!
# Tuples that are rotations outside their tubes

This is case (iii) of the paper's Section 18.4. Shrink each tube to a peg, conjugate the two tuples of rotations with
the prescribed bijection of the pegs, and cable the conjugator.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup hiding map_mul map_inv
open Finset Frame Complexity

/-- Outside the tubes of `T`, some power of `h` is a power of the full twist. -/
def PeriodicOutside (n : ℕ) (T : Frame) (h : Braid) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ p : ℤ, h ^ q * fullTwist n ^ p ∈ T.inside n

/-- The members of the first tuple and their commutators are periodic outside the tubes of `T`. -/
def Problem.RotatesOutside (I : Problem) (T : Frame) : Prop :=
  ∀ f ∈ I.2, PeriodicOutside I.1 T (braid f.1) ∧
    ∀ g ∈ I.2, PeriodicOutside I.1 T (braid f.1 * braid g.1 * (braid f.1)⁻¹ * (braid g.1)⁻¹)

namespace Rotation

/-- A word whose permutation sorts the values `π 0, …, π (k - 1)`, by insertion. -/
def sortingWord (π : ℕ → ℕ) (k : ℕ) : Word :=
  (List.range k).flatMap fun i => passWord #((range i).filter (π · < π i)) (i - #((range i).filter (π · < π i)))

theorem sortingWord_spec (π : ℕ → ℕ) (k : ℕ) (inj : ∀ i < k, ∀ j < k, π i = π j → i = j) :
    braid (sortingWord π k) ∈ Br 0 k ∧ ∀ j < k, perm (braid (sortingWord π k)) #((range k).filter (π · < π j)) = j := by
  induction k with
  | zero => exact ⟨one_mem _, by simp⟩
  | succ k ih =>
    obtain ⟨mem, sorts⟩ := ih fun i hi j hj => inj i (by omega) j (by omega)
    rw [sortingWord, List.range_succ, List.flatMap_append, List.flatMap_singleton, braid_append, ← sortingWord]
    have count (j : ℕ) :
        #((range (k + 1)).filter (π · < π j)) = #((range k).filter (π · < π j)) + if π k < π j then 1 else 0 := by
      simp only [card_filter, sum_range_succ]
    have mono {i j : ℕ} (h : π i < π j) : (range k).filter (π · < π i) ⊆ (range k).filter (π · < π j) :=
      fun _ hx => mem_filter.2 ((mem_filter.1 hx).imp_right (·.trans h))
    have le : #((range k).filter (π · < π k)) ≤ k := (card_filter_le _ _).trans (card_range k).le
    generalize hr : #((range k).filter (π · < π k)) = r at le
    have pass := (onStrands_passWord (lo := r) (a := k - r)).mem
    refine ⟨mul_mem (Br_mono le_rfl k.le_succ mem) (Br_mono (Nat.zero_le _) (by omega) pass), fun j hj => ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, count]
    obtain rfl | lt := (Nat.le_of_lt_succ hj).eq_or_lt
    · rw [hr, ite_eq_right (lt_irrefl _), add_zero,
        ((encircles_of r).smul (braid (passWord r (j - r)))).unique
          ((passWord_smul r (j - r)).1 ▸ (encircles_of _).conj _),
        perm_of_outside mem (by omega)]
      omega
    refine Eq.trans (congrArg _ ?_) (sorts j lt)
    split_ifs with h
    · have few : #((range k).filter (π · < π j)) < k :=
        (card_lt_card ((filter_ssubset (p := (π · < π j))).2 ⟨j, mem_range.2 lt, lt_irrefl _⟩)).trans_eq (card_range k)
      obtain ⟨t, e⟩ := Nat.exists_eq_add_of_le (hr ▸ card_le_card (mono h))
      rw [e]
      exact ((encircles_of _).smul _).unique ((passWord_smul r (k - r)).2 t (by omega) ▸ encircles_of _)
    · have h : π j < π k := by have := inj j hj k (by omega); omega
      exact perm_of_outside pass (.inl (hr ▸ card_lt_card ⟨mono h, fun sub =>
        lt_irrefl _ (mem_filter.1 (sub (mem_filter.2 ⟨mem_range.2 lt, h⟩))).2⟩))

theorem perm_sortingWord {π : ℕ → ℕ} {k : ℕ} (inj : ∀ i < k, ∀ j < k, π i = π j → i = j) (maps : ∀ i < k, π i < k)
    {j : ℕ} (hj : j < k) : perm (braid (sortingWord π k))⁻¹ j = π j := by
  have injOn : Set.InjOn π (range k) := fun i hi j hj => inj i (by simpa using hi) j (by simpa using hj)
  have onto : (range k).image π = range k :=
    eq_of_subset_of_card_le (image_subset_iff.2 (by simpa using maps)) (card_image_of_injOn injOn).ge
  have : #((range k).filter (π · < π j)) = π j := by
    rw [← card_image_of_injOn (injOn.mono (coe_subset.2 (filter_subset _ _))), ← filter_image (p := (· < π j)), onto]
    exact (congrArg card (Finset.ext fun i => by have := maps j hj; simp; omega)).trans (card_range _)
  rw [map_inv, Equiv.Perm.inv_eq_iff_eq, ← this, (sortingWord_spec π k inj).2 j hj]

/-- The word that is formed by the first strand of each tube. -/
def tubularWord (n : ℕ) (T : Frame) (w : Word) : Word := deleteWord (T.2.erase n) (invRev T.1 ++ w ++ T.1)

/-- The conjugacy problem that is left when each tube is shrunk to a strand. -/
def tubularProblem (I : Problem) (T T' : Frame) : Problem :=
  (#T.2 - 1, I.2.map fun f => (tubularWord I.1 T f.1, tubularWord I.1 T' f.2))

/-- For each tube of `T`, the number of the tube of `T'` that is matched with it. -/
def partners (T T' : Frame) (graph : Finset (Finset ℕ × Finset ℕ)) : List ℕ :=
  (List.range (#T.2 - 1)).map fun j => ((List.range (#T.2 - 1)).find? fun k => (tube T j, tube T' k) ∈ graph).getD 0

/-- A word with one strand for each tube, whose permutation is the matching. -/
def matchingWord (T T' : Frame) (graph : Finset (Finset ℕ × Finset ℕ)) : Word :=
  invRev (sortingWord ((partners T T' graph).getD · 0) (#T.2 - 1))

/-- A braid that conjugates outside the tubes and matches the tubes as the graph says. -/
def realize (I : Problem) (T T' : Frame) (graph : Finset (Finset ℕ × Finset ℕ)) : Word :=
  let ψ := conjugateRotations (tubularProblem I T T') (matchingWord T T' graph)
  T'.1 ++ cableWord (((List.range (#T.2 - 1)).map (width T.2)).getD · 0) ψ ++ invRev T.1

@[polytime] theorem polyTime_realize :
    PolyTime fun p : Problem × Frame × Frame × Finset (Finset ℕ × Finset ℕ) => realize p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have : PolyTime fun p : Finset ℕ × ℕ => cutAt p.1 p.2 := by unfold cutAt; polytime
  have : PolyTime fun p : Frame × ℕ => tube p.1 p.2 := by unfold tube; polytime
  have : PolyTime fun p : Frame × Frame × Finset (Finset ℕ × Finset ℕ) => partners p.1 p.2.1 p.2.2 := by
    unfold partners; polytime
  have : PolyTime fun p : List ℕ × ℕ => sortingWord (p.1.getD · 0) p.2 := by unfold sortingWord; polytime
  unfold realize matchingWord tubularProblem; polytime

variable {n j : ℕ} {I : Problem} {T T' : Frame} {φ β : Braid} {ω : Finset ℕ → Finset ℕ}

theorem induces_tubularWord {w : Word} (hT : T.Valid n) (h : MapsTubes n (braid w) T T) :
    Induces T T (braid w) (braid (tubularWord n T w)) := by
  simpa only [tubularWord, braid_deleteWord, braid_append, braid_invRev] using induces_delete hT hT rfl h

attribute [local irreducible] tubularWord conjugateRotations

theorem mapsTubes_second {f : Word × Word} (hφ : I.Conjugator φ) (maps : MapsTubes I.1 φ T T') (hf : f ∈ I.2)
    (first : MapsTubes I.1 (braid f.1) T T) : MapsTubes I.1 (braid f.2) T' T' := by
  simpa [hφ.conj f hf] using (maps.mul first).mul maps.inv

/-- If a braid is periodic outside its tubes, then its tubular braid is periodic. -/
theorem Induces.isPeriodic (induces : Induces T T φ β) (hT : T.Valid n) :
    PeriodicOutside n T φ → IsPeriodic (#T.2 - 1) β := fun ⟨q, pos, p, e⟩ => by
  have := (induces.zpow q).mul ((induces_fullTwist hT).zpow p)
  rw [zpow_natCast, zpow_natCast] at this
  refine ⟨induces.mem, q, pos, -p, ?_⟩
  rw [zpow_neg, eq_inv_iff_mul_eq_one, this.unique hT ((induces_one_iff hT e.1).2 e)]

theorem tube_mem (hj : j < #T.2 - 1) : tube T j ∈ T.tubes := mem_tubes_iff.2 ⟨j, hj, rfl⟩

theorem matchingWord_spec (card : #T'.2 = #T.2) (bij : Set.BijOn ω T.tubes T'.tubes) :
    ∀ o, o = matchingWord T T' (T.tubes.image fun A => (A, ω A)) →
      braid o ∈ Br 0 (#T.2 - 1) ∧ ∀ j < #T.2 - 1, tube T' (perm (braid o) j) = ω (tube T j) := by
  have partner (j : ℕ) (hj : j < #T.2 - 1) : ∀ k, k = (partners T T' (T.tubes.image fun A => (A, ω A))).getD j 0 →
      k < #T.2 - 1 ∧ tube T' k = ω (tube T j) := by
    obtain ⟨k, hk, e⟩ := mem_tubes_iff.1 (bij.mapsTo (tube_mem hj))
    rintro _ rfl
    rw [partners, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some]
    cases found : (List.range (#T.2 - 1)).find? _ with
    | none => exact absurd (by simp [e, tube_mem hj]) (List.find?_eq_none.1 found k (List.mem_range.2 (card ▸ hk)))
    | some k =>
      exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some found),
        Eq.symm (by simpa [tube_mem hj] using List.find?_some found)⟩
  rintro _ rfl
  rw [matchingWord, braid_invRev]
  generalize partners T T' _ = l at partner
  have inj (i : ℕ) (hi : i < #T.2 - 1) (j : ℕ) (hj : j < #T.2 - 1) (e : l.getD i 0 = l.getD j 0) : i = j :=
    tube_inj hi hj (bij.injOn (tube_mem hi) (tube_mem hj) ((partner i hi _ rfl).2.symm.trans (partner j hj _ e).2))
  exact ⟨inv_mem (sortingWord_spec _ _ inj).1, fun j hj =>
    (partner j hj _ (perm_sortingWord inj (fun i hi => (partner i hi _ rfl).1) hj)).2⟩

/-- An equivariant matching of the tubes takes the permutation of one tubular braid to that of the other. -/
theorem Induces.semiconj_perm {f f' β' o : Braid} (first : Induces T T f β) (second : Induces T' T' f' β')
    (hT : T.Valid n) (hT' : T'.Valid n) (card : #T'.2 = #T.2) (ho : o ∈ Br 0 (#T.2 - 1))
    (moves : ∀ j < #T.2 - 1, tube T' (perm o j) = ω (tube T j)) (equivariant : ∀ A ∈ T.tubes, ω (f • A) = f' • ω A) :
    SemiconjBy (perm o) (perm β) (perm β') := Equiv.ext fun j => by
  have mem' : β' ∈ Br 0 (#T.2 - 1) := card ▸ second.mem
  have lt {γ : Braid} (h : γ ∈ Br 0 (#T.2 - 1)) {j : ℕ} (hj : j < #T.2 - 1) :=
    (perm_mem_interval h (Nat.zero_le j) hj).2
  simp only [Equiv.Perm.mul_apply]
  obtain hj | le := lt_or_ge j (#T.2 - 1)
  · refine tube_inj (T := T') (card ▸ lt ho (lt first.mem hj)) (card ▸ lt mem' (lt ho hj)) ?_
    rw [moves _ (lt first.mem hj), ← first.smul_tube hT hT hj, equivariant _ (tube_mem hj), ← moves j hj,
      second.smul_tube hT' hT' (card ▸ lt ho hj)]
  · simp only [perm_of_outside ho (.inr le), perm_of_outside mem' (.inr le), perm_of_outside first.mem (.inr le)]

/-- Braids with the same tubular braid differ only inside the tubes. -/
theorem Induces.inv_mul_mem_inside {ψ : Braid} (h : Induces T T' φ β) (h' : Induces T T' ψ β) (hT : T.Valid n)
    (hφ : φ ∈ Br 0 n) (hψ : ψ ∈ Br 0 n) : φ⁻¹ * ψ ∈ T.inside n :=
  (induces_one_iff hT (mul_mem (inv_mem hφ) hψ)).1 (inv_mul_cancel β ▸ h.inv.mul h')

/-- The algorithm holds the widths of the tubes in a list. -/
theorem getD_widths (hT : T.Valid n) : (((List.range (#T.2 - 1)).map (width T.2)).getD · 0) = width T.2 := by
  funext j
  obtain lt | le := lt_or_ge j (#T.2 - 1)
  · simp [lt]
  · simp [le, width, cutAt_last hT le, cutAt_last hT (le.trans j.le_succ)]

/-- The tubular braids form two conjugate tuples of rotations, and a matching is a bijection of their pegs. So we find a
conjugator of the tubular braids that induces the matching. -/
theorem conjugate_tubularProblem (tubes : I.HasTubes T T') (hφ : I.Conjugator φ) (maps : MapsTubes I.1 φ T T')
    (periodic : I.RotatesOutside T) (matching : I.IsMatching T T' ω) (card : #T'.2 = #T.2) {ψ : Word}
    (hψ : conjugateRotations (tubularProblem I T T') (matchingWord T T' (T.tubes.image fun A => (A, ω A))) = ψ) :
    OnStrands 0 (#T.2 - 1) ψ ∧ (tubularProblem I T T').Conjugator (braid ψ) ∧
      ∀ j < #T.2 - 1, tube T' (perm (braid ψ) j) = ω (tube T j) := by
  obtain ⟨hT, hT', proper, preserved, -⟩ := tubes
  have first {f : Word × Word} (hf : f ∈ I.2) := induces_tubularWord hT (preserved f hf)
  have second {f : Word × Word} (hf : f ∈ I.2) := induces_tubularWord hT' (mapsTubes_second hφ maps hf (preserved f hf))
  obtain ⟨ho, moves⟩ := matchingWord_spec card matching.bijOn _ rfl
  have outer := induces_delete hT hT' card maps
  have conjugator : (tubularProblem I T T').Conjugator _ := ⟨outer.mem, List.forall_mem_map.2 fun f hf =>
    (outer.mul (first hf)).unique hT' (by rw [hφ.conj f hf]; exact (second hf).mul outer)⟩
  have rotations : AreRotations (#T.2 - 1) {β | ∃ f ∈ (tubularProblem I T T').2, braid f.1 = β} := by
    simp only [AreRotations, tubularProblem, Set.mem_ofPred_eq, forall_exists_index, and_imp, List.mem_map]
    rintro _ _ f hf rfl rfl
    refine ⟨(first hf).isPeriodic hT (periodic f hf).1, ?_⟩
    rintro _ _ g hg rfl rfl
    exact ((((first hf).mul (first hg)).mul (first hf).inv).mul (first hg).inv).isPeriodic hT ((periodic f hf).2 g hg)
  obtain ⟨strands, conj, same⟩ := conjugateRotations_spec (I := tubularProblem I T T') (show 2 ≤ #T.2 - 1 by omega)
    conjugator rotations ho (List.forall_mem_map.2 fun f hf =>
      (first hf).semiconj_perm (second hf) hT hT' card ho moves (matching.equivariant f hf)) ψ hψ.symm
  exact ⟨strands, conj, by rwa [same]⟩

/-- **If the first tuple consists of rotations outside the tubes, then every matching of the tubes can be realized.** -/
theorem flexible_realize (tubes : I.HasTubes T T') (hφ : I.Conjugator φ) (maps : MapsTubes I.1 φ T T')
    (periodic : I.RotatesOutside T) : I.Flexible T T' (realize I T T') := by
  intro ω matching word eq
  have hT := tubes.valid
  have hT' := tubes.valid'
  have card : #T'.2 = #T.2 := by
    rw [← hT.card_tubes, ← hT'.card_tubes, ← card_image_of_injOn matching.bijOn.injOn]
    exact congrArg (#· + 1) (coe_injective (by rw [coe_image, matching.bijOn.image_eq]))
  simp only [realize, getD_widths hT] at eq
  generalize hψ : conjugateRotations _ _ = ψ at eq
  obtain ⟨strands, conj, moves⟩ := conjugate_tubularProblem tubes hφ maps periodic matching card hψ
  clear hψ
  have cabled : Induces T T' (braid word) (braid ψ) := eq ▸ induces_cable hT hT' card strands.mem fun j hj => by
    rw [← card_tube, ← card_tube, moves j hj, matching.card_eq _ (tube_mem hj)]
  have strands : OnStrands 0 I.1 word := by
    have := strands.cableWord (width T.2)
    rw [offset_width hT.zero_mem, cutAt_last hT le_rfl] at this
    simpa only [eq, onStrands_append, onStrands_invRev] using ⟨⟨hT'.onStrands, this⟩, hT.onStrands⟩
  refine ⟨strands, fun f hf => ?_, fun A hA => ?_⟩
  · have first := tubes.preserved f hf
    have second := mapsTubes_second hφ maps hf first
    have e := conj.conj _ (List.mem_map_of_mem hf)
    dsimp only at e
    refine ((induces_tubularWord hT' second).mul cabled).inv_mul_mem_inside ?_ hT (mul_mem second.mem strands.mem)
      (mul_mem strands.mem first.mem)
    rw [← e]
    exact cabled.mul (induces_tubularWord hT first)
  · obtain ⟨j, hj, rfl⟩ := mem_tubes_iff.1 hA
    rw [cabled.smul_tube hT hT' hj, moves j hj]

end Rotation

end BraidConjugacy
