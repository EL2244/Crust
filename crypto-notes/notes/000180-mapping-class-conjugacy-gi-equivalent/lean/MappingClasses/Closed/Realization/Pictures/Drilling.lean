import MappingClasses.Closed.Realization.Pictures.Degree
import MappingClasses.Closed.Realization.Presentations

/-!
# Removing the extra preimages of the cone points

A map from a surface to an orbifold may pass over the cone points. We drill an extra hole in the source wherever it
does, so that what is left maps to the punctured surface, and take a homotopic map with as few extra holes as possible.
No turns can then be carried away from an extra hole, so the surface splits. Each extra hole adds at least the order of
its cone point to the absolute degree, and Kneser's inequality leaves no room for any.
-/

noncomputable section

namespace MappingClasses

open Equiv Finset Function Orbifold Orbifold.Shape

namespace Pictures

variable {G : Type} [Group G] {Q : Triangulation} {η : Q.deck →* G} {σ σ' : Shape} {q p : ℕ → Cusp} {k : ℕ → ℤ}
  {X : Letter → G} {Y : Letter → Q.deck} {i j : ℕ}

private theorem exists_prod_update {l : List ℕ} (nodup : l.Nodup) (mem : j ∈ l) (x : ℕ → G) :
    ∃ A B, ∀ z, (l.map (update x j z)).prod = A * z * B := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem mem
  have elsewhere (w : List ℕ) (h : j ∉ w) (z) : w.map (update x j z) = w.map x :=
    List.map_congr_left fun _ mem => update_of_ne (ne_of_mem_of_not_mem mem h) ..
  exact ⟨(u.map x).prod, (v.map x).prod, fun z => by simp [elsewhere u (by grind), elsewhere v (by grind), mul_assoc]⟩

/-- All turns of the circle `j` can be handed to the circle `i`, without `η` noticing. -/
private def Absorbs (η : Q.deck →* G) (σ : Shape) (p : ℕ → Cusp) (k : ℕ → ℤ) (Y : Letter → Q.deck) (i j : ℕ) : Prop :=
  ∃ Y', (∀ l ∈ σ.letters, η (Y' l) = η (Y l)) ∧
    Spans σ (fun l => loopAt Q (p l) ^ if l = i then k i + k j else if l = j then 0 else k l) Y'

/-- A circle that does not wind at all can take the place of another. -/
private theorem Spans.absorbs (h : Spans σ (fun j => loopAt Q (p j) ^ k j) Y) (hi : i ∈ σ.holes) (hj : j ∈ σ.holes)
    (ne : i ≠ j) (same : Q.puncture (p i) = Q.puncture (p j)) (zero : k i = 0) (killed : η (loopAt Q (p j) ^ k j) = 1) :
    Absorbs η σ p k Y i j := by
  have empty : Y (.x i) = 1 := isConj_one_right.1 (by simpa only [zero, zpow_zero] using h.conj i hi)
  have unseen := map_eq_one_of_isConj (h.conj j hj) killed
  let x := update (fun l => Y (.x l)) j 1
  obtain ⟨A, B, first⟩ := exists_prod_update σ.nodup hi x
  obtain ⟨A', B', second⟩ := exists_prod_update σ.nodup hj x
  have equal : B = A⁻¹ * (A' * B') := by
    have keep (l) (one : x l = 1) : update x l 1 = x := one ▸ update_eq_self l x
    simpa [eq_inv_mul_iff_mul_eq] using (keep i (by simp [x, ne, empty]) ▸ first 1).symm.trans
      (keep j (by simp [x]) ▸ second 1)
  refine ⟨withHoles Y (update x i (A⁻¹ * A' * Y (.x j) * (A⁻¹ * A')⁻¹)), ?_, ?_, fun l hl => ?_⟩
  · rintro (_ | _ | l) -
    exacts [rfl, rfl, by simp only [withHoles, x, update_apply]; split_ifs with e e <;> simp [e, unseen, empty]]
  · have old := second (Y (.x j))
    simp only [x, update_idem, update_eq_self (f := fun l => Y (.x l))] at old
    rw [← h.relator, Shape.relator_withHoles, Shape.relator_eq_mul, first, old, equal]
    simp [mul_assoc]
  · simp only [withHoles, x, update_apply]
    split_ifs with e
    · rw [zero, zero_add, e]
      exact ((isConj_zpow (isConj_loopAt same) _).trans (h.conj j hj)).trans (isConj_iff.2 ⟨_, rfl⟩)
    · simp
    · exact h.conj l hl

/-- `Y` lifts the map `X` to the punctured surface, after the holes of `σ'` that `σ` lacks have been drilled. The hole
`j` winds `k j` times around `p j`. -/
private structure Drilled (η : Q.deck →* G) (σ : Shape) (q : ℕ → Cusp) (X : Letter → G) (σ' : Shape) (p : ℕ → Cusp)
    (k : ℕ → ℤ) (Y : Letter → Q.deck) : Prop where
  genus : σ'.genus = σ.genus
  sub : σ.holes.Sublist σ'.holes
  lifts : ∀ l ∈ σ.letters, η (Y l) = X l
  cusp : ∀ j ∈ σ.holes, p j = q j
  extra : ∀ j ∈ σ'.holes, j ∉ σ.holes → η (loopAt Q (p j) ^ k j) = 1
  conj : ∀ j ∈ σ'.holes, IsConj (loopAt Q (p j) ^ k j) (Y (.x j))

/-- The extra holes that are really needed. -/
private def extras (σ σ' : Shape) (k : ℕ → ℤ) : Finset ℕ := σ'.holes.toFinset.filter fun j => j ∉ σ.holes ∧ k j ≠ 0

private theorem mem_extras : j ∈ extras σ σ' k ↔ j ∈ σ'.holes ∧ j ∉ σ.holes ∧ k j ≠ 0 := by simp [extras]

/-- The powers of peripheral loops that `η` kills. -/
def coneRelators (η : Q.deck →* G) : Set Q.deck := {γ | η γ = 1 ∧ ∃ (x : Cusp) (t : ℤ), IsConj (loopAt Q x ^ t) γ}

/-- We drill one hole for each relator that is used. -/
private theorem Drilled.exists_relator_eq_one (h : Drilled η σ q X σ' p k Y)
    (mem : σ'.relator Y ∈ Subgroup.closure (coneRelators η)) :
    ∃ σ' p k Y, Drilled η σ q X σ' p k Y ∧ σ'.relator Y = 1 := by
  have drill {σ' p k Y z} (h : Drilled η σ q X σ' p k Y) (hz : z ∈ coneRelators η) :
      ∃ σ'' p k Y', Drilled η σ q X σ'' p k Y' ∧ σ''.relator Y' = z * σ'.relator Y := by
    obtain ⟨killed, x, t, conj⟩ := hz
    obtain ⟨j, new⟩ := Infinite.exists_notMem_finset σ'.holes.toFinset
    have ne {l} (hl : l ∈ σ'.holes) : l ≠ j := fun eq => new (List.mem_toFinset.2 (eq ▸ hl))
    refine ⟨⟨σ'.genus, j :: σ'.holes, List.nodup_cons.2 ⟨fun h => ne h rfl, σ'.nodup⟩⟩, update p j x, update k j t,
      withHoles Y (update (fun l => Y (.x l)) j z), ⟨h.genus, h.sub.cons _, ?_, fun l hl => ?_, ?_, ?_⟩, ?_⟩
    · rintro (_ | _ | l) hl
      exacts [h.lifts _ hl, h.lifts _ hl, by simpa [withHoles, ne (h.sub.subset hl)] using h.lifts _ hl]
    · simpa [ne (h.sub.subset hl)] using h.cusp l hl
    · exact List.forall_mem_cons.2 ⟨fun _ => by simpa using map_eq_one_of_isConj conj.symm killed,
        fun l hl => by simpa [ne hl] using h.extra l hl⟩
    · exact List.forall_mem_cons.2
        ⟨by simpa [withHoles] using conj, fun l hl => by simpa [withHoles, ne hl] using h.conj l hl⟩
    · rw [Shape.relator_withHoles, Shape.relator_eq_mul, List.map_cons, List.prod_cons, update_self, mul_assoc,
        List.map_congr_left fun l hl => update_of_ne (ne hl) ..]
  generalize eq : σ'.relator Y = γ at mem
  induction mem using Subgroup.closure_induction_left generalizing σ' p k Y with
  | one => exact ⟨σ', p, k, Y, h, eq⟩
  | mul_left z hz γ _ ih =>
    obtain ⟨killed, x, t, conj⟩ := hz
    obtain ⟨_, _, _, _, h', eq'⟩ :=
      drill h (z := z⁻¹) ⟨by simpa using killed, x, -t, by simpa using isConj_zpow conj (-1)⟩
    exact ih h' (by rw [eq', eq, inv_mul_cancel_left])
  | inv_mul_cancel z hz γ _ ih =>
    obtain ⟨_, _, _, _, h', eq'⟩ := drill h hz
    exact ih h' (by rw [eq', eq, mul_inv_cancel_left])

/-- With as few extra holes as possible, the surface splits, and each extra hole shares its puncture with an original
hole that does wind. -/
private theorem Drilled.exists_splits (h : Drilled η σ q X σ' p k Y) (relator : σ'.relator Y = 1)
    (unique : ∀ x, ∃! j, j ∈ σ.holes ∧ Q.puncture (q j) = Q.puncture x) :
    ∃ k Y, Drilled η σ q X σ' p k Y ∧ σ'.relator Y = 1 ∧ Splits Q σ' p k ∧
      ∀ i ∈ σ.holes, ∀ j ∈ extras σ σ' k, Q.puncture (p j) = Q.puncture (p i) → k i ≠ 0 := by
  induction count : (extras σ σ' k).card using Nat.strong_induction_on generalizing k Y with | _ n ih => ?_
  by_contra none
  have spans : Spans σ' (fun j => loopAt Q (p j) ^ k j) Y := ⟨relator, h.conj⟩
  have killed {i j} (hj : j ∈ extras σ σ' k) (same : Q.puncture (p j) = Q.puncture (p i)) :
      η (loopAt Q (p i) ^ k j) = 1 :=
    map_eq_one_of_isConj (isConj_zpow (isConj_loopAt same) _) (h.extra j (mem_extras.1 hj).1 (mem_extras.1 hj).2.1)
  -- No extra hole can hand its turns to another hole, for then there would be fewer.
  have stuck {i j} (hj : j ∈ extras σ σ' k) (ne : i ≠ j) (same : Q.puncture (p j) = Q.puncture (p i))
      (counted : i ∈ σ.holes ∨ k i ≠ 0) : ¬ Absorbs η σ' p k Y i j := fun ⟨Y', agree, spans'⟩ => by
    have fewer : extras σ σ' (fun l => if l = i then k i + k j else if l = j then 0 else k l) ⊆
        (extras σ σ' k).erase j := fun l => by
      simp only [mem_erase, mem_extras]
      clear * - ne counted
      grind
    refine none (ih _ (count ▸ (card_le_card fewer).trans_lt (card_erase_lt_of_mem hj))
      ⟨h.genus, h.sub, fun l hl => (agree l ?_).trans (h.lifts l hl), h.cusp, fun l hl new => ?_, spans'.conj⟩
      spans'.relator rfl)
    · cases l
      exacts [lt_of_lt_of_eq hl h.genus.symm, lt_of_lt_of_eq hl h.genus.symm, h.sub.subset hl]
    · split_ifs with e
      · subst e
        rw [zpow_add, map_mul, h.extra l hl new, killed hj same, one_mul]
      exacts [by simp, h.extra l hl new]
  obtain ⟨i, hi, j, hj, pos, neg, same, transfers⟩ | splits := spans.transfers_or_splits η
  · have ne : i ≠ j := fun eq => by subst eq; omega
    by_cases second : j ∈ σ.holes
    · have extra := mem_extras.2 ⟨hi, fun first => ne <|
        (unique (p j)).unique ⟨first, h.cusp i first ▸ same⟩ ⟨second, h.cusp j second ▸ rfl⟩, pos.ne'⟩
      obtain ⟨Y', agree, spans'⟩ := transfers (-k i) (by simpa using killed extra rfl)
      refine stuck extra ne.symm same (.inl second) ⟨Y', agree, spans'.congr fun l _ => ?_⟩
      split_ifs <;> subst_vars <;> first | contradiction | simp [-isConj_iff, IsConj.refl]
    · have extra := mem_extras.2 ⟨hj, second, neg.ne⟩
      obtain ⟨Y', agree, spans'⟩ := transfers (k j) (killed extra same.symm)
      refine stuck extra ne same.symm (.inr pos.ne') ⟨Y', agree, spans'.congr fun l _ => ?_⟩
      split_ifs <;> subst_vars <;> simp [-isConj_iff, IsConj.refl]
  refine none ⟨k, Y, h, relator, splits, fun i hi j hj same zero => ?_⟩
  have ne := ne_of_mem_of_not_mem hi (mem_extras.1 hj).2.1
  exact stuck hj ne same (.inl hi) (spans.absorbs (h.sub.subset hi) (mem_extras.1 hj).1 ne same.symm zero
    (killed hj rfl))

/-- In degree `d + 1` there are at most `d / n` extra holes over a cone point of order `n`. If the orbifold is
hyperbolic, that makes fewer than `d * c` in all, where `-c` is the Euler characteristic of the punctured surface. -/
private theorem sum_lt_mul {s : Finset ℕ} {n count : ℕ → ℕ} {c d : ℕ} (pos : 0 < d) (finite : ∀ j ∈ s, 0 < n j)
    (few : ∀ j ∈ s, count j * n j ≤ d) (hyperbolic : ∑ j ∈ s, 1 / (n j : ℚ) < c) : ∑ j ∈ s, count j < d * c := by
  refine (Nat.cast_lt (α := ℚ)).1 ?_
  rw [Nat.cast_sum, Nat.cast_mul]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hyperbolic (Nat.cast_pos.2 pos))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.2 (finite j hj))]
  exact_mod_cast few j hj

/-- **Kneser's theorem,** for a source with as many handles and holes as the target. The hole `j` lies over the cone
point `q j`, and the relator holds modulo the orders of the cone points. Then it can be made to hold exactly, with all
holes winding `ε = 0` or `±1` times. -/
theorem exists_spans (unique : ∀ x, ∃! j, j ∈ σ.holes ∧ Q.puncture (q j) = Q.puncture x)
    (size : 2 * σ.genus + σ.holes.length = Q.size / 6 + 2) (finite : ∀ j ∈ σ.holes, 0 < orderOf (η (loopAt Q (q j))))
    (hyperbolic : (σ.holes.map fun j => 1 / (orderOf (η (loopAt Q (q j))) : ℚ)).sum < (Q.size / 6 : ℕ))
    (conj : ∀ j ∈ σ.holes, IsConj (loopAt Q (q j) ^ k j) (Y (.x j)))
    (mem : σ.relator Y ∈ Subgroup.closure (coneRelators η)) :
    ∃ (Y' : Letter → Q.deck) (ε : ℤ), (∀ l ∈ σ.letters, η (Y' l) = η (Y l)) ∧ ε.natAbs ≤ 1 ∧
      Spans σ (fun j => loopAt Q (q j) ^ ε) Y' := by
  -- Drill as few holes as possible. Let `d` be the absolute degree, and `near i` the extra holes at the puncture of
  -- `i`.
  have start : Drilled η σ q (fun l => η (Y l)) σ q k Y :=
    ⟨rfl, .refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ h h' => (h' h).elim, conj⟩
  obtain ⟨σ', p, _, _, drilled, relator⟩ := start.exists_relator_eq_one mem
  obtain ⟨k, Y', h, relator, splits, winds⟩ := drilled.exists_splits relator unique
  obtain ⟨d, degree⟩ : ∃ d, ∀ x, ∑ j ∈ circlesAt Q σ' p x, (k j).natAbs = d := ⟨_, fun x => splits.degree_eq x ⊤⟩
  let near (i : ℕ) := (extras σ σ' k).filter fun j => Q.puncture (p j) = Q.puncture (p i)
  have covered {j} (hj : j ∈ extras σ σ' k) : ∃ i ∈ σ.holes, j ∈ near i :=
    let ⟨i, ⟨hi, same⟩, _⟩ := unique (p j)
    ⟨i, hi, mem_filter.2 ⟨hj, h.cusp i hi ▸ same.symm⟩⟩
  have own {i} (hi : i ∈ σ.holes) : i ∈ circlesAt Q σ' p (p i) := by simp [circlesAt, h.sub.subset hi]
  -- The absolute degree pays `1` for the original hole, and the order of the cone point for each extra one.
  have few {i} (hi : i ∈ σ.holes) : (near i).card * orderOf (η (loopAt Q (q i))) ≤ d - 1 := by
    obtain empty | ⟨j, hj⟩ := (near i).eq_empty_or_nonempty
    · simp [empty]
    have original := winds i hi j (mem_filter.1 hj).1 (mem_filter.1 hj).2
    have each : ∑ j ∈ near i, orderOf (η (loopAt Q (q i))) ≤ ∑ j ∈ near i, (k j).natAbs := sum_le_sum fun j hj => by
      obtain ⟨⟨mem, new, ne⟩, same⟩ := (mem_filter.1 hj).imp_left mem_extras.1
      have killed := map_eq_one_of_isConj (isConj_zpow (isConj_loopAt same) _) (h.extra j mem new)
      rw [map_zpow, h.cusp i hi] at killed
      exact Nat.le_of_dvd (by omega) (Int.ofNat_dvd_left.1 (orderOf_dvd_iff_zpow_eq_one.2 killed))
    have part : ∑ j ∈ near i, (k j).natAbs ≤ ∑ j ∈ (circlesAt Q σ' p (p i)).erase i, (k j).natAbs :=
      sum_le_sum_of_subset fun j hj => by
        obtain ⟨⟨mem, new, -⟩, same⟩ := (mem_filter.1 hj).imp_left mem_extras.1
        simp [circlesAt, mem, same, (ne_of_mem_of_not_mem hi new).symm]
    have total := (add_sum_erase _ _ (own hi)).trans (degree (p i))
    rw [sum_const, smul_eq_mul] at each
    omega
  -- Kneser's inequality asks for more extra holes than that, unless the absolute degree is at most one.
  have small : d ≤ 1 := by
    by_contra large
    obtain ⟨i, hi, ne⟩ := exists_ne_zero_of_sum_ne_zero ((degree ⊤).trans_ne (by omega))
    have area := splits.degree_mul_le degree (List.mem_toFinset.1 (mem_filter.1 hi).1) (by omega)
    have circles : σ'.holes.toFinset.filter (k · ≠ 0) ⊆ σ.holes.toFinset ∪ σ.holes.toFinset.biUnion near := by
      intro j hj
      simp only [mem_filter, mem_union, mem_biUnion, List.mem_toFinset] at hj ⊢
      exact or_iff_not_imp_left.2 fun new => covered (mem_extras.2 ⟨hj.1, new, hj.2⟩)
    have count := (card_le_card circles).trans ((card_union_le ..).trans
      (add_le_add (List.toFinset_card_le _) card_biUnion_le))
    have := sum_lt_mul (s := σ.holes.toFinset) (d := d - 1) (by omega) (fun j hj => finite j (List.mem_toFinset.1 hj))
      (fun j hj => few (List.mem_toFinset.1 hj)) ((List.sum_toFinset _ σ.nodup).trans_lt hyperbolic)
    have := Nat.mul_le_mul_left d (Nat.div_mul_le_self Q.size 6)
    have := h.genus
    simp only [Nat.sub_one_mul, ← mul_assoc] at *
    omega
  -- So no extra hole winds at all. We fill them in again, and each original hole winds as often as the degree says.
  have zero {j} (hj : j ∈ σ'.holes) (new : j ∉ σ.holes) : k j = 0 := by_contra fun ne => by
    obtain ⟨i, hi, mem⟩ := covered (mem_extras.2 ⟨hj, new, ne⟩)
    have := (Nat.mul_pos (card_pos.2 ⟨j, mem⟩) (finite i hi)).trans_le (few hi)
    omega
  have alone {i} (hi : i ∈ σ.holes) : ∀ j ∈ circlesAt Q σ' p (p i), j ≠ i → k j = 0 := fun j hj ne =>
    zero (List.mem_toFinset.1 (mem_filter.1 hj).1) fun mem =>
      ne ((unique (p i)).unique ⟨mem, h.cusp j mem ▸ (mem_filter.1 hj).2⟩ ⟨hi, h.cusp i hi ▸ rfl⟩)
  obtain ⟨i, ⟨hi, -⟩, -⟩ := unique ⊤
  refine ⟨Y', k i, h.lifts, ?_, ?_, fun j hj => ?_⟩
  · exact (single_le_sum (f := fun j => (k j).natAbs) (fun _ _ => Nat.zero_le _) (own hi)).trans
      ((degree _).trans_le small)
  · rw [← relator, relator_eq_mul, relator_eq_mul, h.genus, prod_eq_of_sublist h.sub σ'.nodup fun j hj new =>
      isConj_one_right.1 (by simpa only [zero hj new, zpow_zero] using h.conj j hj)]
  · have equal := Spans.degree_eq ⟨relator, h.conj⟩ (p i) (p j)
    rw [sum_eq_single_of_mem i (own hi) (alone hi), sum_eq_single_of_mem j (own hj) (alone hj)] at equal
    simpa only [equal, h.cusp j hj] using h.conj j (h.sub.subset hj)

end Pictures

end MappingClasses
