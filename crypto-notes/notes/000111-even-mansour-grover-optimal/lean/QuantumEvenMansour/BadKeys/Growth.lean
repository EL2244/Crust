import QuantumEvenMansour.BadKeys.Items

/-! # A random new entry hardly raises the overflow (Lemma 11.9)

An entry in an outer round closes one bucket. An entry in an inner round creates at most one item for each key. That item
can raise the overflow only if both neighbours of the new entry on its chain are recorded points or full buckets. So the
entry is captured by two small sets, and a random entry seldom is. This one argument covers both of the paper's cases. -/

noncomputable section
namespace QuantumEvenMansour.BadKeys
open Finset Function
variable {X Key : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Key] {w L t m j : ℕ} {k : Key → ℕ → X}
  {I I' : ℕ → Table X} {e : X × X}

/-- The overflow of the hash table of an interval. -/
def nullity (w L : ℕ) (k : Key → ℕ → X) (I : ℕ → Table X) : ℤ := overflow endpoints L (items w k I) (closed w I)

/-- Within the interval, `I'` is `I` with the entry `e` added to round `j`, which may lie outside. -/
def Adds (w j : ℕ) (e : X × X) (I I' : ℕ → Table X) : Prop := ∀ i < w, ∀ e', e' ∈ I' i ↔ e' ∈ I i ∨ (i = j ∧ e' = e)

theorem nullity_outer_le (hw : 2 ≤ w) (adds : Adds w j e I I') (outer : ¬(0 < j ∧ j + 1 < w)) :
    nullity w L k I' ≤ nullity w L k I + L := by
  refine (overflow_mono _ _ (items_mono fun i h0 h1 e' mem => ?_) _).trans
    (overflow_close_le _ _ _ (if j = 0 then (true, e.2) else (false, e.1)) fun b mem => ?_)
  · exact ((adds i (by omega) e').1 mem).resolve_right fun h => by omega
  obtain recorded | recorded := mem_union.1 mem <;> obtain ⟨e', he', rfl⟩ := mem_image.1 recorded
  · obtain old | ⟨rfl, rfl⟩ := (adds 0 (by omega) e').1 he'
    · exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ old))
    · exact mem_insert_self _ _
  · obtain old | ⟨rfl, rfl⟩ := (adds (w - 1) (by omega) e').1 he'
    · exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ old))
    · rw [ite_eq_right (by omega)]
      exact mem_insert_self _ _

omit [Fintype X] [AddCommGroup X] in
theorem closed_of_inner (adds : Adds w j e I I') (h0 : 0 < j) (h1 : j + 1 < w) : closed w I' = closed w I := by
  have same (i) (hi : i < w) (ne : i ≠ j) : I' i = I i := Finset.ext fun e' => by simp [adds i hi e', ne]
  rw [closed, closed, same 0 (by omega) (by omega), same (w - 1) (by omega) (by omega)]

variable [DecidableEq Key]

/-- The chain of a new item uses the new entry. -/
theorem exists_chain_of_new (adds : Adds w j e I I') {a : Key × X × X} (new : a ∈ items w k I' \ items w k I) :
    ∃ z, IsChainOf w k I' a z ∧ z j = e.1 - k a.1 j ∧ z (j + 1) = e.2 := by
  obtain ⟨z, chain⟩ := mem_items.1 (mem_sdiff.1 new).1
  refine ⟨z, chain, by_contra fun avoids => (mem_sdiff.1 new).2 (mem_items.2 ⟨z, fun i h0 h1 => ?_, chain.2⟩)⟩
  obtain old | ⟨rfl, rfl⟩ := (adds i (by omega) _).1 (chain.1 i h0 h1)
  · exact old
  · simp at avoids

theorem nullity_inner_le (hw : 4 ≤ w) (injective : ∀ i, 0 < i → i < w → Injective (k · i)) (bounded : Bounded t I)
    {full : Finset (Bool × X)} (room : HasRoom endpoints L (items w k I) (closed w I) full) (few : #full ≤ m) (le : t ≤ m)
    (h0 : 0 < j) (h1 : j + 1 < w) :
    ∃ A B : Finset X, #A * #B ≤ t * m ∧ ∀ e I', (∀ i, IsMatching (I' i)) → Adds w j e I I' →
      nullity w L k I' ≤ nullity w L k I + #(captors (k · j) (k · (j + 1)) A B e) := by
  -- The new items have distinct keys.
  have distinct {e I'} (matching : ∀ i, IsMatching (I' i)) (adds : Adds w j e I I') {a a' : Key × X × X}
      (new : a ∈ items w k I' \ items w k I) (new' : a' ∈ items w k I' \ items w k I) (key : a.1 = a'.1) : a = a' := by
    obtain ⟨z, chain, -, out⟩ := exists_chain_of_new adds new
    obtain ⟨z', chain', -, out'⟩ := exists_chain_of_new adds new'
    exact chain.unique matching chain' key h1 (out.trans out'.symm)
  -- On the chain of a new item, each neighbour of the new entry is an endpoint or a recorded point.
  have before {e I'} (adds : Adds w j e I I') {a : Key × X × X} (new : a ∈ items w k I' \ items w k I) :
      (j = 1 → a.2.1 = e.1 - k a.1 j) ∧ (j ≠ 1 → e.1 - k a.1 j ∈ (I (j - 1)).image Prod.snd) := by
    obtain ⟨z, chain, into, -⟩ := exists_chain_of_new adds new
    rw [← into]
    refine ⟨fun first => first ▸ chain.2.1, fun later => mem_image.2 ⟨_, ((adds (j - 1) (by omega) _).1
      (chain.1 (j - 1) (by omega) (by omega))).resolve_right fun h => by omega, congrArg z (Nat.sub_add_cancel h0)⟩⟩
  have after {e I'} (adds : Adds w j e I I') {a : Key × X × X} (new : a ∈ items w k I' \ items w k I) :
      (w - 1 = j + 1 → a.2.2 = e.2 + k a.1 (j + 1)) ∧
        (w - 1 ≠ j + 1 → e.2 + k a.1 (j + 1) ∈ (I (j + 1)).image Prod.fst) := by
    obtain ⟨z, chain, -, out⟩ := exists_chain_of_new adds new
    rw [← out]
    refine ⟨fun last => last ▸ chain.2.2, fun earlier => mem_image.2 ⟨_, ((adds (j + 1) h1 _).1
      (chain.1 (j + 1) (by omega) (by omega))).resolve_right fun h => by omega, rfl⟩⟩
  by_cases first : j = 1
  · refine ⟨full.image Prod.snd, (I (j + 1)).image Prod.fst,
      mul_comm m t ▸ Nat.mul_le_mul (card_image_le.trans few) (card_image_le.trans (bounded _).2),
      fun e I' matching adds => ?_⟩
    rw [nullity, closed_of_inner adds h0 h1]
    refine (room.overflow_le (fun a => (true, a.2.1)) (by simp [endpoints]) fun a new a' new' same =>
      distinct matching adds new new' (injective j h0 (by omega) ?_)).trans (add_le_add le_rfl (Nat.cast_le.2 ?_))
    · simpa [(before adds new).1 first, (before adds new').1 first] using same
    refine card_le_card_of_injOn Prod.fst (fun a ha => ?_) fun a ha a' ha' =>
      distinct matching adds (mem_filter.1 ha).1 (mem_filter.1 ha').1
    obtain ⟨new, stuck⟩ := mem_filter.1 ha
    exact mem_captors.2 ⟨mem_image.2 ⟨_, stuck, (before adds new).1 first⟩, (after adds new).2 (by omega)⟩
  by_cases last : w - 1 = j + 1
  · refine ⟨(I (j - 1)).image Prod.snd, full.image Prod.snd,
      Nat.mul_le_mul (card_image_le.trans (bounded _).2) (card_image_le.trans few), fun e I' matching adds => ?_⟩
    rw [nullity, closed_of_inner adds h0 h1]
    refine (room.overflow_le (fun a => (false, a.2.2)) (by simp [endpoints]) fun a new a' new' same =>
      distinct matching adds new new' (injective (j + 1) (by omega) h1 ?_)).trans (add_le_add le_rfl (Nat.cast_le.2 ?_))
    · simpa [(after adds new).1 last, (after adds new').1 last] using same
    refine card_le_card_of_injOn Prod.fst (fun a ha => ?_) fun a ha a' ha' =>
      distinct matching adds (mem_filter.1 ha).1 (mem_filter.1 ha').1
    obtain ⟨new, stuck⟩ := mem_filter.1 ha
    exact mem_captors.2 ⟨(before adds new).2 first, mem_image.2 ⟨_, stuck, (after adds new).1 last⟩⟩
  · refine ⟨(I (j - 1)).image Prod.snd, (I (j + 1)).image Prod.fst,
      Nat.mul_le_mul (card_image_le.trans (bounded _).2) (card_image_le.trans ((bounded _).2.trans le)),
      fun e I' matching adds => ?_⟩
    rw [nullity, closed_of_inner adds h0 h1]
    refine (overflow_le_add _ _ (items w k I) _ _).trans (add_le_add le_rfl (Nat.cast_le.2 ?_))
    exact card_le_card_of_injOn Prod.fst (fun a new => mem_captors.2 ⟨(before adds new).2 first, (after adds new).2 last⟩)
      fun a new a' new' => distinct matching adds new new'

/-- **Lemma 11.9.** Summed over all the answers at a point, the increases beyond `L` come to at most `t * m`. -/
theorem nullity_growth (hw : 4 ≤ w) (injective : ∀ i, 0 < i → i < w → Injective (k · i)) (bounded : Bounded t I)
    {full : Finset (Bool × X)} (room : HasRoom endpoints L (items w k I) (closed w I) full) (few : #full ≤ m) (le : t ≤ m)
    (j : ℕ) (x : Bool × X) (Y : Finset X) :
    ∃ G : X → ℕ, ∑ y ∈ Y, G y ≤ t * m ∧ ∀ y I', (∀ i, IsMatching (I' i)) → Adds w j (entry x y) I I' →
      nullity w L k I' ≤ nullity w L k I + L + G y := by
  by_cases inner : 0 < j ∧ j + 1 < w
  · obtain ⟨A, B, size, bound⟩ := nullity_inner_le hw injective bounded room few le inner.1 inner.2
    have total := sum_card_captors_le (injective j inner.1 (by omega)) (injective (j + 1) (by omega) inner.2) A B Y x
    exact ⟨_, total.trans size, fun y I' matching adds => (bound _ I' matching adds).trans (by simp)⟩
  · exact ⟨fun _ => 0, by simp, fun y I' _ adds => by simpa using nullity_outer_le (by omega) adds inner⟩

end QuantumEvenMansour.BadKeys
