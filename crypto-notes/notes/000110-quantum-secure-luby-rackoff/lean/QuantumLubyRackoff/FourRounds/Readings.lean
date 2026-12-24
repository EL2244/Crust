import QuantumLubyRackoff.FourRounds.Generic
import QuantumLubyRackoff.FourRounds.Shifts
import QuantumLubyRackoff.Feistel.Triples

/-! # Readings of a real database (Section 12.3)

An encryption passes through the words a, r, b, c, d, which form its *chain*. A *reading* is a set of chains that could have
left a given triple, each making entries of its own. With four rounds a triple can have many readings. But if the hidden
words are generic, then any rival reading has a row of one or two plaintexts that the first reading does not use.

In this file the ideal databases are written in the coordinates (a, r), so f₁ does not appear. -/

noncomputable section
namespace QuantumLubyRackoff.Four
open Finset Function Shared.Quantum
open Database (size)

/-! ## The table that a set of records leaves -/

section Tabulates
variable {A C V : Type} {key : A → C} {val : A → Option V} {S : Finset A} {T T' : C → Option V} {i : A}

/-- Each `i ∈ S` writes `val i` into a cell `key i` of its own, and the other cells of `T` are empty. -/
structure Tabulates (key : A → C) (val : A → Option V) (S : Finset A) (T : C → Option V) : Prop where
  injOn : Set.InjOn key S
  value : ∀ i ∈ S, T (key i) = val i
  source : ∀ c v, T c = some v → ∃ i ∈ S, key i = c

theorem Tabulates.eq_some (h : Tabulates key val S T) {c : C} {v : V} : T c = some v ↔ ∃ i ∈ S, key i = c ∧ val i = some v :=
  ⟨fun holds => (h.source c v holds).imp fun i ⟨hi, same⟩ => ⟨hi, same, by rw [← h.value i hi, same, holds]⟩,
    fun ⟨i, hi, same, holds⟩ => by rw [← same, h.value i hi, holds]⟩

theorem Tabulates.unique (h : Tabulates key val S T) (h' : Tabulates key val S T') (c : C) : T c = T' c :=
  Option.ext fun _ => h.eq_some.trans h'.eq_some.symm

theorem tabulates_insert [DecidableEq A] [DecidableEq C] (new : i ∉ S) (holds : T (key i) = val i)
    (erased : ∀ c, T' c = if c = key i then none else T c) :
    Tabulates key val (insert i S) T ↔ Tabulates key val S T' ∧ ∀ j ∈ S, key j ≠ key i := by
  have distinct : Set.InjOn key ↑(insert i S) ↔ Set.InjOn key S ∧ ∀ j ∈ S, key j ≠ key i := by
    simp [Set.injOn_insert (s := (S : Set A)) new]
  constructor
  · rintro ⟨injOn, value, source⟩
    obtain ⟨injOn, others⟩ := distinct.1 injOn
    refine ⟨⟨injOn, fun j hj => ?_, fun c v h => ?_⟩, others⟩
    · rw [erased, ite_eq_right (others j hj), value j (mem_insert_of_mem hj)]
    · rw [erased, Option.ite_none_left_eq_some] at h
      exact ((exists_mem_insert _ _ _).1 (source c v h.2)).resolve_left (Ne.symm h.1)
  · rintro ⟨⟨injOn, value, source⟩, others⟩
    refine ⟨distinct.2 ⟨injOn, others⟩, (forall_mem_insert _ _ _).2 ⟨holds, fun j hj => ?_⟩,
      fun c v h => (exists_mem_insert _ _ _).2 ?_⟩
    · rw [← value j hj, erased, ite_eq_right (others j hj)]
    · exact or_iff_not_imp_left.2 fun ne => source c v (by rw [erased, ite_eq_right (Ne.symm ne), h])

end Tabulates

/-! ## Chains and readings -/

/-- The words of one encryption. The last one is missing if the attacker has erased it. -/
@[ext] structure Chain (G : Type) where
  (a r b c : G)
  d : Option G
  deriving DecidableEq

variable {G : Type} [DecidableEq G]

def pairs (S : Finset (Chain G)) : Finset (G × G) := S.image fun i => (i.r, i.b)

/-- The halves c that occur in an ideal database. -/
def used [Fintype G] (I : Table G) : Finset G := {c | ∃ x d, I x = some (c, d)}

theorem card_used_le [Fintype G] [Zero G] (I : Table G) : #(used I) ≤ size I :=
  card_le_card_of_surjOn (fun x => (I x).elim 0 Prod.fst) fun c mem => by
    obtain ⟨x, d, entry⟩ := (mem_filter.1 mem).2
    exact ⟨x, by simp [entry], by simp [entry]⟩

/-- Empties the cells D₂(a), D₃(b) and D₄(c). -/
def erased (D : Triple G) (a b c : G) : Triple G :=
  update (update (update D (side false, a) none) (middle, b) none) (side true, c) none

theorem erased_update (D : Triple G) (a b c : G) (d : Option G) :
    erased (update D (side true, c) d) a b c = erased D a b c := by
  funext cell
  by_cases same : cell = (side true, c) <;> simp [erased, update_apply, same]

variable [AddCommGroup G] {S S' : Finset (Chain G)} {I I' : Table G} {D D' : Triple G} {i : Chain G}

@[simp] theorem used_relabel [Fintype G] (f : G → G) (I : Table G) : used (relabel f I) = used I :=
  filter_congr fun c _ => ((leftRound f).surjective.exists (p := fun x => ∃ d, I x = some (c, d))).symm

/-- The chains `S` leave the ideal database `I` and the triple `D`. In the paper's words, `S` is the set of chains of an
admissible pair (I, b), and `D` is [I, b]. -/
structure Reading (S : Finset (Chain G)) (I : Table G) (D : Triple G) : Prop where
  generic : Generic (pairs S)
  ideal : Tabulates (fun i => (i.a, i.r)) (fun i => some (i.c, i.d)) S I
  two : Tabulates Chain.a (fun i => some (i.r + i.b)) S fun a => D (side false, a)
  three : Tabulates Chain.b (fun i => some (i.a + i.c)) S fun b => D (middle, b)
  four : Tabulates Chain.c (fun i => i.d.map (i.b + ·)) S fun c => D (side true, c)

/-! A new chain can be added to a reading if it passes three tests, one for each of the words a, b and c. -/

def FitsA (a : G) (S : Finset (Chain G)) : Prop := ∀ j ∈ S, j.a ≠ a
def FitsB (a r b : G) (S : Finset (Chain G)) : Prop := FitsA a S ∧ Extends r b (pairs S)
def FitsC (a r b c : G) (S : Finset (Chain G)) : Prop := FitsB a r b S ∧ ∀ j ∈ S, j.c ≠ c

theorem reading_insert (new : i ∉ S) (h₁ : I (i.a, i.r) = some (i.c, i.d)) (h₂ : D (side false, i.a) = some (i.r + i.b))
    (h₃ : D (middle, i.b) = some (i.a + i.c)) (h₄ : D (side true, i.c) = i.d.map (i.b + ·)) :
    Reading (insert i S) I D ↔ Reading S (update I (i.a, i.r) none) (erased D i.a i.b i.c) ∧ FitsC i.a i.r i.b i.c S := by
  have ideal := tabulates_insert (key := fun i : Chain G => (i.a, i.r)) (val := fun i => some (i.c, i.d)) new h₁
    (update_apply I _ none)
  have two := tabulates_insert (key := Chain.a) (val := fun i => some (i.r + i.b)) (T := fun a => D (side false, a))
    (T' := fun a => erased D i.a i.b i.c (side false, a)) new h₂ (by simp [erased, update_apply])
  have three := tabulates_insert (key := Chain.b) (val := fun i => some (i.a + i.c)) (T := fun b => D (middle, b))
    (T' := fun b => erased D i.a i.b i.c (middle, b)) new h₃ (by simp [erased, update_apply])
  have four := tabulates_insert (key := Chain.c) (val := fun i => i.d.map (i.b + ·)) (T := fun c => D (side true, c))
    (T' := fun c => erased D i.a i.b i.c (side true, c)) new h₄ (by simp [erased, update_apply])
  have more : pairs (insert i S) = insert (i.r, i.b) (pairs S) := image_insert _ _ _
  constructor
  · intro h
    have generic := more ▸ h.generic
    exact ⟨⟨generic.subset (subset_insert _ _), (ideal.1 h.ideal).1, (two.1 h.two).1,
        (three.1 h.three).1, (four.1 h.four).1⟩,
      ⟨(two.1 h.two).2, forall_mem_image.2 (three.1 h.three).2, generic⟩, (four.1 h.four).2⟩
  · rintro ⟨h, ⟨newA, newB, generic⟩, newC⟩
    exact ⟨more ▸ generic, ideal.2 ⟨h.ideal, fun j hj same => newA j hj (congrArg Prod.fst same)⟩, two.2 ⟨h.two, newA⟩,
      three.2 ⟨h.three, fun j hj => newB _ (mem_image_of_mem _ hj)⟩, four.2 ⟨h.four, newC⟩⟩

namespace Reading

theorem exists_chain (h : Reading S I D) {a r c : G} {d : Option G} (entry : I (a, r) = some (c, d)) :
    ∃ b, ⟨a, r, b, c, d⟩ ∈ S := by
  obtain ⟨i, hi, ⟨⟩, ⟨⟩⟩ := h.ideal.eq_some.1 entry
  exact ⟨i.b, hi⟩

/-- A reading is determined by its ideal database and its hidden words. -/
theorem eq_of_hidden (h : Reading S I D) (h' : Reading S' I D')
    (same : ∀ i ∈ S, ∀ j ∈ S', i.a = j.a → i.r = j.r → i.b = j.b) : S = S' := by
  ext i
  constructor <;> intro hi
  · obtain ⟨b, hb⟩ := h'.exists_chain (h.ideal.value i hi)
    obtain rfl : i.b = b := same i hi _ hb rfl rfl
    exact hb
  · obtain ⟨b, hb⟩ := h.exists_chain (h'.ideal.value i hi)
    obtain rfl : b = i.b := same _ hb i hi rfl rfl
    exact hb

theorem unique (h : Reading S I D) (h' : Reading S' I D) : S = S' := h.eq_of_hidden h' fun i hi j hj ha hr => by
  simpa [ha, hr, h'.two.value j hj] using (h.two.value i hi).symm

theorem triple_unique (h : Reading S I D) (h' : Reading S I' D') : D = D' := by
  funext ⟨k, w⟩
  rcases k with (_ | _) | _
  exacts [h.two.unique h'.two w, h.four.unique h'.four w, h.three.unique h'.three w]

/-- A chain of a rival reading takes its b from one true chain and its a from another. -/
theorem exists_parents [Module (ZMod 2) G] (h : Reading S I D) (h' : Reading S' I' D) {e : Chain G} (he : e ∈ S') (new : e ∉ S) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ i.b = e.b ∧ j.a = e.a ∧ rival (i.r, i.b) (j.r, j.b) = e.r := by
  obtain ⟨i, hi, hb, three⟩ := h.three.eq_some.1 (h'.three.value e he)
  obtain ⟨j, hj, ha, two⟩ := h.two.eq_some.1 (h'.two.value e he)
  rw [Option.some_inj] at two three
  refine ⟨i, hi, j, hj, ?_, hb, ha, by simp only [rival]; linear_combination (norm := cancel_xor) two + hb⟩
  rintro rfl
  have hc : i.c = e.c := by simpa [ha] using three
  have hd : i.d.map (e.b + ·) = e.d.map (e.b + ·) := by rw [← h'.four.value e he, ← hc, ← hb, ← h.four.value i hi]
  exact new (Chain.ext ha (by simpa [hb] using two) hb hc (Option.map_injective (add_right_injective _) hd) ▸ hi)

variable [Fintype G]

theorem domain_eq (h : Reading S I D) : univ.filter (fun x => (I x).isSome) = S.image fun i => (i.a, i.r) := by
  ext x
  rw [mem_filter, Option.isSome_iff_exists, mem_image]
  exact ⟨fun ⟨_, y, entry⟩ => h.ideal.source x y entry, fun ⟨i, hi, same⟩ => ⟨mem_univ x, _, same ▸ h.ideal.value i hi⟩⟩

theorem card_eq (h : Reading S I D) : #S = size I := by
  rw [size, h.domain_eq, card_image_of_injOn h.ideal.injOn]

theorem mem_used (h : Reading S I D) {c : G} : c ∈ used I ↔ ∃ j ∈ S, j.c = c := by
  refine ⟨fun mem => ?_, fun ⟨j, hj, same⟩ => mem_filter.2 ⟨mem_univ c, _, _, same ▸ h.ideal.value j hj⟩⟩
  obtain ⟨⟨a, r⟩, d, entry⟩ := (mem_filter.1 mem).2
  obtain ⟨b, hb⟩ := h.exists_chain entry
  exact ⟨_, hb, rfl⟩

/-- **The heart of Lemma 12.4.** If two ideal databases share a triple, the second has a row of one or two entries that is
empty in the first. -/
theorem exists_short_row [Module (ZMod 2) G] (h : Reading S I D) (h' : Reading S' I' D) (ne : I ≠ I') :
    ∃ v, (∀ a, I (a, v) = none) ∧ Short v I' := by
  obtain ⟨e, he, new⟩ : ∃ e ∈ S', e ∉ S := not_subset.1 fun subset => by
    obtain rfl : S' = S := subset.antisymm fun i hi => by
      obtain ⟨e, he, same⟩ := h'.two.source _ _ (h.two.value i hi)
      exact h.two.injOn (subset he) hi same ▸ he
    exact ne (funext (h.ideal.unique h'.ideal))
  have mem {i : Chain G} (hi : i ∈ S) : (i.r, i.b) ∈ pairs S := mem_image_of_mem _ hi
  have inj {i j : Chain G} (hi : i ∈ S) (hj : j ∈ S) (same : (i.r, i.b) = (j.r, j.b)) : i = j :=
    h.three.injOn hi hj (congrArg Prod.snd same)
  obtain ⟨i, hi, j, hj, hij, hb, ha, hr⟩ := h.exists_parents h' he new
  have unused (k) (hk : k ∈ S) : e.r ≠ k.r := hr ▸ h.generic.fresh _ (mem hi) _ (mem hj) (mt (inj hi hj) hij) _ (mem hk)
  refine ⟨e.r, fun a => Option.eq_none_iff_forall_ne_some.2 fun (c, d) entry => ?_, ?_⟩
  · obtain ⟨b, hk⟩ := h.exists_chain entry
    exact unused _ hk rfl
  -- The only other chain that can lie in this row has the same parents in the other order.
  have few : univ.filter (fun a => (I' (a, e.r)).isSome) ⊆ {j.a, i.a} := fun a entry => by
    obtain ⟨⟨c, d⟩, entry⟩ := Option.isSome_iff_exists.1 (mem_filter.1 entry).2
    obtain ⟨b, he'⟩ := h'.exists_chain entry
    obtain ⟨i', hi', j', hj', hij', hb', rfl : j'.a = a, hr'⟩ := h.exists_parents h' he' fun hk => unused _ hk rfl
    refine mem_insert.2 (or_iff_not_imp_left.2 fun other => mem_singleton.2 (congrArg Chain.a (inj hi hj' ?_).symm))
    refine h.generic.rare _ (mem hi) _ (mem hj) _ (mem hi') _ (mem hj') (mt (inj hi hj) hij) (mt (inj hi' hj') hij')
      (mt (inj hi hi') ?_) (mt (inj hj hj') ?_) (hr.trans hr'.symm) <;> rintro rfl
    · exact other (congrArg Chain.a (h'.three.injOn he' he (hb'.symm.trans hb)) |>.trans ha.symm)
    · exact other rfl
  have atMost : rowSize e.r I' ≤ 2 := (card_le_card few).trans card_le_two
  have atLeast : 0 < rowSize e.r I' := card_pos.2 ⟨e.a, by simp [h'.ideal.value e he]⟩
  exact (by omega : rowSize e.r I' = 1 ∨ rowSize e.r I' = 2)

end Reading
end QuantumLubyRackoff.Four
