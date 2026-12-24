import QuantumIdealCipher.Square.Tables
import QuantumIdealCipher.Chains.Good

/-! # A good database can be recognized by few equality tests

Whether a table holds a good database depends only on which sums of four of its words are zero. Indeed, if two tables
agree on these, then matching up their words is a well-defined map that creates no short relation, and such a map takes
a good database to a good database. -/

noncomputable section
namespace QuantumIdealCipher
variable {σ : Shape} {net : Network} {s t : ℕ} {V V' ι : Type} [AddCommGroup V] [AddCommGroup V']

/-- A good database with at most `t` entries, no two of which answer the same query. -/
structure Proper (t : ℕ) (D : Set (net.Round V)) : Prop where
  size : D.ncard ≤ t
  database : ∀ w ∈ D, ∀ w' ∈ D, ∀ back, w.point back = w'.point back → w = w'
  good : Good D

theorem proper_empty : Proper t (∅ : Set (net.Round V)) := ⟨by simp, nofun, fun _ => ⟨0, nofun⟩⟩

theorem Table.Holds.word_mem_range {T : Table σ s V} {A : Set (Entry σ V)} (h : T.Holds A) {e : Entry σ V} (he : e ∈ A)
    (p : σ.Part) : e.word p ∈ Set.range T.2 := by
  obtain ⟨l, lists, -, rfl⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact ⟨(⟨i, hi.trans_le lists.fits⟩, p), by simp [lists.word, hi]⟩

theorem Table.Holds.image {T : Table σ s V} {A : Set (Entry σ V)} (h : T.Holds A) {f : V → V'} (zero : f 0 = 0)
    (injective : Set.InjOn (Entry.map f) A) : Table.Holds (T.1, f ∘ T.2) (Entry.map f '' A) := by
  obtain ⟨l, lists, nodup, rfl⟩ := h
  refine ⟨l.map (Entry.map f), ⟨?_, fun i => ?_, fun i p => ?_, fun i hi => ?_⟩, nodup.map_on injective, ?_⟩
  · simpa using lists.fits
  · rw [lists.tag, List.getElem?_map]
    cases l[i.val]? <;> rfl
  · simp only [Function.comp_apply, lists.word, List.getElem?_map]
    cases l[i.val]?
    · exact zero
    · rfl
  · exact lists.die i (by simpa using hi)
  · ext
    simp

/-- The map fixes zero, and on `S` it creates no relation between four words. -/
structure ReflectsSums (f : V → V') (S : Set V) : Prop where
  zero_mem : 0 ∈ S
  map_zero : f 0 = 0
  sum : ∀ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, f v = f a + f b + f c → v = a + b + c

namespace ReflectsSums
variable {f : V → V'} {S : Set V} {D : Set (net.Round V)} (h : ReflectsSums f S) (words : ∀ w ∈ D, ∀ p, w.word p ∈ S)
include h words

theorem exists_inverse : ∃ g : V' → V, ∀ w ∈ D, (w.map f).map g = w := by
  have injective : S.InjOn f := fun u hu v hv same => by
    simpa using h.sum u hu v hv 0 h.zero_mem 0 h.zero_mem (by simpa [h.map_zero] using same)
  exact ⟨f.invFunOn S, fun w hw => Entry.ext rfl (funext fun p => injective.leftInvOn_invFunOn (words w hw p))⟩

theorem good (good : Good D) : Good (Entry.map f '' D) := by
  intro feistel
  obtain ⟨g, back⟩ := h.exists_inverse words
  obtain ⟨time, good⟩ := good feistel
  refine ⟨fun w => time (w.map g), ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have before : earlier (Entry.map f '' D) (fun w => time (w.map g)) (w.map f) ⊆ f '' (S ∩ earlier D time w) := by
    rintro _ (rfl | ⟨_, ⟨u, hu, rfl⟩, different, le, side, rfl⟩)
    · exact ⟨0, ⟨h.zero_mem, .inl rfl⟩, h.map_zero⟩
    · simp only [back u hu, back w hw] at le
      exact ⟨u.sideWord side, ⟨words u hu _, .inr ⟨u, hu, fun same => different (same ▸ rfl), le, side, rfl⟩⟩, rfl⟩
  intro _ ha' _ hb' _ hc' sum
  obtain ⟨a, ha, rfl⟩ := before ha'
  obtain ⟨b, hb, rfl⟩ := before hb'
  obtain ⟨c, hc, rfl⟩ := before hc'
  exact good w hw a ha.2 b hb.2 c hc.2 (h.sum _ (words w hw _) a ha.1 b hb.1 c hc.1 sum)

theorem proper (proper : Proper t D) (finite : D.Finite) : Proper t (Entry.map f '' D) := by
  obtain ⟨g, back⟩ := h.exists_inverse words
  refine ⟨(Set.ncard_image_le finite).trans proper.size, ?_, h.good words proper.good⟩
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ side same
  have points := congrArg (Point.map g) same
  rw [Entry.map_point, Entry.map_point, back w hw, back w' hw'] at points
  rw [proper.database w hw w' hw' side points]

end ReflectsSums

/-- A sum of at most four words. -/
def fourSum (x : ι → V) (q : Fin 4 → Option ι) : V := ∑ j, (q j).elim 0 x

/-- Some table with these labels holds a proper database, and its short sums that vanish are those in `zero`. -/
def LooksProper (t : ℕ) (labels : Labels net.roundShape s) (zero : (Fin 4 → Option (Cells net.roundShape s)) → Prop) :
    Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F2 V) (x : Cells net.roundShape s → V) (D : Set (net.Round V)),
    Table.Holds (labels, x) D ∧ Proper t D ∧ ∀ q, zero q ↔ fourSum x q = 0

variable [Module F2 V] [Module F2 V']

theorem fourSum_eq_zero (x : ι → V) (a b c v : Option ι) :
    fourSum x ![a, b, c, v] = 0 ↔ v.elim 0 x = a.elim 0 x + b.elim 0 x + c.elim 0 x := by
  rw [fourSum, Fin.sum_univ_four, xor_eq_zero, eq_comm]
  rfl

/-- Words with the same short relations correspond to one another. -/
theorem exists_reflectsSums {x : ι → V} {x' : ι → V'} (same : ∀ q, fourSum x' q = 0 ↔ fourSum x q = 0) :
    ∃ f : V → V', x' = f ∘ x ∧ ReflectsSums f (Set.range fun i : Option ι => i.elim 0 x) := by
  have relation (a b c v : Option ι) := same ![a, b, c, v]
  simp only [fourSum_eq_zero] at relation
  have factors : Function.FactorsThrough (Option.elim · 0 x') (Option.elim · 0 x) := fun i j equal => by
    simpa using (relation j none none i).2 (by simpa using equal)
  obtain ⟨f, matched⟩ : ∃ f : V → V', ∀ i : Option ι, f (i.elim 0 x) = i.elim 0 x' := ⟨_, factors.extend_apply 0⟩
  refine ⟨f, funext fun i => (matched (some i)).symm, ⟨none, rfl⟩, matched none, ?_⟩
  rintro _ ⟨v, rfl⟩ _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
  simp only [matched]
  exact (relation a b c v).1

/-- **A table that looks proper is proper.** -/
theorem looksProper_iff {T : Table net.roundShape s V} :
    LooksProper t T.1 (fourSum T.2 · = 0) ↔ ∃ D, T.Holds D ∧ Proper t D := by
  refine ⟨?_, fun ⟨D, holds, proper⟩ => ⟨V, _, ‹_›, T.2, D, holds, proper, fun _ => .rfl⟩⟩
  obtain ⟨labels, x'⟩ := T
  rintro ⟨_, _, _, x, D, holds, proper, same⟩
  obtain ⟨f, rfl, reflects⟩ := exists_reflectsSums (x' := x') same
  have words : ∀ w ∈ D, ∀ p, w.word p ∈ Set.range fun i : Option _ => i.elim 0 x := fun w hw p =>
    (holds.word_mem_range hw p).elim fun c stored => ⟨some c, stored⟩
  obtain ⟨g, back⟩ := reflects.exists_inverse words
  have finite : D.Finite := holds.elim fun l ⟨_, _, listed⟩ => listed ▸ l.finite_toSet
  refine ⟨_, holds.image reflects.map_zero fun w hw w' hw' equal => ?_, reflects.proper words proper finite⟩
  rw [← back w hw, equal, back w' hw']

end QuantumIdealCipher
