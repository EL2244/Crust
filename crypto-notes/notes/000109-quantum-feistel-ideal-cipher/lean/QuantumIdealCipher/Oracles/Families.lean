import QuantumIdealCipher.Oracles.Entries

/-! # Reprogramming one answer of an oracle

Exchanging two answers at one query point is an injection on oracles (`Oracle.exists_reprogramming`). This is why the
answer of a random oracle is uniform among the values that are still available. It is the only place where functions
and permutations have to be told apart. -/

noncomputable section
namespace QuantumIdealCipher
variable {σ : Shape} {V : Type}

/-- The words of an input or of an output. -/
abbrev Shape.Block (σ : Shape) (V : Type) : Type := Fin σ.width → V

/-- The words of the key. -/
def Entry.keyPart (e : Entry σ V) : Fin σ.keyWords → V := fun l => e.word (.inl l)

/-- The input (`false`) or the output (`true`). -/
def Entry.side (e : Entry σ V) (b : Bool) : σ.Block V := fun l => e.word (.inr (b, l))

theorem Entry.point_eq_point {e e' : Entry σ V} {b : Bool} :
    e.point b = e'.point b ↔
      e.tag = e'.tag ∧ e.keyPart = e'.keyPart ∧ e.side (b && σ.invertible) = e'.side (b && σ.invertible) := by
  simp [Entry.point, funext_iff, keyPart, side, Shape.asked]

theorem Entry.answer_eq_side (e : Entry σ V) (b : Bool) : e.answer b = e.side !(b && σ.invertible) := rfl

theorem Point.entry_injective (z : Point σ V) : Function.Injective z.entry := by
  intro a b h
  rw [← z.entry_answer a, h, z.entry_answer]

theorem Point.entry_matches (z : Point σ V) (a : σ.Block V) : (z.entry a).Matches z := z.entry_point a

theorem Entry.Matches.eq_entry {e : Entry σ V} {z : Point σ V} (h : e.Matches z) : e = z.entry (e.answer z.back) := by
  have := e.point_entry z.back
  rwa [h, eq_comm] at this

instance Point.finite [Finite V] : Finite (Point σ V) :=
  Finite.of_injective (fun z : Point σ V => (z.back, z.tag, z.word)) fun _ _ h => by simpa [Point.ext_iff] using h

instance Entry.finite [Finite V] : Finite (Entry σ V) :=
  Finite.of_injective (fun e : Entry σ V => (e.tag, e.word)) fun _ _ h => by simpa [Entry.ext_iff] using h

/-! ## An oracle as a set of entries -/

namespace Oracle

instance [Finite V] : Finite (Oracle σ V) := Finite.of_injective Oracle.answer fun _ _ => Oracle.ext

theorem entry_mem_iff {O : Oracle σ V} {z : Point σ V} {a : σ.Block V} : z.entry a ∈ O.entries ↔ O.answer z = a :=
  ⟨fun h => z.entry_injective (eq_entryAt h (z.entry_matches a)).symm, fun h => h ▸ O.entryAt_mem z⟩

theorem eq_of_same_point {O : Oracle σ V} {e e' : Entry σ V} (he : e ∈ O.entries) (he' : e' ∈ O.entries) {b : Bool}
    (h : e.point b = e'.point b) : e = e' := by
  rw [← entryAt_point he b, h, entryAt_point he']

theorem entries_injective : Function.Injective (entries : Oracle σ V → _) :=
  fun O _ h => Oracle.ext (funext fun z => (entry_mem_iff.1 (h ▸ O.entryAt_mem z)).symm)

/-- Every function of the family is the identity. -/
instance : Inhabited (Oracle σ V) :=
  ⟨fun z l => z.word (.inr l), fun z back => funext fun l => by
    simp [Entry.point, Entry.answer, Point.entry, Shape.asked, Shape.answered]⟩

/-- A set with exactly one entry at each point is an oracle. -/
theorem exists_entries_eq {A : Set (Entry σ V)} (total : ∀ z, ∃ e ∈ A, Entry.Matches e z)
    (unique : ∀ e ∈ A, ∀ e' ∈ A, ∀ b, e.point b = e'.point b → e = e') : ∃ O : Oracle σ V, O.entries = A := by
  have answered (z : Point σ V) : ∃ a, z.entry a ∈ A := by
    obtain ⟨e, mem, hz⟩ := total z
    exact ⟨e.answer z.back, hz.eq_entry ▸ mem⟩
  choose answer mem using answered
  have recovered {e : Entry σ V} (he : e ∈ A) (b : Bool) : (e.point b).entry (answer (e.point b)) = e :=
    unique _ (mem _) e he b ((e.point b).entry_point _)
  refine ⟨⟨answer, fun z b => ?_⟩, Set.ext fun e => ⟨?_, ?_⟩⟩
  · exact Point.entry_injective _ ((recovered (mem z) b).trans (Entry.point_entry _ b).symm)
  · rintro ⟨z, rfl⟩
    exact mem z
  · exact fun he => ⟨e.point false, recovered he false⟩

/-- An involution of the entries that respects query points maps oracles to oracles. -/
theorem exists_preimage (O : Oracle σ V) {τ : Entry σ V → Entry σ V} (invol : τ.Involutive)
    (respects : ∀ b e e', e.point b = e'.point b → (τ e).point b = (τ e').point b) :
    ∃ O' : Oracle σ V, O'.entries = τ ⁻¹' O.entries := by
  refine exists_entries_eq (fun z => ?_) fun e he e' he' b same => ?_
  · let e := O.entryAt ((τ (O.entryAt z)).point z.back)
    have point := respects z.back e (τ (O.entryAt z)) (O.entryAt_matches _)
    rw [invol, O.entryAt_matches z] at point
    refine ⟨τ e, ?_, point⟩
    rw [Set.mem_preimage, invol]
    exact O.entryAt_mem _
  · rw [← invol e, eq_of_same_point he he' (respects b e e' same), invol]

end Oracle

/-! ## Exchanging two answers -/

/-- The entry `e` has used up `a`, which therefore cannot be the answer at `z`. For an entry that does not match `z`,
this can only happen with permutations. -/
def Entry.Excludes (e : Entry σ V) (z : Point σ V) (a : σ.Block V) : Prop :=
  e.point (!z.back) = (z.entry a).point (!z.back)

theorem Entry.Excludes.answer_eq {e : Entry σ V} {z : Point σ V} {a : σ.Block V} (h : e.Excludes z a)
    (hz : ¬ e.Matches z) : e.answer z.back = a := by
  rw [Excludes, point_eq_point] at h
  cases invertible : σ.invertible
  · refine (hz (Eq.trans (point_eq_point.2 ?_) (z.entry_point a))).elim
    simpa [invertible] using h
  · rw [← z.entry_answer a, answer_eq_side, answer_eq_side]
    simpa [invertible] using h.2.2

namespace Point
open Classical
variable (z : Point σ V) (a a' : σ.Block V) (e : Entry σ V)

/-- To reprogram `z`, two answers are exchanged throughout one permutation. For a function they are exchanged only at
`z`. -/
def Affects (p : Point σ V) : Prop :=
  p.tag = z.tag ∧ (∀ l, p.word (.inl l) = z.word (.inl l)) ∧ (σ.invertible = false → p = z)

/-- Exchanges the answers `a` and `a'` at the points that `z` affects. -/
def exchange : Entry σ V :=
  (e.point z.back).entry (if z.Affects (e.point z.back) then Equiv.swap a a' (e.answer z.back) else e.answer z.back)

theorem exchange_point : (z.exchange a a' e).point z.back = e.point z.back := (e.point z.back).entry_point _

theorem exchange_answer : (z.exchange a a' e).answer z.back =
    if z.Affects (e.point z.back) then Equiv.swap a a' (e.answer z.back) else e.answer z.back :=
  (e.point z.back).entry_answer _

theorem exchange_exchange : z.exchange a a' (z.exchange a a' e) = e := by
  rw [exchange, exchange_point, exchange_answer]
  split_ifs <;> simp

theorem exchange_entry : z.exchange a a' (z.entry a') = z.entry a := by
  rw [exchange, entry_point, entry_answer, ite_eq_left ⟨rfl, fun _ => rfl, fun _ => rfl⟩, Equiv.swap_apply_right]

theorem exchange_respects (b : Bool) (e e' : Entry σ V) (h : e.point b = e'.point b) :
    (z.exchange a a' e).point b = (z.exchange a a' e').point b := by
  obtain ⟨tag, key, side⟩ := Entry.point_eq_point.1 h
  refine Entry.point_eq_point.2 ⟨tag, key, ?_⟩
  by_cases sameSide : (b && σ.invertible) = (z.back && σ.invertible)
  · have kept (e) := (Entry.point_eq_point.1 (z.exchange_point a a' e)).2.2
    rw [sameSide] at side ⊢
    rw [kept, kept, side]
  have invertible : σ.invertible = true := by
    cases invertible : σ.invertible
    · simp [invertible] at sameSide
    · rfl
  have affects : z.Affects (e.point z.back) ↔ z.Affects (e'.point z.back) := by
    show e.tag = _ ∧ (∀ l, e.keyPart l = _) ∧ _ ↔ e'.tag = _ ∧ (∀ l, e'.keyPart l = _) ∧ _
    simp [invertible, tag, key]
  rw [Bool.eq_not.2 sameSide, ← Entry.answer_eq_side, ← Entry.answer_eq_side] at side ⊢
  simp only [exchange_answer, side, affects]

variable {z a a' e} in
theorem exchange_eq_self (hz : ¬ e.Matches z) (ha : ¬ e.Excludes z a) (ha' : ¬ e.Excludes z a') :
    z.exchange a a' e = e := by
  rw [exchange]
  split_ifs with affects
  · obtain ⟨tag, key, function⟩ := affects
    have invertible : σ.invertible = true := by simpa using mt function hz
    have excludes : e.Excludes z (e.answer z.back) := by
      refine Entry.point_eq_point.2 ⟨tag, funext key, ?_⟩
      simpa [Entry.answer_eq_side, invertible] using (z.entry_answer (e.answer z.back)).symm
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => ha (by rwa [← h])) fun h => ha' (by rwa [← h]), Entry.point_entry]
  · exact e.point_entry _

end Point

/-- There is an injection on oracles that changes the answer at `z` from `a` to `a'` and keeps all entries that have
nothing to do with these. -/
theorem Oracle.exists_reprogramming (z : Point σ V) (a a' : σ.Block V) :
    ∃ ρ : Oracle σ V → Oracle σ V, ρ.Injective ∧ ∀ O, (O.answer z = a → (ρ O).answer z = a') ∧
      ∀ e ∈ O.entries, ¬ e.Matches z → ¬ e.Excludes z a → ¬ e.Excludes z a' → e ∈ (ρ O).entries := by
  choose ρ entries using fun O : Oracle σ V => O.exists_preimage (z.exchange_exchange a a') (z.exchange_respects a a')
  have mem {O e} : e ∈ (ρ O).entries ↔ z.exchange a a' e ∈ O.entries := Set.ext_iff.1 (entries O) e
  refine ⟨ρ, fun O O' same => ?_, fun O => ⟨fun answer => ?_, fun e he hz ha ha' => ?_⟩⟩
  · refine entries_injective (Set.ext fun e => ?_)
    rw [← z.exchange_exchange a a' e, ← mem, ← mem (O := O'), same]
  · rwa [← entry_mem_iff, mem, Point.exchange_entry, entry_mem_iff]
  · rwa [mem, Point.exchange_eq_self hz ha ha']

end QuantumIdealCipher
