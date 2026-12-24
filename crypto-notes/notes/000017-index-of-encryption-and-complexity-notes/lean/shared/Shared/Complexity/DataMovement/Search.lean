import Shared.Complexity.DataMovement.Scan

/-!
# Many searches for the price of sorting

To find many keys in a list of records, sort the queries together with the records, copy values forward along the sorted
list, and sort back into the original order.
-/

noncomputable section
namespace Complexity
set_option synthInstance.maxSize 1024

namespace Record
variable {n m q d k : ℕ} {B : Type}

/-- The OR of the values of all records with the given key. -/
def search {T : Type} [Fintype T] (x : T → Record k B) (key : Fin k → F2) : B → F2 :=
  fun b => if ∃ j, (x j).1 = key ∧ (x j).2 b = 1 then 1 else 0

/-- If the value of a record is a function of its key, then searching for a key that occurs gives its value. -/
theorem search_eq {T : Type} [Fintype T] {x : T → Record k B} {value : (Fin k → F2) → B → F2}
    (genuine : ∀ j, (x j).2 = value (x j).1) {key : Fin k → F2} (occurs : ∃ j, (x j).1 = key) : search x key = value key := by
  funext b
  have : (∃ j, (x j).1 = key ∧ (x j).2 b = 1) ↔ value key b = 1 :=
    ⟨fun ⟨j, same, one⟩ => by rw [← same, ← genuine, one], fun one => occurs.imp fun j same => by simp [genuine, same, one]⟩
  simp only [search, this, ← F2.eq_ite]

/-- For each record, the OR of the values of all records with its key up to its place. -/
def searchEarlier (x : Fin n → Record k B) (i : Fin n) : B → F2 :=
  fun b => if ∃ j ≤ i, (x j).1 = (x i).1 ∧ (x j).2 b = 1 then 1 else 0

/-- While it is being sorted, a record carries a sort key and its original place. -/
abbrev Tagged (d k : ℕ) (B : Type) : Type := (Fin (d + k) → F2) × (Fin d → F2) × Record k B

/-- The first sort is by key, and among equal keys by place. -/
def tag (d : ℕ) (x : Fin n → Record k B) (i : Fin n) : Tagged d k B := (Fin.append (bin d i) (x i).1, bin d i, x i)

/-- Copy values forward, and prepare to sort by place. -/
def copyForward (y : Fin n → Tagged d k B) (p : Fin n) : Tagged d k B :=
  (Fin.append (y p).2.1 0, (y p).2.1, prefixFold absorb (fun p => (y p).2.2) (p + 1))

theorem searchEarlier_eq {sort : (Fin n → Tagged d k B) → Fin n → Tagged d k B} (sorter : IsSorter sort) (short : n ≤ 2 ^ d)
    (x : Fin n → Record k B) (i : Fin n) : searchEarlier x i = (sort (copyForward (sort (tag d x))) i).2.2.2 := by
  have lt (i : Fin n) : i.val < 2 ^ d := i.2.trans_le short
  have firstKey (i : Fin n) : num (tag d x i).1 = i + 2 ^ d * num (x i).1 := by rw [tag, num_finAppend, num_bin (lt i)]
  obtain ⟨π, first, byKey⟩ := sorter (tag d x) fun i j eq => Fin.ext <| by
    simpa [firstKey, Nat.mod_eq_of_lt (lt _)] using congrArg (num · % 2 ^ d) eq
  simp only [firstKey] at byKey
  have secondKey (p : Fin n) : num (copyForward (sort (tag d x)) p).1 = π p := by
    rw [copyForward, num_finAppend, first, tag, num_bin (lt _)]
    simp [num]
  obtain ⟨ρ, second, byPlace⟩ := sorter (copyForward (sort (tag d x))) fun p p' eq => π.injective <| Fin.ext <| by
    simpa only [secondKey] using congrArg num eq
  simp only [secondKey] at byPlace
  have back : π (ρ i) = i :=
    have strict : StrictMono (ρ.trans π) := Monotone.strictMono_of_injective byPlace (ρ.trans π).injective
    strict.apply_eq
  have sorted : Monotone fun p => num (x (π p)).1 := fun p p' le => by
    simpa [Nat.add_mul_div_left, Nat.div_eq_of_lt (lt _)] using Nat.div_le_div_right (c := 2 ^ d) (byKey le)
  have stable {p p' : Fin n} (same : (x (π p)).1 = (x (π p')).1) : π p ≤ π p' ↔ p ≤ p' := by
    have forward := @byKey p p'
    have backward := @byKey p' p
    have := π.injective.eq_iff (a := p) (b := p')
    simp only [same] at forward backward
    omega
  have found (b : B) : (∃ j ≤ i, (x j).1 = (x i).1 ∧ (x j).2 b = 1) ↔
      (prefixFold absorb (fun p => x (π p)) (ρ i + 1)).2 b = 1 := by
    rw [prefixFold_absorb sorted]
    conv_lhs => rw [← back, π.surjective.exists]
    exact exists_congr fun p => and_congr_left fun h => stable h.1
  funext b
  simp only [second, searchEarlier, found, ← F2.eq_ite, copyForward, first, tag]

/-- The records, then the queries with the value 0, and then padding. -/
def withQueries (n : ℕ) (x : (Fin m → Record k B) × (Fin q → Fin k → F2)) (p : Fin n) : Record k B :=
  if h : p < m then x.1 ⟨p, h⟩ else (if h : p - m < q then x.2 ⟨p - m, h⟩ else 0, 0)

theorem searchEarlier_withQueries (fits : m + q ≤ n) (x : (Fin m → Record k B) × (Fin q → Fin k → F2)) (i : Fin q) :
    searchEarlier (withQueries n x) ⟨m + i, by omega⟩ = search x.1 (x.2 i) := by
  have query : (withQueries n x ⟨m + i, by omega⟩).1 = x.2 i := by simp [withQueries]
  funext b
  suffices (∃ p ≤ (⟨m + i, by omega⟩ : Fin n), (withQueries n x p).1 = x.2 i ∧ (withQueries n x p).2 b = 1) ↔
      ∃ j, (x.1 j).1 = x.2 i ∧ (x.1 j).2 b = 1 by
    simp only [searchEarlier, search, query, this]
    congr
  constructor
  · rintro ⟨p, -, found⟩
    by_cases h : p.val < m
    · exact ⟨⟨p, h⟩, by simpa [withQueries, h] using found⟩
    · simp [withQueries, h] at found
  · rintro ⟨j, found⟩
    exact ⟨⟨j, by omega⟩, Fin.mk_le_mk.2 (by omega), by simpa [withQueries] using found⟩

end Record

open Record
variable {α : Type} {e : α → Tree} {n m q d k s : α → ℕ} {B : α → Type} [∀ a, Fintype (B a)] [∀ a, Coded (B a)]

theorem UCircO.copyForward (hn : PTime e n) (hd : PTime e d) (hk : PTime e k) (hB : Listed e B) :
    UCircO e (fun a => copyForward (n := n a) (d := d a) (k := k a) (B := B a)) fun a => n a * (k a + Fintype.card (B a) + 1) :=
  (((UCircO.absorb hk hB).prefixFold hn (by ptime)).inputs
    (fun a (y : Fin (n a) → Record.Tagged (d a) (k a) (B a)) p => (y p).2.2) (by ptime)).share
    (g := fun a (z : (Fin (n a) → Record.Tagged (d a) (k a) (B a)) × (Fin (n a) → Record (k a) (B a))) p =>
      (Fin.append (z.1 p).2.1 (0 : Fin (k a) → F2), (z.1 p).2.1, z.2 p)) (UProj.bigO (by ptime [UProj.zero]))

/-- **Searching** for `q` keys among `m` records costs two sorts and one pass. -/
theorem UCircO.search {sort : ∀ a, (Fin (n a) → Record.Tagged (d a) (k a) (B a)) → Fin (n a) → Record.Tagged (d a) (k a) (B a)}
    (hsort : UCircO e sort s) (sorter : ∀ a, IsSorter (sort a)) (hn : PTime e n) (hm : PTime e m) (hq : PTime e q)
    (hd : PTime e d) (hk : PTime e k) (hB : Listed e B) (fits : ∀ a, m a + q a ≤ n a) (short : ∀ a, n a ≤ 2 ^ d a) :
    UCircO e (fun a (x : (Fin (m a) → Record (k a) (B a)) × (Fin (q a) → Fin (k a) → F2)) i => search x.1 (x.2 i))
      fun a => s a + n a * (k a + Fintype.card (B a) + 1) := by
  have hsort := hsort.mono fun a => Nat.le_add_right (s a) (n a * (k a + Fintype.card (B a) + 1))
  have copy := (UCircO.copyForward hn hd hk hB).mono fun a => Nat.le_add_left _ (s a)
  have tagged : UProj e fun a => tag (n := n a) (k := k a) (B := B a) (d a) := by unfold tag; ptime
  have merged : UProj e fun a => withQueries (m := m a) (q := q a) (k := k a) (B := B a) (n a) := by
    unfold withQueries; ptime [UProj.zero]
  refine ((hsort.comp (copy.comp (hsort.inputs _ (tagged.comp merged)))).outputs
    (fun a y (i : Fin (q a)) => (y ⟨m a + i, by have := fits a; omega⟩).2.2.2) (by ptime)).congr fun a x => funext fun i => ?_
  rw [← searchEarlier_withQueries (fits a), searchEarlier_eq (sorter a) (short a)]

end Complexity
