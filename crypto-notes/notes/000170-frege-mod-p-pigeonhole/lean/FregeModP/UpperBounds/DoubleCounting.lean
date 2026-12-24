import FregeModP.UpperBounds.Game
import FregeModP.Background.Clauses
/-!
# Counting in the game

Each entry `i` of a finite table holds a variable `X i`. A counter lets the Prover ask how many entries of a set are
true, modulo `q`. It has one law: adding an entry to the set adds its truth value to the count. From this law the
Prover can count the whole table block by block, for any division into blocks.
-/
namespace FregeModP.UpperBounds
open ProofSystems Finset
variable {p : ℕ} {V ι κ : Type} [DecidableEq ι]

/-- A counter modulo `q`. Its law costs `u` rounds, and so does a binary search among `2 ^ k` of its values. -/
structure Counter (G : Game p V) (X : ι → V) (q k u : ℕ) where
  /-- The number of true entries of a set, according to the Liar. -/
  value : Finset ι → Answers p V → ZMod q
  /-- The number of questions that it takes to find out a value. -/
  width : ℕ
  determined : ∀ S, Determined G.Allows width (value S)
  search_le : k * (2 * width) ≤ u
  law : ∀ S i, i ∉ S → G.Proves u fun α => value (insert i S) α = value S α + (α (.var (X i))).toNat

/-- The table `X` has at most `2 ^ k` entries, and any counter modulo `q` for it lets the Prover refute `Φ` quickly. -/
structure RefutedByCounting [Fintype ι] (Φ : CNF V) (X : ι → V) (q k : ℕ) : Prop where
  few : Fintype.card ι ≤ 2 ^ k
  wins : ∀ {p u} {G : Game p V}, G.Enforces Φ k u → Counter G X q k u → G.Proves (12 * u) fun _ => False

namespace Counter
variable {G : Game p V} {X : ι → V} {q k u h h' lo hi lo' hi' : ℕ} {H : Answers p V → Prop} {T : Finset ι}

/-- Under the assumption `H`, adding the entries `T` to a set raises its count by between `lo` and `hi`. -/
def Between (c : Counter G X q k u) (h : ℕ) (H : Answers p V → Prop) (T : Finset ι) (lo hi : ℕ) : Prop :=
  ∀ S, Disjoint S T → G.Proves h fun α => H α → ∃ x : ℕ, lo ≤ x ∧ x ≤ hi ∧ c.value (S ∪ T) α = c.value S α + x

variable {c : Counter G X q k u}

/-- Two ways of counting that cannot agree modulo `q` win the game. -/
theorem Between.contradiction (first : c.Between h (fun _ => True) T lo hi)
    (second : c.Between h' (fun _ => True) T lo' hi')
    (differ : ∀ x y, lo ≤ x → x ≤ hi → lo' ≤ y → y ≤ hi' → x % q ≠ y % q) : G.Proves (h + h') fun _ => False := by
  refine ((first ∅ (by simp)).and (second ∅ (by simp))).imp fun α both => ?_
  obtain ⟨⟨x, x_ge, x_le, hx⟩, y, y_ge, y_le, hy⟩ := And.intro (both.1 trivial) (both.2 trivial)
  exact differ x y x_ge x_le y_ge y_le ((ZMod.natCast_eq_natCast_iff' x y q).1 (add_left_cancel (hx.symm.trans hy)))

/-- One true entry, and the others. -/
theorem Between.with_true {i : ι} (hT : i ∈ T) (others : c.Between h (· (.var (X i)) = true) (T.erase i) lo hi) :
    c.Between (h + u) (· (.var (X i)) = true) T (lo + 1) (hi + 1) := by
  intro S disjoint
  have law := c.law (S ∪ T.erase i) i (by simpa using disjoint_right.1 disjoint hT)
  rw [← union_insert, insert_erase hT] at law
  refine ((others S (disjoint.mono_right (erase_subset i T))).and law).imp fun α both said => ?_
  obtain ⟨x, x_ge, x_le, hx⟩ := both.1 said
  exact ⟨x + 1, by omega, by omega, by simp [both.2, hx, said, add_assoc]⟩

variable [Fintype ι]

/-- The counts of disjoint blocks add up. -/
theorem between_blocks [DecidableEq κ] (block : ι → κ) {K : Finset κ} (few : #K ≤ 2 ^ k)
    (each : ∀ z ∈ K, c.Between h H {i | block i = z} lo hi) :
    c.Between (h + u) H {i | block i ∈ K} (#K * lo) (#K * hi) := by
  intro S disjoint
  let Counted (t : List κ) (before after : ZMod q) :=
    ∃ x : ℕ, t.length * lo ≤ x ∧ x ≤ t.length * hi ∧ after = before + x
  have search := Game.Proves.list_induction (G := G) (h := h) (H := H) (k := k) (l := K.toList)
    (fun t α => Counted t (c.value S α) (c.value (S ∪ ({i | block i ∈ t} : Finset ι)) α)) (by simpa using few)
    (fun t _ => (c.determined _).map₂ (c.determined _) (Counted t)) fun z t suffix => by
      have hz : z ∈ K := mem_toList.1 (suffix.subset (by simp))
      have new : z ∉ t := (List.nodup_cons.1 (K.nodup_toList.sublist suffix.sublist)).1
      have next := each z hz (S ∪ ({i | block i ∈ t} : Finset ι)) (by grind [disjoint_left])
      rw [show S ∪ ({i | block i ∈ t} : Finset ι) ∪ ({i | block i = z} : Finset ι) =
        S ∪ ({i | block i ∈ z :: t} : Finset ι) by grind] at next
      refine next.imp fun α next hH ⟨x, x_ge, x_le, hx⟩ => ?_
      obtain ⟨y, y_ge, y_le, hy⟩ := next hH
      simp only [Counted, List.length_cons, Nat.succ_mul]
      exact ⟨x + y, by omega, by omega, by rw [hy, hx, Nat.cast_add, add_assoc]⟩
  have := c.search_le
  exact search.imp fun α step hH => by simpa [Counted] using step hH ⟨0, by simp⟩

/-- The whole table, counted block by block. -/
theorem between_univ {m : ℕ} (block : ι → κ) [Fintype κ] [DecidableEq κ] (card : Fintype.card κ = m) (few : m ≤ 2 ^ k)
    (each : ∀ z, c.Between h H {i | block i = z} lo hi) : c.Between (h + u) H univ (m * lo) (m * hi) := by
  simpa [card] using between_blocks block (K := univ) (card.trans_le few) fun z _ => each z

variable (few : Fintype.card ι ≤ 2 ^ k)
include few

/-- A set, counted entry by entry. -/
theorem between_entries (each : ∀ i ∈ T, G.Proves h fun α => H α → (α (.var (X i))).toNat ∈ Set.Icc lo hi) :
    c.Between (h + u + u) H T (#T * lo) (#T * hi) := by
  have single (i) (hT : i ∈ T) : c.Between (h + u) H {j | id j = i} lo hi := fun S disjoint => by
    rw [show S ∪ ({j | id j = i} : Finset ι) = insert i S by grind]
    exact ((each i hT).and (c.law S i (disjoint_right.1 disjoint (by simp)))).imp
      fun α both hH => ⟨_, (both.1 hH).1, (both.1 hH).2, both.2⟩
  simpa using between_blocks id (T.card_le_univ.trans few) single

/-- Modulo `q`, a block of `q` copies of one variable counts for nothing. -/
theorem copies {v : V} (card : #T = q) (same : ∀ i ∈ T, X i = v) : c.Between (4 * u) (fun _ => True) T 0 0 := by
  have given (a : Bool) : c.Between (0 + u + u) (· (.var v) = a) T (#T * a.toNat) (#T * a.toNat) :=
    between_entries few fun i hT => .obvious fun α said => by simp [same i hT, said]
  refine fun S disjoint => (Game.Proves.all fun a => given a S disjoint).imp (fun α counts _ => ?_) (by simp; omega)
  obtain ⟨x, x_ge, x_le, hx⟩ := counts _ rfl
  exact ⟨0, le_rfl, le_rfl, by simp [hx, le_antisymm x_le x_ge, card]⟩

/-! ## What the clauses say about a block, whose entries `T` hold the variables `U` -/

variable {Φ : CNF V} {U : Finset V} (enforces : G.Enforces Φ k u) (holds : Set.BijOn X T U)
include enforces holds

/-- The Prover can find a true entry. -/
theorem find_true (some : atLeastOne U ⊆ Φ) (each : ∀ i ∈ T, c.Between h (· (.var (X i)) = true) T lo hi) :
    c.Between (h + u) (fun _ => True) T lo hi := by
  have short : #U ≤ 2 ^ k := (card_le_card_of_surjOn X holds.surjOn).trans (T.card_le_univ.trans few)
  refine fun S disjoint => enforces _ (some (mem_atLeastOne.2 rfl)) (by simpa using short) ?_
  refine List.forall_mem_map.2 fun v hv => ?_
  obtain ⟨i, hT, rfl⟩ := holds.surjOn (mem_toList.1 hv)
  exact (each i hT S disjoint).imp fun α count said _ => count said

/-- If one entry is true, then the others are false. -/
theorem only_true (unique : atMostOne U ⊆ Φ) {i : ι} (hT : i ∈ T) :
    c.Between (4 * u) (· (.var (X i)) = true) T 1 1 := by
  have others : c.Between (0 + u + u + u) (· (.var (X i)) = true) (T.erase i) 0 0 := by
    refine between_entries (lo := 0) (hi := 0) few fun j hj => ?_
    obtain ⟨ne, hj⟩ := mem_erase.1 hj
    refine enforces _ (unique (mem_atMostOne.2 ⟨X j, holds.mapsTo hj, X i, holds.mapsTo hT,
      fun eq => ne (holds.injOn hj hT eq), rfl⟩)) ((card_pair ne).ge.trans ((card_le_univ _).trans few)) ?_
    exact fun a ha => .obvious (by grind)
  exact fun S disjoint => (others.with_true hT S disjoint).mono

theorem at_least_one (some : atLeastOne U ⊆ Φ) (card : #T ≤ hi) : c.Between (4 * u) (fun _ => True) T 1 hi := by
  refine fun S disjoint => (find_true few enforces holds some (h := 3 * u) (fun i hT S disjoint => ?_) S disjoint).mono
  have others : c.Between (0 + u + u) (· (.var (X i)) = true) (T.erase i) (_ * 0) (_ * 1) :=
    between_entries few fun j _ => .obvious fun α _ => ⟨Nat.zero_le _, Bool.toNat_le _⟩
  have := card_erase_add_one hT
  exact (others.with_true hT S disjoint).imp fun α count said =>
    (count said).imp fun x hx => ⟨by omega, by omega, hx.2.2⟩

theorem exactly_one (some : atLeastOne U ⊆ Φ) (unique : atMostOne U ⊆ Φ) :
    c.Between (4 * u + u) (fun _ => True) T 1 1 :=
  find_true few enforces holds some fun _ => only_true few enforces holds unique

/-- If the count does not rise by one, then no entry is true. -/
theorem at_most_one (unique : atMostOne U ⊆ Φ) : c.Between (6 * u) (fun _ => True) T 0 1 := by
  intro S disjoint
  have zero : c.Between (4 * u + u + u) (fun α => c.value (S ∪ T) α ≠ c.value S α + (1 : ℕ)) T (#T * 0) (#T * 0) :=
    between_entries few fun i hT => by
      refine (only_true (c := c) few enforces holds unique hT S disjoint).imp fun α count ne => ?_
      cases said : α (.var (X i))
      · simp
      · obtain ⟨x, x_ge, x_le, hx⟩ := count said
        exact absurd (le_antisymm x_le x_ge ▸ hx) ne
  refine (zero S disjoint).imp fun α count _ => ?_
  by_cases one : c.value (S ∪ T) α = c.value S α + (1 : ℕ)
  exacts [⟨1, by omega, le_rfl, one⟩, (count one).imp fun x hx => ⟨by omega, by omega, hx.2.2⟩]

end Counter
end FregeModP.UpperBounds
