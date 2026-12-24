import Shared.Complexity.DataMovement.Comparison

/-!
# One pass along a sorted list

A record is a key and a value, which is a string of bits. In a list sorted by key, one pass gives each record the OR of the
values of all records with its key up to that place.
-/

noncomputable section
namespace Complexity

/-- The state after `g` has been applied to the first entries of `x`, starting from 0. -/
def prefixFold {n : ℕ} {X Y : Type} [Zero Y] (g : Y × X → Y) (x : Fin n → X) : ℕ → Y
  | 0 => 0
  | i + 1 => if h : i < n then g (prefixFold g x i, x ⟨i, h⟩) else 0

theorem prefixFold_succ {n : ℕ} {X Y : Type} [Zero Y] (g : Y × X → Y) (x : Fin n → X) {i : ℕ} (h : i < n) :
    prefixFold g x (i + 1) = g (prefixFold g x i, x ⟨i, h⟩) := dite_eq_left h

/-- A key of `k` bits, and a value whose bits are indexed by `B`. -/
abbrev Record (k : ℕ) (B : Type) : Type := (Fin k → F2) × (B → F2)

/-- The second record takes over the ones of the first, if their keys are equal. -/
def Record.absorb {k : ℕ} {B : Type} (r : Record k B × Record k B) : Record k B :=
  (r.2.1, fun b => if r.1.1 = r.2.1 ∧ r.1.2 b = 1 then 1 else r.2.2 b)

theorem Record.absorb_eq_one {k : ℕ} {B : Type} (r r' : Record k B) (b : B) :
    (absorb (r, r')).2 b = 1 ↔ r.1 = r'.1 ∧ r.2 b = 1 ∨ r'.2 b = 1 := by
  simp only [absorb]
  grind

theorem Record.prefixFold_absorb {n k : ℕ} {B : Type} {x : Fin n → Record k B} (sorted : Monotone fun i => num (x i).1)
    (i : Fin n) (b : B) : (prefixFold absorb x (i + 1)).2 b = 1 ↔ ∃ j ≤ i, (x j).1 = (x i).1 ∧ (x j).2 b = 1 := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero =>
    rw [prefixFold_succ _ _ hi, absorb_eq_one]
    refine ⟨fun h => ⟨_, le_rfl, rfl, h.resolve_left (by simp [prefixFold])⟩, fun ⟨j, le, _, one⟩ => .inr ?_⟩
    rwa [show j = ⟨0, hi⟩ from Fin.ext (Nat.le_zero.1 le)] at one
  | succ i ih =>
    have hi' : i < n := by omega
    have key : (prefixFold absorb x (i + 1)).1 = (x ⟨i, hi'⟩).1 := by rw [prefixFold_succ _ _ hi', absorb]
    rw [prefixFold_succ _ _ hi, absorb_eq_one, key, ih hi']
    constructor
    · rintro (⟨same, j, le, same', one⟩ | one)
      exacts [⟨j, Nat.le_succ_of_le le, same'.trans same, one⟩, ⟨_, le_rfl, rfl, one⟩]
    · rintro ⟨j, le, same, one⟩
      rcases le.eq_or_lt with rfl | lt
      · exact .inr one
      have le : j ≤ ⟨i, hi'⟩ := Nat.le_of_lt_succ lt
      have between : (x ⟨i, hi'⟩).1 = (x ⟨i + 1, hi⟩).1 :=
        num_injective (le_antisymm (sorted (Nat.le_succ i)) (same ▸ sorted le))
      exact .inl ⟨between, j, le, same.trans between.symm, one⟩

variable {α : Type} {e : α → Tree} {n k s : α → ℕ}

theorem UCircO.prefixFold {X Y : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)]
    [∀ a, Coded (Idx (Y a))] [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)] {g : ∀ a, Y a × X a → Y a} (hg : UCircO e g s)
    (hn : PTime e n) (hY : Listed e fun a => Idx (Y a)) :
    UCircO e (fun a (x : Fin (n a) → X a) (i : Fin (n a)) => prefixFold (g a) x (i + 1)) fun a => n a * (s a + 1) := by
  -- The state consists of the last result and of all results so far.
  have next : UCircO (ext e fun a => Fin (n a)) _ _ := (hg.pull _ ptree_ext).inputs
    (fun (p : Σ a, Fin (n a)) (z : (Fin (n p.1) → X p.1) × Y p.1 × (Fin (n p.1) → Y p.1)) => (z.2.1, z.1 p.2)) (by ptime)
  have step := next.share (g := fun p z => (z.2, fun i => if i = p.2 then z.2 else z.1.2.2 i)) (UProj.bigO (by ptime))
  refine ((UCircO.iterate hn (by ptime) (fun a t (x : Fin (n a) → X a) => (Complexity.prefixFold (g a) x t,
    fun i : Fin (n a) => if i < t then Complexity.prefixFold (g a) x (i + 1) else 0)) s
    (UProj.zero.congr fun _ _ => rfl) step fun a t x => ?_).outputs _ UProj.id.snd).congr fun a x => by simp
  refine Prod.ext (prefixFold_succ _ _ t.2) (funext fun i => ?_)
  have := prefixFold_succ (g a) x t.2
  grind

theorem UCircO.absorb {B : α → Type} [∀ a, Fintype (B a)] [∀ a, Coded (B a)] (hk : PTime e k) (hB : Listed e B) :
    UCircO e (fun a => Record.absorb (k := k a) (B := B a)) fun a => k a + Fintype.card (B a) := by
  have sameKey := ((UCircO.word_eq hk).mono fun a => Nat.le_add_right (k a) (Fintype.card (B a))).inputs
    (fun a (r : Record (k a) (B a) × Record (k a) (B a)) => (r.1.1, r.2.1)) (by ptime)
  have value : UCircO e (fun a (z : (Record (k a) (B a) × Record (k a) (B a)) × Bool) b =>
      if z.2 = true ∧ z.1.1.2 b = 1 then 1 else z.1.2.2 b) _ :=
    .pi hB (fun _ => 0) <| (UCircO.fixed fun y : Bool × F2 × F2 => if y.1 = true ∧ y.2.1 = 1 then 1 else y.2.2).inputs
      (fun (p : Σ a, B a) (z : (Record (k p.1) (B p.1) × Record (k p.1) (B p.1)) × Bool) =>
        (z.2, z.1.1.2 p.2, z.1.2.2 p.2)) (by ptime)
  exact (UProj.id.snd.fst.bigO.prodMk (sameKey.share (value.mono (by simp)))).congr fun a r => by simp [Record.absorb]

end Complexity
