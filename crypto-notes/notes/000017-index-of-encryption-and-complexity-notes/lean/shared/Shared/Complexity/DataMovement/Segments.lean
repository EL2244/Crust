import Shared.Complexity.DataMovement.Compaction
import Shared.Complexity.DataMovement.Pratt
import Shared.Complexity.DataMovement.Search

/-!
# Fetching a few long segments

Sorting costs `log²` gates for each bit, so it must not touch all the data. It is used first on the numbers of the segments
alone, to mark those that are wanted. Compaction discards nearly all the others. The short list that remains is then sorted
together with the requests.
-/

noncomputable section
namespace Complexity
open Record Finset
set_option synthInstance.maxSize 1024

namespace Segments
variable {r q : ℕ} {B : Type}

/-- Segment number `j` is among those that are wanted. -/
def wanted (requests : Fin q → Fin r → F2) (j : Fin (2 ^ r)) : Bool := decide (∃ i, requests i = bin r j)

theorem marks_wanted_le (requests : Fin q → Fin r → F2) : marks (wanted requests) ≤ q := by
  refine (card_le_card (t := univ.image fun i => ⟨num (requests i), num_lt _⟩) fun j hj => ?_).trans
    (card_image_le.trans (by simp))
  obtain ⟨i, eq⟩ : ∃ i, requests i = bin r j := by simpa [wanted] using hj
  exact mem_image.2 ⟨i, mem_univ _, Fin.ext (by simp only [eq, num_bin j.2])⟩

/-- Each segment with its mark and its number. -/
def items (x : ((Fin r → F2) → B → F2) × (Fin q → Fin r → F2)) (j : Fin (2 ^ r)) : Bool × Record r B :=
  (wanted x.2 j, bin r j, x.1 (bin r j))

/-- A list that keeps the marked segments is as good as the whole. -/
theorem search_of_keepsMarked {J : Type} [Fintype J] {x : ((Fin r → F2) → B → F2) × (Fin q → Fin r → F2)}
    {y : J → Bool × Record r B} (keeps : KeepsMarked (items x) y) (i : Fin q) :
    search (fun j => (y j).2) (x.2 i) = x.1 (x.2 i) := by
  refine search_eq (fun j => ?_) ?_
  · obtain ⟨j', eq⟩ := keeps.genuine j
    rw [eq, items]
  · obtain ⟨j, eq⟩ := keeps.complete ⟨num (x.2 i), num_lt _⟩ (by simp [items, wanted])
    exact ⟨j, by simp [eq, items]⟩

end Segments

open Segments
variable {α : Type} {e : α → Tree} {m q d k r : α → ℕ} {B : α → Type} [∀ a, Fintype (B a)] [∀ a, Coded (B a)]

/-- Searching with Pratt's network, among at most `2 ^ d` records and queries with keys of at most `d` bits. -/
theorem UCircO.search_by_network (hm : PTime e m) (hq : PTime e q) (hd : PTime e d) (hk : PTime e k) (hB : Listed e B)
    (small : PBound e fun a => 2 ^ d a) (fits : ∀ a, m a + q a ≤ 2 ^ d a) (short : ∀ a, k a < d a) :
    UCircO e (fun a (x : (Fin (m a) → Record (k a) (B a)) × (Fin (q a) → Fin (k a) → F2)) i => Record.search x.1 (x.2 i))
      fun a => (m a + q a + 1) * d a ^ 2 * (d a + Fintype.card (B a)) := by
  obtain ⟨sort, sorter, circuits⟩ := exists_uniform_sorter (Y := fun a => (Fin (d a) → F2) × Record (k a) (B a))
    (hm.addNat hq) hd (hd.addNat hk) small (by ptime) fits
  refine (circuits.search sorter (hm.addNat hq) hm hq hd hk hB (fun _ => le_rfl) fits).of_le_mul 5 fun a => ?_
  obtain ⟨j, eq⟩ := Nat.exists_eq_add_of_lt (short a)
  simp only [len_prod, len_fun, len_F2, Fintype.card_fin]
  rw [eq]
  grind

variable (hr : PTime e r) (hq : PTime e q) (hd : PTime e d) (small : PBound e fun a => 2 ^ d a)
  (fits : ∀ a, 2 ^ r a + q a ≤ 2 ^ d a) (short : ∀ a, r a < d a)
include hr hq hd small fits short

/-- Every segment searches for its number among the requests. -/
theorem UCircO.wanted : UCircO e (fun a => wanted (r := r a) (q := q a)) fun a => (q a + 2 ^ r a + 1) * d a ^ 2 * (d a + 1) := by
  have power : PTime e fun a => 2 ^ r a := .powNat (.const 2) hr (small.two_pow_of_le fun a => (short a).le)
  have searches := (UCircO.search_by_network hq power hd hr (.const Unit) small (fun a => (add_comm ..).trans_le (fits a))
    short).inputs (fun a (x : Fin (q a) → Fin (r a) → F2) => (fun i => (x i, fun _ => 1), fun j => bin (r a) j.val)) (by ptime)
  have asMarks : UCircO e (fun a (y : Fin (2 ^ r a) → Unit → F2) j => decide (y j () = 1)) _ :=
    .pi (.fin power) (fun _ => 0) <| (UCircO.fixed fun b : F2 => decide (b = 1)).inputs
      (fun (p : Σ a, Fin (2 ^ r a)) (y : Fin (2 ^ r p.1) → Unit → F2) => y p.2 ()) (by ptime)
  refine ((asMarks.mono fun a => ?_).comp searches).congr fun a x => funext fun j => by simp [Segments.wanted, Record.search]
  obtain ⟨j, eq⟩ := Nat.exists_eq_add_of_lt (short a)
  simp only [eq, Fintype.card_fin, Fintype.card_unit]
  grind

/-- **Fetching `q` of `2 ^ r` segments.** Only the segments that are fetched cost more than `O(1)` gates for each bit. -/
theorem UCircO.fetch_segments (hB : Listed e B) :
    UCircO e (fun a (x : ((Fin (r a) → F2) → B a → F2) × (Fin (q a) → Fin (r a) → F2)) i => x.1 (x.2 i))
      fun a => 2 ^ r a * (d a ^ 3 + Fintype.card (B a)) + (q a + 1) * d a ^ 2 * (d a + Fintype.card (B a)) := by
  obtain ⟨c, compaction⟩ := exists_compaction
  have smaller := small.two_pow_of_le fun a => (short a).le
  obtain ⟨t, ht, t_le, enough, few⟩ : ∃ t : α → ℕ, PTime e t ∧ (∀ a, t a ≤ r a) ∧ (∀ a, t a = r a ∨ c * q a ≤ 2 ^ t a) ∧
      ∀ a, 2 ^ t a ≤ 2 * (c * q a + 1) := by
    refine ⟨fun a => min (r a) (Nat.log 2 (c * q a + 1) + 1), by ptime, fun a => min_le_left .., fun a => ?_, fun a => ?_⟩
    · exact (min_choice ..).imp_right fun h => by
        simpa only [h] using (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self one_lt_two (c * q a + 1)).le
    · refine (Nat.pow_le_pow_right two_pos (min_le_right ..)).trans ?_
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
  obtain ⟨compact, compacting, keeps⟩ := compaction (fun a => Record (r a) (B a)) hr ht smaller (by ptime)
  have marking : UCircO e (fun a => items (r := r a) (q := q a) (B := B a)) _ :=
    ((UCircO.wanted hr hq hd small fits short).inputs _ UProj.id.snd).share
      (g := fun a (z : (((Fin (r a) → F2) → B a → F2) × (Fin (q a) → Fin (r a) → F2)) × (Fin (2 ^ r a) → Bool)) j =>
        (z.2 j, bin (r a) j, z.1.1 (bin (r a) j))) (UProj.bigO (by ptime))
  have reading := (UCircO.search_by_network (.powNat (.const 2) ht (smaller.two_pow_of_le t_le)) hq hd hr hB small
    (fun a => (Nat.add_le_add_right (Nat.pow_le_pow_right two_pos (t_le a)) _).trans (fits a)) short).inputs
    (fun a (z : (((Fin (r a) → F2) → B a → F2) × (Fin (q a) → Fin (r a) → F2)) × (Fin (2 ^ t a) → Bool × Record (r a) (B a))) =>
      (fun j => (z.2 j).2, z.1.2)) (by ptime)
  refine (((compacting.of_le_mul 2 fun a => ?_).comp (marking.of_le_mul 2 fun a => ?_)).share
    (reading.of_le_mul (2 * c + 3) fun a => ?_)).congr fun a x => funext fun i => (search_of_keepsMarked (keeps a _ ?_) i).symm
  · have item : r a + 1 + len (Record (r a) (B a)) ≤ 2 * (d a ^ 3 + Fintype.card (B a)) := by
      have := (short a).trans_le (Nat.le_self_pow three_ne_zero (d a))
      simp only [len_prod, len_fun, len_F2, Fintype.card_fin]
      omega
    exact (Nat.mul_le_mul_left _ item).trans ((mul_left_comm ..).trans_le (Nat.mul_le_mul_left 2 (Nat.le_add_right ..)))
  · obtain ⟨j, eq⟩ := Nat.exists_eq_add_of_lt (Nat.zero_lt_of_lt (short a))
    rw [eq]
    grind
  · have : 2 ^ t a + q a + 1 ≤ (2 * c + 3) * (q a + 1) := by have := few a; grind
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)).trans
      (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))
  · exact (enough a).imp_right fun le => ⟨t_le a, (Nat.mul_le_mul_left c (marks_wanted_le x.2)).trans le⟩

end Complexity
