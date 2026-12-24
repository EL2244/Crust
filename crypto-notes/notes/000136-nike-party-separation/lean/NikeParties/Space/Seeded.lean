import NikeParties.Oracle.World
import Shared.Cryptography.EfficientIndependence

/-!
# A random table from a short seed

A table is too large to be held in polynomial space. But an experiment that reads `K` of its values runs exactly the
same if the values are only `K`-wise independent, and such values are computed from a seed of polynomial length.
-/

noncomputable section

namespace NikeParties.Space

open Complexity
open Cryptography (HasQueries Str)

variable {k L : ℕ}

/-- The table whose values are cut from strings of the greatest width. -/
def cutTable (value : points k L → Str (3 * L)) : Table := ofValues fun p => (toWord (value p)).take (p.val.width k)

theorem law_cutTable (k L : ℕ) : law (cutTable (k := k) (L := L)) = randomTable k L := by
  have one (p : points k L) :
      randomWord (p.val.width k) = law fun x : Str (3 * L) => (toWord x).take (p.val.width k) := by
    rw [← randomWord_map_take (width_le p.2), randomWord_eq_law, law_map]
  simp only [randomTable, one, ← law_pi_eq_pi]
  rfl

theorem hasQueries_cutTable (p : Point) : HasQueries (fun value : points k L → Str (3 * L) => cutTable value p) 1 := by
  by_cases h : p ∈ points k L <;> simp only [cutTable, ofValues, h, dite_true, dite_false]
  exacts [(HasQueries.query (⟨p, h⟩ : points k L)).map fun x => (toWord x).take (p.width k), .const _]

section
variable {α : Type} {e : α → Complexity.Tree} {p : α → Point}

@[ptime] theorem ptime_width (hp : PTime e p) : PTime e fun a => (p a).width k :=
  PTime.congr (f := fun a => (p a).fields.elim (fun x => 3 * x.length) fun Y =>
      if Y.card ≤ k ∧ ∀ y ∈ Y, y.length = 3 * (Y.sup (·.length) / 3) then Y.sup (·.length) / 3 else 0)
    (by polytime) fun a => by cases p a <;> rfl

theorem pdec_mem_points {L : α → ℕ} (hL : PTime e L) (hp : PTime e p) : PDec e fun a => p a ∈ points k (L a) :=
  PDec.congr (p := fun a => (p a).fields.elim (fun x => x.length ≤ L a) fun Y =>
      ∃ n < L a + 1, (∀ y ∈ Y, y.length = 3 * n) ∧ Y.card ≤ k)
    (by polytime) fun a => by cases p a <;> simp [Point.fields]

end

/-- A way to compute tables from seeds. `L` limits the private keys, and `K` the number of values that are read. -/
structure Seeded (k : ℕ) where
  /-- The length of the seed, given `L` and `K`. -/
  length : ℕ × ℕ → ℕ
  table : (ℕ × ℕ) × Word → Table
  polyTime_length : PolyTime length
  polyTime_table : PolyTime fun p : ((ℕ × ℕ) × Word) × Point => table p.1 p.2
  mem_support : ∀ L K seed, table ((L, K), seed) ∈ (randomTable k L).support
  pr_eq : ∀ L K (E : Table → Prop), HasQueries E K →
    ((randomWord (length (L, K))).pr fun seed => E (table ((L, K), seed))) = (randomTable k L).pr E

theorem Seeded.nonempty (k : ℕ) : Nonempty (Seeded k) := by
  have short : Bounded enc fun s : ℕ × ℕ => points k s.1 :=
    ⟨fun s => lengthLimit k s.1, PTime.pbound (by polytime), fun _ p => size_le_lengthLimit p.2⟩
  obtain ⟨length, value, hlength, hvalue, uniform⟩ :=
    Cryptography.exists_ptime_kWiseUniform (n := fun s => 3 * s.1) short PTime.self.snd (by polytime)
  refine ⟨length, fun s => cutTable (value s.1 (truncate _ s.2)), hlength.polyTime, PTime.polyTime ?_,
    fun L K seed => law_cutTable k L ▸ mem_support_law.2 ⟨_, rfl⟩, fun L K E few => ?_⟩
  · have call := hlength.polyTime
    refine .dite (pdec_mem_points (by polytime) (by polytime)) (.take (by polytime) (ptime_toWord ?_)) (.const _)
    exact hvalue.substAlong (f := fun s (x : Str (length s) × points k s.1) => value s x.1 x.2)
      (fun p : {p : ((ℕ × ℕ) × Word) × Point // p.2 ∈ points k p.1.1.1} => p.1.1.1) PTree.self.fst.fst
      (i := fun p => (truncate _ p.1.1.2, ⟨p.1.2, p.2⟩)) (by polytime)
  · classical
    obtain ⟨A, few, run⟩ :=
      ((few.map fun e => decide e).comp (hasQueries_cutTable (k := k) (L := L))).mono (mul_one K).le
    have same := sub_eq_zero.1 (abs_nonpos_iff.1 (Cryptography.queryIndist_of_kWiseUniform (uniform (L, K)) A few))
    simp only [run, decide_eq_true_eq] at same
    rw [law, ← randomWord_map_truncate le_rfl] at same
    rw [← law_cutTable]
    exact same

end NikeParties.Space
