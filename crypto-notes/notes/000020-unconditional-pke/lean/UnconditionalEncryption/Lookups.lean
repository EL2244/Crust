import UnconditionalEncryption.Statements.Construction
import Shared.Complexity.DataMovement.Multiselection

/-!
# A few look-ups are cheap (Section 13.1)

The circuit of Section 16 is in the shared library, under `Shared/Complexity/DataMovement`. It marks the segments of the
string that contain a wanted bit, moves them into a much shorter list with an expander, and sorts that list together with the
addresses. The sorting network is Pratt's, which has the same size as Batcher's.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity

/-- **Lemma 13.1.** Circuits of `O(2 ^ v)` gates, written in time `2 ^ O(v)`, fetch `q ≤ 2 ^ v / v⁵` bits of a string of `2 ^ v`
bits. -/
theorem fetch_bits :
    UCircO (fun a : {a : ℕ × ℕ // 1 ≤ a.1 ∧ a.2 * a.1 ^ 5 ≤ 2 ^ a.1} => enc (a.1, 2 ^ a.1.1))
      (fun a (x : (Str a.1.1 → F2) × (Fin a.1.2 → Str a.1.1)) i => x.1 (x.2 i)) fun a => 2 ^ a.1.1 :=
  .multiselection PTree.self.fst.fst PTree.self.fst.snd (PTime.pbound PTree.self.snd) (fun a => a.2.1) fun a => a.2.2

/-- **A few look-ups are cheap.** Fetching a fraction `1 / v⁵` of the `2 ^ v` words of a database takes a constant number of gates
for each bit of the database: apply Lemma 13.1 to each of the `w` bit positions. -/
theorem multiselection : ∃ C : ℕ, ∀ (α : Type) (e : α → Tree) (v w : α → ℕ) (Q : α → Type) [∀ a, Fintype (Q a)]
    [∀ a, Coded (Q a)], PTime e v → PTime e w → PBound e (fun a => 2 ^ v a) → Listed e Q →
    (∀ a, 1 ≤ v a ∧ Fintype.card (Q a) * v a ^ 5 ≤ 2 ^ v a) →
    UCirc e (fun a (x : (Str (v a) → Str (w a)) × (Q a → Str (v a))) i => x.1 (x.2 i)) fun a => C * (2 ^ v a * w a) := by
  obtain ⟨C, circuits⟩ := fetch_bits
  refine ⟨2 * C, fun α e v w Q _ _ hv hw small hQ few => ?_⟩
  obtain ⟨number, _, _⟩ := hQ.exists_equivFin
  have bits : UCirc e (fun a (x : (Str (v a) → F2) × (Fin (Fintype.card (Q a)) → Str (v a))) i => x.1 (x.2 i))
      fun a => C * (2 ^ v a + 1) :=
    circuits.pull (fun a => ⟨(v a, Fintype.card (Q a)), few a⟩) ((hv.pair (.fintypeCard hQ)).pair (.powNat (.const 2) hv small))
  have positions := UCirc.pi_const (s := fun a => C * (2 ^ v a + 1))
    (f := fun a (x : (Str (v a) → Str (w a)) × (Q a → Str (v a))) b i => x.1 (x.2 ((number a).symm i)) b) (.fin hw) <|
    (bits.pull _ ptree_ext).comp_proj (f := fun (p : Σ a, Fin (w a)) (x : (Str (v p.1) → Str (w p.1)) × (Q p.1 → Str (v p.1))) =>
      (fun address => x.1 address p.2, fun i => x.2 ((number p.1).symm i))) (by ptime)
  have transpose : UProj e fun a (y : Fin (w a) → Fin (Fintype.card (Q a)) → F2) i b => y b (number a i) := by ptime
  refine ((transpose.comp_circ positions).congr (by simp)).mono fun a => ?_
  calc Fintype.card (Fin (w a)) * (C * (2 ^ v a + 1)) ≤ w a * (C * (2 ^ v a + 2 ^ v a)) := by
        rw [Fintype.card_fin]; gcongr; exact Nat.one_le_two_pow
    _ = 2 * C * (2 ^ v a * w a) := by ring

theorem few_lookups_are_cheap : FewLookupsAreCheap := by
  obtain ⟨C, circuits⟩ := multiselection
  exact ⟨C, fun v w q pos few => (circuits Unit enc (fun _ => v) (fun _ => w) (fun _ => Fin q) (.const _) (.const _)
    (PTime.const _).pbound (.const _) fun _ => ⟨pos, by rwa [Fintype.card_fin]⟩).hasCirc ()⟩

end UnconditionalEncryption
