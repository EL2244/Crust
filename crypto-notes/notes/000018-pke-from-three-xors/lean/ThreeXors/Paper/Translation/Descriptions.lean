import ThreeXors.Paper.StatementsInFull
import ThreeXors.Definitions
import Shared.Complexity.Bits.Projection
import Shared.Complexity.PolyTime.Calculus.Types

/-! # Descriptions as strings

The proof writes the truth tables of a description one after another, as a single string. -/

noncomputable section
namespace ThreeXors.Paper
open Complexity Cryptography
variable {l s m : ℕ}

/-- The place in the string of the entry (v, w) of the table (i, j). -/
def entry (W : ℕ) : Fin W × Fin W × F2 × F2 ≃ Fin (4 * W ^ 2) :=
  (Equiv.prodAssoc ..).symm.trans <| (finProdFinEquiv.prodCongr (finProdFinEquiv (m := 2) (n := 2))).trans <|
    finProdFinEquiv.trans (finCongr (by ring))

theorem val_entry {W : ℕ} (i j : Fin W) (v w : F2) : (entry W (i, j, v, w)).val = 4 * (W * i + j) + 2 * v.val + w.val := by
  change w.val + 2 * v.val + 4 * (j + W * i) = _
  ring

namespace Description

/-- A description as a string. -/
def flatten (c : Description l s m) : Str (4 * (l + s + m) ^ 2) := fun p =>
  let q := (entry _).symm p
  c q.1 q.2.1 q.2.2.1 q.2.2.2

/-- A string as a description. -/
def ofString (y : Str (4 * (l + s + m) ^ 2)) : Description l s m := fun i j v w => y (entry _ (i, j, v, w))

@[simp] theorem flatten_ofString (y : Str (4 * (l + s + m) ^ 2)) : (ofString y).flatten = y :=
  funext fun p => congrArg y ((entry _).apply_symm_apply p)

@[simp] theorem ofString_flatten (c : Description l s m) : ofString c.flatten = c := by
  funext i j v w
  simp only [ofString, flatten, Equiv.symm_apply_apply]

@[fun_prop] theorem isProj_ofString : IsProj (ofString (l := l) (s := s) (m := m)) := fun ⟨i, j, v, w, _⟩ =>
  .inl ⟨⟨entry _ (i, j, v, w), ()⟩, rfl⟩

@[fun_prop] theorem isProj_flatten : IsProj (flatten (l := l) (s := s) (m := m)) := fun ⟨p, _⟩ =>
  let q := (entry _).symm p
  .inl ⟨⟨q.1, q.2.1, q.2.2.1, q.2.2.2, ()⟩, rfl⟩

theorem len_eq : len (Description l s m) = 4 * (l + s + m) ^ 2 := by
  simp only [len_fun, len_F2, Fintype.card_fin, ZMod.card]
  ring

theorem nth_flatten (c : Description l s m) (i j : Fin (l + s + m)) (v w : F2) :
    nth (k := 4 * (l + s + m) ^ 2) c.flatten (4 * ((l + s + m) * i + j) + 2 * v.val + w.val) = c i j v w := by
  rw [← val_entry]
  refine (dite_eq_left (Fin.is_lt _)).trans ?_
  change c.flatten (entry _ (i, j, v, w)) = c i j v w
  simp only [flatten, Equiv.symm_apply_apply]

theorem wire_flatten (c : Description l s m) (x : Str l) (i : Fin (l + s + m)) :
    ThreeXors.wire (n := l) (L := 4 * (l + s + m) ^ 2) (l + s + m) c.flatten x i = c.wire x i := by
  induction i using WellFoundedLT.induction with | ind i earlier => ?_
  refine (ThreeXors.wire.eq_1 ..).trans (Eq.trans (dite_congr rfl (fun _ => rfl) fun _ => ?_) (Description.wire.eq_1 ..).symm)
  refine congrArg (Fin.foldl i · (0 : F2)) (funext₂ fun v j => ?_)
  rw [← earlier (j.castLE i.2.le) j.2]
  exact nth_flatten c i (j.castLE i.2.le) v _

theorem run_flatten {t : ℕ} (c : Description l t t) : CircuitObfuscation.run (l := l) (t := t) c.flatten = c.run :=
  funext₂ fun x o => wire_flatten c x (o.natAdd (l + t))

section PolynomialTime
variable {α : Type} {e : α → Complexity.Tree} {W l s m : α → ℕ}

theorem ptime_entry (hW : PTime e W) : PTime e fun a q => entry (W a) q := by
  have place (W : ℕ) (q : Fin W × Fin W × F2 × F2) : entry W q =
      ⟨4 * (W * q.1.val + q.2.1.val) + 2 * q.2.2.1.val + q.2.2.2.val, (val_entry ..).symm.trans_lt (Fin.is_lt _)⟩ :=
    Fin.ext (val_entry q.1 q.2.1 q.2.2.1 q.2.2.2)
  simp only [place]
  ptime

theorem ptime_flatten {c : ∀ a, Description (l a) (s a) (m a)} (hc : PTime e c) : PTime e fun a => (c a).flatten := by
  have hW := PTime.of_listed_fin hc.listed
  have := PTime.equiv_symm (φ := fun a => entry (l a + s a + m a)) (by ptime) (ptime_entry hW)
  unfold flatten
  ptime

theorem ptime_ofString {y : ∀ a, Str (4 * (l a + s a + m a) ^ 2)} (hW : PTime e fun a => l a + s a + m a) (hy : PTime e y) :
    PTime e fun a => ofString (y a) := by
  have := ptime_entry hW
  unfold ofString
  ptime

end PolynomialTime
end Description
end ThreeXors.Paper
