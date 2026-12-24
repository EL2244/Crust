import Mathlib
import BlockCiphers.ShortWitnesses.Summation.CiphertextsSharesAndSummation

/-! A multilinear extension is evaluated along a walk from a cube point to a grid point c, one coordinate at a time.
If the last nonzero value precedes the end, the next step's line determines c as a root (`owner_eq`). Telescoping
splits a function over the positions wherever the extension vanishes at c (`sum_pos`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm.Cube

variable {ν m n : ℕ} {K : BinField ν}

/-- The value at c of the multilinear extension of z. -/
noncomputable def ev (z : (Fin m → F2) → K) (c : Fin m → K) : K := ∑ Q, (∏ i, (1 + embed K Q i + c i)) * z Q

theorem ev_add (z z' : (Fin m → F2) → K) (c : Fin m → K) : ev (z + z') c = ev z c + ev z' c := by
  simp only [ev, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ev_embed (z : (Fin m → F2) → K) (Q : Fin m → F2) : ev z (embed K Q) = z Q := by
  have factor (Q' : Fin m → F2) (i : Fin m) : 1 + embed K Q' i + embed K Q i = if Q' i = Q i then 1 else 0 := by
    rcases F2.eq_zero_or_one (Q' i) with h' | h' <;> rcases F2.eq_zero_or_one (Q i) with h | h <;>
      simp [embed, h, h', CharTwo.add_self_eq_zero]
  simp [ev, factor, Finset.prod_boole, ← funext_iff]

/-- In every single coordinate the multilinear extension is affine. -/
theorem ev_update (z : (Fin m → F2) → K) (c : Fin m → K) (i : Fin m) (x : K) :
    ev z (Function.update c i x) =
      ev z (Function.update c i 0) + x * (ev z (Function.update c i 0) + ev z (Function.update c i 1)) := by
  have split (y : K) (Q : Fin m → F2) : ∏ j, (1 + embed K Q j + Function.update c i y j) =
      (1 + embed K Q i + y) * ∏ j ∈ Finset.univ.erase i, (1 + embed K Q j + c j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [add_comm _ (ev z (Function.update c i 1)), ← CharTwo.sub_eq_add (ev z (Function.update c i 1))]
  simp only [ev, split, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun Q _ => by ring

/-- The point that agrees with c on the first i coordinates and with Q on the remaining ones. -/
def hyb (Q : Fin m → F2) (c : Fin m → K) (i : ℕ) : Fin m → K := fun j => if j < i then c j else embed K Q j

theorem hyb_zero (Q : Fin m → F2) (c : Fin m → K) : hyb Q c 0 = embed K Q := funext fun _ => by simp [hyb]

theorem hyb_self (Q : Fin m → F2) (c : Fin m → K) : hyb Q c m = c := funext fun _ => by simp [hyb]

/-- The points of the line in direction i that passes through points number i and i + 1 of the walk. -/
theorem hyb_update (Q : Fin m → F2) (c : Fin m → K) (i : Fin m) (x : K) :
    hyb Q (Function.update c i x) (i + 1) = Function.update (hyb Q c i) i x := by
  funext j
  rcases eq_or_ne j i with rfl | ne
  · simp [hyb]
  · have : (j : ℕ) < i + 1 ↔ (j : ℕ) < i := by
      have := Fin.val_ne_of_ne ne
      omega
    simp only [hyb, Function.update_of_ne ne, this]

/-- The extension of z evaluated at the successive points of the walk from Q to c. -/
noncomputable def walk (z : (Fin m → F2) → K) (Q : Fin m → F2) (c : Fin m → K) : Fin (m + 1) → K :=
  fun i => ev z (hyb Q c i)

theorem walk_add (z z' : (Fin m → F2) → K) (Q : Fin m → F2) (c : Fin m → K) :
    walk (z + z') Q c = walk z Q c + walk z' Q c := funext fun _ => ev_add ..

open Classical in
/-- Equals 1 if i is the last index where w is nonzero, and 0 otherwise. -/
noncomputable def last (i : Fin m) (w : Fin (m + 1) → K) : F2 :=
  if w i.castSucc ≠ 0 ∧ ∀ j, i.castSucc < j → w j = 0 then 1 else 0

/-- A telescoping sum over F2. -/
private theorem sum_add_succ (f : ℕ → F2) (k : ℕ) : ∑ i : Fin k, (f i + f (i + 1)) = f 0 + f k := by
  rw [Fin.sum_univ_eq_sum_range fun i => f i + f (i + 1), add_comm]
  simpa only [CharTwo.sub_eq_add, add_comm] using Finset.sum_range_sub f k

open Classical in
/-- If the first entry of a sequence is nonzero, then its final entry is zero if and only if the last nonzero
entry occurs before the end. -/
theorem sum_last {w : Fin (m + 1) → K} (h : w 0 ≠ 0) : ∑ i, last i w = if w (Fin.last m) = 0 then 1 else 0 := by
  let tail (k : ℕ) : Prop := ∀ j : Fin (m + 1), k ≤ j → w j = 0
  have step (i : Fin m) : tail i ↔ w i.castSucc = 0 ∧ tail (i + 1) :=
    ⟨fun all => ⟨all _ le_rfl, fun j hj => all j (Nat.le_of_succ_le hj)⟩, fun ⟨here, later⟩ j hj =>
      hj.eq_or_lt.elim (fun e => (Fin.ext e : i.castSucc = j) ▸ here) (later j)⟩
  have jump (i : Fin m) : last i w = (if tail i then 1 else 0) + if tail (i + 1) then 1 else 0 := by
    change (if w i.castSucc ≠ 0 ∧ tail (i + 1) then 1 else 0) = _
    by_cases here : w i.castSucc = 0 <;> by_cases later : tail (i + 1) <;>
      simp [step, here, later, CharTwo.add_self_eq_zero]
  have start : ¬tail 0 := fun all => h (all 0 le_rfl)
  have stop : tail m ↔ w (Fin.last m) = 0 :=
    ⟨fun all => all _ le_rfl, fun e j hj => (Fin.last_le_iff.1 hj : j = Fin.last m) ▸ e⟩
  simp only [jump, sum_add_succ fun k => if tail k then 1 else 0, start, stop, ite_false, zero_add]

open Classical in
/-- If the first value along a walk is nonzero, then the final value is zero if and only if some step departs
from the last nonzero value. -/
theorem sum_last_walk {z : (Fin m → F2) → K} {Q : Fin m → F2} (h : z Q ≠ 0) (c : Fin m → K) :
    ∑ i, last i (walk z Q c) = if ev z c = 0 then 1 else 0 := by
  rw [sum_last (by simpa [walk, hyb_zero, ev_embed] using h)]
  simp only [walk, Fin.val_last, hyb_self]

/-- A position: a direction, a cube point, and the coordinates of a grid point in the remaining directions. -/
abbrev Pos (K : BinField ν) (n : ℕ) : Type := Fin (n + 1) × (Fin (n + 1) → F2) × (Fin n → K)

/-- The extension of z evaluated at the points 0 and 1 of the line attached to a position. -/
noncomputable def restr (z : (Fin (n + 1) → F2) → K) (θ : Pos K n) : K × K :=
  (ev z (hyb θ.2.1 (θ.1.insertNth 0 θ.2.2) (θ.1 + 1)), ev z (hyb θ.2.1 (θ.1.insertNth 1 θ.2.2) (θ.1 + 1)))

theorem restr_add (z z' : (Fin (n + 1) → F2) → K) : restr (z + z') = restr z + restr z' :=
  funext fun _ => Prod.ext (ev_add ..) (ev_add ..)

/-- The grid point whose coordinate in the direction of θ is the root of the affine function with the two
values f. -/
noncomputable def owner (θ : Pos K n) (f : K × K) : Fin (n + 1) → K := θ.1.insertNth (f.1 / (f.1 + f.2)) θ.2.2

theorem owner_eq {z : (Fin (n + 1) → F2) → K} {Q : Fin (n + 1) → F2} {c : Fin (n + 1) → K} {i : Fin (n + 1)}
    (h : last i (walk z Q c) ≠ 0) : owner (i, Q, i.removeNth c) (restr z (i, Q, i.removeNth c)) = c := by
  obtain ⟨before, later⟩ : walk z Q c i.castSucc ≠ 0 ∧ ∀ j, i.castSucc < j → walk z Q c j = 0 := by
    by_contra none
    exact h (ite_eq_right none)
  let A (x : K) : K := ev z (Function.update (hyb Q c i) i x)
  have affine (x : K) : A x = A 0 + x * (A 0 + A 1) := ev_update z _ i x
  have root : A 0 + c i * (A 0 + A 1) = 0 := by
    rw [← affine, ← later i.succ i.castSucc_lt_succ]
    simp only [A, ← hyb_update, Function.update_eq_self, walk, Fin.val_succ]
  have slope : A 0 + A 1 ≠ 0 := fun flat => before <| by
    have here : walk z Q c i.castSucc = A (hyb Q c i i) := by
      simp only [A, Function.update_eq_self, walk, Fin.val_castSucc]
    rw [flat, mul_zero] at root
    rw [here, affine, flat, mul_zero, root]
  have coord : A 0 / (A 0 + A 1) = c i := by
    rw [div_eq_iff slope]
    exact CharTwo.add_eq_zero.1 root
  simp only [owner, restr, Fin.insertNth_removeNth, hyb_update]
  rw [coord, Function.update_eq_self]

/-- The index of a cube point in a fixed enumeration of the cube. -/
noncomputable def rank (Q : Fin m → F2) : ℕ := Fintype.equivFin _ Q

/-- The table that equals z at points of rank at least t and vanishes at the others. -/
noncomputable def cut (t : ℕ) (z : (Fin m → F2) → K) : (Fin m → F2) → K := fun Q => if t ≤ rank Q then z Q else 0

theorem cut_add (t : ℕ) (z z' : (Fin m → F2) → K) : cut t (z + z') = cut t z + cut t z' := by
  funext Q
  by_cases h : t ≤ rank Q <;> simp [cut, h]

theorem cut_zero (z : (Fin m → F2) → K) : cut 0 z = z := by
  funext Q
  simp [cut]

theorem rank_lt (Q : Fin m → F2) : rank Q < 2 ^ m := by
  simpa [rank] using (Fintype.equivFin _ Q).isLt

theorem cut_succ {z : (Fin m → F2) → K} {Q : Fin m → F2} (h : z Q = 0) : cut (rank Q + 1) z = cut (rank Q) z := by
  funext Q'
  rcases eq_or_ne Q' Q with rfl | ne
  · simp [cut, h]
  · have : rank Q' ≠ rank Q := fun e => ne ((Fintype.equivFin _).injective (Fin.ext e))
    have : rank Q + 1 ≤ rank Q' ↔ rank Q ≤ rank Q' := by omega
    simp only [cut, this]

/-- A telescoping sum along the enumeration of the cube. -/
theorem sum_cut (Ξ : ((Fin m → F2) → K) → F2) (z : (Fin m → F2) → K) :
    ∑ Q : Fin m → F2, (Ξ (cut (rank Q) z) + Ξ (cut (rank Q + 1) z)) = Ξ z + Ξ 0 := by
  have all : cut (Fintype.card (Fin m → F2)) z = 0 :=
    funext fun Q => ite_eq_right (not_le.2 (Fintype.equivFin _ Q).isLt)
  refine ((Fintype.equivFin _).sum_comp fun i : Fin _ => Ξ (cut i z) + Ξ (cut (i + 1) z)).trans ?_
  rw [sum_add_succ fun t => Ξ (cut t z), cut_zero, all]

open Classical in
/-- The splitting over the positions, evaluated at z, the difference between a word and the special word. -/
theorem sum_pos {Ξ : ((Fin (n + 1) → F2) → K) → F2} (h : Ξ 0 = 0) (c : Fin (n + 1) → K)
    (z : (Fin (n + 1) → F2) → K) :
    (∑ θ : Pos K n, if θ.2.2 = θ.1.removeNth c then
        last θ.1 (walk z θ.2.1 c) * (Ξ (cut (rank θ.2.1) z) + Ξ (cut (rank θ.2.1 + 1) z)) else 0) =
      (if ev z c = 0 then 1 else 0) * Ξ z := by
  simp only [Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have total := sum_cut Ξ z
  rw [h, add_zero] at total
  rw [Finset.sum_comm, ← total, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [← Finset.sum_mul]
  by_cases zero : z Q = 0
  · rw [cut_succ zero, CharTwo.add_self_eq_zero, mul_zero, mul_zero]
  · rw [sum_last_walk zero]

end Pke.Kdm.Cube
