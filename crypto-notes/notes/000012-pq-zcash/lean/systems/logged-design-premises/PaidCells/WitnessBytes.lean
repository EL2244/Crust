import Checks.ReadBounds
import PayingToy.ChainLedgerSide
/-! The toy payment's witness is spelled by bytes at the addresses of witAt. -/
namespace PaidCells
open WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame TapeTheorems PayingToy
def flag (b : Bool) : Byte := bif b then 1 else 0
def pathB (l : List (Bool × Wd 64)) : List ℕ → Byte
  | [0, i] => (le 1 l.length).getD i 0
  | [1, i] => flag (l.getD i (false, z64)).1
  | [2, i, j] => (l.getD i (false, z64)).2.1.getD j 0
  | _ => 0
variable {L : Type} [Field L] {V : Side L}
/-- The bytes of a witness whose readings of earlier eras are blank; addresses are reversed. -/
def witB (w : V.par.Wit) : List ℕ → Byte
  | [0, i] => w.kd.1.getD i 0
  | [1, i] => w.θ.1.getD i 0
  | [2, i] => w.θ'.1.getD i 0
  | [3, i] => (le 8 w.sm).getD i 0
  | [4, i] => (le 2 w.acc).getD i 0
  | [5, i] => (le 2 w.rem).getD i 0
  | [6, i] => (le 8 w.sm').getD i 0
  | [7, i] => (le 2 w.acc').getD i 0
  | [8, i] => (le 2 w.rem').getD i 0
  | [9, i] => w.Ds.1.getD i 0
  | [10, i] => (le 8 w.w).getD i 0
  | [11, i] => (le 8 w.cap).getD i 0
  | [12, i] => (le 8 w.lmax).getD i 0
  | [13, j, i] => (w.ow j).1.getD i 0
  | [14, j, i] => (le 8 (w.v' j)).getD i 0
  | [15, j, 0] => flag (w.ins j).1
  | [15, j, 1, i] => (w.ins j).2.1.getD i 0
  | [15, j, 2, i] => (w.ins j).3.1.getD i 0
  | [15, j, 3, i] => (w.ins j).4.1.getD i 0
  | [15, j, 4, i] => (w.ins j).5.1.getD i 0
  | [15, j, 5, i] => (le 8 (w.ins j).6).getD i 0
  | [15, j, 6, i] => (le 1 (w.ins j).7).getD i 0
  | [15, j, 7, i] => (le 8 (w.ins j).8).getD i 0
  | [15, j, 8, i] => (w.ins j).9.1.getD i 0
  | 15 :: j :: 9 :: p => pathB (w.ins j).10 p
  | [16, 0, i] => w.seat.rt.1.getD i 0
  | [16, 1, i] => w.seat.hv.1.getD i 0
  | [16, 2, i] => (le 2 w.seat.tm).getD i 0
  | [16, 3] => flag w.seat.on
  | [16, 4, i] => w.seat.Y.1.getD i 0
  | [16, 5, i] => w.seat.uw.1.getD i 0
  | 16 :: 6 :: p => pathB w.seat.path p
  | [16, 7, i] => w.seat.k.1.getD i 0
  | _ => 0
variable {s : List ℕ → Byte} {a : List ℕ}
theorem wd_at {n} {w : Wd n} (h : ∀ i, s (i :: a) = w.1.getD i 0) : wdAt s n a = w :=
  Subtype.ext (List.ext_getElem (List.length_ofFn.trans w.2.symm) fun i _ l => (List.getElem_ofFn ..).trans ((h i).trans (List.getD_eq_getElem _ _ l)))
theorem num_at {n k} (l : k < 256 ^ n) (h : ∀ i, s (i :: a) = (le n k).getD i 0) : numAt s n a = k :=
  (congrArg (fun w : Wd n => val w.1) (wd_at (w := num n k) h)).trans ((val_le _ _).trans (Nat.mod_eq_of_lt l))
theorem flag_at {b} (h : s a = flag b) : flagAt s a = b := by rw [flagAt, h]; cases b <;> rfl
theorem path_at {l : List (Bool × Wd 64)} (n : l.length < 256) (h0 : ∀ i, s (i :: 0 :: a) = pathB l [0, i]) (h1 : ∀ i, s (i :: 1 :: a) = pathB l [1, i])
    (h2 : ∀ i j, s (j :: i :: 2 :: a) = pathB l [2, i, j]) : pathAt s a = l := by
  rw [pathAt, num_at (n := 1) (by simpa using n) h0]
  refine List.ext_getElem (by simp) fun i _ c => ?_
  rw [List.getElem_map, List.getElem_range, flag_at (h1 i), wd_at (h2 i), List.getD_eq_getElem _ _ c]
theorem wit_at (w : V.par.Wit) (n : (w.sm < 256 ^ 8 ∧ w.acc < 256 ^ 2 ∧ w.rem < 256 ^ 2 ∧ w.sm' < 256 ^ 8 ∧ w.acc' < 256 ^ 2 ∧ w.rem' < 256 ^ 2) ∧
      (w.w < 256 ^ 8 ∧ w.cap < 256 ^ 8 ∧ w.lmax < 256 ^ 8) ∧ w.seat.tm < 256 ^ 2 ∧ w.seat.path.length < 256)
    (i : ∀ j, ((w.ins j).v < 256 ^ 8 ∧ (w.ins j).j < 256 ^ 1 ∧ (w.ins j).β < 256 ^ 8) ∧ (w.ins j).path.length < 256 ∧
      (w.ins j).read = (fun _ => ⟨0, 0, 0, 0, []⟩) ∧ w.v' j < 256 ^ 8) : witAt (fun x => witB w x.reverse) V = w := by
  generalize hs : (fun x : List ℕ => witB w x.reverse) = s
  have W : ∀ {n} (a) (x : Wd n), (∀ i, witB w (i :: a).reverse = x.1.getD i 0) → wdAt s n a = x := fun _ _ h => hs ▸ wd_at h
  have N : ∀ {n} (a) {k}, k < 256 ^ n → (∀ i, witB w (i :: a).reverse = (le n k).getD i 0) → numAt s n a = k := fun _ _ l h => hs ▸ num_at l h
  have G : ∀ (a) (b), witB w a.reverse = flag b → flagAt s a = b := fun _ _ h => hs ▸ flag_at h
  have z : ∀ k g j, numAt s 32 [k, g, 10, j, 15] = 0 := fun k g j => N _ (by positivity) fun i => by
    rw [le_zero, LoggedLedger.Frame.zero, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  have y : ∀ g j, pathAt s [4, g, 10, j, 15] = [] := fun g j => by
    rw [pathAt, N (n := 1) (k := 0) _ (by decide) fun i => by rcases i with _ | _ <;> rfl]; rfl
  have p1 : ∀ j, pathAt s [9, j, 15] = (w.ins j).path := fun j => hs ▸ path_at (i j).2.1 (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  have p2 : pathAt s [6, 16] = w.seat.path := hs ▸ path_at n.2.2.2 (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, ⟨n7, n8, n9⟩, n10, -⟩ := n
  simp only [witAt, z, y, p1, p2, W [0] w.kd fun _ => rfl, W [1] w.θ fun _ => rfl, W [2] w.θ' fun _ => rfl, N [3] n1 fun _ => rfl, N [4] n2 fun _ => rfl,
    N [5] n3 fun _ => rfl, N [6] n4 fun _ => rfl, N [7] n5 fun _ => rfl, N [8] n6 fun _ => rfl, W [9] w.Ds fun _ => rfl, N [10] n7 fun _ => rfl,
    N [11] n8 fun _ => rfl, N [12] n9 fun _ => rfl, fun j => W [j, 13] (w.ow j) fun _ => rfl, fun j => N [j, 14] (i j).2.2.2 fun _ => rfl,
    fun j => G [0, j, 15] (w.ins j).real rfl, fun j => W [1, j, 15] (w.ins j).bl fun _ => rfl, fun j => W [2, j, 15] (w.ins j).nk fun _ => rfl,
    fun j => W [3, j, 15] (w.ins j).rcm fun _ => rfl, fun j => W [4, j, 15] (w.ins j).a fun _ => rfl, fun j => N [5, j, 15] (i j).1.1 fun _ => rfl,
    fun j => N [6, j, 15] (i j).1.2.1 fun _ => rfl, fun j => N [7, j, 15] (i j).1.2.2 fun _ => rfl, fun j => W [8, j, 15] (w.ins j).s fun _ => rfl,
    W [0, 16] w.seat.rt fun _ => rfl, W [1, 16] w.seat.hv fun _ => rfl, N [2, 16] n10 fun _ => rfl, G [3, 16] w.seat.on rfl,
    W [4, 16] w.seat.Y fun _ => rfl, W [5, 16] w.seat.uw fun _ => rfl, W [7, 16] w.seat.k fun _ => rfl]
  congr 1
  exact funext fun j => by rw [← (i j).2.2.1]
theorem wit_bytes (H) (a : Lnk L) : ∃ s, witAt s (side H a) = w H a := by
  refine ⟨_, wit_at _ ?_ fun j => ?_⟩
  · simp [w, ww, sp]
  · simp only [w, ww]
    split_ifs
    · exact ⟨by norm_num, (way_ok (a := a) (x := z64) 40 0).1.trans_lt (by decide), rfl, by norm_num⟩
    · exact ⟨by norm_num, by simp, rfl, by norm_num⟩
end PaidCells
