import Acceptance.AcceptanceProofs.Solve
/-! Rows of calls, boxes, wide calls, muxes and and-rows meet their local facts. -/
open Finset
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1100
namespace ByteValidator
noncomputable def outOf (y : ℕ → F2) (m n : ℕ) : F2 := bits (perm (stOf y m)) (nIx n)
theorem outOf_congr {y y' m} (h : ∀ n < m, y n = y' n) : outOf y m = outOf y' m := by
  unfold outOf stOf; rw [funext fun i => ite_congr rfl (h (ixN i)) fun _ => rfl]
theorem sponge_out {y m t i} {d : Str} (hm : 1088 ≤ m ∧ m ≤ 1600) (c : ∀ n, 1088 ≤ n → n < m → y n = 0) (l : d.length ≤ 128) (e : val d = fld y 0 1024)
    (e' : fld y 1024 64 = padw t i) (g : i + 2 ^ 51 * t < 2 ^ 56) : (sponge (frame t i d)).2 = perm (stOf y m) := by
  have a : ∀ s n, s + n ≤ 1088 → fld (fun n => bits (stOf y m) (nIx n)) s n = fld y s n := fun s n h => fld_ext fun j l => by
    rw [bits_stOf _ _ (by omega), if_pos (by omega)]
  rw [one_call (I := fun n => bits (stOf y m) (nIx n)) (fun _ => rfl) (fun n p q => by rw [bits_stOf _ _ q]; split; exacts [c n p ‹_›, rfl]) l
    (e.trans (a _ _ (by omega)).symm) ((a _ _ (by omega)).trans e') g]
theorem call_out (y) : Call (fun _ => True) y (outOf y 1088) 0 := fun _ _ _ l e e' g =>
  ⟨trivial, out_eq (sponge_out (by omega) (fun _ _ _ => by omega) l e e' g) fun _ => rfl⟩
theorem call_back {R : ℕ → ℕ → F2} {A : St} (r : ∀ s < 4, (fun n => R s (ixN n)) = bits (mid A (3 * s))) :
    (∀ s < 3, ∀ n, view kp (R s) (rcw s) n 1 = view kp (R (s + 1)) (rcw (s + 1)) n 2) ∧ (∀ n, bwd kp (R 0) n = bits A (nIx n)) ∧
    ∀ n, fwd kp (R 3) (rcw 3) (nIx n) = bits (perm A) (nIx n) := by
  simp only [bits_mid] at r
  refine ⟨fun s l n => ?_, fun n => by rw [bwd, r 0 (by omega), Seal.Kp.Bk_chi]; rfl, fun n => by rw [fwd_eq (by omega) (r 3 (by omega)), bits_perm, Seal.Kp.perm]⟩
  simp only [view, Seal.lin_F2, fwd_eq (by omega : s < 4) (r s (by omega)), r (s + 1) (by omega), Seal.chiInv_chi, LinearEquiv.coe_coe]
variable {ν : Row → ℕ → F2}
/-- The rows at place i are the call on the first m bits of y. -/
structure CallAt (ν : Row → ℕ → F2) (i : ℕ) (y : ℕ → F2) (m : ℕ) : Prop where
  j : ∀ s < 3, ∀ n, ν (.loc i s 1) n = ν (.loc i (s + 1) 2) n
  I : ∀ n < 1600, ν (.loc i 0 3) n = if n < m then y n else 0
  O : ∀ n, ν (.loc i 3 4) n = outOf y m n
theorem hold {n r s l} (h : ∀ j < n, ν r (s + j) = (l.map (·.ev ν j)).sum) : Holds ν (n, .cp r s :: l) := fun j m => CharTwo.add_eq_zero.mpr (h j m)
theorem hcp {n r s r' t} (h : ∀ j < n, ν r (s + j) = ν r' (t + j)) : Holds ν (cpy n r s r' t) := hold fun j m => (h j m).trans (add_zero _).symm
theorem hfl {n r s r' t} (h : fld (ν r) s n = fld (ν r') t n) : Holds ν (cpy n r s r' t) := hcp fun _ => fld_bit h
theorem hz {n r s} (h : fld (ν r) s n = 0) : Holds ν (n, [.cp r s]) := hold fun j m => by rw [← tb_fld (y := ν r) m, h]; simp [tb, b2]
theorem CallAt.jn {i y m s} (c : CallAt ν i y m) (l : s < 3) : ∀ f ∈ jn i s, Holds ν f.2 := by
  simp only [ByteValidator.jn, List.forall_mem_cons]
  exact ⟨hcp fun _ _ => c.j s l _, hcp fun _ _ => c.j s l _, hcp fun _ _ => c.j s l _, hcp fun _ _ => c.j s l _, nofun⟩
theorem CallAt.lo {i y m n} (c : CallAt ν i y m) (l : n < m ∧ m ≤ 1600) : ν (.loc i 0 3) n = y n := (c.I n (by omega)).trans (if_pos l.1)
theorem CallAt.call {i y} (c : CallAt ν i y 1088) : ∀ f ∈ callL i, Holds ν f.2 := by
  simp only [callL, List.forall_mem_append, List.forall_mem_cons]
  exact ⟨c.jn (by omega), c.jn (by omega), c.jn (by omega), hold fun j l => (c.I _ (by omega)).trans (if_neg (by omega)),
    hold fun j l => (c.I _ (by omega)).trans (if_neg (by omega)), nofun⟩
theorem wide_back {i y} {D : ℕ → F2} (c : CallAt ν (i + 1) y 1600) (a : ∀ n < 1600, ν (.loc i 0 0) n = y n) (b : ∀ n < 1600, ν (.loc i 3 0) n = D n)
    (o : ∀ j < 1600, D j = outOf y 1600 j) : ∀ f ∈ wideL i, Holds ν f.2 := by
  have p : ∀ n < 1600, ν (.loc (i + 1) 0 3) n = ν (.loc i 0 0) n := fun n l => (c.lo (by omega)).trans (a n l).symm
  have q : ∀ n < 1600, ν (.loc (i + 1) 3 4) n = ν (.loc i 3 0) n := fun n l => (c.O n).trans ((b n l).trans (o n l)).symm
  simp only [wideL, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_range]
  exact ⟨c.jn (by omega), c.jn (by omega), c.jn (by omega), hcp fun j l => p _ (by omega), hcp fun j l => q _ (by omega),
    fun g l => ⟨hcp fun j l => p _ (by omega), hcp fun j l => q _ (by omega), nofun⟩⟩
theorem half {D y : ℕ → F2} {d} {s : Bool} (h : fld D d 512 = if s then fld y 512 512 else fld y 0 512) (j) (l : j < 512) :
    y j = b2 s * (y j + y (512 + j)) + D (d + j) := by
  cases s
  · simp [fld_bit h l, b2]
  · rw [fld_bit h l]; exact (by decide : ∀ a b : F2, a = 1 * (a + b) + b) _ _
theorem pair_len {p : Bool × Str} {u : Str} (a : p.2.length = 64) (b : u.length = 64) : (pairOf p u).1.length = 64 ∧ (pairOf p u).2.length = 64 ∧
    u = if p.1 then (pairOf p u).2 else (pairOf p u).1 := by unfold pairOf; split <;> simp [*]
theorem climb_len {t p y} (h : y.length = 64) : ∀ n, (climb t p y n).length = 64
  | 0 => h
  | _ + 1 => by rw [climb]; exact H_len _
def cyF (x y : ℕ → F2) : ℕ → F2 := cy x y
theorem cy_succ (x y j) : cyF x y (j + 1) = cyF x y j + (x j + cyF x y j) * (y j + cyF x y j) := rfl
theorem preB_eq (e : ℕ → F2) : ∀ j, @Eq F2 (preB e j) (∑ i ∈ range j, e i)
  | 0 => rfl
  | j + 1 => by rw [sum_range_succ, ← preB_eq e j]; rfl
theorem cy_sum (x y) : ∀ j, ∑ i ∈ range j, (x i + cyF x y i) * (y i + cyF x y i) = cyF x y j
  | 0 => rfl
  | j + 1 => by rw [sum_range_succ, cy_sum x y j, cy_succ]
theorem cy_lt (x y : ℕ → F2) (n) : cyF (x · + 1) y n = 1 ↔ fld x 0 n < fld y 0 n := by
  rw [← cy_sum]
  exact less (P := fun j => x j + 1 + cyF (x · + 1) y j) (Q := fun j => y j + cyF (x · + 1) y j) fun j _ =>
    ⟨rfl, by rw [cy_sum, add_assoc, CharTwo.add_self_eq_zero, add_zero], by rw [cy_sum, add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
theorem and_row (m) (p q p' q' : ℕ → F2) {G : ℕ → F2} (e : G = andRow m p q p' q') : And8 G ∧ (∀ j < m, j < 512 → G j = p j ∧ G (512 + j) = q j ∧ G (1024 + j) = p j * q j) ∧
    ∀ j, m + j < 512 → G (m + j) = p' j ∧ G (512 + m + j) = q' j ∧ G (1024 + m + j) = p' j * q' j := by
  have e : ∀ n, G n = if n < 512 then (if n < m then p n else p' (n - m)) else if n < 1024 then (if n - 512 < m then q (n - 512) else q' (n - 512 - m)) else
    (if n - 1024 < m then p (n - 1024) else p' (n - 1024 - m)) * if n - 1024 < m then q (n - 1024) else q' (n - 1024 - m) := fun n => congrFun e n
  refine ⟨fun n l => ?_, fun j a b => ?_, fun j a => ?_⟩ <;> simp (disch := omega) only [e, if_pos, if_neg, add_assoc, Nat.add_sub_cancel_left, and_self]
theorem pad_row {d : Str} (t i) (l : d.length = 128) (g : i + 2 ^ 51 * t < 2 ^ 56) :
    fld (tb (padRow d t i)) 0 1024 = val d ∧ fld (tb (padRow d t i)) 1024 64 = padw t i := by
  have := val_lt d
  rw [l] at this
  exact ⟨by rw [fld_tb, padRow]; omega, by rw [fld_tb, padRow, padw]; omega⟩
theorem halves {y} {a b : Str} {s m n} (la : 8 * a.length = m) (e : fld y s (m + n) = val (a ++ b)) : val a = fld y s m ∧ val b = fld y (s + m) n := by
  have x := val_lt a
  rw [val_append, fld_add, p256, la] at e
  rw [p256, la] at x
  have := congrArg (· % 2 ^ m) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x, Nat.mod_eq_of_lt (fld_lt ..)] at this
  exact ⟨this.symm, (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos m) (by omega)).symm⟩
def Vw (ν : Row → ℕ → F2) : Prop := ∀ i s n, ν (.loc i s 5) n = ν (.loc i s 0) 1663 * (ν (.loc i s 3) n + ν (.loc i s 3) (512 + n)) ∧
  ν (.loc i s 6) n = ν (.loc i s 0) 1662 * (ν (.loc i s 3) n + ν (.loc i s 3) (256 + n)) ∧ ν (.loc i s 7) n = ν (.loc i s 0) 1663 * ν (.loc i s 0) 1662 ∧
  ν (.loc i s 8) n = ν (.loc i s 0) n * ν (.loc i s 0) (512 + n)
variable (vw : Vw ν)
include vw
theorem mux_back {i y r} (c : CallAt ν i y 1088) (h : ∀ j < 512, y j = ν (.loc i 0 0) 1663 * (y j + y (512 + j)) + ν r j) :
    Holds ν (512, [.cp (.loc i 0 3) 0, .cp (.loc i 0 5) 0, .cp r 0]) := hold fun j l => by
  simpa only [Src.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, (vw ..).1, c.lo (n := j) (by omega),
    c.lo (n := 512 + j) (by omega)] using h j l
theorem box_back {i y} {D : ℕ → F2} (c : CallAt ν (i + 1) y 1088) (a : ∀ n < 1600, ν (.loc i 0 0) n = y n) (b : ∀ n < 1600, ν (.loc i 3 0) n = D n)
    (o : ∀ j < 512, y (1088 + j) = outOf y 1088 j) (m : ∀ j < 512, y j = ν (.loc (i + 1) 0 0) 1663 * (y j + y (512 + j)) + D (0 + j)) : ∀ f ∈ boxL i, Holds ν f.2 := by
  have p : ∀ n < 1088, ν (.loc (i + 1) 0 3) n = ν (.loc i 0 0) n := fun n l => (c.lo (by omega)).trans (a n (by omega)).symm
  simp only [boxL, List.forall_mem_append, List.forall_mem_cons]
  exact ⟨c.call, hcp fun j l => p _ (by omega), hcp fun j l => p _ (by omega), hcp fun j l => p _ (by omega),
    hcp fun j l => by rw [c.O, a _ (by omega), o j l, zero_add], mux_back vw c fun j l => by rw [b j (by omega)]; simpa using m j l, nofun⟩
theorem and_back {i s} {G : ℕ → F2} (a : ∀ n < 1600, ν (.loc i s 0) n = G n) (g : And8 G) : Holds ν (andL i s).2 :=
  hcp fun j l => by rw [zero_add, (vw ..).2.2.2, a _ (by omega), a _ (by omega), a _ (by omega), g j l]
end ByteValidator
