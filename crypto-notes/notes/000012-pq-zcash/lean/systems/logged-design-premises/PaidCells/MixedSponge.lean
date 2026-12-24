import MergedToy.MarkedSponge
import PayingToy.ToyFunctionGood
/-! A toy permutation of twelve chi rounds that is linear: a move of the rows between shifts that spare the rows of Marked.
Its sponge copies the marked bits and is computed on numbers. It has no security. -/
open Module
set_option exponentiation.threshold 2000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
namespace LoggedLedger.NarrowNodeRig
open TapeTheorems TapeTheorems.NodeRounds LoggedLedger.Frame ApprovalProof ApprovalProof.Plan
namespace Mixed
open Marked
abbrev V := FlatLedger.Gate.St (Fin 320) F2
def bitv (s : V) (n : ℕ) : F2 := if h : n < 1600 then s ⟨n / 5, by omega⟩ (⟨n % 5, by omega⟩ : Fin 5) else 0
theorem bitv_add (s t : V) (n) : bitv (s + t) n = bitv s n + bitv t n := by unfold bitv; split_ifs; exacts [rfl, (add_zero _).symm]
theorem bitv_ext {s t : V} (h : ∀ n < 1600, bitv s n = bitv t n) : s = t := funext fun r => funext fun (c : Fin 5) => by
  have := h (5 * r + c) (by omega)
  rw [bitv, bitv, dif_pos (by omega), dif_pos (by omega)] at this
  have a : (⟨(5 * r + c : ℕ) / 5, by omega⟩ : Fin 320) = r := Fin.ext (by dsimp only; omega)
  have b : (⟨(5 * r + c : ℕ) % 5, by omega⟩ : Fin 5) = c := Fin.ext (by dsimp only; omega)
  rwa [a, b] at this
/-- Down by b places, then up by a. -/
def sh (a b : ℕ) (s : V) : V := fun r (c : Fin 5) => if a ≤ 5 * r + c then bitv s (5 * r + c - a + b) else 0
theorem bitv_sh (a b s n) : bitv (sh a b s) n = if n < 1600 ∧ a ≤ n then bitv s (n - a + b) else 0 := by
  rw [bitv]
  by_cases h : n < 1600
  · rw [dif_pos h, sh]; simp only [Nat.div_add_mod, h, true_and]
  · rw [dif_neg h, if_neg fun x => h x.1]
theorem bitv_big (s) {n} (h : 1600 ≤ n) : bitv s n = 0 := dif_neg (by omega)
def Ok (z : ℕ × ℕ) : Prop := z.1 = 0 ∧ 800 ≤ z.2 ∨ z.2 = 0 ∧ 800 ≤ z.1
/-- The rows that Marked moves. -/
def mk (r : ℕ) : Prop := r ≤ 3 ∨ r = 10 ∨ r = 103 ∨ r = 211 ∨ r = 215 ∨ 218 ≤ r ∧ r ≤ 259
instance : DecidablePred mk := fun _ => by unfold mk; infer_instance
def msk (s : V) : V := fun r c => if mk r then 0 else s r c
theorem bitv_msk (s n) : bitv (msk s) n = if mk (n / 5) then 0 else bitv s n := by
  unfold bitv msk; split_ifs <;> rfl
def fz (s : V) (z : ℕ × ℕ) : V := s + msk (sh z.1 z.2 s)
theorem fz_add (s t z) : fz (s + t) z = fz s z + fz t z := bitv_ext fun n _ => by
  simp only [fz, bitv_add, bitv_sh, bitv_msk]; split_ifs <;> ring
theorem fz_fz {z} (h : Ok z) (s) : fz (fz s z) z = s := bitv_ext fun n l => by
  have two : ∀ x y : F2, x + y + (y + 0) = x := by decide
  simp only [fz, bitv_add, bitv_sh, bitv_msk]
  split_ifs with m a b c
  · simp
  · exact two _ _
  · rw [bitv_big s (n := n - z.1 + z.2 - z.1 + z.2) (by unfold Ok at h; omega)]; exact two _ _
  · exact two _ _
  · simp
theorem fold_mk (l : List (ℕ × ℕ)) {n} (m : mk (n / 5)) : ∀ s, bitv (l.foldl fz s) n = bitv s n := by
  induction l with
  | nil => exact fun _ => rfl
  | cons z l ih => exact fun s => by rw [List.foldl_cons, ih, fz, bitv_add, bitv_msk, if_pos m, add_zero]
theorem fold_add (l : List (ℕ × ℕ)) : ∀ s t, l.foldl fz (s + t) = l.foldl fz s + l.foldl fz t := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons z l ih => exact fun s t => by simp only [List.foldl_cons, fz_add, ih]
theorem fold_rev (l : List (ℕ × ℕ)) (h : ∀ z ∈ l, Ok z) : ∀ s, l.reverse.foldl fz (l.foldl fz s) = s := by
  induction l with
  | nil => exact fun _ => rfl
  | cons z l ih =>
    intro s
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons (l := l), ih fun y m => h y (.tail _ m)]
    exact fz_fz (h z (.head _)) s
def steps : List (ℕ × ℕ) := [(0, 1000), (860, 0), (0, 904), (1207, 0), (0, 1291), (878, 0), (0, 874), (824, 0), (0, 822), (903, 0), (0, 932), (1070, 0)]
theorem steps_ok : ∀ z ∈ steps, Ok z := by simp [steps, Ok]
def mixer : V ≃+ V where
  toFun := steps.reverse.foldl fz
  invFun := steps.foldl fz
  left_inv s := by simpa using fold_rev steps.reverse (by simpa using steps_ok) s
  right_inv := fold_rev steps steps_ok
  map_add' := fold_add _
/-- Runs of rows: first row, length, first source. They agree with Marked.src on its rows and move five blocks of 46 other rows in a cycle. -/
def runs : List (ℕ × ℕ × ℕ) := [(0, 1, 211), (1, 1, 215), (2, 1, 103), (3, 1, 258), (4, 6, 4), (10, 1, 259), (11, 92, 104), (103, 1, 256), (104, 46, 260), (150, 46, 11), 
  (196, 15, 196), (211, 1, 250), (212, 3, 212), (215, 1, 253), (216, 2, 216), (218, 1, 0), (219, 32, 218), (251, 1, 1), (252, 2, 251), (254, 1, 2), (255, 2, 254), (257, 1, 10), (258, 1, 257), (259, 1, 3), (260, 46, 57), (306, 14, 306)]
def src' (r : ℕ) : ℕ := (runs.find? fun z => z.1 ≤ r ∧ r < z.1 + z.2.1).elim r fun z => r - z.1 + z.2.2
def q' (r : Fin 320) : Fin 320 := Fin.ofNat 320 (src' r)
theorem q35 : ∀ r, q'^[35] r = r := by decide +kernel
theorem q_val : ∀ r : Fin 320, (q' r).1 = src' r ∧ (mk r → src' r = src r ∧ mk (src r)) := by decide +kernel
def lay : V ≃+ V where
  toFun s r := s (q'^[3] r)
  invFun s r := s (q'^[32] r)
  left_inv s := funext fun r => congrArg s ((Function.iterate_add_apply q' 3 32 r).symm.trans (q35 r))
  right_inv s := funext fun r => congrArg s ((Function.iterate_add_apply q' 32 3 r).symm.trans (q35 r))
  map_add' _ _ := rfl
theorem run_lay (s : V) (n : ℕ) (r) :
    FlatLedger.Gate.run lay.toEquiv 0 s n r = (FlatLedger.Gate.chi (R := F2))^[n] (s (q'^[3 * n] r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', mul_add, mul_one, Function.iterate_add_apply q', ← ih]
    exact add_zero (M := ZMod 5 → F2) _
theorem run12 (s : V) {n} (l : n < 1600) : bitv (FlatLedger.Gate.run lay.toEquiv 0 s 12) n = bitv s (5 * src' (n / 5) + n % 5) := by
  have c : (FlatLedger.Gate.chi (R := F2))^[4] = id := funext fun x => funext (chi4 x)
  have v : (q' ⟨n / 5, by omega⟩).1 = src' (n / 5) := (q_val _).1
  have := (q' ⟨n / 5, by omega⟩).2
  rw [bitv, dif_pos l, run_lay, show 12 = 4 * 3 from rfl, Function.iterate_mul, c, Function.iterate_id, show 3 * (4 * 3) = 35 + 1 from rfl,
    Function.iterate_add_apply, q35, bitv, dif_pos (by omega)]
  exact congrArg₂ s (Fin.ext (v.trans (by dsimp only; omega))) (Fin.ext (show n % 5 = (5 * src' (n / 5) + n % 5) % 5 by omega))
/-! The same on numbers. -/
def shN (a b N : ℕ) : ℕ := ((N >>> b) <<< a) % 2 ^ 1600
def mskN : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000003ff07fff07fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff83fffffff00000
theorem mskN_bit (n) : mskN.testBit n = decide (n < 1600 ∧ ¬ mk (n / 5)) := by
  by_cases l : n < 1600
  · exact (by decide +kernel : ∀ n : Fin 1600, mskN.testBit n = decide (n.1 < 1600 ∧ ¬ mk (n / 5))) ⟨n, l⟩
  · rw [decide_eq_false fun x => l x.1]
    exact Nat.testBit_lt_two_pow ((by decide +kernel : mskN < 2 ^ 1600).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
def fzN (N : ℕ) (z : ℕ × ℕ) : ℕ := N ^^^ (shN z.1 z.2 N &&& mskN)
def moveN (N : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | z :: l => ((N >>> (5 * z.2.2)) % 2 ^ (5 * z.2.1)) <<< (5 * z.1) ^^^ moveN N l
def from' (n : ℕ) (l : List (ℕ × ℕ × ℕ)) : List ℕ := (l.filter fun z => 5 * z.1 ≤ n ∧ n - 5 * z.1 < 5 * z.2.1).map fun z => 5 * z.2.2 + (n - 5 * z.1)
theorem move_bit (N n) : ∀ l, (moveN N l).testBit n = ((from' n l).map N.testBit).foldr xor false
  | [] => Nat.zero_testBit _
  | z :: l => by
    rw [moveN, Nat.testBit_xor, move_bit N n l, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, from', from', List.filter_cons]
    by_cases a : 5 * z.1 ≤ n <;> by_cases b : n - 5 * z.1 < 5 * z.2.1 <;> simp [a, b]
theorem from_runs : ∀ n : Fin 1600, from' n runs = [5 * src' (n / 5) + n % 5] := by decide +kernel
/-- Makes the kernel evaluate n first. -/
def now (n : ℕ) (k : ℕ → ℕ) : ℕ := n.casesOn (k 0) fun m => k m.succ
theorem now_eq (n k) : now n k = k n := by cases n <;> rfl
def foldN : List (ℕ × ℕ) → ℕ → ℕ
  | [], N => N
  | z :: l, N => now (fzN N z) (foldN l)
def pN (N : ℕ) : ℕ := now N fun x => now (foldN steps x) fun y => now (moveN y runs) (foldN steps.reverse)
def Rep (s : V) (N : ℕ) : Prop := ∀ n, bitv s n = Marked.ind (N.testBit n)
theorem Rep.add {s t N M} (h : Rep s N) (k : Rep t M) : Rep (s + t) (N ^^^ M) := fun n => by
  rw [bitv_add, h, k, Nat.testBit_xor]; cases N.testBit n <;> cases M.testBit n <;> decide
theorem Rep.sh {s N} (h : Rep s N) (a b) : Rep (sh a b s) (shN a b N) := fun n => by
  unfold shN
  rw [bitv_sh, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h, add_comm b]
  by_cases x : n < 1600 <;> by_cases y : a ≤ n <;> simp [x, y, Marked.ind]
theorem Rep.msk {s N} (h : Rep s N) : Rep (msk s) (N &&& mskN) := fun n => by
  rw [bitv_msk, Nat.testBit_and, mskN_bit]
  by_cases m : mk (n / 5)
  · simp [m, Marked.ind]
  by_cases l : n < 1600
  · simp [m, l, h n]
  · simp [m, l, Marked.ind, bitv_big s (not_lt.1 l)]
theorem Rep.move {s N} (h : Rep s N) : Rep (FlatLedger.Gate.run lay.toEquiv 0 s 12) (moveN N runs) := fun n => by
  rw [move_bit]
  by_cases l : n < 1600
  · rw [run12 s l, from_runs ⟨n, l⟩, h]; simp
  · rw [bitv_big _ (not_lt.1 l), from', List.filter_eq_nil_iff.2 fun z m => by
      have := (by decide : ∀ z ∈ runs, z.1 + z.2.1 ≤ 320) z m
      simp only [decide_eq_true_eq]; omega]
    rfl
theorem Rep.fold (l : List (ℕ × ℕ)) : ∀ {s N}, Rep s N → Rep (l.foldl fz s) (foldN l N) := by
  induction l with
  | nil => exact id
  | cons z l ih => exact fun h => by rw [foldN, now_eq]; exact ih (h.add (h.sh _ _).msk)
/-- The state after i blocks of m. -/
def spN (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => pN ((m >>> (1088 * i)) % 2 ^ 1088 ^^^ spN m i)
def hN (x : Byte × Str) : Wd 64 := PayingToy.num 64 (spN (val (x.2 ++ Fast.padB x.1 x.2.length)) (x.2.length / 136 + 1))
theorem bit_val : ∀ (s : Str) (n), bit s n = (val s).testBit n
  | [], n => by simp [bit, val]
  | b :: s, n => by
    rw [val, add_comm, show (256 * val s + b.1).testBit n = _ from Nat.testBit_two_pow_mul_add (i := 8) _ b.2 n, ← bit_val s, bit, bit]
    split_ifs with c
    · rw [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; rfl
    · rw [show n / 8 = (n - 8) / 8 + 1 by omega, show n % 8 = (n - 8) % 8 by omega]; rfl
variable {B K : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K] [Fintype B] [Fintype K]
  (β : Basis (Fin 16) F2 B) (βK : Basis (Fin 128) F2 K) {k : ℕ} (ρ : (Fin 320 × ZMod 5) ⊕ Fin 4 ⊕ Unit ↪ Fin k)
noncomputable def kec : Kec B K (Fin 320) (Fin 68) (Fin 4) k := ⟨lay, 0, ρ, mixer.trans (AddEquiv.ofBijective _ (rows_bij β βK)).symm⟩
theorem rows_p (t) : rows β βK ((kec β βK ρ).p t) = mixer (FlatLedger.Gate.run lay.toEquiv 0 (mixer.symm (rows β βK t)) 12) :=
  (AddEquiv.ofBijective _ (rows_bij β βK)).apply_symm_apply _
theorem rep_p {t N} (h : Rep (rows β βK t) N) : Rep (rows β βK ((kec β βK ρ).p t)) (pN N) := by
  rw [rows_p, pN, now_eq, now_eq, now_eq]
  exact Rep.fold _ (h.fold steps).move
theorem bitv_rows (t) {n} (l : n < 1600) : bitv (rows β βK t) n = rdb β βK t n := by
  rw [bitv, dif_pos l, rows_at, Nat.div_add_mod]
theorem pad_len (D) (s : Str) : (s ++ Fast.padB D s.length).length = 136 * (s.length / 136 + 1) := by
  unfold Fast.padB; split_ifs <;> simp <;> omega
theorem rep_abs (x : Byte × Str) : ∀ i, Rep (rows β βK ((blocks (kec β βK ρ).p).abs ((blocks (kec β βK ρ).p).blk (strB (sy β) x)) i))
    (spN (val (x.2 ++ Fast.padB x.1 x.2.length)) i)
  | 0 => fun n => by
    show bitv (rows β βK 0) n = Marked.ind (Nat.testBit 0 n)
    rw [map_zero, Nat.zero_testBit, bitv]; split_ifs <;> rfl
  | i + 1 => by
    refine rep_p β βK ρ ?_
    rw [map_add]
    refine Rep.add (fun n => ?_) (rep_abs x i)
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, ← bit_val]
    by_cases c : n < 1088
    · rw [bitv_rows _ _ _ (by omega), rdb, if_pos c, decide_eq_true c, Bool.true_and, ← repr_rd β _ _ (by rw [pad_len]; omega),
        show Fin.ofNat 16 (1088 * i + n) = Fin.ofNat 16 n from Fin.ext (by simp only [Fin.val_ofNat]; omega)]
      congr 2
      simp only [Sponge.blk, strB, padB_eq_fast, List.append_nil, rdS, Fin.val_ofNat]
      congr 1; omega
    · rw [decide_eq_false c, Bool.false_and]
      by_cases l : n < 1600
      · rw [bitv_rows _ _ _ l, rdb, if_neg c]; exact congrFun (congrArg _ (map_zero βK.repr)) _
      · exact bitv_big _ (by omega)
theorem hB_eq : hB (sy β) (kec β βK ρ).p = hN := funext fun x => by
  have o : ∀ n < 512, bit (hB (sy β) (kec β βK ρ).p x).1 n = (spN (val (x.2 ++ Fast.padB x.1 x.2.length)) (x.2.length / 136 + 1)).testBit n := fun n l => ind_inj <| by
    rw [← rep_abs β βK ρ x _ n, bitv_rows _ _ _ (by omega), ← repr_rd β _ _ (by rw [wd_len]), rdb, if_pos (by omega)]
    have := congrFun ((hshB (sy β)).apply_symm_apply ((blocks (kec β βK ρ).p).H (strB (sy β) x))) ⟨n / 16, by omega⟩
    refine congrArg (fun x => β.repr x (Fin.ofNat 16 n)) (this.trans ?_)
    have e : ((strB (sy β) x).length - 1) / 68 = x.2.length / 136 := by
      have := pad_len x.1 x.2
      simp only [strB, padB_eq_fast, syms_len, this]; omega
    simp only [Sponge.H, e]
    exact congrArg _ (Fin.ext (by simp only [Fin.val_ofNat, Fin.val_castLE]; omega))
  generalize hB (sy β) (kec β βK ρ).p x = w at o
  refine Subtype.ext ((le_val w.1).symm.trans ?_)
  have lt := val_lt w.1
  rw [w.2] at lt ⊢
  have t := le_val (hN x).1
  rw [(hN x).2] at t
  rw [← t, hN, PayingToy.num, PayingToy.val_le]
  refine congrArg _ (Nat.eq_of_testBit_eq fun n => ?_)
  rw [show 256 ^ 64 = 2 ^ 512 by norm_num, Nat.testBit_mod_two_pow] at *
  by_cases l : n < 512
  · rw [← bit_val, o n l, decide_eq_true l, Bool.true_and]
  · rw [decide_eq_false l, Bool.false_and, Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
theorem rdb_p (t) {r j : ℕ} (h : r < 320) (l : j < 5) (m : mk r) : rdb β βK ((kec β βK ρ).p t) (5 * r + j) = rdb β βK t (5 * src r + j) := by
  obtain ⟨v, k⟩ := q_val ⟨r, h⟩
  obtain ⟨a, b⟩ : src' r = src r ∧ mk (src r) := k m
  have lt : src r < 320 := a ▸ v ▸ Fin.is_lt _
  have e : (5 * r + j) / 5 = r := by omega
  rw [← bitv_rows _ _ _ (by omega), ← bitv_rows _ _ _ (by omega), rows_p]
  refine (fold_mk _ (e.symm ▸ m) _).trans ((run12 _ (by omega)).trans ?_)
  rw [e, a, show (5 * r + j) % 5 = j by omega]
  exact fold_mk _ (by rwa [show (5 * src r + j) / 5 = src r by omega]) _
section
variable (D : Byte) (s : Str)
/-- The state after i blocks. -/
noncomputable def st (i : ℕ) := (blocks (kec β βK ρ).p).abs ((blocks (kec β βK ρ).p).blk (strB (sy β) (D, s))) i
theorem st_zero (n) : rdb β βK (st β βK ρ D s 0) n = 0 := by
  show rdb β βK 0 n = 0
  unfold rdb; split_ifs <;> simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero, Finsupp.zero_apply]
variable {D s} (w : s.length % 136 = 135)
include w
theorem st_succ (i) {r j : ℕ} (h : r < 320) (l : j < 5) (m : mk r := by unfold mk; omega) : rdb β βK (st β βK ρ D s (i + 1)) (5 * r + j) =
    (if 5 * src r + j < 1088 then Marked.ind (bit (s ++ [D + 128]) (1088 * i + (5 * src r + j))) else 0) + rdb β βK (st β βK ρ D s i) (5 * src r + j) := by
  refine (rdb_p β βK ρ _ h l m).trans ?_
  generalize 5 * src r + j = n
  unfold rdb
  split_ifs with c
  · rw [← repr_rd β _ _ (by simp; omega), show Fin.ofNat 16 (1088 * i + n) = Fin.ofNat 16 n from Fin.ext (by simp only [Fin.val_ofNat]; omega),
      Prod.fst_add, Pi.add_apply, map_add, Finsupp.add_apply]
    congr 3
    simp only [Sponge.blk, strB, padB_eq_fast, Fast.padB, if_pos w, List.append_nil, rdS, Fin.val_ofNat]
    congr 1; omega
  · rw [Prod.snd_add, zero_add, zero_add]; rfl
theorem out {n : ℕ} (l : n < 512) : Marked.ind (bit (hB (sy β) (kec β βK ρ).p (D, s)).1 n) = rdb β βK (st β βK ρ D s (s.length / 136 + 1)) n := by
  rw [← repr_rd β _ _ (by simp), rdb, if_pos (by omega)]
  have := congrFun ((hshB (sy β)).apply_symm_apply ((blocks (kec β βK ρ).p).H (strB (sy β) (D, s)))) ⟨n / 16, by omega⟩
  refine congrArg (fun x => β.repr x (Fin.ofNat 16 n)) (this.trans ?_)
  have e : ((strB (sy β) (D, s)).length - 1) / 68 = s.length / 136 := by simp [strB, padB_eq_fast, Fast.padB, w]; omega
  simp only [Sponge.H, st, e]
  exact congrArg _ (Fin.ext (by simp only [Fin.val_ofNat, Fin.val_castLE]; omega))
/-- Rows 218 to 250 fill one after the other. -/
theorem quiet {j : ℕ} (l : j < 5) : ∀ i r, 218 + i ≤ r → r ≤ 250 → rdb β βK (st β βK ρ D s i) (5 * r + j) = 0
  | 0, _, _, _ => st_zero ..
  | i + 1, r, a, b => by
    have e : src r = r - 1 := (by decide : ∀ r : Fin 251, 218 < r.1 → src r = r - 1) ⟨r, by omega⟩ (by dsimp only; omega)
    rw [st_succ β βK ρ w i (by omega) l, e, if_neg (by omega), zero_add]
    exact quiet l i _ (by omega) (by omega)
end
theorem marks : Marks (hB (sy β) (kec β βK ρ).p) where
  tag D s j l w b := ind_inj <| by
    have z : rdb β βK (st β βK ρ D s (s.length / 136)) (5 * 211 + j) = 0 := by
      rcases e : s.length / 136 with _ | i
      · exact st_zero ..
      · rw [st_succ β βK ρ w i (by omega) l, show src 211 = 250 from rfl, if_neg (by omega), zero_add]
        exact quiet β βK ρ w l _ _ (by omega) le_rfl
    have := st_succ β βK ρ w (D := D) (s.length / 136) (r := 0) (by omega) l
    rw [show src 0 = 211 from rfl, z, if_pos (by omega), add_zero, bit_app _ (by omega), mul_zero, zero_add] at this
    rw [out β βK ρ w (by omega), this]; congr 2; omega
  one D s j l e := by
    have w : s.length % 136 = 135 := by omega
    have a := st_succ β βK ρ w (D := D) 0 (r := 1) (by omega) l
    have b := st_succ β βK ρ w (D := D) 0 (r := 2) (by omega) l
    rw [show src 1 = 215 from rfl, st_zero, if_pos (by omega), add_zero, bit_app _ (by omega), mul_zero, Nat.zero_add (_ + j)] at a
    rw [show src 2 = 103 from rfl, st_zero, if_pos (by omega), add_zero, bit_app _ (by omega), mul_zero, Nat.zero_add (_ + j)] at b
    refine ⟨ind_inj ?_, ind_inj ?_⟩ <;> rw [out β βK ρ w (by omega), show s.length / 136 = 0 by omega]
    exacts [a, b]
  key D s j l e := ind_inj <| by
    have w : s.length % 136 = 135 := by omega
    have a := st_succ β βK ρ w (D := D) 0 (r := 257) (by omega) l
    have b := st_succ β βK ρ w (D := D) 1 (r := 258) (by omega) l
    have c := st_succ β βK ρ w (D := D) 2 (r := 3) (by omega) l
    rw [show src 257 = 10 from rfl, st_zero, if_pos (by omega), add_zero, bit_app _ (by omega), mul_zero, Nat.zero_add (_ + j)] at a
    rw [show src 258 = 257 from rfl, if_neg (by omega), zero_add, a] at b
    rw [show src 3 = 258 from rfl, if_neg (by omega), zero_add, b] at c
    rw [out β βK ρ w (by omega), show s.length / 136 = 2 by omega]
    exact c
  few D s j l w b := ind_inj <| by
    have z : ∀ i r, 251 + i ≤ r → r ≤ 253 → rdb β βK (st β βK ρ D s i) (5 * r + j) = 0 := fun i => by
      induction i with
      | zero => exact fun _ _ _ => st_zero ..
      | succ i ih =>
        intro r a c
        have e : src r = r - 1 := (by decide : ∀ r : Fin 254, 251 < r.1 → src r = r - 1) ⟨r, by omega⟩ (by dsimp only; omega)
        rw [st_succ β βK ρ w i (by omega) l, e, if_neg (by omega), zero_add]
        exact ih _ (by omega) (by omega)
    have y : rdb β βK (st β βK ρ D s (s.length / 136)) (5 * 215 + j) = 0 := by
      rcases e : s.length / 136 with _ | i
      · exact st_zero ..
      · rw [st_succ β βK ρ w i (by omega) l, show src 215 = 253 from rfl, if_neg (by omega), zero_add]
        exact z _ _ (by omega) le_rfl
    have := st_succ β βK ρ w (D := D) (s.length / 136) (r := 1) (by omega) l
    rw [show src 1 = 215 from rfl, y, if_pos (by omega), add_zero, bit_app _ (by omega)] at this
    rw [out β βK ρ w (by omega)]
    refine this.trans ?_
    congr 2; omega
end Mixed
/-- The kit of four types exists over the toy permutation. -/
theorem full_mixed : ∃ (B K' K1 K E : Type) (_ : Field B) (_ : Field K') (_ : Field K) (_ : Algebra F2 B) (_ : Algebra F2 K) (_ : Algebra B K)
    (_ : Algebra B K') (_ : Algebra K' K) (_ : IsScalarTower B K' K) (_ : IsScalarTower F2 B K) (_ : Fintype B) (_ : Fintype K') (_ : Fintype K)
    (_ : Field K1) (_ : Algebra B K1) (_ : Algebra K1 K) (_ : IsScalarTower B K1 K) (_ : Fintype K1) (_ : Field E) (_ : Algebra E B)
    (_ : Algebra E K) (_ : IsScalarTower E B K) (_ : CharP B 2) (_ : Fintype E)
    (T : Full B K' K1 K (Fin 320) E (Fin 2112) Empty (Fin 1088) Empty (Fin 3 → ZMod 2)) (π : B →ₗ[F2] K),
    Disjoint T.Pk.A T.Fk.A ∧ Low T.sy π ∧ hB T.sy T.P.p = Mixed.hN ∧ Marks (hB T.sy T.P.p) ∧ T.P.RC = 0 := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, -, -, -, -, -, dj, -⟩ := full_low 1
  obtain ⟨e⟩ : Nonempty (Fin 320 ≃ FlatLedger.Gate.KI) := ⟨Fintype.equivOfCardEq (by simp)⟩
  obtain ⟨π, lo⟩ := Marked.sy_low (K := K) T.β
  let ρ := ((e.prodCongr (.refl (ZMod 5))).sumCongr (.refl (Fin 4 ⊕ Unit))).toEmbedding.trans T.P.ρ
  exact ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, ‹_›, ‹_›, _, _, _, _, _, _, ‹_›, _, _, _, _, ‹_›, ‹_›, _,
    {T with P := Mixed.kec T.β T.βK ρ, cι := Nat.card_fin _, ρ := ⟨fun _ => T.ρ.1 _, T.ρ.2⟩, sy := Marked.sy T.β, s0 := Marked.sy_zero _},
    π, dj, lo, Mixed.hB_eq _ _ _, Mixed.marks _ _ _, rfl⟩
end LoggedLedger.NarrowNodeRig
#print axioms LoggedLedger.NarrowNodeRig.full_mixed
