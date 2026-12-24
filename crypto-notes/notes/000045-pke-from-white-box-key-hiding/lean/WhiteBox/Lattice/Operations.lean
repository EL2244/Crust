import WhiteBox.Definitions.Lattice
import WhiteBox.Lattice.Words

/-!
# Addition modulo `2 ^ b` and modulo `2 ^ b - 1` (Section 9.1)

Pass `h = 0, 1` of the cipher works modulo `2 ^ b - h`. Its operation is a commutative Latin square, which differs from
modular addition only where the two words are equal or one of them is `∞`, the word `2 ^ b - 1`. So a run of lookups almost
always just adds up the entries.
-/

noncomputable section
namespace WhiteBox.Lattice
open Complexity Cryptography

/-! ## On numbers -/

/-- The `y` with `addOdd q y s = z`. -/
def subOdd (q z s : ℕ) : ℕ :=
  if z = q then s else if s = q then (z + z % 2 * q) / 2 else if z = 2 * s % q then q else if s ≤ z then z - s else z + q - s

/-- What `omega` needs to know about a remainder. -/
private theorem mod_cases {n q : ℕ} (pos : 0 < q) :
    n % q < q ∧ (n < q → n % q = n) ∧ (q ≤ n → n < 2 * q → n % q = n - q) :=
  ⟨Nat.mod_lt _ pos, Nat.mod_eq_of_lt, fun le lt => by rw [Nat.mod_eq_sub_mod le, Nat.mod_eq_of_lt (by omega)]⟩

theorem subOdd_addOdd {q y s : ℕ} (odd : q % 2 = 1) (hy : y ≤ q) (hs : s ≤ q) : subOdd q (addOdd q y s) s = y := by
  have pos : 0 < q := by omega
  have double := mod_cases (n := 2 * s) pos
  unfold addOdd subOdd
  by_cases same : y = s
  · simp [same]
  by_cases top : s = q
  · obtain ⟨lt, low, high⟩ := mod_cases (n := 2 * y) pos
    simp only [ite_eq_right same, ite_eq_left top, ite_eq_right lt.ne]
    rcases lt_or_ge (2 * y) q with h | h
    · simp [low h]
    · rw [high h (by omega), show (2 * y - q) % 2 = 1 by omega]
      omega
  by_cases top' : y = q
  · simp only [ite_eq_right same, ite_eq_right top, ite_eq_left top', ite_eq_right double.1.ne, ite_true]
    exact top'.symm
  have sum := mod_cases (n := y + s) pos
  simp only [ite_eq_right same, ite_eq_right top, ite_eq_right top']
  split_ifs <;> omega

variable {b : ℕ}

/-- The operation of pass `h`, on numbers below `2 ^ b`. -/
def add (b : ℕ) (h : Fin 2) (y s : ℕ) : ℕ := if h = 0 then (y + s) % 2 ^ b else addOdd (2 ^ b - 1) y s

/-- Its inverse. -/
def sub (b : ℕ) (h : Fin 2) (z s : ℕ) : ℕ := if h = 0 then if s ≤ z then z - s else z + 2 ^ b - s else subOdd (2 ^ b - 1) z s

theorem add_symm (h : Fin 2) (y s : ℕ) : add b h y s = add b h s y := by
  unfold add addOdd
  rw [Nat.add_comm s y]
  split_ifs <;> omega

theorem add_lt (pos : 0 < b) (h : Fin 2) (y s : ℕ) : add b h y s < 2 ^ b := by
  have two : 1 < 2 ^ b := Nat.one_lt_two_pow pos.ne'
  have odd (n : ℕ) : n % (2 ^ b - 1) < 2 ^ b := (Nat.mod_lt _ (by omega)).trans (by omega)
  unfold add addOdd
  split_ifs
  exacts [Nat.mod_lt _ (by omega), by omega, odd _, odd _, odd _]

theorem sub_add_self (pos : 0 < b) (h : Fin 2) {y s : ℕ} (hy : y < 2 ^ b) (hs : s < 2 ^ b) :
    sub b h (add b h y s) s = y := by
  unfold add sub
  by_cases first : h = 0
  · have := mod_cases (n := y + s) (Nat.two_pow_pos b)
    simp only [ite_eq_left first]
    split_ifs <;> omega
  · have even : 2 ∣ 2 ^ b := dvd_pow_self 2 pos.ne'
    simp only [ite_eq_right first]
    exact subOdd_addOdd (by omega) (by omega) (by omega)

/-! ## On words -/

/-- The operation of pass `h`. -/
def operation (pos : 0 < b) (h : Fin 2) : Operation b where
  combine y s := bin b (add b h (num y) (num s))
  undo z s := bin b (sub b h (num z) (num s))
  solve y z := bin b (sub b h (num z) (num y))
  undo_combine y s := by rw [num_bin (add_lt pos ..), sub_add_self pos h (num_lt y) (num_lt s), bin_num]
  solve_combine y s := by rw [num_bin (add_lt pos ..), add_symm, sub_add_self pos h (num_lt s) (num_lt y), bin_num]

variable (pos : 0 < b) (h : Fin 2)

theorem num_combine (y s : Str b) : num ((operation pos h).combine y s) = add b h (num y) (num s) := num_bin (add_lt pos ..)

theorem isModular_operation : (operation pos h).IsModular := by
  by_cases first : h = 0
  · exact .inl fun y s => (num_combine pos h y s).trans (ite_eq_left first)
  · exact .inr fun y s => (num_combine pos h y s).trans (ite_eq_right first)

/-- On two different residues, the operation is modular addition. -/
theorem combine_eq {y s : Str b} (hy : num y < 2 ^ b - h) (hs : num s < 2 ^ b - h) (ne : y ≠ s) :
    (operation pos h).combine y s = toWord b (residue (2 ^ b - h) y + residue (2 ^ b - h) s) := by
  rw [toWord, residue, residue, ← Nat.cast_add, ZMod.val_natCast]
  refine congrArg (bin b) ?_
  match h with
  | 0 => rfl
  | 1 => exact (ite_eq_right one_ne_zero).trans ((ite_eq_right (num_injective.ne ne)).trans ((ite_eq_right hs.ne).trans (ite_eq_right hy.ne)))

/-- A uniform word is rarely `∞`. -/
theorem pr_not_residue : ((unif (Str b)).pr fun y => ¬num y < 2 ^ b - h) ≤ 1 / 2 ^ b := by
  refine (Law.pr_mono _ fun y large => ?_).trans ((pr_unif_eq (bin b (2 ^ b - 1))).trans_le (by simp))
  have := num_lt y
  rw [← show num y = 2 ^ b - 1 by omega, bin_num]

/-- The word `y` after it has been combined with each of the entries `s` in turn. -/
def combineAll {m : ℕ} (op : Operation b) (s : Fin m → Str b) (y : Str b) : Str b :=
  Fin.foldl m (fun y i => op.combine y (s i)) y

theorem combineAll_succ {m : ℕ} (op : Operation b) (s : Fin (m + 1) → Str b) (y : Str b) :
    combineAll op s y = combineAll op (fun i => s i.succ) (op.combine y (s 0)) := Fin.foldl_succ ..

theorem law_combine (op : Operation b) (s : Str b) : law (op.combine · s) = unif _ :=
  law_bijective <| Finite.injective_iff_bijective.1 <|
    Function.LeftInverse.injective (g := (op.undo · s)) (op.undo_combine · s)

/-- The word stays uniform. -/
theorem law_combineAll {m : ℕ} (op : Operation b) (s : Fin m → Str b) : law (combineAll op s) = unif _ := by
  induction m with
  | zero => exact (law_congr fun _ => Fin.foldl_zero ..).trans law_id
  | succ m ih => exact (law_congr (combineAll_succ op s)).trans ((law_comp (law_combine op _) _).trans (ih _))

/-- For most words `y`, a run of lookups adds up the entries. -/
theorem pr_combineAll_ne [NeZero (2 ^ b - h.val)] {m : ℕ} (s : Fin m → Str b) (small : ∀ i, num (s i) < 2 ^ b - h) :
    ((unif (Str b)).pr fun y =>
      combineAll (operation pos h) s y ≠ toWord b (residue (2 ^ b - h) y + ∑ i, residue (2 ^ b - h) (s i))) ≤
        (2 * m + 1) / 2 ^ b := by
  induction m with
  | zero =>
    refine (Law.pr_mono _ fun y ne hy => ne ?_).trans ((pr_not_residue h).trans_eq (by simp))
    simp [combineAll, toWord_residue hy]
  | succ m ih =>
    -- The first lookup is an addition unless `y` is `∞` or equals the entry, and it leaves a uniform word for the rest.
    have rest := (pr_unif_comp (law_combine (operation pos h) (s 0)) _).trans_le (ih (fun i => s i.succ) fun i => small _)
    have equal : (unif (Str b)).pr (· = s 0) ≤ 1 / 2 ^ b := by simp [pr_unif_eq]
    refine (Law.pr_mono _ fun y ne => ?_).trans (((Law.pr_or_le _ _ _).trans (add_le_add (pr_not_residue h)
      ((Law.pr_or_le _ _ _).trans (add_le_add equal rest)))).trans_eq (by push_cast; ring))
    by_contra! good
    obtain ⟨finite, differs, later⟩ := good
    rw [combineAll_succ, later, combine_eq pos h finite (small 0) differs, residue_toWord (Nat.sub_le ..),
      Fin.sum_univ_succ, add_assoc] at ne
    exact ne rfl

/-- The operations take polynomial time. -/
theorem ptime_operation {α : Type} {e : α → Tree} {b : α → ℕ} (pos : ∀ a, 0 < b a) {h : α → Fin 2} {y z : ∀ a, Str (b a)}
    (hh : PTime e h) (hy : PTime e y) (hz : PTime e z) : PTime e fun a => ((operation (pos a) (h a)).combine (y a) (z a),
      (operation (pos a) (h a)).undo (y a) (z a), (operation (pos a) (h a)).solve (y a) (z a)) := by
  have hb : PTime e b := .of_listed_fin hy.listed
  have first : PDec e fun a => h a = 0 := .eq hh (.const 0)
  have time {m n : α → ℕ} (hm : BTime e m) (hn : BTime e n) :
      (BTime e fun a => add (b a) (h a) (m a) (n a)) ∧ BTime e fun a => sub (b a) (h a) (m a) (n a) := by
    unfold add sub addOdd subOdd
    constructor <;> ptime [PDec.eqBinary, PDec.leBinary]
  exact (ptime_bin hb (time (btime_num hy) (btime_num hz)).1).pair
    ((ptime_bin hb (time (btime_num hy) (btime_num hz)).2).pair (ptime_bin hb (time (btime_num hz) (btime_num hy)).2))

end WhiteBox.Lattice
