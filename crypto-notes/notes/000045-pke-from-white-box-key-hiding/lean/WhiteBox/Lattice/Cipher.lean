import WhiteBox.Cipher.Basic
import WhiteBox.Lattice.Moduli
import WhiteBox.Lattice.Operations

/-!
# The cipher of Section 9.2

The state is a word `y`, a string `r` and two vectors `w 0`, `w 1`. Pass `h` uses each bit of `w h` as an address, adds
`A r` to `w h`, and uses each bit again. Every entry is combined with `y`. To make this a table cipher, each round
permutation moves the next address bit to the front of the block.
-/

noncomputable section
namespace WhiteBox.Lattice
open Complexity Cryptography

/-! ## The tables -/

/-- A table of one pass: before or after the addition, the number of a word of `w h`, and the number of one of its bits. -/
abbrev Spot (σ : Sizes) : Type := Fin 2 × Fin σ.d × Fin σ.b

/-- The number of tables in one pass. -/
abbrev Sizes.M (σ : Sizes) : ℕ := 2 * (σ.d * σ.b)

variable {σ : Sizes}

theorem Sizes.M_pos (σ : Sizes) : 0 < σ.M := Nat.mul_pos two_pos (Nat.mul_pos σ.d_pos σ.b_pos)

/-! No array that we use has more than `4 d b` members in a pass. -/

theorem Sizes.card_coordinates (σ : Sizes) : Fintype.card (Fin σ.d) ≤ 4 * (σ.d * σ.b) := by
  have := Nat.le_mul_of_pos_right σ.d σ.b_pos
  rw [Fintype.card_fin]
  omega

theorem Sizes.card_spots (σ : Sizes) : Fintype.card (Spot σ) ≤ 4 * (σ.d * σ.b) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  omega

theorem Sizes.card_entries (σ : Sizes) : Fintype.card (Spot σ × F2) ≤ 4 * (σ.d * σ.b) := by
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  omega

/-- The order of the tables within a pass. -/
def spot : Spot σ ≃ Fin σ.M := ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- The order of all `4 d b` tables. -/
def table : Fin 2 × Spot σ ≃ Fin (2 * σ.M) := ((Equiv.refl _).prodCongr spot).trans finProdFinEquiv

/-- Each table has two entries, and there is no whitening key. -/
abbrev Sizes.params (σ : Sizes) : Params where
  n := σ.b + (σ.N + σ.M)
  L := 2 * σ.M
  a := 1
  b := σ.b
  n' := 0
  op ℓ := operation σ.b_pos (table.symm ℓ).1
  positive := ⟨Nat.mul_pos two_pos σ.M_pos, one_pos, σ.b_pos⟩
  fits := by have := σ.M_pos; omega

/-! ## The state -/

/-- The word `y`, the string `r` and the two vectors `w`. -/
abbrev State (σ : Sizes) : Type := Str σ.b × Str σ.N × Words σ (Fin σ.d)

/-- The inner product `⟨x, r⟩` with a string of bits. -/
def subsetSum {R : Type} [CommRing R] {n : ℕ} (r : Str n) (x : Fin n → R) : R := ∑ i, (r i).val * x i

/-- The vector that the paper writes as `A r`. -/
def hash (A : Rows σ) (r : Str σ.N) : Fin σ.d → ZMod σ.Q := fun j => subsetSum r (A · j)

/-- The vectors `w`, after `u` has been added to the first `m` of them. -/
def shift (u : Fin σ.d → ZMod σ.Q) (m : ℕ) (w : Words σ (Fin σ.d)) : Words σ (Fin σ.d) :=
  fun h j => if h.val < m then addWord (reduce h (u j)) (w h j) else w h j

theorem shift_neg_shift (u : Fin σ.d → ZMod σ.Q) (m : ℕ) (w : Words σ (Fin σ.d)) : shift (-u ·) m (shift u m w) = w :=
  funext₂ fun h j => by by_cases lt : h.val < m <;> simp [shift, lt, addWord_neg_addWord (σ.q_le h)]

/-- The address that is read in the table `s` of pass `h`, when `A r = u`. -/
def address (u : Fin σ.d → ZMod σ.Q) (w : Words σ (Fin σ.d)) (h : Fin 2) (s : Spot σ) : F2 :=
  shift u (h.val + s.1.val) w h s.2.1 s.2.2

/-- The addresses that encode `w` and `u`, in the order of the tables. -/
def addresses (u : Fin σ.d → ZMod σ.Q) (w : Words σ (Fin σ.d)) : Addresses σ.params :=
  fun ℓ _ => address u w (table.symm ℓ).1 (table.symm ℓ).2

/-- If no word is `∞`, the addresses of pass `h` are the bits of `w h` and of `w h + u`. -/
theorem address_toWords (u : Fin σ.d → ZMod σ.Q) (w : Residues σ (Fin σ.d)) (h : Fin 2) (s : Spot σ) :
    address u (toWords w) h s = toWord σ.b (w h s.2.1 + (s.1.val : ZMod (σ.q h)) * reduce h (u s.2.1)) s.2.2 := by
  match s with
  | (0, j, i) => simp [address, shift, toWords]
  | (1, j, i) => simp [address, shift, toWords, addWord_toWord (σ.q_le h)]

/-! ## The round permutations -/

/-- The first `m` additions. -/
def advance (A : Rows σ) (m : ℕ) : Equiv.Perm (State σ) where
  toFun x := (x.1, x.2.1, shift (hash A x.2.1) m x.2.2)
  invFun x := (x.1, x.2.1, shift (-hash A x.2.1 ·) m x.2.2)
  left_inv x := by simp only [shift_neg_shift]
  right_inv x := by simpa [Prod.ext_iff] using shift_neg_shift (-hash A x.2.1 ·) m x.2.2

/-- The input and the output of the cipher are `y`, `r` and `w` in a row. -/
def pack : State σ ≃ Block σ.params where
  toFun x := Fin.append x.1 (Fin.append x.2.1 fun i => x.2.2 (spot.symm i).1 (spot.symm i).2.1 (spot.symm i).2.2)
  invFun v := (left v, left (right v), fun h j i => right (right v) (spot (h, j, i)))
  left_inv x := by simp
  right_inv v := by
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    exact (congrArg _ Fin.append_castAdd_natAdd).trans Fin.append_castAdd_natAdd

/-- Moves bit `i` of a string to the front, by the cycle `(0 1 … i)` on the positions. -/
def toFront {n : ℕ} (i : Fin n) : Equiv.Perm (Str n) := i.cycleRange.arrowCongr (.refl F2)

theorem toFront_zero {n : ℕ} (pos : 0 < n) (x : Str n) : toFront ⟨0, pos⟩ x = x := by
  rw [toFront, Fin.cycleRange_mk_zero]
  rfl

/-- That cycle, in terms of numbers. -/
theorem val_cycleRange {n : ℕ} (i j : Fin n) :
    (i.cycleRange j).val = if j.val < i.val then j.val + 1 else if j.val = i.val then 0 else j.val := by
  rcases le_or_gt j i with le | gt
  · rw [Fin.coe_cycleRange_of_le le]
    split_ifs <;> omega
  · rw [Fin.cycleRange_of_gt gt]
    split_ifs <;> omega

/-- The number of additions that have been made, and the bit that is at the front. Stage 0 is the input, stage `ℓ + 1` is the
lookup in table `ℓ`, and the last stage is the output. -/
def stage (σ : Sizes) (k : ℕ) : ℕ × Fin σ.params.n :=
  if lookup : 0 < k ∧ k - 1 < 2 * σ.M then
    let t := table.symm ⟨k - 1, lookup.2⟩
    (t.1.val + t.2.1.val, Fin.natAdd σ.b (Fin.natAdd σ.N (spot (t.1, t.2.2))))
  else (min k 2, ⟨0, Nat.add_pos_left σ.b_pos _⟩)

/-- The block at a given stage, as a function of the current `y` and the initial `r` and `w`. -/
def layout (A : Rows σ) (k : ℕ) : State σ ≃ Block σ.params :=
  (advance A (stage σ k).1).trans (pack.trans (toFront (stage σ k).2))

/-- A round permutation leads from one stage to the next. -/
def rounds (A : Rows σ) : Rounds σ.params := fun ℓ x => layout A (ℓ + 1) ((layout A ℓ).symm x)

def inverseRounds (A : Rows σ) : Rounds σ.params := fun ℓ x => layout A ℓ ((layout A (ℓ + 1)).symm x)

/-! ## What the cipher computes -/

private theorem addr_toFront (i : Fin σ.params.n) (x : Block σ.params) : addr (toFront i x) = fun _ => x i :=
  funext fun j => congrArg x (i.cycleRange.symm_apply_eq.2 (Fin.ext (by simp [val_cycleRange])))

private theorem withWord_toFront (i : Fin (σ.N + σ.M)) (y y' : Str σ.b) (rest : Str (σ.N + σ.M)) :
    withWord (p := σ.params) (toFront (Fin.natAdd σ.b i) (Fin.append y rest)) y' =
      toFront (Fin.natAdd σ.b i) (Fin.append y' rest) := by
  have bit (y : Str σ.b) (j : Fin (σ.b + (σ.N + σ.M))) :
      Fin.append y rest j = if h : j.val < σ.b then y ⟨j, h⟩ else rest ⟨j - σ.b, by omega⟩ := by
    cases j using Fin.addCases <;> simp
  refine funext ((Fin.natAdd σ.b i).cycleRange.surjective.forall.2 fun j => ?_)
  simp only [withWord, toFront, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, Equiv.symm_apply_apply,
    val_cycleRange, bit, Fin.val_natAdd]
  grind

variable (A : Rows σ) (T : Tables σ.params) (y : Str σ.b) (r : Str σ.N) (w : Words σ (Fin σ.d))

private theorem stage_succ (ℓ : Fin (2 * σ.M)) : stage σ (ℓ + 1) = ((table.symm ℓ).1.val + (table.symm ℓ).2.1.val,
    Fin.natAdd σ.b (Fin.natAdd σ.N (spot ((table.symm ℓ).1, (table.symm ℓ).2.2)))) := dite_eq_left ⟨ℓ.val.succ_pos, ℓ.2⟩

theorem addr_layout (ℓ : Fin (2 * σ.M)) : addr (layout A (ℓ + 1) (y, r, w)) = addresses (hash A r) w ℓ := by
  simp only [layout, stage_succ, Equiv.trans_apply, addr_toFront, pack, Equiv.coe_fn_mk, Fin.append_right,
    Equiv.symm_apply_apply]
  rfl

/-- A lookup changes only `y`. -/
theorem lookup_layout (ℓ : Fin (2 * σ.M)) : lookup T ℓ (layout A (ℓ + 1) (y, r, w)) =
    layout A (ℓ + 1) ((σ.params.op ℓ).combine y (T ℓ (addresses (hash A r) w ℓ)), r, w) := by
  have replace (y' : Str σ.b) : withWord (layout A (ℓ + 1) (y, r, w)) y' = layout A (ℓ + 1) (y', r, w) := by
    simp only [layout, stage_succ, Equiv.trans_apply, advance, pack, Equiv.coe_fn_mk]
    exact withWord_toFront ..
  rw [lookup, addr_layout, replace, ← replace y, word_withWord]

/-- Before lookup `m`, the word `y` has been combined with the first `m` entries. -/
theorem state_rounds (m : ℕ) (le : m ≤ 2 * σ.M) : state (rounds A) T (pack (y, r, w)) ⟨m, Nat.lt_succ_of_le le⟩ =
    layout A (m + 1) (Fin.foldl m (fun y ℓ =>
      (σ.params.op (ℓ.castLE le)).combine y (T (ℓ.castLE le) (addresses (hash A r) w (ℓ.castLE le)))) y, r, w) := by
  induction m with
  | zero =>
    have input : layout A 0 (y, r, w) = pack (y, r, w) := toFront_zero (Nat.add_pos_left σ.b_pos _) (pack (y, r, w))
    rw [Fin.foldl_zero, ← input]
    exact congrArg (layout A 1) ((layout A 0).symm_apply_apply _)
  | succ m ih =>
    refine (state_succ (rounds A) T _ ⟨m, le⟩).trans ?_
    rw [Fin.castSucc_mk, ih (Nat.le_of_succ_le le), lookup_layout A T _ r w ⟨m, le⟩, Fin.foldl_succ_last]
    exact congrArg (layout A (m + 2)) ((layout A (m + 1)).symm_apply_apply _)

/-- The addresses depend only on `w` and `A r`. -/
theorem accessPattern_rounds : accessPattern (rounds A) T (pack (y, r, w)) = addresses (hash A r) w :=
  funext fun ℓ => (congrArg addr (state_rounds A T y r w ℓ ℓ.2.le)).trans (addr_layout ..)

/-- What pass `h` of the cipher does to `y`, when it reads the addresses `c`. -/
def cipherPass (c : Fin 2 → Spot σ → F2) (h : Fin 2) : Str σ.b → Str σ.b :=
  combineAll (operation σ.b_pos h) fun i => T (table (h, spot.symm i)) fun _ => c h (spot.symm i)

/-- The cipher makes its two passes over `y`, and adds `A r` to both vectors `w`. -/
theorem encrypt_rounds (k : Key σ.params) : encrypt (rounds A) k (pack (y, r, w)) =
    let pass := cipherPass k.1 (address (hash A r) w)
    pack (pass 1 (pass 0 y), r, shift (hash A r) 2 w) := by
  have output (y : Str σ.b) : layout A (2 * σ.M + 1) (y, r, w) = pack (y, r, shift (hash A r) 2 w) := by
    rw [layout, stage, dite_eq_right (by omega), min_eq_right (by have := σ.M_pos; omega)]
    exact toFront_zero _ (pack (y, r, shift (hash A r) 2 w))
  have halves (f : Str σ.b → Fin (2 * σ.M) → Str σ.b) : Fin.foldl (2 * σ.M) f y =
      Fin.foldl σ.M (fun y i => f y (table (1, spot.symm i)))
        (Fin.foldl σ.M (fun y i => f y (table (0, spot.symm i))) y) := by
    have number (h : Fin 2) (i : Fin σ.M) : (table (h, spot.symm i)).val = i + σ.M * h :=
      congrArg (fun i : Fin σ.M => i.val + σ.M * h) (spot.apply_symm_apply i)
    rw [Fin.foldl_congr (two_mul σ.M), Fin.foldl_add]
    exact congrArg₂ (fun g g' => Fin.foldl σ.M g (Fin.foldl σ.M g' y))
      (funext₂ fun y i => congrArg (f y) (Fin.ext (by simp [number])))
      (funext₂ fun y i => congrArg (f y) (Fin.ext (by simp [number])))
  refine (state_rounds A k.1 y r w _ le_rfl).trans ?_
  rw [output, halves]
  simp only [cipherPass, combineAll, Fin.castLE_refl, Equiv.symm_apply_apply]
  unfold addresses
  simp only [Equiv.symm_apply_apply]

end WhiteBox.Lattice
