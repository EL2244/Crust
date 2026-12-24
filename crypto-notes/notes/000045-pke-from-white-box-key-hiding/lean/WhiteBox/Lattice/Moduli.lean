import WhiteBox.Lattice.Words

/-!
# The moduli of Section 9.2

LWE is taken modulo `Q = q 0 * q 1`, and pass `h = 0, 1` of the cipher works modulo `q h = 2 ^ b - h`. All three moduli are
so close to powers of two that uniform strings can replace uniform residues. So an entry of the public matrix takes `2b`
coins here, where the paper has `2b + t`.
-/

noncomputable section
namespace WhiteBox.Lattice
open Complexity Cryptography

/-- The secret has `d` coordinates, a word has `b` bits, and the input `r` has `N` bits. The paper takes `d = t`. -/
structure Sizes where
  (d b N : ℕ)
  d_pos : 0 < d
  b_pos : 0 < b

namespace Sizes
variable (σ : Sizes) (h : Fin 2)

instance : NeZero σ.d := ⟨σ.d_pos.ne'⟩
instance : NeZero σ.b := ⟨σ.b_pos.ne'⟩

/-- The modulus of pass `h`. -/
def q : ℕ := 2 ^ σ.b - h

/-- The modulus of LWE. -/
def Q : ℕ := σ.q 0 * σ.q 1

instance : NeZero (σ.q h) := ⟨by have := Nat.one_lt_two_pow σ.b_pos.ne'; unfold q; omega⟩
instance : NeZero σ.Q := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩

theorem q_zero : σ.q 0 = σ.q 1 + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm

theorem q_le : σ.q h ≤ 2 ^ σ.b := Nat.sub_le ..

theorem Q_le : σ.Q ≤ 2 ^ (σ.b + σ.b) := (Nat.mul_le_mul (σ.q_le 0) (σ.q_le 1)).trans (pow_add ..).ge

theorem cast_q : (σ.q h : ℝ) = 2 ^ σ.b - h.val := by
  rw [q, Nat.cast_sub (Nat.le_of_lt_succ h.2 |>.trans Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_two]

/-- What it costs, at most, to replace one of our arrays of uniform residues by uniform strings. -/
def slack : ℝ := ((σ.N + 8 * σ.b) * σ.d : ℕ) / 2 ^ σ.b

theorem le_slack {m : ℕ} (few : m ≤ σ.N * σ.d + 8 * (σ.d * σ.b)) : m * (1 / 2 ^ σ.b) ≤ σ.slack := by
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (few.trans_eq (by ring))) (by positivity)

theorem slack_nonneg : 0 ≤ σ.slack := by simpa using σ.le_slack (Nat.zero_le _)

end Sizes

variable {σ : Sizes} {ι : Type} {m : ℕ}

/-! ## A residue modulo `Q` is one residue for each pass -/

/-- The two moduli differ by 1, so the Chinese remainder theorem applies. -/
def Sizes.remainders (σ : Sizes) : ZMod σ.Q ≃+* ∀ h, ZMod (σ.q h) :=
  have coprime : (σ.q 0).Coprime (σ.q 1) := by simp [σ.q_zero]
  (ZMod.chineseRemainder coprime).trans (RingEquiv.piFinTwo fun h => ZMod (σ.q h)).symm

/-- Reduction modulo `q h`. -/
def reduce (h : Fin 2) : ZMod σ.Q →+* ZMod (σ.q h) := (Pi.evalRingHom _ h).comp σ.remainders.toRingHom

theorem reduce_eq (h : Fin 2) (z : ZMod σ.Q) : reduce h z = z.val := by
  rw [← map_natCast (reduce h), ZMod.natCast_zmod_val]

/-- The number with the given residues. -/
def lift (x : ∀ h, ZMod (σ.q h)) : ZMod σ.Q := σ.remainders.symm x

theorem lift_reduce (z : ZMod σ.Q) : lift (reduce · z) = z := σ.remainders.symm_apply_apply z

theorem reduce_lift (x : ∀ h, ZMod (σ.q h)) (h : Fin 2) : reduce h (lift x) = x h :=
  congrFun (σ.remainders.apply_symm_apply x) h

/-- The formula by which the reduction to LWE computes `lift`. -/
theorem lift_eq (x : ∀ h, ZMod (σ.q h)) : lift x = (σ.q 0 * (x 1).val : ℕ) - ((x 0).val * σ.q 1 : ℕ) := by
  rw [← reduce_lift x 0, ← reduce_lift x 1]
  simp only [reduce_eq, ZMod.val_natCast]
  rw [← Nat.mul_mod_mul_left, ← Nat.mul_mod_mul_right, ← Sizes.Q, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul,
    Nat.cast_mul, ZMod.natCast_zmod_val, σ.q_zero, Nat.cast_succ]
  ring

/-! ## Arrays for both passes -/

/-- For each pass, an array of residues. -/
abbrev Residues (σ : Sizes) (ι : Type) : Type := ∀ h : Fin 2, ι → ZMod (σ.q h)

/-- For each pass, an array of words. -/
abbrev Words (σ : Sizes) (ι : Type) : Type := Fin 2 → ι → Str σ.b

def toWords (x : Residues σ ι) : Words σ ι := fun h i => toWord σ.b (x h i)

def residues (y : Words σ ι) : Residues σ ι := fun h i => residue (σ.q h) (y h i)

@[simp] theorem residues_toWords (x : Residues σ ι) : residues (toWords x) = x :=
  funext₂ fun h _ => residue_toWord (σ.q_le h) _

theorem close_toWords [Fintype ι] (few : Fintype.card ι ≤ 4 * (σ.d * σ.b)) :
    Close σ.slack (law (toWords : Residues σ ι → _)) (unif _) := by
  have one (h : Fin 2) : Close (1 / 2 ^ σ.b) (law (toWord σ.b : ZMod (σ.q h) → _)) (unif _) := by
    have : (h.val : ℝ) ≤ 1 := Nat.cast_le_one.2 (Nat.le_of_lt_succ h.2)
    refine close_toWord (σ.q_le h) (by positivity) ?_
    rw [σ.cast_q, sub_mul, one_div_mul_cancel (by positivity)]
    linarith
  refine (close_table fun h => close_table fun _ : ι => one h).mono ?_
  rw [← mul_assoc, ← Nat.cast_mul, Fintype.card_fin]
  exact σ.le_slack (by omega)

theorem close_residues [Fintype ι] (few : Fintype.card ι ≤ 4 * (σ.d * σ.b)) :
    Close σ.slack (law (residues : Words σ ι → _)) (unif _) := close_read (close_toWords few) residues_toWords

/-- Uniform words are rarely `∞`. -/
theorem pr_not_toWords [Fintype ι] (few : Fintype.card ι ≤ 4 * (σ.d * σ.b)) :
    ((unif (Words σ ι)).pr fun y => ¬∃ x, toWords x = y) ≤ σ.slack := by
  have never : ((law (toWords : Residues σ ι → _)).pr fun y => ¬∃ x, toWords x = y) = 0 :=
    Law.pr_eq_zero_iff.2 fun _ mem => not_not.2 (mem_support_law.1 mem)
  exact ((close_toWords few).symm.pr_le _).trans_eq (by rw [never, zero_add])

/-! ## Vectors and matrices modulo `Q` -/

/-- A vector is written with `2b` bits for each entry. -/
def writeVector (z : Fin m → ZMod σ.Q) : Str (m * (σ.b + σ.b)) := (blocks _ _).symm fun i => toWord _ (z i)

def readVector (x : Str (m * (σ.b + σ.b))) : Fin m → ZMod σ.Q := fun i => residue σ.Q (blocks _ _ x i)

@[simp] theorem readVector_writeVector (z : Fin m → ZMod σ.Q) : readVector (writeVector z) = z :=
  funext fun i => by rw [readVector, writeVector, LinearEquiv.apply_symm_apply, residue_toWord σ.Q_le]

private theorem close_glued {X : Type} [Finite X] [Nonempty X] {n : ℕ} {f : X → Str n} {ε : ℝ}
    (h : Close ε (law f) (unif _)) :
    Close (m * ε) (law fun x : Fin m → X => (blocks m n).symm fun i => f (x i)) (unif _) := by
  have glued := (close_table fun _ : Fin m => h).map (blocks m n).symm
  rwa [Fintype.card_fin, unif_map, law_bijective (blocks m n).symm.bijective] at glued

theorem close_writeVector : Close (m * (1 / 2 ^ σ.b)) (law (writeVector : (Fin m → ZMod σ.Q) → _)) (unif _) :=
  close_glued <| close_toWord σ.Q_le (by positivity) <| le_of_eq <| by
    rw [Sizes.Q, Nat.cast_mul, σ.cast_q, σ.cast_q, pow_add, Fin.val_zero, Fin.val_one]
    push_cast
    field_simp
    ring

theorem close_readVector : Close σ.slack (law (readVector : _ → Fin σ.d → ZMod σ.Q)) (unif _) :=
  (close_read close_writeVector readVector_writeVector).mono
    (σ.le_slack (by have := Nat.le_mul_of_pos_right σ.d σ.b_pos; omega))

/-- The public matrix has one row for each bit of `r`. It is the transpose of the paper's `A`. -/
abbrev Rows (σ : Sizes) : Type := Fin σ.N → Fin σ.d → ZMod σ.Q

/-- The public coins `ρ₀`. -/
abbrev PublicCoins (σ : Sizes) : Type := Str (σ.N * (σ.d * (σ.b + σ.b)))

def writeMatrix (A : Rows σ) : PublicCoins σ := (blocks _ _).symm fun i => writeVector (A i)

def readMatrix (ρ₀ : PublicCoins σ) : Rows σ := fun i => readVector (blocks _ _ ρ₀ i)

@[simp] theorem readMatrix_writeMatrix (A : Rows σ) : readMatrix (writeMatrix A) = A :=
  funext fun i => by rw [readMatrix, writeMatrix, LinearEquiv.apply_symm_apply, readVector_writeVector]

theorem close_writeMatrix : Close σ.slack (law (writeMatrix (σ := σ))) (unif _) :=
  (close_glued close_writeVector).mono (by rw [← mul_assoc, ← Nat.cast_mul]; exact σ.le_slack (Nat.le_add_right ..))

end WhiteBox.Lattice
