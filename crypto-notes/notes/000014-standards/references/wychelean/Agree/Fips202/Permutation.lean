import Agree.Bytes
import Standards.Fips202.Lemmas
import Wychelean.Permutations.Keccak.Basic

/-! FIPS 202, section 3, at all seven widths. Their lanes and strings are `BitVec`, bit 0 the least significant. -/
namespace Agree.Fips202
open Standards Standards.Fips202
open Wychelean.Permutations

instance (width : Keccak.Width) : Width (Keccak.b width) := ⟨by cases width <;> decide⟩

variable {width : Keccak.Width}

/-- Table 1. -/
theorem w_eq (width : Keccak.Width) : w (Keccak.b width) = Keccak.w width := by cases width <;> rfl
theorem l_eq (width : Keccak.Width) : l (Keccak.b width) = width.ℓ := by cases width <;> rfl

/-- The state array that lanes stand for. -/
def array (A : Keccak.State width) : StateArray (Keccak.b width) :=
  Standards.Fips202.array fun x y z => A[x][y].getLsbD z

theorem get_array (A : Keccak.State width) (x y : Fin 5) (z : Fin (w (Keccak.b width))) :
    (array A)[x][y][z] = A[x][y].getLsbD z := Standards.Fips202.get_array ..

theorem array_ofFn (f : Fin 5 → Fin 5 → Keccak.Lane width) {A : StateArray (Keccak.b width)}
    (h : ∀ x y (z : Fin (w (Keccak.b width))), z < Keccak.w width → (f x y).getLsbD z = A[x][y][z]) :
    array (.ofFn fun x => .ofFn fun y => f x y) = A :=
  StateArray.ext fun x y z => by rw [get_array, ← h x y z (w_eq width ▸ z.isLt)]; simp

/-- 3.1.2, for every string. -/
theorem vecToState (S : BitVec (Keccak.b width)) : array (Keccak.vecToState S) = toStateArray (bitsLsb S) :=
  array_ofFn _ fun x y z hz => by
    rw [toStateArray, Standards.Fips202.get_array]; simp [hz, ← BitVec.getLsbD_eq_getElem]

/-- 3.1.3, for every state. -/
theorem stateToVec (A : Keccak.State width) : bitsLsb (Keccak.stateToVec A) = toBitString (array A) := by
  ext i h
  have hw : 0 < Keccak.w width := Nat.two_pow_pos _
  have : i / Keccak.w width < 25 := (Nat.div_lt_iff_lt_mul hw).2 h
  rw [getElem_toBitString _ ⟨i / Keccak.w width % 5, by omega⟩ ⟨i / Keccak.w width / 5, by omega⟩
    ⟨i % Keccak.w width, (w_eq width).symm ▸ Nat.mod_lt _ hw⟩ i (by simp [Nat.div_add_mod]), get_array,
    Keccak.stateToVec, ofBitsLE]
  simp

theorem getLsbD_rot (v : Keccak.Lane width) (k : Nat) (z : Fin (w (Keccak.b width))) :
    (v.rotateLeft k).getLsbD z = v.getLsbD (((z : Int) - k) mod w (Keccak.b width)) := by
  have hz : z < Keccak.w width := w_eq width ▸ z.isLt
  have := Nat.mod_lt k (Nat.zero_lt_of_lt hz)
  rw [BitVec.getLsbD_rotateLeft, val_mod, ← Int.sub_emod_emod, ← Int.natCast_emod]
  simp only [w_eq]
  by_cases h : z < k % Keccak.w width
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega), if_yes h]; congr 1; omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega), if_no h, decide_eq_true hz, Bool.true_and]; congr 1; omega

/-- Algorithm 1, for every state. -/
theorem theta (A : Keccak.State width) : array (Keccak.θ A) = θ (array A) :=
  array_ofFn _ fun x y z _ => by
    have e1 : ∀ x : Fin 5, (x - 1) mod 5 = x - 1 := by decide
    have e2 : ∀ x : Fin 5, (x + 1) mod 5 = x + 1 := by decide
    rw [θ, Standards.Fips202.get_array]
    simp only [get_array, e1, e2]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, BitVec.getLsbD_xor, getLsbD_rot]
    rfl

/-- Table 2. -/
theorem offsets : ∀ x y : Fin 5, Keccak.ρ.Offsets[x][y] = offset x y := by decide +kernel

/-- Algorithm 2, for every state. -/
theorem rho (A : Keccak.State width) : array (Keccak.ρ A) = ρ (array A) :=
  array_ofFn _ fun x y z _ => by rw [get_ρ, get_array, getLsbD_rot, offsets]

/-- Algorithm 3, for every state. -/
theorem pi (A : Keccak.State width) : array (Keccak.π A) = π (array A) :=
  array_ofFn _ fun x y z _ => by
    have e : ∀ x y : Fin 5, (x + 3 * y) mod 5 = x + 3 * y := by decide
    rw [π, Standards.Fips202.get_array, get_array, e]

/-- Algorithm 4, for every state. -/
theorem chi (A : Keccak.State width) : array (Keccak.χ A) = χ (array A) :=
  array_ofFn _ fun x y z hz => by
    have e1 : ∀ x : Fin 5, (x + 1) mod 5 = x + 1 := by decide
    have e2 : ∀ x : Fin 5, (x + 2) mod 5 = x + 2 := by decide
    rw [χ, Standards.Fips202.get_array, get_array, get_array, get_array, e1, e2]
    simp [hz]

/-- Algorithm 5, for every integer: their register. -/
theorem lfsr (t : Int) : Keccak.rc.lfsr t = Standards.Fips202.rc t := by
  have e : ∀ t : Fin 255, Keccak.rc.lfsr t = Standards.Fips202.rc t := by decide +kernel
  have h : ((t mod 255 : Fin 255) : Int) % 255 = t % 255 := by rw [val_mod]; omega
  have h' : ((t mod 255 : Fin 255) : Int) mod 255 = t mod 255 := Fin.ext (congrArg Int.toNat h)
  simpa only [Keccak.rc.lfsr, Standards.Fips202.rc, h, h'] using e (t mod 255)

/-- Algorithm 5, for every integer: their table of one period. -/
theorem rc (t : Int) : Keccak.rc t = Standards.Fips202.rc t := by
  have h : ((t % 255).toNat : Int) % 255 = t % 255 := by omega
  rw [← lfsr]; simp only [Keccak.rc, Keccak.rc.period, Vector.getElem_ofFn, Keccak.rc.lfsr, h]

theorem RC (ir : Int) (z : Nat) (hz : z < Keccak.w width) :
    (Keccak.ι.RC width ir).getLsbD z = Standards.Fips202.RC (Keccak.b width) ir z := by
  simp only [Keccak.ι.RC, Standards.Fips202.RC, l_eq, rc]
  cases width <;> simp [List.range', List.range_succ] <;> grind

/-- Algorithm 6, for every state and every integer as round index. -/
theorem iota (A : Keccak.State width) (ir : Int) : array (Keccak.ι ir A) = ι (array A) ir :=
  array_ofFn _ fun x y z hz => by
    rw [get_ι, get_array, ← RC ir z hz]
    split
    · exact BitVec.getLsbD_xor ..
    · rfl

/-- 3.3, for every state and every integer as round index. -/
theorem rnd (A : Keccak.State width) (ir : Int) : array (Keccak.Rnd A ir) = Rnd (array A) ir := by
  simp only [Keccak.Rnd, Function.comp, iota, chi, pi, rho, theta, Rnd]

/-- Algorithm 7, at every width and for every number of rounds. -/
theorem keccak_p (width : Keccak.Width) (nr : Nat) (S : BitVec (Keccak.b width)) :
    bitsLsb (Keccak.keccak_p width nr S) = KECCAK_p (Keccak.b width) nr (bitsLsb S) := by
  have r : fromTo (12 + 2 * l (Keccak.b width) - nr) (12 + 2 * l (Keccak.b width) - 1) =
      (List.finRange nr).map fun j : Fin nr => Keccak.roundIndex width nr j :=
    List.ext_getElem (by simp [fromTo]; omega) fun _ _ _ => by simp [fromTo, Keccak.roundIndex, l_eq]
  rw [KECCAK_p_eq, r, List.foldl_map, ← vecToState, Keccak.keccak_p, stateToVec, Fin.foldl_eq_finRange_foldl,
    List.foldl_hom array (g₁ := fun A (j : Fin nr) => Keccak.Rnd A (Keccak.roundIndex width nr j))
      fun A _ => (rnd A _).symm]

/-- 3.4, at every width. -/
theorem keccak_f (width : Keccak.Width) (S : BitVec (Keccak.b width)) :
    bitsLsb (Keccak.keccak_f width S) = KECCAK_f (Keccak.b width) (bitsLsb S) := by
  rw [Keccak.keccak_f, keccak_p, KECCAK_f, l_eq]

end Agree.Fips202
