import KeysThatCompose.Background.Groups
import Shared.Algebra.Groups.Alternating

/-! # Even keys in polynomial time -/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography Equiv

section
variable {n : ℕ}

/-- The cycle of three letters, as an even key. It is the identity if two of the letters are equal. -/
def evenCycle (x y z : Fin n) : EvenKey n :=
  if h : x ≠ y ∧ y ≠ z then ⟨swap x y * swap y z, Perm.mem_alternatingGroup.2 (by simp [h.1, h.2])⟩ else 1

theorem coe_evenCycle {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) : (evenCycle x y z).1 = Perm.threeCycle x y z := by
  rw [evenCycle, dite_eq_left ⟨hxy, hyz⟩, Perm.threeCycle]

theorem conj_evenCycle (g : EvenKey n) (x y z : Fin n) :
    g * evenCycle x y z * g⁻¹ = evenCycle (g.1 x) (g.1 y) (g.1 z) := by
  simp only [evenCycle, g.1.injective.ne_iff]
  split_ifs
  · exact Subtype.ext (Perm.conj_threeCycle g.1 x y z)
  · simp

theorem one_lt_of_odd {g : Key n} (odd : Perm.sign g ≠ 1) : 1 < n := by
  by_contra few
  exact odd ((congrArg _ (Equiv.ext fun x => Fin.ext (by omega))).trans Perm.sign_one)

/-- An odd key is made even by swapping the first two letters. -/
def makeEven (g : Key n) : EvenKey n :=
  if h : Perm.sign g = 1 then ⟨g, Perm.mem_alternatingGroup.2 h⟩
  else ⟨g * swap ⟨0, Nat.zero_lt_of_lt (one_lt_of_odd h)⟩ ⟨1, one_lt_of_odd h⟩,
    Perm.mem_alternatingGroup.2 (by simp [(Int.units_eq_one_or _).resolve_left h])⟩

theorem makeEven_mul (h : EvenKey n) (g : Key n) : makeEven (h.1 * g) = h * makeEven g := by
  simp only [makeEven, map_mul, Perm.mem_alternatingGroup.1 h.2, one_mul]
  split_ifs <;> rfl

theorem law_makeEven : law (makeEven (n := n)) = unif (EvenKey n) :=
  law_eq_unif_of_symm fun h h' => ⟨Equiv.mulLeft (h * h'⁻¹).1, fun g => by
    rw [coe_mulLeft, makeEven_mul, mul_assoc, mul_eq_left, inv_mul_eq_one, eq_comm]⟩

end

variable {α : Type} {e : α → Complexity.Tree} {n : α → ℕ} {g : ∀ a, Key (n a)}

@[ptime] theorem ptime_permSupport (hn : PTime e n) (hg : PTime e g) : PTime e fun a => (g a).support :=
  PTime.congr (f := fun a => Finset.univ.filter fun x => g a x ≠ x) (by ptime) fun _ => Finset.ext fun _ => by simp

/-- The sign is the determinant of the permutation matrix, which may be computed modulo 3. -/
theorem pdec_even (hn : PTime e n) (hg : PTime e g) : PDec e fun a => Perm.sign (g a) = 1 := by
  refine PDec.congr (p := fun a => (Matrix.of fun x y => if g a x = y then (1 : ZMod 3) else 0).det = 1) (by polytime)
    fun a => ?_
  rw [show (Matrix.of fun x y => if g a x = y then (1 : ZMod 3) else 0) = Matrix.submatrix 1 (g a) id from rfl,
    Matrix.det_permute, Matrix.det_one]
  rcases Int.units_eq_one_or (Perm.sign (g a)) with sign | sign <;> rw [sign] <;> decide

@[ptime] theorem pgroup_evenKey (hn : PTime e n) : PGroup e fun a => {g // g ∈ alternatingGroup (Fin (n a))} :=
  (PGroup.perm (.fin hn)).subgroup _

@[ptime] theorem ptime_evenCycle {x y z : ∀ a, Fin (n a)} (hn : PTime e n) (hx : PTime e x) (hy : PTime e y)
    (hz : PTime e z) : PTime e fun a => evenCycle (x a) (y a) (z a) := by
  unfold evenCycle
  ptime

theorem ptime_makeEven (hn : PTime e n) (hg : PTime e g) : PTime e fun a => makeEven (g a) :=
  .dite (pdec_even hn hg) (by ptime) (by ptime)

@[ptime] theorem puniform_evenKey (hn : PTime e n) : PUniform e fun a => {g // g ∈ alternatingGroup (Fin (n a))} :=
  ⟨inferInstance, inferInstance, (PApprox.law (f := fun a => makeEven (n := n a)) (.perm hn)
    (ptime_makeEven hn.weaken .var)).congr fun _ => law_makeEven.symm⟩

end KeysThatCompose
