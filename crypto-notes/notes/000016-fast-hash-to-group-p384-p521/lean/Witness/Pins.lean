import Spec.Distance
import Spec.Points
import Theorems.Domain
import Witness.Cases

/-! # Values of the definitions that are not executable -/
namespace HashToGroup.Pins
open Standards Small

/-! ## Curves and points -/

instance : GF.OddPrime 7 := ⟨by decide, by decide⟩
instance : GF.OddPrime 19 := ⟨by decide, by decide⟩
instance : GF.OddPrime 23 := ⟨by decide, by decide⟩
instance : GF.OddPrime 31 := ⟨by decide, by decide⟩

variable {p : ℕ} [NeZero p] [GF.OddPrime p]

instance (E : Weierstrass (GF p)) : DecidablePred E.OnCurve
  | none => isTrue trivial
  | some _ => inferInstanceAs (Decidable (_ = _))

theorem N_eq (E : Weierstrass (GF p)) : N E = Curve.card (K := .prime p) ⟨E.a, E.b⟩ := Curve.card_eq (K := .prime p) ⟨E.a, E.b⟩

theorem trace : τ (curve 7 1) = 3 ∧ τ (curve 7 6) = -3 ∧ τ (curve 23 15) = 7 ∧ τ (curve 23 8) = -7 ∧ τ (curve 31 6) = -9 := by
  simp only [τ, N_eq]; decide +kernel

theorem admissible (b : ℕ) (h : 4 * (-3) ^ 3 + 27 * GF.ofNat p b ^ 2 ≠ 0 := by decide +kernel)
    (odd : Odd (Curve.card (K := .prime p) ⟨-3, .ofNat p b⟩) := by decide +kernel) (p_mod : p % 8 = 7 := by decide) :
    Admissible (curve p b) :=
  { two := GF.two_ne_zero', disc := h, a_eq := rfl, odd_order := by rwa [N_eq], p_mod }

instance positive : Admissible (curve 23 15) :=
  { two := by decide, disc := by decide +kernel, a_eq := by decide, odd_order := by rw [N_eq]; decide +kernel, p_mod := by decide }
instance negative : Admissible (curve 23 8) := admissible 8
instance least : Admissible (curve 7 1) := admissible 1
instance fifteen : Admissible (curve 31 6) := admissible 6

/-- Each condition excludes a curve that meets the others. -/
theorem not_admissible : ¬Admissible (curve 23 4) ∧ ¬Admissible (curve 19 3) ∧ ¬Admissible (p := 23) ⟨1, 4⟩ ∧
    ¬Admissible (curve 23 2) :=
  ⟨fun h => absurd h.odd_order (by simp only [N_eq]; decide +kernel), fun h => absurd h.p_mod (by decide),
    fun h => absurd h.a_eq (by decide), fun h => absurd h.disc (by decide +kernel)⟩

instance : GF.OddPrime 3 := ⟨by decide, by decide⟩
instance : GF.OddPrime 13 := ⟨by decide, by decide⟩

theorem oddOrder : OddOrder (curve 19 3) :=
  { two := by decide, disc := by decide +kernel, a_eq := by decide, odd_order := by rw [N_eq]; decide +kernel,
    p_mod := by decide, three_lt := by decide }

theorem not_oddOrder : ¬OddOrder (curve 23 4) ∧ ¬OddOrder (curve 13 1) ∧ ¬OddOrder (p := 23) ⟨1, 4⟩ ∧ ¬OddOrder (curve 3 1) :=
  ⟨fun h => absurd h.odd_order (by simp only [N_eq]; decide +kernel), fun h => absurd h.p_mod (by decide),
    fun h => absurd h.a_eq (by decide), fun h => absurd h.three_lt (by decide)⟩

def P : (curve 23 15).Point := ⟨some (11, 18), by decide +kernel⟩

theorem represents :
    Represents _ (22, 13, 2) P ∧ ¬Represents _ (21, 13, 2) P ∧ ¬Represents _ (22, 12, 2) P ∧ ¬Represents _ (0, 0, 0) P ∧
    Represents (curve 23 15) (0, 5, 0) 0 ∧ ¬Represents (curve 23 15) (1, 5, 0) 0 ∧
    ¬Represents (curve 23 15) (0, 0, 0) 0 ∧ ¬Represents (curve 23 15) (0, 5, 1) 0 := by
  show Represents _ _ ⟨_, _⟩ ∧ ¬Represents _ _ ⟨_, _⟩ ∧ ¬Represents _ _ ⟨_, _⟩ ∧ ¬Represents _ _ ⟨_, _⟩ ∧
    Represents _ _ ⟨none, _⟩ ∧ ¬Represents _ _ ⟨none, _⟩ ∧ ¬Represents _ _ ⟨none, _⟩ ∧ ¬Represents _ _ ⟨none, _⟩
  simp only [Represents]; decide +kernel

theorem point_val (E : Weierstrass (GF p)) (T) : (point E T).1 = if E.OnCurve (affine T) then affine T else none := by
  unfold point toPoint; split <;> simp [*, Weierstrass.Point.val_zero]

theorem points : (point (curve 23 15) (22, 13, 2)).1 = some (11, 18) ∧ (point (curve 23 15) (21, 13, 2)).1 = none ∧
    (onPairs (curve 31 6) (8, 25)).1 = some (2, 15) ∧ (onBytes (curve 31 6) 1 #v[0xa3, 0x5e]).1 = some (2, 15) ∧
    (FourthRoot.onPairs (curve 31 6) (16, 7)).1 = some (2, 15) ∧
    (FourthRoot.onBytes (curve 31 6) 1 #v[0xb0, 0x47]).1 = some (2, 15) := by
  simp only [onPairs, onBytes, FourthRoot.onPairs, FourthRoot.onBytes, point_val]; decide +kernel

/-! ## Distributions -/

def isZero (a : Fin 3) : Bool := a = 0
def try₀ (ω : Fin 3) : Option Bool := if ω = 0 then none else some (ω = 1)

theorem distance_pure : distance (PMF.pure 0) (uniform (Fin 3)) = 2 / 3 := by
  simp [distance, Fin.sum_univ_three]; norm_num [abs_of_pos] <;> decide

theorem bias_isZero : bias isZero = 1 / 6 := by
  simp [bias, distance, isZero, PMF.map_apply, Fin.sum_univ_three, ENNReal.toReal_add]; norm_num [abs_of_pos] <;> decide

theorem preimages_isZero : preimages isZero true = 1 ∧ preimages isZero false = 2 := by
  simp only [preimages, Set.ncard_eq_toFinset_card', Set.toFinset_setOf]; decide

theorem collisions_isZero : collisions isZero = 5 := by
  simp only [collisions, Set.ncard_eq_toFinset_card', Set.toFinset_setOf]; decide

theorem success_try : success try₀ = 2 / 3 := by
  simp [success, try₀, PMF.map_apply, Fin.sum_univ_three, ENNReal.toReal_add]; norm_num <;> decide

theorem exact_all : Exact try₀ {a | a = a} := by
  simp only [Exact, ExistsUnique, Set.mem_setOf_eq]; decide

theorem exact_some : Exact (fun ω => (try₀ ω).filter id) {a | a = true} := by
  simp only [Exact, ExistsUnique, Set.mem_setOf_eq]; decide

/-- An output outside the set, a missed element and a repeated one are refused. -/
theorem not_exact : ¬Exact try₀ {a | a = true} ∧ ¬Exact (fun ω => (try₀ ω).filter id) {a | a = a} ∧
    ¬Exact (fun ω => some (isZero ω)) {a | a = a} := by
  simp only [Exact, ExistsUnique, Set.mem_setOf_eq]; decide

theorem inverseBias_try : inverseBias (fun (_ : Unit) ω => try₀ ω) = 1 / 3 := by
  simp [inverseBias, distance, try₀, PMF.map_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num [abs_of_pos] <;> decide

theorem pads : (List.finRange _ : List (Pad 23 1)).length = 8 ∧ (List.finRange _ : List (Pad 251 1)).length = 1 := by
  decide +kernel

end HashToGroup.Pins
