import LossyFunctions.OneShot.Circuits.Gates
import Shared.Complexity.Circuit.Gates

/-!
# A classical circuit inside a quantum one

Bennett's method, as a function from descriptions to descriptions. The input is at the offset `src`, and everything from
`base` on is zero. The circuit's gates are computed there, after two bits for the constants. Its outputs are used, and
the gates are erased.
-/

noncomputable section
namespace LossyFunctions.OneShot
open Complexity Cryptography Function Matrix Shared.Quantum

variable {q a b s : ℕ} (src base : ℕ) (C : Gates (Fin a) (Fin b) s)

/-- Where a wire is kept. -/
def wirePlace (v : Fin a ⊕ F2 ⊕ Fin s) : ℕ :=
  v.elim (fun j => src + j.val) (Sum.elim (fun c => if c = 1 then base + 1 else base) fun g => base + 2 + g.val)

/-- Where the gate `g` reads a wire. A gate that reads itself reads zero. -/
def source (g : Fin s) (v : Fin a ⊕ F2 ⊕ Fin s) : ℕ :=
  if wirePlace src base v = base + 2 + g then base else wirePlace src base v

/-- A gate is a sum of four monomials. -/
def gateCode (g : Fin s) : QuantumCode :=
  let x := source src base g (C.left g)
  let y := source src base g (C.right g)
  addProduct (C.op g 0 0) (base + 1) (base + 1) (base + 2 + g) ++
    addProduct (C.op g 0 0 + C.op g 1 0) x x (base + 2 + g) ++
    addProduct (C.op g 0 0 + C.op g 0 1) y y (base + 2 + g) ++
    addProduct (C.op g 0 0 + C.op g 1 0 + C.op g 0 1 + C.op g 1 1) x y (base + 2 + g)

/-- Computes all the gates. -/
def compute : QuantumCode := [(0, [base + 1])] ++ (List.finRange s).flatMap fun g => gateCode src base C g

/-- Adds the output of `C` to the register at the offset `dst`. -/
def addOutput (dst : ℕ) : QuantumCode :=
  compute src base C ++
    ((List.finRange b).flatMap fun j =>
      addProduct 1 (wirePlace src base (C.out j)) (wirePlace src base (C.out j)) (dst + j)) ++
    (compute src base C).reverse

/-- Multiplies by `i` if the output of `C` is 1. -/
def phaseIf (C : Gates (Fin a) (Fin 1) s) : QuantumCode :=
  compute src base C ++ [(6, [wirePlace src base (C.out 0)])] ++ (compute src base C).reverse

/-- The row `z` holds the input `x`, and has room for `s` gates. -/
structure Ready (q s : ℕ) (z : ℕ → F2) (x : Str a) : Prop where
  input : ∀ j : Fin a, z (src + j) = x j
  blank : ∀ j, base ≤ j → z j = 0
  below : src + a ≤ base
  room : base + 2 + s ≤ q

/-- What has been written after `m` gates. -/
def scratch (x : Str a) (m : ℕ) : ℕ → F2 := Pi.single (base + 1) 1 + place (base + 2) (fit m (C.value x))

variable {src base C} {z : ℕ → F2} {x : Str a}

theorem wirePlace_range (v : Fin a ⊕ F2 ⊕ Fin s) :
    src ≤ wirePlace src base v ∧ wirePlace src base v < src + a ∨
      base ≤ wirePlace src base v ∧ wirePlace src base v < base + 2 + s := by
  rcases v with j | c | g <;> simp only [wirePlace, Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;> omega

theorem Ready.wire (h : Ready src base q s z x) (m : ℕ) (v : Fin a ⊕ F2 ⊕ Fin s) :
    (z + scratch base C x m) (wirePlace src base v) =
      v.elim x (Sum.elim id fun g => if g.val < m then C.value x g else 0) := by
  have := h.below
  rcases v with j | c | g <;> simp only [wirePlace, scratch, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.single_apply]
  · rw [h.input, ite_eq_right (by omega), place_outside _ (by omega), add_zero, add_zero]
  · rcases F2.eq_zero_or_one c with rfl | rfl <;> simp [h.blank, place_outside]
  · rw [h.blank _ (by omega), ite_eq_right (by omega)]
    simp [place, fit]

theorem Ready.act_compute (h : Ready src base q s z x) :
    act q (compute src base C) *ᵥ basis q z = basis q (z + scratch base C x s) := by
  have := h.below
  have := h.room
  rw [compute, act_append, act_not _ (by omega)]
  refine Eq.trans (by simp [scratch]) (act_flatMap (code := fun g => gateCode src base C g)
    (fun m => basis q (z + scratch base C x m)) fun g => ?_)
  have fine (v : Fin a ⊕ F2 ⊕ Fin s) : source src base g v < q ∧ source src base g v ≠ base + 2 + g := by
    have := wirePlace_range (src := src) (base := base) v
    unfold source
    split_ifs <;> omega
  have reads (v : Fin a ⊕ F2 ⊕ Fin s) :
      (z + scratch base C x g) (source src base g v) = Gates.read x (C.value x) g v := by
    refine Eq.trans ?_ (h.wire (C := C) g v)
    unfold source
    split_ifs with self
    · rw [self]
      exact (h.wire g (.inr (.inl 0))).trans ((h.wire (C := C) g (.inr (.inr g))).trans (by simp)).symm
    · rfl
  have one : (z + scratch base C x g) (base + 1) = 1 := h.wire g (.inr (.inl 1))
  have term (c d : F2) {i j : ℕ} (hi : i < q ∧ i ≠ base + 2 + g) (hj : j < q ∧ j ≠ base + 2 + g) (w : ℕ → F2) :
      act q (addProduct c i j (base + 2 + g)) *ᵥ basis q (w + Pi.single (base + 2 + g) d) =
        basis q (w + Pi.single (base + 2 + g) (d + c * (w i * w j))) := by
    rw [act_addProduct c hi hj (by omega), Pi.single_add, add_assoc w]
    simp only [Pi.add_apply, Pi.single_eq_of_ne hi.2, Pi.single_eq_of_ne hj.2, add_zero]
  have start : basis q (z + scratch base C x g) = basis q (z + scratch base C x g + Pi.single (base + 2 + g) 0) := by
    simp
  simp only [gateCode, act_append]
  rw [start, term _ _ (by omega) (by omega), term _ _ (fine _) (fine _), term _ _ (fine _) (fine _),
    term _ _ (fine _) (fine _), one, reads, reads, scratch, scratch, place_fit_succ, add_assoc z,
    add_assoc (Pi.single _ _), C.value_eq x g]
  have monomials : ∀ p₀ p₁ p₂ p₃ u v : F2, 0 + p₀ * (1 * 1) + (p₀ + p₁) * (u * u) + (p₀ + p₂) * (v * v) +
      (p₀ + p₁ + p₂ + p₃) * (u * v) = if u = 0 then (if v = 0 then p₀ else p₂) else if v = 0 then p₁ else p₃ := by
    decide
  rw [monomials]
  rcases F2.eq_zero_or_one (Gates.read x (C.value x) g (C.left g)) with e | e <;>
    rcases F2.eq_zero_or_one (Gates.read x (C.value x) g (C.right g)) with e' | e' <;> simp [e, e']

theorem Ready.act_erase (h : Ready src base q s z x) :
    act q (compute src base C).reverse *ᵥ basis q (z + scratch base C x s) = basis q z := by
  rw [← h.act_compute]
  refine act_reverse (fun c mem => ?_) _
  simp only [compute, gateCode, List.mem_append, List.mem_flatMap, List.mem_singleton] at mem
  rcases mem with rfl | ⟨g, -, ((mem | mem) | mem) | mem⟩
  · simp
  all_goals exact addProduct_real _ _ _ _ c mem

theorem Ready.output (h : Ready src base q s z x) (j : Fin b) :
    (z + scratch base C x s) (wirePlace src base (C.out j)) = C.run x j := by
  rw [h.wire, Gates.run_apply]
  simp

theorem Ready.act_addOutput (h : Ready src base q s z x) {dst : ℕ} (below : dst + b ≤ base)
    (apart : src + a ≤ dst ∨ dst + b ≤ src) :
    act q (addOutput src base C dst) *ᵥ basis q z = basis q (z + place dst (C.run x)) := by
  have := h.below
  have := h.room
  have after : Ready src base q s (z + place dst (C.run x)) x :=
    ⟨fun j => by rw [Pi.add_apply, h.input, place_outside _ (by omega), add_zero],
      fun j hj => by rw [Pi.add_apply, h.blank j hj, place_outside _ (by omega), add_zero], h.below, h.room⟩
  have copy := act_flatMap (q := q)
    (code := fun j => addProduct 1 (wirePlace src base (C.out j)) (wirePlace src base (C.out j)) (dst + j))
    (fun m => basis q (z + scratch base C x s + place dst (fit m (C.run x)))) fun j => by
      have := wirePlace_range (src := src) (base := base) (C.out j)
      rw [act_addProduct 1 (by omega) (by omega) (by omega), Pi.add_apply, h.output, place_outside _ (by omega),
        place_fit_succ, (by decide : ∀ c : F2, 1 * ((c + 0) * (c + 0)) = c), add_assoc]
  rw [place_nil, add_zero, show fit b (C.run x) = C.run x from resize_self _, add_right_comm] at copy
  rw [addOutput, act_append, act_append, h.act_compute, copy, after.act_erase]

theorem Ready.act_phaseIf {C : Gates (Fin a) (Fin 1) s} (h : Ready src base q s z x) :
    act q (phaseIf src base C) *ᵥ basis q z = (if C.run x 0 = 1 then Complex.I else 1) • basis q z := by
  have := h.below
  have := h.room
  have := wirePlace_range (src := src) (base := base) (C.out 0)
  rw [phaseIf, act_append, act_append, h.act_compute, act_phase _ (by omega), mulVec_smul, h.act_erase, h.output]

end LossyFunctions.OneShot
