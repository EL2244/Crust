import ShannonKEM.Quantum.Programs.Basic
import ShannonKEM.Quantum.Watching.Damping
/-!
# A weak measurement from one query

The oracle adds a flag to a new qubit, the *probe*. We apply a reflection to the probe before the query
and again after it. If the flag is 0, the probe returns to |0⟩. If it is 1, the probe ends in
`z |0⟩ + √(1 - z²) |1⟩`, up to a sign, and measuring it is a weak measurement of the flag. For
`z = 1` the probe returns to |0⟩ in both cases, and the flag leaves no trace.
-/
noncomputable section
namespace ShannonKEM.KEM.Watching
open Classical Sum Shared.Quantum
variable {W Q A : Type}

/-- The reflection with the rows `(c, s)` and `(s, -c)`. -/
structure Reflection where
  (c s : ℝ)
  unit : c ^ 2 + s ^ 2 = 1

/-- A qubit in the state |0⟩. -/
def idle (b : Bit) : ℂ := if b = 0 then 1 else 0

private theorem bit_cases : ∀ b : Bit, b = 0 ∨ b = 1 := by decide

private theorem sum_one_bit (f : Bits (Fin 1) → ℂ) : ∑ x, f x = f (fun _ => 0) + f fun _ => 1 :=
  ((Equiv.funUnique (Fin 1) Bit).symm.sum_comp f).symm.trans (Fin.sum_univ_two _)

namespace Reflection
variable (ρ : Reflection)

/-- The strength of the weak measurement. -/
def z : ℝ := 2 * ρ.c * ρ.s

theorem exists_z {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) : ∃ ρ : Reflection, ρ.z = z := by
  have a := Real.sq_sqrt (show 0 ≤ 1 + z by linarith [hz.1])
  have b := Real.sq_sqrt (show 0 ≤ 1 - z by linarith [hz.2])
  exact ⟨⟨(√(1 + z) + √(1 - z)) / 2, (√(1 + z) - √(1 - z)) / 2, by linarith⟩, by
    simp only [Reflection.z]; linarith⟩

def entry (a b : Bit) : ℂ := ((if a = b then (if a = 0 then ρ.c else -ρ.c) else ρ.s : ℝ) : ℂ)

def act (φ : Bit → ℂ) (a : Bit) : ℂ := ρ.entry a 0 * φ 0 + ρ.entry a 1 * φ 1

/-- The state of a probe whose flag was 1. -/
def fired (b : Bit) : ℂ := ((if b = 0 then ρ.z else ρ.s ^ 2 - ρ.c ^ 2 : ℝ) : ℂ)

private theorem unit' : (ρ.c : ℂ) ^ 2 + (ρ.s : ℂ) ^ 2 = 1 := by exact_mod_cast ρ.unit

theorem act_flag_act (flag : Bit) :
    ρ.act (fun b => ρ.act idle (b + flag)) = if flag = 1 then ρ.fired else idle := by
  funext b
  have two : (1 + 1 : Bit) = 0 := rfl
  rcases bit_cases flag with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [act, entry, idle, fired, z, two] <;> first | ring1 | linear_combination ρ.unit'

def gate (q : Q) : Gate Q where
  arity := 1
  arity_le := by decide
  qubits := ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩
  matrix := Matrix.of fun x y => ρ.entry (x 0) (y 0)
  unitary := by
    refine Matrix.ext fun x y => ?_
    have same : x = y ↔ x 0 = y 0 :=
      ⟨fun h => h ▸ rfl, fun h => funext fun i => Subsingleton.elim 0 i ▸ h⟩
    simp only [Matrix.mul_apply, sum_one_bit, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, same]
    rcases bit_cases (x 0) with hx | hx <;> rcases bit_cases (y 0) with hy | hy <;>
      simp [entry, hx, hy] <;> first | ring1 | linear_combination ρ.unit'

theorem gate_apply [DecidableEq Q] (q : Q) (ψ : Ket (Bits Q)) (y : Bits Q) :
    (ρ.gate q).apply ψ y = ρ.act (fun b => ψ (Function.update y q b)) (y q) := by
  have put (b : Bit) : Function.extend (fun _ : Fin 1 => q) (fun _ => b) y = Function.update y q b := by
    funext p
    by_cases h : p = q <;> simp [Function.extend, h, eq_comm (a := q)]
  exact (sum_one_bit _).trans (by simp only [act, ← put]; rfl)

end Reflection

variable [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] (ρ : Reflection)

/-- Beside the basis state `y` of the old qubits, probe `a` is in the state `φ y a`. -/
def attach (ψ : Ket (Bits Q)) (φ : Bits Q → A → Bit → ℂ) : Ket (Bits (Q ⊕ A)) :=
  fun w => ψ (w ∘ inl) * ∏ a, φ (w ∘ inl) a (w (inr a))

theorem gate_attach (a : A) (ψ : Ket (Bits Q)) (φ : Bits Q → A → Bit → ℂ) :
    (ρ.gate (inr a)).apply (attach ψ φ) =
      attach ψ fun y b => if b = a then ρ.act (φ y b) else φ y b := by
  funext w
  have old (b) : Function.update w (inr a) b ∘ inl = w ∘ inl := by funext q; simp
  simp only [Reflection.gate_apply, attach, old, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have others (b) : ∏ c ∈ Finset.univ.erase a, φ (w ∘ inl) c (Function.update w (inr a) b (inr c)) =
      ∏ c ∈ Finset.univ.erase a, (if c = a then ρ.act (φ (w ∘ inl) c) else φ (w ∘ inl) c) (w (inr c)) :=
    Finset.prod_congr rfl fun c hc => by simp [(Finset.mem_erase.1 hc).1]
  simp only [others, Function.update_self, ite_true]
  simp only [Reflection.act]
  ring

theorem applyGates_attach (wires : Bits W) {l : List A} (distinct : l.Nodup) (ψ : Ket (Bits Q))
    (φ : Bits Q → A → Bit → ℂ) :
    applyGates wires (l.map fun a => ([], ρ.gate (inr a))) (attach ψ φ) =
      attach ψ fun y a => if a ∈ l then ρ.act (φ y a) else φ y a := by
  induction l generalizing φ with
  | nil => simp [applyGates]
  | cons a l ih =>
    obtain ⟨new, distinct⟩ := List.nodup_cons.1 distinct
    rw [List.map_cons, applyGates, List.foldl_cons, ite_eq_left (by simp), gate_attach, ← applyGates,
      ih distinct]
    congr 1; funext y b
    by_cases h : b = a <;> simp [h, new]

/-- The state in which, beside the basis state `y`, the probes `up y` have fired. -/
def probed (ψ : Ket (Bits Q)) (up : Bits Q → A → Prop) : Ket (Bits (Q ⊕ A)) :=
  attach ψ fun y a => if up y a then ρ.fired else idle

theorem normSq_probed (ψ : Ket (Bits Q)) (up : Bits Q → A → Prop) :
    normSq (probed ρ ψ up) = normSq ψ := by
  have unit (y a) : ∑ b : Bit, ‖(if up y a then ρ.fired else idle) b‖ ^ 2 = 1 := by
    rw [show (Finset.univ : Finset Bit) = {0, 1} from rfl, Finset.sum_pair zero_ne_one]
    split_ifs
    · simp only [Reflection.fired, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp [Reflection.z]
      linear_combination (ρ.c ^ 2 + ρ.s ^ 2 + 1) * ρ.unit
    · simp [idle]
  rw [normSq, ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow Q A Bit).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  show ∑ v : Bits A, ‖ψ y * ∏ a, (if up y a then ρ.fired else idle) (v a)‖ ^ 2 = _
  simp only [norm_mul, norm_prod, mul_pow, ← Finset.prod_pow, ← Finset.mul_sum]
  rw [← Fintype.prod_sum fun a b => ‖(if up y a then ρ.fired else idle) b‖ ^ 2]
  simp only [unit, Finset.prod_const_one, mul_one]

/-- If some probes are measured and all give 0, each that has fired leaves a factor `z`. -/
theorem collapse_probed {m : ℕ} (q : Fin m ↪ A) (ψ : Ket (Bits Q)) (up : Bits Q → A → Prop) :
    collapse (fun i => inr (q i)) 0 (probed ρ ψ up) =
      probed ρ (damp (fun y => ρ.z ^ (Finset.univ.filter fun i => up y (q i)).card) ψ)
        fun y a => up y a ∧ ∀ i, q i ≠ a := by
  funext w
  simp only [collapse, probed, attach, damp]
  split_ifs with zero
  · have count : (Finset.univ.filter fun i => up (w ∘ inl) (q i)).card =
        (Finset.univ.filter fun a => up (w ∘ inl) a ∧ ∃ i, q i = a).card := by
      rw [← Finset.card_map q]
      congr 1; ext a; simp; grind
    rw [count, Complex.ofReal_pow, ← Finset.prod_const, Finset.prod_filter, mul_comm _ (ψ _), mul_assoc,
      ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    by_cases h : ∃ i, q i = a
    · obtain ⟨i, rfl⟩ := h
      have : w (inr (q i)) = 0 := congrFun zero i
      by_cases u : up (w ∘ inl) (q i) <;> simp [u, this, idle, Reflection.fired]
    · simp [not_exists.1 h]
  · obtain ⟨i, hi⟩ : ∃ i, w (inr (q i)) ≠ 0 := by simpa [funext_iff] using zero
    rw [Finset.prod_eq_zero (Finset.mem_univ (q i)), mul_zero]
    rw [ite_eq_right fun h => h.2 i rfl, idle, ite_eq_right hi]

end ShannonKEM.KEM.Watching
