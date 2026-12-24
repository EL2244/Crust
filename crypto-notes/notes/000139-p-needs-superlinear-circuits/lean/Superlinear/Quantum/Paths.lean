import Superlinear.SignedSums
import Shared.Quantum.Circuits.Wires

/-! # Sums over paths (Lemma 20.2, Step 4)

An entry of a product of operators is a sum over paths through the basis states. If the operators are local and their
entries have `h` binary digits, then a Boolean circuit follows a path with O(h) gates for each operator, and a path
contributes 0 or a power of i. So the real part of the entry is a signed sum. -/

noncomputable section
namespace Superlinear.Quantum
open Complexity Shared.Quantum Matrix Function

variable {α : Type} [Bits α] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {k h s t : ℕ}

theorem sum_bit {R : Type} [AddCommMonoid R] (f : F2 → R) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f

/-! ## Zero and the powers of i -/

/-- A value 0, 1 or -1, and a bit that says whether it is multiplied by i. -/
abbrev Phase : Type := (F2 × F2) × F2

/-- The complex number for which a phase stands. -/
def phaseValue (p : Phase) : ℂ := (signedValue p.1 : ℝ) * if p.2 = 0 then 1 else Complex.I

/-- The product of two phases. -/
def phaseMul (p q : Phase) : Phase := ((p.1.1 * q.1.1, p.1.2 + q.1.2 + p.2 * q.2), p.2 + q.2)

theorem phaseValue_mul (p q : Phase) : phaseValue (phaseMul p q) = phaseValue p * phaseValue q := by
  obtain ⟨⟨a, b⟩, c⟩ := p
  obtain ⟨⟨a', b'⟩, c'⟩ := q
  have real : signedValue (a * a', b + b' + c * c') = signedValue (a, b) * signedValue (a', b') * bitSign (c * c') := by
    rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one a' with rfl | rfl <;> simp [bitSign_add]
  have imaginary : ((bitSign (c * c') : ℝ) * if c + c' = 0 then 1 else Complex.I) =
      (if c = 0 then 1 else Complex.I) * if c' = 0 then 1 else Complex.I := by
    rcases F2.eq_zero_or_one c with rfl | rfl <;> rcases F2.eq_zero_or_one c' with rfl | rfl <;>
      simp [show (1 + 1 : F2) = 0 by decide]
  rw [phaseMul]
  dsimp only [phaseValue]
  rw [real, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, imaginary]
  ring

/-! ## A number with `h` binary digits is a sum of phases -/

/-- An integer `±n` is the sum of the sign over the first `n` strings of `h` bits. -/
theorem exists_signed_counting (h : ℕ) (m : ℤ) (hm : |(m : ℝ)| ≤ 2 ^ h) :
    ∃ σ : Word h → F2 × F2, HasCirc σ (6 * h) ∧ ∑ u, signedValue (σ u) = m := by
  obtain ⟨n, sign, hn⟩ : ∃ (n : ℕ) (sign : F2), (m : ℝ) = n * bitSign sign := by
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    exacts [⟨n, 0, by simp⟩, ⟨n, 1, by simp⟩]
  rw [hn, abs_mul, abs_bitSign, mul_one, abs_of_nonneg n.cast_nonneg] at hm
  refine ⟨fun u => (if num u < n then 1 else 0, sign), by gates, ?_⟩
  rw [hn, ← sum_ind_num_lt (k := h) (n := n) (by exact_mod_cast hm), Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ => by by_cases below : num u < n <;> simp [below]

/-- The real and the imaginary part of `z` are multiples of 2⁻ʰ. -/
def IsDyadic (h : ℕ) (z : ℂ) : Prop := ∃ m n : ℤ, z.re = m / 2 ^ h ∧ z.im = n / 2 ^ h

/-- The bit `c` chooses between the real and the imaginary part. -/
theorem IsDyadic.exists_phases {z : ℂ} (dyadic : IsDyadic h z) (bounded : ‖z‖ ≤ 1) :
    ∃ term : F2 → Word h → Phase,
      (∀ c, HasCirc (term c) (6 * h)) ∧ z = (∑ c, ∑ u, phaseValue (term c u)) / 2 ^ h := by
  obtain ⟨m, n, re, im⟩ := dyadic
  have scaled {r : ℝ} (hr : |r / 2 ^ h| ≤ 1) : |r| ≤ 2 ^ h := by
    rwa [abs_div, abs_of_pos (a := (2 : ℝ) ^ h) (by positivity), div_le_one (by positivity)] at hr
  obtain ⟨σ, sizeσ, sumσ⟩ := exists_signed_counting h m (scaled (re ▸ (Complex.abs_re_le_norm z).trans bounded))
  obtain ⟨τ, sizeτ, sumτ⟩ := exists_signed_counting h n (scaled (im ▸ (Complex.abs_im_le_norm z).trans bounded))
  refine ⟨fun c u => (if c = 0 then σ u else τ u, c), fun c => ?_, ?_⟩
  · refine HasCirc.prodMk (t := 0) ?_ (IsProj.const c).hasCirc
    split_ifs <;> assumption
  · simp only [sum_bit, phaseValue, ite_true, one_ne_zero, ite_false, ← Finset.sum_mul, ← Complex.ofReal_sum, sumσ, sumτ]
    conv_lhs => rw [← Complex.re_add_im z, re, im]
    push_cast
    ring

/-! ## Operators as sums over paths -/

/-- Up to a power of two, `T x` is a sum over paths `y`. A circuit of `s` gates follows the path `y` from the basis
state `a`, and finds where it ends and what its phase is. The paths are all the strings of at most `s` bits that make up
the type `γ`. -/
def HasPaths (T : α → Op (ι → Bool)) (s : ℕ) : Prop :=
  ∃ (γ : Type) (_ : Strings γ) (_ : Fintype γ) (e : ℕ) (follow : α × (ι → Bool) × γ → (ι → Bool) × Phase),
    e ≤ len γ ∧ len γ ≤ s ∧ HasCirc follow s ∧
    ∀ x ψ a, (T x *ᵥ ψ) a = (∑ y, phaseValue (follow (x, a, y)).2 * ψ (follow (x, a, y)).1) / 2 ^ e

theorem HasPaths.one : HasPaths (fun _ : α => (1 : Op (ι → Bool))) s :=
  ⟨Unit, inferInstance, inferInstance, 0, fun p => (p.2.1, (1, 0), 0), by simp, by simp, by gates,
    fun x ψ a => by simp [phaseValue]⟩

/-- A path through a product is a path through each factor in turn. -/
theorem HasPaths.mul {F T : α → Op (ι → Bool)} (hF : HasPaths F s) (hT : HasPaths T t) :
    HasPaths (fun x => F x * T x) (s + t + 5) := by
  obtain ⟨γ, _, _, e, first, he, short, circuit, sum⟩ := hF
  obtain ⟨γ', _, _, e', second, he', short', circuit', sum'⟩ := hT
  refine ⟨γ × γ', inferInstance, inferInstance, e + e',
    fun p =>
      let halfway := first (p.1, p.2.1, p.2.2.1)
      let finish := second (p.1, halfway.1, p.2.2.2)
      (finish.1, phaseMul halfway.2 finish.2),
    by lengths; omega, by lengths; omega, by unfold phaseMul; gates, fun x ψ a => ?_⟩
  rw [← mulVec_mulVec, sum]
  simp only [sum', Fintype.sum_prod_type, Finset.sum_div, Finset.mul_sum, phaseValue_mul, pow_add]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring

/-- The number of gates that follow a path through a matrix on `k` qubits whose entries have `h` binary digits. -/
def pathCost (k h : ℕ) : ℕ := 4 ^ (k + 1) * (6 * h + 2 * k + 8)

/-- A path through a local operator chooses an entry of its matrix, and one of the phases that add up to that entry. -/
theorem hasPaths_onWires (w : κ ↪ ι) (small : Fintype.card κ ≤ k) {control : α → F2} (isBit : IsProj control)
    (M : F2 → Op (κ → Bool)) (dyadic : ∀ b u v, IsDyadic h (M b u v)) (bounded : ∀ b u v, ‖M b u v‖ ≤ 1) :
    HasPaths (fun x => onWires w (M (control x))) (pathCost k h) := by
  choose term size entry using fun b u v => (dyadic b u v).exists_phases (bounded b u v)
  have moves : IsProj fun p : α × (ι → Bool) × (κ → Bool) × F2 × Word h => overwrite w p.2.2.1 p.2.1 :=
    IsProj.extend w IsProj.id.snd.snd.fst IsProj.id.snd.fst
  have selects : IsProj fun p : α × (ι → Bool) × (κ → Bool) × F2 × Word h =>
      (control p.1, fun i => p.2.1 (w i), p.2.2.1, p.2.2.2.1) := (isBit.comp IsProj.id.fst).prodMk (by fun_prop)
  have phase := HasCirc.cases (s := 6 * h) (selects.hasCirc (s := 0))
    (f := fun v p => term v.1 v.2.1 v.2.2.1 v.2.2.2 p.2.2.2.2) fun v =>
      (size _ _ _ _).comp_proj IsProj.id.snd.snd.snd.snd
  refine ⟨(κ → Bool) × F2 × Word h, inferInstance, inferInstance, h, _, ?_, ?_,
    ((moves.hasCirc (s := 0)).prodMk phase).mono ?_, fun x ψ a => ?_⟩
  · simp; omega
  · exact le_trans (by simp; omega) (Nat.le_mul_of_pos_left _ (by positivity))
  · rw [Nat.zero_add, Nat.zero_add]
    refine Nat.mul_le_mul (le_trans (le_of_eq ?_) (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ small)))
      (by simp; omega)
    rw [show 4 = 2 * 2 from rfl, mul_pow]
    simp [pow_succ]
    ring
  · rw [onWires_mulVec, Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only
    rw [← Finset.sum_mul, Fintype.sum_prod_type, entry, div_mul_eq_mul_div]
    rfl

/-- The real part of an entry adds up the paths that end in the right place and have a real phase. -/
theorem HasPaths.isSignedSum {T : α → Op (ι → Bool)} (hT : HasPaths T s) (a b : ι → Bool) :
    IsSignedSum (fun x => (T x a b).re) (s + Fintype.card ι + 2) := by
  obtain ⟨γ, _, _, e, follow, he, short, circuit, sum⟩ := hT
  let keep (p : (ι → Bool) × Phase) : F2 × F2 :=
    ((if p.1 = b then 1 else 0) * if p.2.2 = 0 then p.2.1.1 else 0, p.2.1.2)
  have keepCircuit : HasCirc keep (len (ι → Bool) + 1 + 1 + 0) :=
    (((hasCirc_eq_const b).comp_proj IsProj.id.fst).mul
      (IsProj.id.snd.snd.op (fun c n => if c = 0 then n else 0) IsProj.id.snd.fst.fst)).prodMk
        IsProj.id.snd.fst.snd.hasCirc
  have keepValue (p : (ι → Bool) × Phase) : signedValue (keep p) = (phaseValue p.2 * ket b p.1).re := by
    by_cases ends : p.1 = b <;> by_cases real : p.2.2 = 0 <;>
      simp [keep, phaseValue, ket_apply, ends, real]
  refine .of_circuit e (fun p : α × γ => keep (follow (p.1, a, p.2))) he (by omega) ?_ fun x => ?_
  · exact (keepCircuit.comp (circuit.comp_proj (by fun_prop))).mono (by simp; omega)
  · have entry : T x a b = _ := (congrFun (mulVec_ket (T x) b) a).symm.trans (sum x (ket b) a)
    rw [entry, show (2 : ℂ) ^ e = ((2 ^ e : ℝ) : ℂ) by simp, Complex.div_ofReal_re, Complex.re_sum]
    simp only [keepValue]

end Superlinear.Quantum
