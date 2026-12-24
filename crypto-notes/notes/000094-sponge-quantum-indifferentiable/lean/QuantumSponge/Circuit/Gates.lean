import QuantumSponge.Circuit.Local
import QuantumSponge.Circuit.Held
import QuantumSponge.Circuit.Exchange
import QuantumSponge.Hashing.Rows
import Shared.Quantum.Circuits.Parallel
import Shared.Quantum.Circuits.Control

/-! # The gates that are not classical

Apart from hash queries there are two kinds: Hadamard gates, and a phase that is chosen from a short list. -/

noncomputable section
namespace QuantumSponge.Circuit
open Matrix Shared.Quantum Complexity Finset

/-- The Hadamard transform on the bits that `m` marks. -/
def hadamardOn {w : ℕ} (m : Word w) : Op (Word w) := tensorPi fun i => if m i = 1 then hadamardBit else 1

theorem isReflection_hadamardIf (m : Bit) : IsReflection (if m = 1 then hadamardBit else 1) := by
  split_ifs
  exacts [isReflection_hadamardBit, isReflection_one]

theorem isReflection_hadamardOn {w : ℕ} (m : Word w) : IsReflection (hadamardOn m) :=
  ⟨by simp only [hadamardOn, conjTranspose_tensorPi, (isReflection_hadamardIf _).hermitian],
    by simp only [hadamardOn, tensorPi_mul, (isReflection_hadamardIf _).mul_self, tensorPi_one]⟩

theorem hadamardOn_one {w : ℕ} : hadamardOn 1 = hadamardWord w := by simp [hadamardOn, hadamardWord]

theorem hadamardOn_zero {w : ℕ} : hadamardOn (0 : Word w) = 1 := by simp [hadamardOn]

/-- The numbers below `n`, as words. -/
def below (w n : ℕ) : Finset (Word w) := univ.filter (num · < n)

theorem mem_below {w n : ℕ} {l : Word w} : l ∈ below w n ↔ num l < n := by simp [below]

theorem card_below {w n : ℕ} (le : n ≤ 2 ^ w) : #(below w n) = n :=
  (card_bij (t := range n) (fun l _ => num l) (fun _ h => mem_range.2 (mem_below.1 h)) (fun _ _ _ _ h => num_injective h) fun i hi =>
    have eq := num_bin ((mem_range.1 hi).trans_le le)
    ⟨bin w i, mem_below.2 (eq.trans_lt (mem_range.1 hi)), eq⟩).trans (card_range n)

theorem hadamardOn_mulVec_zero {w k : ℕ} (le : k ≤ w) :
    hadamardOn (fun i : Fin w => if i < k then 1 else 0) *ᵥ ket 0 = uniformOver (below w (2 ^ k)) := by
  have low (l : Word w) : l ∈ below w (2 ^ k) ↔ ∀ i : Fin w, k ≤ i → l i = 0 := by
    refine mem_below.trans ⟨fun lt i hi => ?_, fun h => lt_of_eq_of_lt ?_ (Nat.mod_lt (num l) (Nat.two_pow_pos k))⟩
    · rw [← bin_num l]
      exact (bit_bin lt i).symm.trans (dite_eq_right (not_lt.2 hi))
    · refine Nat.eq_of_testBit_eq fun i => ?_
      have digit : k ≤ i → binDigit (num l) i = 0 := fun hi => by
        rw [binDigit_num, Word.bit]; split_ifs; exacts [h _ hi, rfl]
      by_cases hi : i < k
      · simp [hi]
      · simpa [hi, binDigit] using digit (not_lt.1 hi)
  obtain ⟨σ, σ0, shape⟩ : ∃ σ : ℝ, 0 ≤ σ ∧
      hadamardOn (fun i : Fin w => if i < k then 1 else 0) *ᵥ ket 0 = fun l => if l ∈ below w (2 ^ k) then (σ : ℂ) else 0 := by
    refine ⟨∏ i : Fin w, if i < k then (√2)⁻¹ else 1, prod_nonneg fun _ _ => by split_ifs <;> positivity, funext fun l => ?_⟩
    rw [mulVec_ket]
    simp only [hadamardOn, tensorPi_apply, low]
    split_ifs with h
    · rw [Complex.ofReal_prod]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i < k
      · simp [hi, hadamardBit]
      · simp only [ite_eq_right hi, zero_ne_one, ite_false, Complex.ofReal_one]
        exact ite_eq_left (h i (not_lt.1 hi))
    · obtain ⟨i, hi⟩ := not_forall.1 h
      obtain ⟨high, ne⟩ := Classical.not_imp.1 hi
      exact prod_eq_zero (mem_univ i) (by simp [not_lt.2 high, ne])
  have unit := ((isReflection_hadamardOn fun i : Fin w => if i < k then 1 else 0).isUnitary.isState_mulVec (isState_ket 0)).normSq_eq
  rw [shape] at unit ⊢
  have total : (#(below w (2 ^ k)) : ℝ) * σ ^ 2 = 1 := by simpa [normSq, apply_ite (‖·‖ ^ 2)] using unit
  funext l
  rw [uniformOver, ← Real.sqrt_inv, inv_eq_of_mul_eq_one_right total, Real.sqrt_sq σ0]

variable {P : Type} [Scale P] [Family] [Lengths P] {X α L : P → Type} [∀ p, Bits (α p)] [Short α] {e : ∀ p, X p → α p} {w : P → ℕ}

/-- One controlled Hadamard gate for each bit. -/
theorem Local.hadamardOn (hw : Affordable w) {m : ∀ p, X p → Word (w p)} (hm : Cheap e m) : Local 0 e fun p _ x => hadamardOn (m p x) := by
  have := Short.word hw
  have : Short fun p => Fin (w p) × Bool → Bool := ⟨(hw.const_mul 2).mono fun _ => by simp [Nat.mul_comm]⟩
  refine Local.comap (e := fun p (m : Word (w p)) => m) (U := fun _ _ m => Circuit.hadamardOn m) ⟨?_⟩ m hm
  let two : (Bool → Bool) ≃ Bit × Bit := ⟨fun y => (F2.ofBool (y true), F2.ofBool (y false)), fun c s => F2.toBool (if s then c.1 else c.2),
    fun y => funext fun s => by cases s <;> simp, fun c => by simp⟩
  let gate := (Shared.Quantum.controlled fun m : Bit => if m = 1 then hadamardBit else 1).submatrix two two
  have unitary : IsUnitary gate := by
    rw [IsUnitary, IsIsometry, conjTranspose_submatrix, submatrix_mul_equiv,
      isIsometry_controlled fun m => (isReflection_hadamardIf m).isUnitary, submatrix_one_equiv]
  let pairs (p) : Word (w p) × Word (w p) ≃ (Fin (w p) × Bool → Bool) :=
    ⟨fun x i => two.symm (x.1 i.1, x.2 i.1) i.2, fun y => (fun i => F2.ofBool (y (i, true)), fun i => F2.ofBool (y (i, false))),
      fun x => by simp [two], fun y => funext fun (i, s) => by cases s <;> simp [two]⟩
  have layer : Fast 0 (fun p (y : Fin (w p) × Bool → Bool) => y) (fun p (y : Fin (w p) × Bool → Bool) => y)
      fun _ _ T => T ᵥ* blockwise fun _ => gate :=
    Fast.iff_runs.2 ⟨w, hw, fun p => (Runs.ofImplementable (implementable_blockwise (α := Fin (w p)) fun _ =>
      implementable_gatesOn (a := 0) unitary (by simp))).mono (by simp)⟩
  have split := (Cheap.const fun _ => false).pair ((Cheap.refl (e := fun p (x : Word (w p) × Word (w p)) => x)).wire (fun p => pairs p)
    fun p => .pi fun i => IsProj.toBool (.ite _ ((IsProj.apply i.1).comp IsProj.id.fst) ((IsProj.apply i.1).comp IsProj.id.snd)))
  have join := ((Cheap.refl (e := fun p x => (false, pairs p x))).snd.wire (fun p => (pairs p).symm)
    fun p => .prodMk (.pi fun i => IsProj.ofBool (.apply (i, true))) (.pi fun i => IsProj.ofBool (.apply (i, false)))).congr
    fun p x => (pairs p).symm_apply_apply x
  refine layer.within (fun _ _ => false) (fun p => pairs p) (fun _ _ => false) (fun p => pairs p) split join split join fun p _ T x => ?_
  have entry (y) : blockwise (fun _ => gate) (pairs p y) (pairs p x) = Shared.Quantum.controlled Circuit.hadamardOn y x := by
    show ∏ i, Shared.Quantum.controlled (fun m : Bit => if m = 1 then hadamardBit else 1) (two (two.symm (y.1 i, y.2 i)))
      (two (two.symm (x.1 i, x.2 i))) = _
    simp only [Equiv.apply_symm_apply, controlled_apply]
    split_ifs with same
    · exact prod_congr rfl fun i _ => ite_eq_left (congrFun same i)
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 same
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  refine Eq.trans ?_ (vecMul_controlled (fun y => T false (pairs p y)) Circuit.hadamardOn x)
  exact ((pairs p).sum_comp _).symm.trans (sum_congr rfl fun y _ => congrArg _ (entry y))

/-- There is one qubit for each phase in the list, and only the chosen one is set. -/
theorem Fast.phase (ω : P → ℕ → ℂ) (unit : ∀ p i, ‖ω p i‖ = 1) {j : ∀ p, X p → ℕ} (hj : Scalar e j) :
    Fast 0 e e fun p _ T x => T x * if j p x ≤ rows p then ω p (j p x) else 1 := by
  have few := (narrow_const (P := P) 1).perRow
  have : Short fun p : P => Fin (rows p + 1) → Bool := ⟨few.mono fun _ => by simp⟩
  have layer : Fast 0 (fun p (x : X p) (i : Fin (rows p + 1)) => decide (j p x = i))
      (fun p (x : X p) (i : Fin (rows p + 1)) => decide (j p x = i))
      fun p _ T x => T x * if j p x ≤ rows p then ω p (j p x) else 1 := by
    refine Fast.iff_runs.2 ⟨_, few, fun p => ((Runs.ofImplementable (implementable_qubitwise (G := gatesOn 2)
      (U := fun i : Fin (rows p + 1) => diagonal fun y => if y 0 then ω p i else 1) fun i =>
        ⟨Nat.le_succ 1, isUnitary_diagonal fun _ => by split_ifs <;> simp [unit]⟩)).along _ (fun _ => rfl) fun _ T x => ?_).mono (by simp)⟩
    refine (sum_eq_single (fun i : Fin (rows p + 1) => decide (j p x = i)) (fun y _ ne => ?_) (by simp)).trans (congrArg _ ?_)
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (diagonal_apply_ne _ fun eq => hi (congrFun eq 0)))
    · show ∏ i : Fin (rows p + 1), diagonal (fun y : Fin 1 → Bool => if y 0 then ω p i else 1)
        (fun _ => decide (j p x = i)) (fun _ => decide (j p x = i)) = _
      simp only [diagonal_apply_eq, decide_eq_true_eq]
      rw [Fin.prod_univ_eq_prod_range fun i => if j p x = i then ω p i else 1, prod_ite_eq]
      simp only [mem_range, Nat.lt_succ_iff]
  have marks : Cheap e fun p x (i : Fin (rows p + 1)) => decide (j p x = i) :=
    ((hj.spread.eq Arr.index.held).bits.wire (fun p y (i : Fin (rows p + 1)) => F2.toBool (y i))
      fun _ => .pi fun i => IsProj.toBool (.apply i)).congr
      fun p x => funext fun i => by by_cases h : j p x = i <;> simp [h, F2.toBool]
  exact layer.within e (fun _ x => x) e (fun _ x => x) (Cheap.refl.pair marks) (Cheap.fst Cheap.refl) (Cheap.refl.pair marks)
    (Cheap.fst Cheap.refl) fun _ _ _ _ => rfl

/-- Such a phase, on those contents of a register that pass a cheap test. -/
theorem Local.phaseOn [∀ p, Bits (L p)] [∀ p, Fintype (L p)] [∀ p, DecidableEq (L p)] [Short L] (ω : P → ℕ → ℂ) (unit : ∀ p i, ‖ω p i‖ = 1)
    {j : ∀ p, X p → ℕ} (hj : Scalar e j) (le : ∀ p x, j p x ≤ rows p) {s : ∀ p, X p → Finset (L p)}
    (hs : Test (withRegister e L) fun p x => x.2 ∈ s p x.1) : Local 0 e fun p _ x => phaseOn (s p x) (ω p (j p x)) :=
  have place := hj.via (e' := withRegister e L) (fun p (x : X p × L p) => x.1) cheap_context
  have chosen := hs.ite place (Held.lastRow.add (.numeral 1))
  ⟨(Fast.phase ω unit chosen).congr fun p _ T x => by
    by_cases h : x.2 ∈ s p x.1 <;> simp [Circuit.phaseOn, vecMul_diagonal, h, le]⟩

end QuantumSponge.Circuit
