import LossyFunctions.OneShot.Circuits.Hadamard
import LossyFunctions.OneShot.Circuits.Reversible
import LossyFunctions.OneShot.Programs

/-!
# Generating a key and signing

The first program is run on a superposition of all inputs, and the second erases the input. Measuring the name leaves
the uniform superposition of its coset. Half of the points begin with the message. One round of Grover's search, with
quarter turns in place of reflections, cancels the other half exactly. The turn about the coset's state is made by
the third program, in the Hadamard basis.
-/

noncomputable section
namespace LossyFunctions.OneShot
open Complexity Cryptography Function Matrix Shared.Quantum

variable {q n N l L : ℕ}

/-- The circuit that generates a key, from circuits for the first two programs. -/
def generateCode (N l : ℕ) (P : Netlist (Fin l) (Fin (N + l))) (Q : Netlist (Fin (N + l)) (Fin l)) : QuantumCode :=
  hadamards (N + l) l ++ addOutput (N + l) (N + l + l) P.2 0 ++ addOutput 0 (N + l + l) Q.2 (N + l)

/-- The quarter turn about the coset's state, from a circuit for the third program. -/
def turnCode (N l : ℕ) (D : Netlist (Fin (N + l)) (Fin 1)) : QuantumCode :=
  hadamards N l ++ phaseIf 0 (N + l) D.2 ++ (hadamards N l).reverse

/-- The circuit that signs. The qubit `N` holds the first bit of the position. -/
def signCode (N l : ℕ) (D : Netlist (Fin (N + l)) (Fin 1)) (message : Str 1) : QuantumCode :=
  phaseAt N (message 0) ++ turnCode N l D

/-- The state |s⟩|0…0⟩. -/
def state (q : ℕ) (s : Str L) : Ket (Fin q → Bool) := basis q (place 0 s)

/-! ## Measuring -/

theorem firstBits_place {m : ℕ} (room : m ≤ q) (s : Str L) :
    firstBits m (fun j : Fin q => decide (place 0 s j = 1)) = fit m s := by
  funext j
  rw [firstBits, fit, dite_eq_left (j.2.trans_le room), (by decide : ∀ c : F2, (if decide (c = 1) then 1 else 0) = c)]
  simp [place, fit]

open Classical in
theorem proj_state {m : ℕ} (room : m ≤ q) (E : Str m → Prop) (s : Str L) :
    proj (fun z => E (firstBits m z)) *ᵥ state q s = (if E (fit m s) then 1 else 0 : ℂ) • state q s := by
  rw [proj, state, diagonal_mulVec_basis, firstBits_place room]

theorem outcomeProb_sum {ι : Type} [Fintype ι] (room : L ≤ q) {s : ι → Str L} (distinct : Injective s) (a : ι → ℂ)
    {E : Str L → Prop} (h : ∀ x, a x ≠ 0 → E (s x)) :
    outcomeProb (∑ x, a x • state q (s x)) (fun z => E (firstBits L z)) = ∑ x, ‖a x‖ ^ 2 := by
  have self (x) : fit L (s x) = s x := resize_self _
  have kept (x) : proj (fun z => E (firstBits L z)) *ᵥ a x • state q (s x) = a x • state q (s x) := by
    by_cases zero : a x = 0
    · simp [zero]
    · rw [mulVec_smul, proj_state room, self, ite_eq_left (h x zero), one_smul]
  rw [outcomeProb_eq_normSq, mulVec_sum]
  simp only [kept]
  rw [normSq_sum_of_orthogonal]
  · simp [normSq_smul, state, basis]
  · intro x _ x' _ ne
    rw [braket_smul_left, braket_smul_right, state, state, basis, basis, braket_ket_left, ket_of_ne, mul_zero, mul_zero]
    exact fun e => ne (distinct (by simpa only [firstBits_place room, self] using congrArg (firstBits L) e))

/-! ## The two circuits -/

theorem act_generateCode {P : Netlist (Fin l) (Fin (N + l))} {Q : Netlist (Fin (N + l)) (Fin l)}
    (inverse : LeftInverse Q.run P.run) (room : N + l + l + 2 + P.1 + Q.1 ≤ q) :
    act q (generateCode N l P Q) *ᵥ zeros = invSqrtTwo ^ l • ∑ x, state q (P.run x) := by
  have start : (zeros : Ket (Fin q → Bool)) = basis q (0 + place (N + l) (0 : Str l)) := by simp [basis, zeros]
  rw [generateCode, act_append, act_append, start, act_hadamards (z := 0) (by omega) fun _ _ _ => rfl]
  simp only [mulVec_smul, mulVec_sum, zero_add]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  have first : Ready (N + l) (N + l + l) q P.1 (place (N + l) x) x :=
    ⟨place_inside x, fun j hj => place_outside _ (by omega), le_rfl, by omega⟩
  have second : Ready 0 (N + l + l) q Q.1 (place (N + l) x + place 0 (P.2.run x)) (P.2.run x) :=
    ⟨fun j => by rw [Pi.add_apply, place_outside x (by omega), place_inside, zero_add],
      fun j hj => by rw [Pi.add_apply, place_outside _ (by omega), place_outside _ (by omega), add_zero], by omega,
        by omega⟩
  rw [first.act_addOutput (by omega) (by omega), second.act_addOutput (by omega) (by omega),
    show Q.2.run (P.2.run x) = x from inverse x, add_right_comm,
    show place (N + l) x + place (N + l) x = 0 from funext fun j => LinearBits.add_self (place (N + l) x j)]
  simp [state, Netlist.run]

theorem act_phaseIf_state (M : Netlist (Fin L) (Fin 1)) (room : L + 2 + M.1 ≤ q) (s : Str L) :
    act q (phaseIf 0 L M.2) *ᵥ state q s = (if M.run s 0 = 1 then Complex.I else 1) • state q s :=
  Ready.act_phaseIf ⟨place_inside s, fun j hj => place_outside _ (by omega), by omega, room⟩

variable {cosets : Str N → Coset n} {D : Netlist (Fin (N + (n + (n + 1)))) (Fin 1)} {message : Str 1}

theorem act_hadamards_pointOf (room : N + (n + (n + 1)) ≤ q) (y : Str N) (J : Str n) :
    act q (hadamards N (n + (n + 1))) *ᵥ state q (pointOf cosets y J) = ∑ v : Point n,
      (invSqrtTwo ^ (n + (n + 1)) * bitSign ((cosets y).1 ⬝ᵥ right v) * bitSign ((cosets y).syndrome v ⬝ᵥ J)) •
        state q (Fin.append y v) := by
  have dot (v : Point n) :
      Fin.append J ((cosets y).value J) ⬝ᵥ v = (cosets y).1 ⬝ᵥ right v + (cosets y).syndrome v ⬝ᵥ J := by
    have split (u : Str (n + 1)) : Fin.append J u ⬝ᵥ v = ∑ j, J j * left v j + u ⬝ᵥ right v := by
      rw [dotProduct, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rfl
    rw [split, Coset.value, add_dotProduct, sum_dotProduct, add_left_comm, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [smul_dotProduct, Coset.syndrome, smul_eq_mul]; ring)
  simp only [state, pointOf, place_append y, zero_add]
  rw [act_hadamards room fun j h _ => place_outside _ (by omega)]
  simp only [Finset.smul_sum, smul_smul, dot, bitSign_add, Complex.ofReal_mul, mul_assoc]

theorem act_turnCode (hD : ∀ s, D.run s 0 = 1 ↔ Orthogonal cosets (fun _ => False) s)
    (room : N + (n + (n + 1)) + 2 + D.1 ≤ q) (y : Str N) (J : Str n) :
    act q (turnCode N _ D) *ᵥ state q (pointOf cosets y J) =
      state q (pointOf cosets y J) + ((Complex.I - 1) / 2 ^ n) • ∑ J', state q (pointOf cosets y J') := by
  rw [turnCode, act_append, act_append]
  refine Eq.trans (congrArg _ ?_) (act_reverse (by simp [hadamards]) _)
  simp only [mulVec_add, mulVec_smul, mulVec_sum, act_hadamards_pointOf (show N + (n + (n + 1)) ≤ q by omega),
    act_phaseIf_state D room, hD, Orthogonal, left_append, right_append, or_false]
  rw [Finset.sum_comm, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum, sum_bitSign, smul_smul, smul_smul, ← add_smul]
  refine congrArg (· • _) ?_
  by_cases zero : (cosets y).syndrome v = 0
  · have : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    simp only [zero, ite_true, zero_dotProduct, bitSign_zero, Complex.ofReal_one]
    field_simp
    ring
  · simp [zero]

theorem says_iff (pos : 0 < n) (s : Named N n) : Says message s ↔ left (right s) ⟨0, pos⟩ = message 0 := by
  simp only [Says, funext_iff, Fin.forall_fin_one, fit, Fin.val_zero, dite_eq_left pos]

open Classical in
theorem act_phaseAt_state (pos : 0 < n) (room : N < q) (s : Named N n) :
    act q (phaseAt N (message 0)) *ᵥ state q s = (if Says message s then Complex.I else 1) • state q s := by
  have first : place 0 s N = left (right s) ⟨0, pos⟩ :=
    (congrArg _ (Nat.zero_add N).symm).trans (place_inside s ⟨N, by omega⟩)
  simp only [state, act_phaseAt _ room, says_iff pos, first]

open Classical in
/-- Half of the points of a coset begin with the message. -/
theorem sum_says {R : Type} [CommRing R] (pos : 0 < n) (y : Str N) (a b : R) :
    2 * ∑ J, (if Says message (pointOf cosets y J) then a else b) = 2 ^ n * (a + b) := by
  have flip (J : Str n) : (if Says message (pointOf cosets y J) then a else b) +
      (if Says message (pointOf cosets y (J + 1)) then a else b) = a + b := by
    have : Says message (pointOf cosets y (J + 1)) ↔ ¬ Says message (pointOf cosets y J) := by
      simp only [says_iff pos, pointOf, left_append, right_append]
      exact (by decide : ∀ c d : F2, c + 1 = d ↔ ¬ c = d) _ _
    by_cases h : Says message (pointOf cosets y J) <;> simp [this, h, add_comm b]
  rw [two_mul]
  nth_rewrite 2 [← Equiv.sum_comp (Equiv.addRight (1 : Str n))]
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun J _ => flip J).trans (by simp [mul_add])

open Classical in
/-- **Signing leaves only the points that begin with the message.** -/
theorem act_signCode (pos : 0 < n) (hD : ∀ s, D.run s 0 = 1 ↔ Orthogonal cosets (fun _ => False) s)
    (room : N + (n + (n + 1)) + 2 + D.1 ≤ q) (y : Str N) :
    act q (signCode N _ D message) *ᵥ ∑ J, state q (pointOf cosets y J) =
      ∑ J, (if Says message (pointOf cosets y J) then Complex.I - 1 else 0) • state q (pointOf cosets y J) := by
  have mean : (∑ J, if Says message (pointOf cosets y J) then Complex.I else 1) * ((Complex.I - 1) / 2 ^ n) = -1 := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero _ two_ne_zero)]
    linear_combination (Complex.I - 1) / 2 * sum_says (cosets := cosets) (message := message) pos y Complex.I 1 +
      2 ^ n / 2 * Complex.I_mul_I
  rw [signCode, act_append]
  simp only [mulVec_sum, act_phaseAt_state pos (show N < q by omega), mulVec_smul, act_turnCode hD room, smul_add,
    Finset.sum_add_distrib]
  rw [← Finset.sum_smul, smul_smul, mean, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun J _ => (add_smul _ _ _).symm.trans (congrArg (· • _) (by split_ifs <;> ring))

/-- **An honest signature is always accepted.** -/
theorem sum_outcomeProb_verifies (pos : 0 < n) {t : Table N (n + (n + 1))} (ht : WellFormed t)
    {P : Netlist (Fin (n + (n + 1))) (Fin (N + (n + (n + 1))))} (hP : P.run = forward t)
    {Q : Netlist (Fin (N + (n + (n + 1)))) (Fin (n + (n + 1)))} (hQ : Q.run = backward t)
    (hD : ∀ s, D.run s 0 = dual t s) (room : N + (n + (n + 1)) + (n + (n + 1)) + 2 + P.1 + Q.1 + D.1 ≤ q) :
    ∑ key : Str N, outcomeProb
      (act q (signCode N _ D message) *ᵥ proj (firstBits N · = key) *ᵥ act q (generateCode N _ P Q) *ᵥ zeros)
      (fun z => Verifies t key message (firstBits _ z)) = 1 := by
  classical
  obtain ⟨π, name, unname, cosets, hname, rfl⟩ := ht
  replace hP := hP.trans forward_table
  have back := backward_table (D := Orthogonal cosets fun _ => False)
    (leftInverse_programs π.symm_apply_apply hname cosets)
  -- The state after generating, after measuring the key, and after signing.
  have generated : act q (generateCode N _ P Q) *ᵥ zeros =
      invSqrtTwo ^ (n + (n + 1)) • ∑ h, ∑ J, state q (pointOf cosets (name h) J) := by
    rw [act_generateCode (by rw [hP, hQ]; exact back) (by omega), hP,
      Equiv.sum_comp π fun x => state q (pointOf cosets (name (right x)) (left x)), Finset.sum_comm]
    exact congrArg _ (sum_left_right fun J h => state q (pointOf cosets (name h) J))
  have measured (key y : Str N) : proj (firstBits N · = key) *ᵥ ∑ J, state q (pointOf cosets y J) =
      (if y = key then 1 else 0 : ℂ) • ∑ J, state q (pointOf cosets y J) := by
    have first (s : Named N n) : fit N s = left s := funext fun j => dite_eq_left (by omega)
    rw [mulVec_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun J _ =>
      (proj_state (by omega) (· = key) _).trans (by simp only [first, pointOf, left_append])
  let a (key : Str N) (p : Str (n + 1) × Str n) : ℂ := invSqrtTwo ^ (n + (n + 1)) * ((if name p.1 = key then 1 else 0) *
    if Says message (pointOf cosets (name p.1) p.2) then Complex.I - 1 else 0)
  have signed (key : Str N) :
      act q (signCode N _ D message) *ᵥ proj (firstBits N · = key) *ᵥ act q (generateCode N _ P Q) *ᵥ zeros =
      ∑ p, a key p • state q (pointOf cosets (name p.1) p.2) := by
    rw [generated, mulVec_smul, mulVec_smul, mulVec_sum, mulVec_sum, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [measured, mulVec_smul, act_signCode pos (fun s => by rw [hD]; exact dual_table s) (by omega)]
    simp only [Finset.smul_sum, smul_smul, a]
  -- Every point that is left is a valid signature, and their weights add up to one.
  have distinct : Injective fun p : Str (n + 1) × Str n => pointOf cosets (name p.1) p.2 :=
    LeftInverse.injective (g := fun s => (unname (left s), left (right s))) fun p => by simp [pointOf, hname _]
  have accepted (key : Str N) := outcomeProb_sum (q := q) (by omega) distinct (a key)
    (E := Verifies (programs (fun x => π x) (fun x => π.symm x) name unname cosets fun _ => False) key message)
    fun p ne => by
      have := back (π.symm (Fin.append p.2 p.1))
      simp only [Equiv.apply_symm_apply, left_append, right_append] at this
      refine ⟨(congrArg _ this).trans ((congrFun forward_table _).trans (by simp)), ?_, ?_⟩ <;> by_contra h
      · exact ne (by simp [a, show name p.1 ≠ key by simpa [pointOf] using h])
      · exact ne (by simp [a, h])
  have weight (p : Str (n + 1) × Str n) :
      ∑ key, ‖a key p‖ ^ 2 =
        2⁻¹ ^ (n + (n + 1)) * (2 * if Says message (pointOf cosets (name p.1) p.2) then 1 else 0) := by
    have root : ‖invSqrtTwo‖ ^ 2 = 2⁻¹ := by rw [pow_two, ← norm_mul, invSqrtTwo, invSqrtTwo_mul_self]; simp
    have two : ‖Complex.I - 1‖ ^ 2 = 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
    rw [Finset.sum_eq_single (name p.1) (fun key _ ne => by simp [a, ne.symm]) (by simp)]
    simp only [a, ite_true, one_mul, norm_mul, norm_pow, mul_pow, pow_right_comm ‖invSqrtTwo‖ _ 2, root]
    split_ifs <;> simp [two]
  simp only [signed, accepted]
  rw [Finset.sum_comm]
  simp only [weight, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun h _ => by rw [← Finset.mul_sum, ← Finset.mul_sum, sum_says pos]).trans ?_
  simp [pow_add]
  field_simp

end LossyFunctions.OneShot
