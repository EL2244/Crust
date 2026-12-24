import NumberPartitioning.Background.Machines.Sampling

/-!
# Primes can be recognized in randomized polynomial time

This is Lehmann's test. Modulo an odd prime `n`, the power `a ^ ((n - 1) / 2)` is `±1` for every `a ≠ 0`, and is often `-1`.
Modulo an odd composite number it is either never `-1`, or often not `±1`.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography

section Test
variable {n : ℕ}

/-- The residue `a` behaves as Euler's criterion says it does modulo a prime. -/
abbrev ObeysEuler (a : ZMod n) : Prop := a = 0 ∨ a ^ (n / 2) = 1 ∨ a ^ (n / 2) = -1

theorem obeysEuler_of_prime (prime : n.Prime) (a : ZMod n) : ObeysEuler a :=
  have := Fact.mk prime
  or_iff_not_imp_left.2 (ZMod.pow_div_two_eq_neg_one_or_one n)

/-- Modulo a composite number, some nonzero residue has square 0, or some residue other than 0 and 1 is its own square. -/
theorem exists_nilpotent_or_idempotent (large : 2 ≤ n) (composite : ¬n.Prime) :
    (∃ r : ZMod n, r ≠ 0 ∧ r * r = 0) ∨ ∃ ε : ZMod n, ε ≠ 0 ∧ ε ≠ 1 ∧ ε * ε = ε := by
  obtain ⟨p, prime, r, factors⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have r_pos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have r_ne_one : r ≠ 1 := by rintro rfl; exact composite (by rwa [factors, mul_one])
  have nonzero {d : ℕ} (pos : 0 < d) (lt : d < p * r) : (d : ZMod n) ≠ 0 := fun zero =>
    absurd (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff _ _).1 zero)) (by omega)
  have hp := nonzero prime.pos (lt_mul_of_one_lt_right prime.pos (by omega))
  have hr := nonzero r_pos (lt_mul_of_one_lt_left r_pos prime.one_lt)
  have product : (p * r : ZMod n) = 0 := by rw [← Nat.cast_mul, ← factors, ZMod.natCast_self]
  by_cases divides : p ∣ r
  · obtain ⟨d, hd⟩ := divides
    have multiple : (r : ZMod n) = p * d := by rw [hd, Nat.cast_mul]
    exact Or.inl ⟨r, hr, by linear_combination d * product + r * multiple⟩
  · obtain ⟨u, v, bezout⟩ : ∃ u v : ZMod n, 1 = p * u + r * v := ⟨p.gcdA r, p.gcdB r, by
      simpa [Nat.Coprime.gcd_eq_one (prime.coprime_iff_not_dvd.2 divides)] using
        congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab p r)⟩
    exact Or.inr ⟨r * v, fun zero => hr (by linear_combination r * bezout + u * product + r * zero),
      fun one => hp (by linear_combination v * product - p * one),
      by linear_combination (-(r * v)) * bezout - u * v * product⟩

/-- If the power is ever `-1` modulo an odd composite number, then for some unit it is not `±1`. -/
theorem exists_unit_against_euler (odd : n % 2 = 1) (large : 2 < n) (composite : ¬n.Prime) {a : ZMod n}
    (negative : a ^ (n / 2) = -1) : ∃ b : ZMod n, IsUnit b ∧ b ^ (n / 2) ≠ 1 ∧ b ^ (n / 2) ≠ -1 := by
  have pos : n / 2 ≠ 0 := by omega
  have half : (2 * (n / 2 : ℕ) + 1 : ZMod n) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 * (n / 2) + 1) n).2 (dvd_of_eq (by omega))
  generalize n / 2 = h at *
  rcases exists_nilpotent_or_idempotent large.le composite with ⟨r, nonzero, square⟩ | ⟨ε, ne_zero, ne_one, square⟩
  · have power (j : ℕ) : (1 + r) ^ j = 1 + j * r := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ih]; push_cast; linear_combination j * square
    have not_one : (1 + r) ^ (h * 2) ≠ 1 := fun one => nonzero (by
      rw [power] at one; push_cast at one; linear_combination r * half - one)
    rw [pow_mul] at not_one
    exact ⟨1 + r, isUnit_iff_exists_inv.2 ⟨1 - r, by linear_combination -square⟩, fun eq => not_one (by rw [eq]; ring),
      fun eq => not_one (by rw [eq]; ring)⟩
  · have power (j : ℕ) : (ε * a + (1 - ε)) ^ j = ε * a ^ j + (1 - ε) := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ih]; linear_combination (a ^ j - 1) * (a - 1) * square
    have value : (ε * a + (1 - ε)) ^ h = 1 - 2 * ε := by rw [power, negative]; ring
    refine ⟨ε * a + (1 - ε), (isUnit_pow_iff pos).1 ?_, ?_, ?_⟩ <;> rw [value]
    · exact isUnit_iff_exists_inv.2 ⟨1 - 2 * ε, by linear_combination 4 * square⟩
    · exact fun eq => ne_zero (by linear_combination ε * half + h * eq)
    · exact fun eq => ne_one (by linear_combination (ε - 1) * half + h * eq)

variable [NeZero n]

/-- A set of residues is not much more than half of them if a unit moves its nonzero members out of it. -/
theorem pr_le_two_thirds (large : 2 < n) {E : ZMod n → Prop} {b : ZMod n} (unit : IsUnit b)
    (moves : ∀ a, a ≠ 0 → E a → ¬E (b * a)) : (unif (ZMod n)).pr E ≤ 2 / 3 := by
  have split := (unif (ZMod n)).pr_le_add (E := E) (F := (· = 0)) (G := fun a => ¬E (b * a))
    fun a h => or_iff_not_imp_left.2 fun ne => moves a ne h
  have moved := pr_unif_comp (law_bijective (IsUnit.isUnit_iff_mulLeft_bijective.1 unit)) fun a => ¬E a
  have zero : (1 : ℝ) / n ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large)
  rw [moved, Law.pr_not, pr_unif_eq, ZMod.card] at split
  linarith

/-- Modulo an odd prime, the power is `-1` for at least a third of the residues. -/
theorem pr_not_negative_le (prime : n.Prime) (large : 2 < n) : ((unif (ZMod n)).pr fun a => a ^ (n / 2) ≠ -1) ≤ 2 / 3 := by
  have := Fact.mk prime
  obtain ⟨b, nonsquare⟩ := FiniteField.exists_nonsquare ((ZMod.ringChar_zmod_n n).trans_ne large.ne')
  have nonzero : b ≠ 0 := fun zero => nonsquare (zero ▸ .zero)
  rw [ZMod.euler_criterion n nonzero] at nonsquare
  have negative := ((obeysEuler_of_prime prime b).resolve_left nonzero).resolve_left nonsquare
  refine pr_le_two_thirds large (IsUnit.mk0 b nonzero) fun a ha positive => not_not.2 ?_
  rw [mul_pow, negative, ((obeysEuler_of_prime prime a).resolve_left ha).resolve_right positive, mul_one]

/-- If the power is ever `-1` modulo an odd composite number, then at least a third of the residues give the number away. -/
theorem pr_obeysEuler_le (odd : n % 2 = 1) (large : 2 < n) (composite : ¬n.Prime) {a : ZMod n}
    (negative : a ^ (n / 2) = -1) : (unif (ZMod n)).pr ObeysEuler ≤ 2 / 3 := by
  obtain ⟨b, unit, ne_one, ne_neg⟩ := exists_unit_against_euler odd large composite negative
  refine pr_le_two_thirds large unit fun x nonzero obeys product => ?_
  have product := product.resolve_left (mt unit.mul_right_eq_zero.1 nonzero)
  rcases obeys.resolve_left nonzero with sign | sign <;> simp [mul_pow, sign, ne_one, ne_neg, neg_eq_iff_eq_neg] at product

/-- **Lehmann's test** draws `t` residues. It accepts if all obey Euler's criterion and one of them gives `-1`. -/
def lehmannTest (n t : ℕ) [NeZero n] : Law Bool :=
  ((unif (ZMod n)).iid (Fin t)).map fun a => decide ((∀ i, ObeysEuler (a i)) ∧ ∃ i, a i ^ (n / 2) = -1)

theorem close_lehmannTest (odd : n % 2 = 1) (large : 2 < n) (t : ℕ) :
    Close ((2 / 3) ^ t) (lehmannTest n t) (Law.pure (decide n.Prime)) := by
  have always {E : ZMod n → Prop} (h : (unif (ZMod n)).pr E ≤ 2 / 3) :
      (((unif (ZMod n)).iid (Fin t)).pr fun a => ∀ i, E (a i)) ≤ (2 / 3) ^ t := by
    rw [Law.pr_iid_forall, Fintype.card_fin]
    exact pow_le_pow_left₀ (Law.pr_nonneg _ _) h t
  rw [← Law.map_const ((unif (ZMod n)).iid (Fin t))]
  refine (close_map_map _ _ _).mono ?_
  by_cases prime : n.Prime
  · refine (Law.pr_mono _ fun a wrong i negative => wrong ?_).trans (always (pr_not_negative_le prime large))
    exact decide_eq_decide.2 (iff_of_true ⟨fun _ => obeysEuler_of_prime prime _, i, negative⟩ prime)
  by_cases ever : ∃ a : ZMod n, a ^ (n / 2) = -1
  · refine (Law.pr_mono _ fun a wrong => not_not.1 fun fails => wrong ?_).trans
      (always (pr_obeysEuler_le odd large prime ever.choose_spec))
    exact decide_eq_decide.2 (iff_of_false (fun h => fails h.1) prime)
  · refine (Law.pr_eq_zero _ fun a wrong => wrong ?_).trans_le (by positivity)
    exact decide_eq_decide.2 (iff_of_false (fun ⟨_, i, negative⟩ => ever ⟨a i, negative⟩) prime)

end Test

universe u
variable {α : Type u} {e : α → Tree} {n t : α → ℕ}

theorem papprox_lehmannTest [∀ a, NeZero (n a)] (hn : BTime e n) (ht : PTime e t) :
    PApprox e fun a => lehmannTest (n a) (t a) := by
  refine (((papprox_residue hn).iid (.fin ht)).map
    (f := fun a x => decide ((∀ i, ObeysEuler (x i).val) ∧ ∃ i, (x i).val ^ (n a / 2) = -1)) (by polytime)).congr fun a => ?_
  rw [law, Law.iid, Law.pi_map]
  rfl

/-- **Primality** is decided in polynomial time, with exponentially small error. -/
theorem papprox_prime (hn : BTime e n) : PApprox e fun a => Law.pure (decide (n a).Prime) := by
  -- The test is run on `n` if this is odd and above 2, and its answer is ignored otherwise.
  have isOdd : PDec e fun a => n a % 2 = 1 ∧ 2 < n a :=
    (PDec.eqBinary (hn.modNat (.const 2)) (.const 1)).and (.ltBinary (.const 2) hn)
  let n' (a : α) : ℕ := if n a % 2 = 1 ∧ 2 < n a then n a else 3
  have hn' : BTime e n' := .ite isOdd hn (.const 3)
  have odd (a) : n' a % 2 = 1 ∧ 2 < n' a := by dsimp only [n']; split_ifs <;> omega
  have nonzero (a : α) : NeZero (n' a) := ⟨by have := odd a; omega⟩
  have test : PApprox e fun a => Law.pure (decide (n' a).Prime) := by
    have rounds : PTime (ext e fun _ => ℕ) fun p => 2 * p.2 := by ptime
    refine papprox_of_limit (ρ := fun a t => lehmannTest (n' a) (2 * t))
      (papprox_lehmannTest (n := fun p : Σ _ : α, ℕ => n' p.1) hn'.weaken rounds)
      fun a t => (close_lehmannTest (odd a).1 (odd a).2 _).mono ?_
    rw [pow_mul, ← one_div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) t
  refine (PApprox.ite isOdd test (.pure (.decide (.eqBinary hn (.const 2))))).congr fun a => ?_
  by_cases h : n a % 2 = 1 ∧ 2 < n a
  · rw [ite_eq_left h, show n' a = n a from ite_eq_left h]
  · rw [ite_eq_right h]
    exact congrArg _ (decide_eq_decide.2
      ⟨fun prime => by have := prime.eq_two_or_odd; have := prime.two_le; omega, fun two => two ▸ Nat.prime_two⟩)

end NumberPartitioning
