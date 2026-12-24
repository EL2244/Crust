import PolynomialFactoring.Arithmetic.Effective
import PolynomialFactoring.Algorithm.Recursion
import PolynomialFactoring.Nonresidues.Finds
import Shared.Algebra.Fields.Basic

/-!
# A nonresidue from a Gauss sum

Let the field `F`, with `q` elements, contain the `r`th roots of unity, and let `q` not be an `r`th power modulo a small
prime `l`. Take the Gauss sum of a character `χ` of order `r` modulo `l`. Its `r`th power is a product of Jacobi sums,
which lies in `F` and is easy to compute. But Frobenius divides the Gauss sum by `χ q ≠ 1`, so no `r`th root of that
product lies in `F`.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Finset

section Characters

variable {E F L : Type} [Field E] [Fintype E] [Field F] [Field L] [Algebra F L] {χ : MulChar E F} {r : ℕ} {ζ : F}

/-- The `r`th power of the Gauss sum of `χ`, as a product of Jacobi sums. -/
def gaussPower (χ : E → F) (r : ℕ) : F :=
  χ (-1) * Fintype.card E * ∏ i ∈ range (r - 2), ∑ x, χ x * χ (1 - x) ^ (i + 1)

theorem algebraMap_gaussPower {ψ : AddChar E L} (primitive : ψ.IsPrimitive) (prime : r.Prime) (pow : χ ^ r = 1)
    (ne : χ ≠ 1) : algebraMap F L (gaussPower χ r) = gaussSum (χ.ringHomComp (algebraMap F L)) ψ ^ r := by
  have := Fact.mk prime
  have order : orderOf (χ.ringHomComp (algebraMap F L)) = r := orderOf_eq_prime
    (by rw [MulChar.ringHomComp_pow, pow, MulChar.ringHomComp_one])
    ((MulChar.ringHomComp_ne_one_iff (algebraMap F L).injective).2 ne)
  have formula := gaussSum_pow_eq_prod_jacobiSum (order.symm ▸ prime.two_le) primitive
  rw [order, prod_Ico_eq_prod_range] at formula
  simp [formula, gaussPower, jacobiSum, MulChar.pow_apply', add_comm 1, Nat.sub_sub]

/-- Frobenius divides a Gauss sum by `χ q`. -/
theorem mul_gaussSum_pow_card [Fintype F] (χ : MulChar E F) (ψ : AddChar E L) (ne : (Fintype.card F : E) ≠ 0) :
    algebraMap F L (χ (Fintype.card F)) * gaussSum (χ.ringHomComp (algebraMap F L)) ψ ^ Fintype.card F =
      gaussSum (χ.ringHomComp (algebraMap F L)) ψ := by
  refine .trans (congrArg _ ?_) (gaussSum_mulShift (χ.ringHomComp (algebraMap F L)) ψ (Units.mk0 _ ne))
  rw [← FiniteField.frobeniusAlgHom_apply F, gaussSum, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul, MulChar.ringHomComp_apply, AlgHom.commutes, FiniteField.frobeniusAlgHom_apply, Units.val_mk0,
    AddChar.mulShift_spec']

/-- If `χ q ≠ 1`, then the `r`th power of the Gauss sum has no `r`th root in `F`. -/
theorem pow_ne_gaussPower [Fintype F] (prime : r.Prime) (hζ : IsPrimitiveRoot ζ r) (pow : χ ^ r = 1)
    (ne : (Fintype.card F : E) ≠ 0) (moves : χ (Fintype.card F) ≠ 1) (x : F) : x ^ r ≠ gaussPower χ r := fun root => by
  have nontrivial : χ ≠ 1 := fun one => moves (by rw [one, MulChar.one_apply ne.isUnit])
  have chars : ringChar F ≠ ringChar E := fun same =>
    ne ((ringChar.spec E _).2 (same ▸ ringChar.dvd (FiniteField.cast_card_eq_zero F)))
  have card : (Fintype.card E : F) ≠ 0 := by
    obtain ⟨k, prime, card⟩ := FiniteField.card E (ringChar E)
    rw [card, Nat.cast_pow]
    exact pow_ne_zero _ (CharP.cast_ne_zero_of_ne_of_prime F prime chars)
  obtain ⟨n, ψ, primitive⟩ := AddChar.FiniteField.primitiveChar E F chars
  have inj := (algebraMap F (CyclotomicField n F)).injective
  have nonzero := gaussSum_ne_zero_of_nontrivial (by simpa using inj.ne card)
    ((MulChar.ringHomComp_ne_one_iff inj).2 nontrivial) primitive
  have frobenius := mul_gaussSum_pow_card χ ψ ne
  have power := algebraMap_gaussPower primitive prime pow nontrivial
  generalize gaussSum (χ.ringHomComp (algebraMap F (CyclotomicField n F))) ψ = G at nonzero frobenius power
  -- The Gauss sum would be `x` times a power of `ζ`, and Frobenius would fix it.
  rw [← root, map_pow] at power
  have mem : G ∈ Polynomial.nthRoots r (G ^ r) := (Polynomial.mem_nthRoots prime.pos).2 rfl
  rw [(hζ.map_of_injective inj).nthRoots_eq power] at mem
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 mem
  rw [← map_pow, ← map_mul] at nonzero frobenius
  rw [← map_pow, FiniteField.pow_card, mul_eq_right₀ nonzero] at frobenius
  exact moves (inj (by rw [frobenius, map_one]))

/-- The character that takes a generator to `ζ` is `1` only at `r`th powers. -/
theorem exists_character {γ q : E} (prime : r.Prime) (hζ : IsPrimitiveRoot ζ r) (ne : γ ≠ 0)
    (generates : ∀ x : E, x ≠ 0 → ∃ i : ℕ, γ ^ i = x) (nonpower : ∀ x, x ^ r ≠ q) :
    ∃ χ : MulChar E F, χ γ = ζ ∧ χ ^ r = 1 ∧ χ q ≠ 1 := by
  have := NeZero.mk prime.ne_zero
  have nonzero : q ≠ 0 := fun zero => nonpower 0 (by rw [zero, zero_pow prime.ne_zero])
  have cyclic (x : Eˣ) : x ∈ Subgroup.zpowers (Units.mk0 γ ne) :=
    let ⟨i, hi⟩ := generates x x.ne_zero
    ⟨i, Units.ext (by simpa using hi)⟩
  classical
  have dvd : r ∣ Fintype.card Eˣ := by
    by_contra coprime
    rw [← prime.coprime_iff_not_dvd, ← Nat.card_eq_fintype_card] at coprime
    obtain ⟨x, hx⟩ := coprime.symm.pow_left_bijective.2 (Units.mk0 q nonzero)
    exact nonpower x (congrArg Units.val hx)
  have root := rootsOfUnity_le_of_dvd dvd hζ.toRootsOfUnity.2
  obtain ⟨χ, value⟩ : ∃ χ : MulChar E F, χ γ = ζ := ⟨_, MulChar.ofRootOfUnity_spec root cyclic⟩
  refine ⟨χ, value, (MulChar.eq_iff cyclic _ _).2 ?_, fun one => ?_⟩
  · rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, Units.val_mk0, value, hζ.pow_eq_one]
  · obtain ⟨i, rfl⟩ := generates q nonzero
    rw [map_pow, value, hζ.pow_eq_one_iff_dvd] at one
    obtain ⟨j, rfl⟩ := one
    exact nonpower (γ ^ j) (pow_mul' ..).symm

end Characters

variable {α : Type} {e : α → Tree} {F : α → Type} [∀ a, Coded (F a)] [∀ a, Field (F a)] {r n l : α → ℕ} {ζ : ∀ a, F a}

/-- Modulo a small prime, a generator and the logarithms to it are found by trial. -/
theorem exists_logarithms [∀ a, Fact (l a).Prime] (hl : PTime e l) :
    ∃ (γ : ∀ a, ZMod (l a)) (log : ∀ a, ZMod (l a) → ℕ),
      (PTime (ext e fun a => ZMod (l a)) fun p => log p.1 p.2) ∧ ∀ a, γ a ≠ 0 ∧ ∀ x, x ≠ 0 → γ a ^ log a x = x := by
  obtain ⟨γ, hγ, generates⟩ := PDec.exists_ptime (Listed.zmod hl)
    (p := fun a γ => γ ≠ 0 ∧ ∀ x : ZMod (l a), x ≠ 0 → ∃ i < l a - 1, γ ^ i = x) (by polytime) fun a => by
      obtain ⟨γ, primitive, generates⟩ := FiniteField.exists_generator (ZMod (l a))
      exact ⟨γ, primitive.ne_zero (Nat.sub_ne_zero_of_lt Fintype.one_lt_card),
        by simpa only [ZMod.card] using generates⟩
  obtain ⟨log, time, correct⟩ := exists_ptime_search (e := ext e fun a => ZMod (l a))
    (P := fun p i => γ p.1 ^ i = p.2) (n := fun p => l p.1 - 1) (by polytime) (by polytime)
  refine ⟨γ, fun a x => log ⟨a, x⟩, time, fun a => ⟨(generates a).1, fun x ne => ?_⟩⟩
  obtain ⟨i, lt, eq⟩ := (generates a).2 x ne
  exact correct ⟨a, x⟩ i lt eq

/-- A nonresidue is found from a small prime modulo which the order of the field is not an `r`th power. -/
theorem finds_nonresidue_of_prime [∀ a, Fact (l a).Prime] (hF : Effective e F) (hr : PTime e r) (hζ : PTime e ζ)
    (hl : PTime e l) (prime : ∀ a, (r a).Prime) (primitive : ∀ a, IsPrimitiveRoot (ζ a) (r a))
    (nonpower : ∀ a (x : ZMod (l a)), x ^ r a ≠ Nat.card (F a)) : Finds e fun a (ν : F a) => ∀ x, x ^ r a ≠ ν := by
  obtain ⟨γ, log, time, correct⟩ := exists_logarithms hl
  have := hF.add
  have := hF.mul
  have formula (χ : ∀ a, ZMod (l a) → F a) (hχ : PTime (ext e fun a => ZMod (l a)) fun p => χ p.1 p.2) :
      PTime e fun a => gaussPower (χ a) (r a) := by
    simp only [gaussPower, ZMod.card]
    polytime
  refine ⟨_, formula (fun a x => if x = 0 then 0 else ζ a ^ log a x) (by polytime), fun a => ?_⟩
  obtain ⟨χ, value, pow, moves⟩ := exists_character (prime a) (primitive a) (correct a).1
    (fun x ne => ⟨_, (correct a).2 x ne⟩) (nonpower a)
  have same (x : ZMod (l a)) : (if x = 0 then 0 else ζ a ^ log a x) = χ x := by
    split_ifs with zero
    · rw [zero, χ.map_zero]
    · rw [← value, ← map_pow, (correct a).2 x zero]
  have := hF.finite a
  have := Fintype.ofFinite (F a)
  have ne := (nonpower a 0).symm
  rw [zero_pow (prime a).ne_zero] at ne
  rw [Nat.card_eq_fintype_card] at ne moves
  simpa only [same] using pow_ne_gaussPower (prime a) (primitive a) pow ne moves

/-- It is enough to know a bound on such a prime. -/
theorem finds_nonresidue (hF : Effective e F) (hr : PTime e r) (hζ : PTime e ζ) (hn : PBound e n)
    (prime : ∀ a, (r a).Prime) (primitive : ∀ a, IsPrimitiveRoot (ζ a) (r a))
    (small : ∀ a, ∃ l ≤ n a, l.Prime ∧ ∀ x : ZMod l, x ^ r a ≠ Nat.card (F a)) :
    Finds e fun a (ν : F a) => ∀ x, x ^ r a ≠ ν := by
  obtain ⟨N, hN, le⟩ := hn.exists_ptime
  have test : PDec (ext (ext e fun _ => ℕ) fun _ => ℕ) fun p => p.2 ^ r p.1.1 % p.1.2 = Nat.card (F p.1.1) % p.1.2 :=
    have modulus := (PTime.var (e := e) (ι := fun _ => ℕ)).btime.weaken (ι := fun _ => ℕ)
    (PDec.eq ((PTime.var.btime.powNat hr.weaken.weaken).modNat modulus) (hF.card.weaken.weaken.modNat modulus)).congr
      (by simp)
  obtain ⟨l, hl, found⟩ := exists_ptime_search hN.succ
    (P := fun a l => l.Prime ∧ ∀ x < l, ¬x ^ r a % l = Nat.card (F a) % l) (by polytime)
  have good (a : α) : (l a).Prime ∧ ∀ x < l a, ¬x ^ r a % l a = Nat.card (F a) % l a := by
    obtain ⟨l, bound, prime, nonpower⟩ := small a
    exact found a l (Nat.lt_succ_of_le (bound.trans (le a)))
      ⟨prime, fun x _ eq => nonpower x (by rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', eq])⟩
  have (a : α) : Fact (l a).Prime := ⟨(good a).1⟩
  refine finds_nonresidue_of_prime hF hr hζ hl prime primitive fun a x eq => (good a).2 x.val x.val_lt ?_
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, ZMod.natCast_zmod_val, eq]

end PolynomialFactoring
