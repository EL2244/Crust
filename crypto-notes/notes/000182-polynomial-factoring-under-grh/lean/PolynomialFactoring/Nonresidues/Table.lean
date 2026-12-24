import PolynomialFactoring.Arithmetic.PrimeFields
import PolynomialFactoring.Nonresidues.GaussSum
import PolynomialFactoring.Nonresidues.RootsOfUnity
import PolynomialFactoring.Zeta.SmallPrime

/-!
# Nonresidues under the generalized Riemann hypothesis (Theorem 9.1)

This is a theorem of Huang (J. Algorithms 12, 1991). The primes `r` are taken in order. With nonresidues for the smaller
ones we build the field of the `r`th roots of unity. A zero-free half-plane gives a small prime modulo which `p` is not
an `r`th power, and a Gauss sum for that prime gives the next nonresidue.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial

/-- The entry of the table for `r`: three polynomials of low degree, which for a prime other than the characteristic are
a field, a root of unity and a nonresidue. -/
def IsEntry {K : Type} [Field K] (r : ℕ) (d : K[X] × K[X] × K[X]) : Prop :=
  (d.1.natDegree ≤ r ∧ d.2.1.natDegree ≤ r ∧ d.2.2.natDegree ≤ r) ∧
    (r.Prime → (r : K) ≠ 0 → IsNonresidue r d.1 d.2.1 d.2.2)

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Field (K a)] [∀ a, Coded (K a)] {r : α → ℕ}

/-- An irreducible factor of `Φᵣ` is completed to an entry. -/
theorem ZeroFreeHalfPlane.finds_entry_of_factor {h : ∀ a, (K a)[X]} [∀ a, Fact (Irreducible (h a))]
    (free : ZeroFreeHalfPlane) (hK : Effective e K) (card : ∀ a, (Nat.card (K a)).Prime) (hr : PTime e r)
    (prime : ∀ a, (r a).Prime ∧ (r a : K a) ≠ 0) (hh : Modulus e h) (dvd : ∀ a, h a ∣ cyclotomic (r a) (K a)) :
    Finds e fun a => IsEntry (K := K a) (r a) := by
  have degree (a : α) : (h a).natDegree < r a := (natDegree_le_of_dvd (dvd a) (cyclotomic_ne_zero _ _)).trans_lt
    ((natDegree_cyclotomic ..).trans_lt (Nat.totient_lt _ (prime a).1.one_lt))
  have primitive (a : α) : IsPrimitiveRoot (AdjoinRoot.root (h a)) (r a) := by
    have := NeZero.mk (prime a).2
    have : NeZero (r a : AdjoinRoot (h a)) := .nat_of_injective (AdjoinRoot.of (h a)).injective
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic _ (AdjoinRoot.of (h a))]
    exact (AdjoinRoot.isRoot_root _).dvd (Polynomial.map_dvd _ (dvd a))
  obtain ⟨c, small⟩ := free.exists_small_prime
  have hζ := PTime.adjoinRootRoot hK hh
  obtain ⟨ν, hν, nonresidue⟩ := finds_nonresidue (F := fun a => AdjoinRoot (h a)) (hK.adjoinRoot hh) hr hζ
    ((hr.addNat (BTime.log (.const 2) hK.card)).pbound.pow c) (fun a => (prime a).1) primitive fun a => by
      -- The degree of the field is prime to `r`, so its order is an `r`th power only where `p` is.
      obtain ⟨l, le, hl, nonpower⟩ := small _ _ (card a) (prime a).1
      have := Fact.mk hl
      refine ⟨l, le, hl, fun x eq => ?_⟩
      rw [card_adjoinRoot (hh.monic a), Nat.cast_pow] at eq
      have coprime := Nat.coprime_of_lt_prime (Fact.out : Irreducible (h a)).natDegree_pos.ne' (degree a) (prime a).1
      exact ((pow_mem_range_pow_of_coprime coprime.symm _).1 ⟨x, eq⟩).elim nonpower
  have low (a : α) (x : AdjoinRoot (h a)) := (natDegree_remainder_le (hh.monic a) x).trans (degree a).le
  exact ⟨fun a => (h a, remainder (AdjoinRoot.root (h a)), remainder (ν a)),
    hh.ptime.pair ((PTime.remainder hζ).pair (PTime.remainder hν)), fun a => ⟨⟨(degree a).le, low a _, low a _⟩,
      fun _ _ => ⟨hh.monic a, Fact.out, dvd a, by simpa using primitive a, by simpa using nonresidue a⟩⟩⟩

/-- Each entry is found from the earlier ones. -/
theorem ZeroFreeHalfPlane.finds_entry (free : ZeroFreeHalfPlane) (hK : Effective e K)
    (card : ∀ a, (Nat.card (K a)).Prime) (hr : PTime e r) (earlier : HasNonresiduesBelow e K r) :
    Finds e fun a => IsEntry (K := K a) (r a) := by
  let Usable (a : α) := (r a).Prime ∧ (r a : K a) ≠ 0
  refine .of_cases (c := Usable) (by simp only [Usable]; effective) ?_
    ⟨fun _ => (0, 0, 0), by effective, fun p => ⟨by simp, fun prime ne => absurd ⟨prime, ne⟩ p.2⟩⟩
  replace hK := hK.pull _ (ptree_sub (c := Usable))
  have (p : Subtype Usable) := Fact.mk p.2.1
  obtain ⟨l, hl, factors⟩ :=
    finds_factorization_cyclotomic hK hr.restrict (fun p => card p.1) (earlier.pull _ ptree_sub)
  have mem (p : Subtype Usable) : (l p).headD 0 ∈ l p := by
    have degree := congrArg natDegree (factors p).2
    rw [natDegree_cyclotomic] at degree
    cases h : l p
    · exact absurd (by simpa [h] using degree.symm) p.2.1.ne_zero
    · exact List.mem_cons_self
  have irreducible (p : Subtype Usable) := (factors p).1 _ (mem p)
  have associated (p : Subtype Usable) := associated_monicPart (irreducible p).ne_zero
  have (p : Subtype Usable) := Fact.mk ((associated p).irreducible (irreducible p))
  exact free.finds_entry_of_factor hK (fun p => card p.1) hr.restrict (fun p => p.2)
    (Modulus.monicPart hK (hl.headD (PTime.zeroPolynomial hK)))
    fun p => (associated p).symm.dvd.trans ((List.dvd_prod (mem p)).trans (factors p).2.dvd)

/-- **Theorem 9.1,** from a zero-free half-plane. Over a prime field, the field of the `r`th roots of unity, a
primitive one and an `r`th nonresidue are found in time polynomial in `r` and `log p`. -/
theorem ZeroFreeHalfPlane.hasNonresidues (free : ZeroFreeHalfPlane) (hK : Effective e K)
    (card : ∀ a, (Nat.card (K a)).Prime) : HasNonresidues e K := by
  replace hK := hK.pull _ (ptree_ext (ι := fun _ => ℕ))
  have zero := PTime.zeroPolynomial hK
  have short := SmallIf.natDegree_le hK PTime.var.pbound
  have small : SmallIf (ext e fun _ => ℕ) fun p d => ∃ r ≤ p.2, IsEntry (K := K p.1) r d :=
    (short.prod (short.prod short)).mono fun _ _ ⟨_, le, low, _⟩ => ⟨low.1.trans le, low.2.1.trans le, low.2.2.trans le⟩
  obtain ⟨find, time, correct⟩ := Finds.strong_induction _ (zero.pair (zero.pair zero)) PTime.var small
    fun ρ _ table hρ hr time entries =>
      free.finds_entry (hK.pull ρ hρ) (fun _ => card _) hr ⟨table, time, fun a r lt => (entries a r lt).2⟩
  exact ⟨fun a r => find ⟨a, r⟩, time, fun a r => (correct ⟨a, r⟩).2⟩

open BinaryResidues in
/-- The same on a Turing machine, which is given `p` in binary and `r` in unary. -/
theorem ZeroFreeHalfPlane.exists_machine_for_nonresidues (free : ZeroFreeHalfPlane) :
    ∃ (M : TuringMachine) (c : ℕ), ∀ (p r : ℕ) [Fact p.Prime], r.Prime → r ≠ p →
      ∃ h ζ ν : (ZMod p)[X], IsNonresidue r h ζ ν ∧ M.Outputs (encode (Binary.mk p, r))
        (encode (writeModP h, writeModP ζ, writeModP ν)) ((codeLength (Binary.mk p, r) + 1) ^ c) := by
  let P := {p : Binary ℕ // p.val.Prime}
  have (a : P) : Fact a.1.val.Prime := ⟨a.2⟩
  obtain ⟨find, time, correct⟩ := free.hasNonresidues (e := enc) (K := fun a : P => ZMod a.1.val)
    (Effective.zmod PTree.self) fun a => (Nat.card_zmod _).symm ▸ a.2
  obtain ⟨M, c, runs⟩ := PTime.polyTime (α := Σ _ : P, ℕ) time
  refine ⟨M, c, fun p r prime hr ne => ⟨_, _, _, correct ⟨⟨p⟩, prime.out⟩ r hr fun zero => ?_, ?_⟩⟩
  · exact ne ((Nat.prime_dvd_prime_iff_eq prime.out hr).1 ((ZMod.natCast_eq_zero_iff r p).1 zero)).symm
  · have written (x y z : (ZMod p)[X]) : encode (writeModP x, writeModP y, writeModP z) = encode (x, y, z) :=
      congrArg Complexity.Tree.word (congrArg₂ Complexity.Tree.node (enc_writeModP x)
        (congrArg₂ Complexity.Tree.node (enc_writeModP y) (enc_writeModP z)))
    rw [written]
    exact runs ⟨⟨⟨p⟩, prime.out⟩, r⟩

end PolynomialFactoring
