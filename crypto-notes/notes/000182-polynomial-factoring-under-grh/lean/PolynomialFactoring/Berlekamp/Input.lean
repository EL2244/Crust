import PolynomialFactoring.Arithmetic.PrimeFields

/-!
# Reading the input

The prime, the field and the polynomial can be read from the input string of `FactorsInTime`, whose length is polynomial
in the degree and `log q`.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial BinaryResidues

/-- An instance of the factoring problem. -/
structure Input where
  p : ℕ
  h : (ZMod p)[X]
  f : (AdjoinRoot h)[X]
  prime : p.Prime
  monic : h.Monic
  irreducible : Irreducible h
  degree : 3 ≤ f.natDegree

namespace Input

instance (a : Input) : Fact a.p.Prime := ⟨a.prime⟩

instance (a : Input) : Fact (Irreducible a.h) := ⟨a.irreducible⟩

/-- What the machine is given. -/
def written (a : Input) : Binary ℕ × List (Binary ℕ) × List (List (Binary ℕ)) :=
  (⟨a.p⟩, writeModP a.h, writePolynomial a.monic a.f)

/-- The input string determines the field and the polynomial. -/
theorem written_injective : Function.Injective written := by
  rintro ⟨p, h, f, prime, monic, _, _⟩ ⟨p', h', f', _, _, _, _⟩ eq
  simp only [written, Prod.mk.injEq, Binary.mk.injEq] at eq
  obtain ⟨rfl, sameField, samePolynomial⟩ := eq
  have := Fact.mk prime
  obtain rfl : h = h' := enc_injective (by rw [← enc_writeModP, sameField, enc_writeModP])
  obtain rfl : f = f' := enc_injective (by rw [← enc_writePolynomial monic, samePolynomial, enc_writePolynomial])
  rfl

instance : Coded Input := .comap written written_injective

variable {e : Input → Tree}

theorem btime_p (given : PTime e fun a => a) : BTime e p := PTree.fst given

theorem modulus (given : PTime e fun a => a) : Modulus e h :=
  ⟨(PTree.snd given).fst.congr fun a => (enc_writeModP a.h).symm, monic⟩

theorem ptime_f (given : PTime e fun a => a) : PTime e f :=
  (PTree.snd given).snd.congr fun a => (enc_writePolynomial a.monic a.f).symm

/-- The length of the input is polynomial in the two degrees and `log p`. -/
theorem pbound_codeLength (hn : PBound e fun a => a.f.natDegree) (hm : PBound e fun a => a.h.natDegree)
    (hp : PBound e fun a => Nat.log 2 a.p) : PBound e fun a => codeLength a := by
  have number := SmallIf.lt_two_pow (hp.add (.const 1))
  have element := number.list (hm.add (.const 1))
  obtain ⟨b, hb, le⟩ := number.prod (element.prod (element.list (hn.add (.const 1))))
  refine hb.of_le fun a => (codeLength_eq a).trans_le (le a a.written ?_)
  have lt := Nat.lt_pow_succ_log_self Nat.one_lt_two a.p
  have short (g : (ZMod a.p)[X]) (le : g.natDegree ≤ a.h.natDegree) :
      (writeModP g).length ≤ a.h.natDegree + 1 ∧ ∀ x ∈ writeModP g, x.val < 2 ^ (Nat.log 2 a.p + 1) :=
    ⟨(List.length_map _).trans_le ((length_coeffList_le g).trans (Nat.succ_le_succ le)),
      List.forall_mem_map.2 fun c _ => c.val_lt.trans lt⟩
  exact ⟨lt, short _ le_rfl, (List.length_map _).trans_le (length_coeffList_le a.f),
    List.forall_mem_map.2 fun x _ => short _ (remainder_eq a.monic x ▸ natDegree_remainder_le a.monic x)⟩

end Input

end PolynomialFactoring
