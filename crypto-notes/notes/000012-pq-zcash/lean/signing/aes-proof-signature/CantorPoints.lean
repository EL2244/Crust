import Aes256Instance
/-! The Cantor points of the byte format are distinct; om(0..3) are the roots of Y^4 + Y; the weights
be_i are nonzero. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes

lemma wd_xor (a b) : wd (a ^^^ b) = wd a + wd b := io_xor θ 64 a b
/-- A Cantor chain: be 0 = 1 and be (i+1)^2 + be (i+1) = be i. om p sums be i over the set bits of p. -/
noncomputable def om (be : ℕ → K) : ℕ → ℕ → K
  | 0, _ => 0
  | k + 1, p => om be k p + if p.testBit k then be k else 0
lemma om_shift (be : ℕ → K) (n) (h0 : be 0 = 1) (h : ∀ i < n, be (i + 1) ^ 2 + be (i + 1) = be i) :
    ∀ k ≤ n, ∀ p, om be (k + 1) p ^ 2 + om be (k + 1) p = om be k (p / 2)
  | 0, _, p => by simp only [om, h0]; split_ifs <;> simp [CharTwo.add_self_eq_zero]
  | k + 1, hk, p => by
    have := om_shift be n h0 h k (by omega) p
    rw [om.eq_2 be _ (k + 1), om.eq_2 be (p / 2) k, ← this, CharTwo.add_sq, Nat.testBit_succ]
    split_ifs
    · linear_combination h k (by omega)
    · ring
lemma om_low (be : ℕ → K) (p q : ℕ) (h : p / 2 = q / 2) : ∀ k, om be (k + 1) p - om be (k + 1) q =
    (if p.testBit 0 then be 0 else 0) - if q.testBit 0 then be 0 else 0
  | 0 => by simp [om]
  | k + 1 => by
    rw [om.eq_2 be _ (k + 1), om.eq_2 be q (k + 1), Nat.testBit_succ, Nat.testBit_succ, h, ← om_low be p q h k]; ring
theorem om_inj (be : ℕ → K) (n) (h0 : be 0 = 1) (h : ∀ i < n, be (i + 1) ^ 2 + be (i + 1) = be i) :
    ∀ k ≤ n + 1, ∀ p < 2 ^ k, ∀ q < 2 ^ k, om be k p = om be k q → p = q
  | 0, _, p, hp, q, hq, _ => by omega
  | k + 1, hk, p, hp, q, hq, e => by
    have h1 := om_inj be n h0 h k (by omega) (p / 2) (by omega) (q / 2) (by omega) (by
      rw [← om_shift be n h0 h k (by omega), ← om_shift be n h0 h k (by omega), e])
    have h2 := om_low be p q h1 k
    rw [e, sub_self, h0] at h2
    simp only [Nat.testBit_zero, decide_eq_true_eq] at h2
    split_ifs at h2 <;> first | omega | simp at h2
def beN (i : ℕ) : ℕ := [0x1,0x19c9369f278adc02,0xa181e7d66f5ff794,0x5db84357ce785d08,0xb973d466f5c9d0ca,0x521ac889831a075e,0x33ce8beddc8a656,0xb5846c4e07b91010,0x4087b8cbb37a32ec,0xd0d3888c0ae17c,0xafd5ac70237f2222,0xe3f5af99cc3aaaf8].getD i 0
noncomputable def be (i : ℕ) : K := wd (beN i)
theorem be_chain : be 0 = 1 ∧ ∀ i < 11, be (i + 1) ^ 2 + be (i + 1) = be i := by
  refine ⟨io_one θ 63, fun i hi => ?_⟩
  have h : ∀ i < 11, mw 64 (beN (i + 1)) (beN (i + 1)) ^^^ beN (i + 1) = beN i := by decide +kernel
  unfold be; rw [← h i hi, wd_xor, pow_two]; congr 1; exact (io_mw θ hθ 64 _ _).symm
example : beN 1 = 0x19c9369f278adc02 ∧ beN 8 = 0x4087b8cbb37a32ec ∧ ∀ i < 11, beN (i + 1) % 2 = 0 := by decide +kernel
/-- The first N points, N at most 4096, are distinct (hypotheses hx and, for N = 4, hh of ls_aes). -/
theorem points_inj (N : ℕ) (hN : N ≤ 4096) : Function.Injective fun p : Fin N => om be 12 p := fun p q e =>
  Fin.ext (om_inj be 11 be_chain.1 be_chain.2 12 le_rfl p (by omega) q (by omega) e)
theorem be_ne : ∀ i ≤ 11, be i ≠ 0
  | 0, _ => by rw [be_chain.1]; exact one_ne_zero
  | i + 1, h => fun z => be_ne i (by omega) (by rw [← be_chain.2 i (by omega), z]; simp)
/-- The vanishing polynomial of om(0..3) is Y^4 + Y. -/
theorem nodal_F4 (r : LL) : (Lagrange.nodal univ fun j : Fin 4 => algebraMap K LL (om be 12 j)).eval r = r ^ 4 + r := by
  have h := congrArg (algebraMap K LL) (be_chain.2 0 (by omega))
  rw [be_chain.1] at h
  simp only [map_add, map_pow, map_one, zero_add] at h
  have o : om be 12 0 = 0 ∧ om be 12 1 = 1 ∧ om be 12 2 = be 1 ∧ om be 12 3 = 1 + be 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp +decide [om, be_chain.1]
  have t2 : (2 : LL) = 0 := CharTwo.two_eq_zero
  rw [Lagrange.eval_nodal, Fin.prod_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, o, map_add, map_one, map_zero]
  linear_combination (r ^ 2 - r) * h + (-r ^ 3 - r ^ 3 * algebraMap K LL (be 1) + r ^ 2 + r ^ 2 * algebraMap K LL (be 1) - r) * t2
end AesProofSig
#print axioms AesProofSig.points_inj
#print axioms AesProofSig.be_ne
#print axioms AesProofSig.nodal_F4
