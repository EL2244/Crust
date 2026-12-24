import ThreeXors.Background.Probability.SumOfUnpredictableBits
import ThreeXors.ThreeObjects.MatrixAndFunction.LocalAndComposedGenerators

/-! # The XOR lemma for generators with a public index

Lemma 12.29. If a string is pseudorandom with advantage 1/4 given a uniform public index, then the sum of enough
independent copies is pseudorandom with advantage 2^(−E) against smaller circuits, given all the indices. The proof
applies the XOR lemma to each bit, given the bits before it. -/

open scoped Classical

namespace Pke.LocalGenerators

variable {Ω W : Type} [Finite Ω] [Nonempty Ω] [Bits W] [Finite W] [Nonempty W] {M s : ℕ}

/-- The first p bits of y, followed by zeros. -/
def xPre (p : ℕ) (y : V M) : V M := fun i => if i.1 < p then y i else 0

/-- Keeping the first p bits is a projection. -/
theorem xPre_proj {α : Type} [Bits α] (p : ℕ) {y : α → V M} (hy : IsProj y) : IsProj fun a => xPre p (y a) :=
  IsProj.pi fun i => by
    unfold xPre
    by_cases h : i.1 < p
    · simp only [ite_eq_left h]; exact (IsProj.apply i).comp hy
    · simp only [ite_eq_right h]; exact IsProj.const _

/-- Each bit of a string that is pseudorandom with advantage 1/4 has correlation at most 1/2 with any small circuit on
the public index and the earlier bits. This is a case of Lemma 12.28(d). -/
theorem unpredictable_of_pseudorandom_with_index {A : Ω → W} {Y : Ω → V M}
    (h : Pseudorandom (s + 1) (1 / 4) fun ω => (A ω, Y ω)) (p : Fin M) :
    XUnc s (1 / 2) (fun ω => (A ω, xPre p.1 (Y ω))) fun ω => Y ω p := by
  classical
  intro C hC
  -- From the predictor C, make the test D that is 0 when the prediction is right.
  let D (z : W × V M) : F2 := C (z.1, xPre p.1 z.2) + z.2 p
  have pj : IsProj fun z : W × V M => (z.1, xPre p.1 z.2) := IsProj.prodMk (by fun_prop) (xPre_proj _ (by fun_prop))
  have hD : HasCirc D (s + 1) := by
    simpa using HasCirc.op (· + ·) (hC.comp_proj pj)
      (IsProj.hasCirc (s := 0) (f := fun z : W × V M => z.2 p) (by fun_prop))
  have o := h.accept hD 0
  -- On a uniform string it is right half the time, since flipping bit p flips D.
  have half : ((unif (W × V M)).pr fun z => D z = 0) = 1 / 2 := by
    let c : V M := fun i => if i = p then 1 else 0
    let e : W × V M ≃ W × V M := Equiv.prodCongr (Equiv.refl W) (Equiv.addRight c)
    have fl (z : W × V M) : D (e z) = D z + 1 := by
      have : xPre p.1 (z.2 + c) = xPre p.1 z.2 := funext fun i => by
        unfold xPre
        by_cases h : i.1 < p.1
        · have : i ≠ p := fun e => by rw [e] at h; omega
          simp [h, c, this]
        · simp [h]
      show C (z.1, xPre p.1 (z.2 + c)) + (z.2 p + c p) = _
      rw [this]; simp [c, D, add_assoc]
    have m : ((unif (W × V M)).pr fun z => D (e z) = 0) = (unif (W × V M)).pr fun z => D z = 0 :=
      congrArg (·.pr fun z => D z = 0) (law_bijective e.bijective)
    have n : (fun z => D (e z) = 0) = fun z => ¬D z = 0 := funext fun z => by
      rw [fl]; generalize D z = b; revert b; intro b; exact propext (by revert b; decide)
    rw [n, Law.pr_not] at m
    linarith
  -- So on the pseudorandom string it is right with a probability between 1/4 and 3/4.
  rw [half, pr_law] at o
  rw [Law.ex_sign_add]
  have n : (fun ω => C (A ω, xPre p.1 (Y ω)) ≠ Y ω p) = fun ω => ¬D (A ω, Y ω) = 0 := funext fun ω => by
    show _ = ¬(C (A ω, xPre p.1 (Y ω)) + Y ω p = 0)
    generalize C _ = a; generalize Y ω p = b; exact propext (by revert a b; decide)
  rw [n, Law.pr_not]
  rw [abs_le] at o ⊢
  constructor <;> linarith [o.1, o.2]

/-- The next-bit test. If the public index is uniform and each bit is unpredictable from the index and the earlier bits,
then the index and the string are jointly pseudorandom. The hybrids replace one bit at a time. -/
theorem x_chain {Ξ U : Type} [Finite Ξ] [Nonempty Ξ] [Bits U] [Finite U] [Nonempty U] {A : Ξ → U} {Z : Ξ → V M} {ρ : ℝ}
    (hA : law A = unif U) (h : ∀ p : Fin M, XUnc s ρ (fun ω => (A ω, xPre p.1 (Z ω))) fun ω => Z ω p) :
    Pseudorandom s (M * ρ) fun ω => (A ω, Z ω) := by
  classical
  -- The hybrid H p has the first p bits of Z, and uniform bits after them.
  let H (p : ℕ) : Law (U × V M) := law fun q : Ξ × V M => (A q.1, fun i => if i.1 < p then Z q.1 i else q.2 i)
  have ch : H 0 ≈[s, M * ρ] H M := Indist.chain fun p hp => by
    let P : Fin M := ⟨p, hp⟩
    -- Both H p and H (p + 1) are the projection Φ of the index, the first p bits and one more bit. The uniform string r
    -- fills the remaining positions.
    let Φ (r : V M) (z : (U × V M) × F2) : U × V M :=
      (z.1.1, fun i => if i.1 < p then z.1.2 i else if i = P then z.2 else r i)
    have pj (r : V M) : IsProj (Φ r) := IsProj.prodMk (by fun_prop) (IsProj.pi fun i => by
      by_cases h1 : i.1 < p
      · simp only [ite_eq_left h1]; fun_prop
      · by_cases h2 : i = P
        · simp only [ite_eq_right h1, ite_eq_left h2]; fun_prop
        · simp only [ite_eq_right h1, ite_eq_right h2]; exact IsProj.const _)
    -- In H (p + 1), that bit is bit p of Z.
    have e1 : H (p + 1) = law fun q : Ξ × V M => Φ q.2 ((A q.1, xPre p (Z q.1)), Z q.1 P) :=
        law_congr fun q => Prod.ext rfl (funext fun i => by
      simp only [Φ, xPre]
      by_cases h1 : i.1 < p
      · simp [h1, Nat.lt_succ_of_lt h1]
      · by_cases h2 : i = P
        · subst h2; simp [P]
        · have : ¬i.1 < p + 1 := fun h => h2 (Fin.ext (by show i.1 = p; omega))
          simp [h1, h2, this])
    -- In H p, it is uniform.
    have up : (law fun q : F2 × V M => Function.update q.2 P q.1) = unif (V M) := by
      let e : F2 × V M ≃ V M × F2 :=
        ⟨fun q => (Function.update q.2 P q.1, q.2 P), fun q => (q.1 P, Function.update q.1 P q.2),
          fun q => by simp, fun q => by simp⟩
      exact law_fst_of_bijective e.bijective
    have e2 : H p = law fun q : (Ξ × F2) × V M => Φ q.2 ((A q.1.1, xPre p (Z q.1.1)), q.1.2) := by
      refine (law_comp_snd (Ω' := F2 × V M) (e := fun (_ : Ξ) q => Function.update q.2 P q.1)
        (fun _ => up) _).symm.trans ?_
      refine Eq.trans ?_ (law_equiv (Equiv.prodAssoc Ξ F2 (V M)).symm _)
      refine law_congr fun q => Prod.ext rfl (funext fun i => ?_)
      simp only [Φ, xPre]
      by_cases h1 : i.1 < p
      · simp [h1]
      · by_cases h2 : i = P
        · subst h2; simp [P]
        · simp [h1, h2, Function.update_of_ne h2]
    -- Fix r. An unpredictable bit looks uniform.
    rw [e1, e2]
    refine Indist.symm (Indist.law_prod' fun r => ?_)
    simpa using (unpredictable_indist_uniform (h P)).map_proj (pj r)
  -- The first hybrid is uniform, and the last is the real pair.
  have h0 : H 0 = unif _ :=
    (law_congr fun q => by simp).trans (law_pair_unif (X := A) (Y := fun _ (r : V M) => r) hA fun _ => law_id)
  have hM : H M = law fun ω => (A ω, Z ω) :=
    Eq.trans (law_congr (Y := fun q : Ξ × V M => (A q.1, Z q.1)) fun q => Prod.ext rfl (funext fun i => ite_eq_left i.2))
      (law_fst fun ω => (A ω, Z ω))
  rw [h0, hM] at ch
  exact ch.symm

/-- Lemma 12.29. Each bit is mildly unpredictable in one copy, so it is very unpredictable in the sum of the copies, and
the next-bit test makes the sum pseudorandom. -/
theorem xor_lemma_for_generators : XorLemmaForGenerators := by
  intro Ω W _ _ _ _ _ M ν τ E K K' A Y hM hν hE hK hA h
  -- The XOR lemma is used with the precision 1/m, for m = 2^(E + 2τ + 2). Its circuits fit within 2^K, since each of
  -- the two terms is at most 2^(K − 2).
  have size : (2 ^ (E + 2 * τ + 2)) ^ 2 * (2 ^ K' + ν * M + 1) +
      16 * (2 * (2 ^ (E + 2 * τ + 2)) ^ 2 + 3) ^ 3 + 1 ≤ 2 ^ K := by
    have additions : ν * M ≤ 2 ^ (K' + 2 * τ) :=
      (Nat.mul_le_mul hν hM).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
    have test : 2 ^ K' ≤ 2 ^ (K' + 2 * τ) := Nat.pow_le_pow_right two_pos (by omega)
    have pos := Nat.two_pow_pos (K' + 2 * τ)
    have each : 2 ^ K' + ν * M + 1 ≤ 2 ^ (K' + 2 * τ + 2) := by rw [pow_add _ _ 2]; omega
    have first : (2 ^ (E + 2 * τ + 2)) ^ 2 * (2 ^ K' + ν * M + 1) ≤ 2 ^ (K - 2) :=
      (Nat.mul_le_mul_left _ each).trans (by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
    have base : 2 * (2 ^ (E + 2 * τ + 2)) ^ 2 + 3 ≤ 2 ^ ((E + 2 * τ + 2) * 2 + 3) := by
      rw [← pow_mul, pow_add _ _ 3]; have := Nat.two_pow_pos ((E + 2 * τ + 2) * 2); omega
    have second : 16 * (2 * (2 ^ (E + 2 * τ + 2)) ^ 2 + 3) ^ 3 ≤ 2 ^ (K - 2) :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 3)).trans (by
        rw [← pow_mul, show 16 = 2 ^ 4 from rfl, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
    have d := Nat.two_pow_pos (K - 2)
    have e : 2 ^ K = 2 ^ (K - 2) * 4 := by rw [show 4 = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
    omega
  -- By the next-bit test, it is enough that each bit of the sum has correlation at most ρ = 2^(−ν) + ν/m.
  have key := x_chain (s := 2 ^ K') (A := fun (ω : Fin ν → Ω) i => A (ω i)) (Z := fun ω => ∑ i, Y (ω i))
    (ρ := (1 / 2) ^ ν + ν / ((2 ^ (E + 2 * τ + 2) : ℕ) : ℝ)) (law_pi_unif fun _ => hA) fun p => by
      -- The XOR lemma gives this when the predictor sees the index and the earlier bits of every copy.
      have b := x_sum (s := 2 ^ K' + ν * M) (Nat.two_pow_pos (E + 2 * τ + 2)) (by norm_num) (by norm_num)
        (unpredictable_of_pseudorandom_with_index (h.mono size le_rfl) p) ν
      -- From these, νM gates compute the earlier bits of the sum.
      have c : HasCirc (fun z : Fin ν → W × V M => (fun i => (z i).1, ∑ i, (z i).2)) (ν * M) := by
        have c1 : HasCirc (fun z : Fin ν → W × V M => fun i => (z i).1) 0 := IsProj.hasCirc (by fun_prop)
        have c2 := HasCirc.sum (s := 0) Finset.univ fun (i : Fin ν) _ =>
          IsProj.hasCirc (f := fun z : Fin ν → W × V M => (z i).2) (by fun_prop)
        exact (c1.prodMk c2).mono (by simp)
      have d := b.comp c
      have e1 : (fun ω : Fin ν → Ω => ((fun i => A (ω i)), ∑ i, xPre p.1 (Y (ω i)))) =
          fun ω => (fun i => A (ω i), xPre p.1 (∑ i, Y (ω i))) :=
        funext fun ω => Prod.ext rfl (funext fun j => by
          simp only [Finset.sum_apply, xPre]
          by_cases h : j.1 < p.1 <;> simp [h])
      have e2 : (fun ω : Fin ν → Ω => ∑ i, Y (ω i) p) = fun ω => (∑ i, Y (ω i)) p :=
        funext fun ω => (Finset.sum_apply _ _ _).symm
      rw [← e1, ← e2]
      exact d
  -- The advantage Mρ is at most 2^(−E).
  refine key.mono le_rfl ?_
  have m : (M : ℝ) ≤ 2 ^ τ := by exact_mod_cast hM
  have n : (ν : ℝ) ≤ 2 ^ τ := by exact_mod_cast hν
  have t : (0 : ℝ) < 2 ^ τ := by positivity
  have u : (0 : ℝ) < 2 ^ E := by positivity
  have a : (1 / 2 : ℝ) ^ ν ≤ 1 / (2 ^ E * 2 ^ τ * 8) := by
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hE).trans (le_of_eq ?_)
    rw [one_div_pow, pow_add, pow_add]; norm_num
  have b : (ν : ℝ) / ((2 ^ (E + 2 * τ + 2) : ℕ) : ℝ) ≤ 1 / (2 ^ E * 2 ^ τ * 4) := by
    have : ((2 ^ (E + 2 * τ + 2) : ℕ) : ℝ) = 2 ^ E * 2 ^ τ * 4 * 2 ^ τ := by
      push_cast; rw [two_mul, pow_add, pow_add, pow_add]; ring
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (mul_pos u t) (show (0 : ℝ) < 4 by norm_num)]
  calc (M : ℝ) * _ ≤ 2 ^ τ * (1 / (2 ^ E * 2 ^ τ * 8) + 1 / (2 ^ E * 2 ^ τ * 4)) :=
        mul_le_mul m (add_le_add a b) (by positivity) t.le
    _ = 3 / 8 * (1 / 2 ^ E) := by field_simp; ring
    _ ≤ _ := by
        have : (0 : ℝ) < 1 / 2 ^ E := by positivity
        linarith

end Pke.LocalGenerators
