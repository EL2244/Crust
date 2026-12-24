import Theorems.Sec1.Recovery

/-! Sections 3.1.3.2, 4.1.3 and 4.1.7: each loop gives the result of the first turn that succeeds. -/
namespace Standards.Sec1
variable {K : Fq}

/-- 3.1.3.2, steps 1 to 9: the counter `c` gives `x` and `z`. -/
def Candidate (S : Bytes) (H : Hash) (c : ℕ) (x : K) (z : Fin 2) : Prop :=
  ∃ C h, octetsToInteger C = c ∧ C.length = 1 + Nat.log 256 c ∧
    hash H ("Base point".toList.map (.ofNat 8 ·.toNat) ++ [1] ++ C ++ S) = some h ∧
    Fq.val x + z * K.q = octetsToInteger h % (2 * K.q)

private theorem turn {S H c} {x : K} {z} (E : Curve K) (h : ℕ) (e : Candidate S H c x z) : selectPoint S H E h c =
    (recoverY E x z).elim (selectPoint S H E h (c + 1)) fun y => some (some (E.mul h (some (x, y)))) := by
  obtain ⟨C, v, rfl, len, hv, e⟩ := e
  have len : C.length = 1 + (octetsToInteger C).log2 / 8 := by
    rw [len, Nat.log2_eq_log_two, show 256 = 2 ^ 8 from rfl, Nat.log_pow_left]
  have eC (h) : (integerToOctets (octetsToInteger C) (1 + (octetsToInteger C).log2 / 8) h).toList = C := by
    have := octetsToInteger_injective (M := integerToOctets _ _ h) (M' := (whole C).cast len)
      (by rw [octetsToInteger_integerToOctets, Vector.toList_cast, toList_first, List.take_length])
    rw [this, Vector.toList_cast, toList_first, List.take_length]
  have lt := Fq.val_lt x
  have u : octetsToInteger v % (2 * K.q) % K.q = Fq.val x := by rw [← e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
  have w : octetsToInteger v % (2 * K.q) / K.q = z := by
    rw [← e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt lt, zero_add]
  replace hv : hash H ([66, 97, 115, 101, 32, 112, 111, 105, 110, 116] ++ [1] ++ C ++ S) = some v := hv
  rw [selectPoint]
  simp only [eC, hv, u, w, Fin.eta,
    show Sp800186.integerToFieldElement K (Fq.val x) = x from Sp800186.integerToFieldElement_fieldElementToInteger x]
  cases recoverY E x z <;> rfl

theorem selectPoint_of_first {S H} {E : Curve K} {h c c' x z y} (hc : c ≤ c')
    (before : ∀ k, c ≤ k → k < c' → ∃ x z, Candidate S H k x z ∧ recoverY E x z = none)
    (e : Candidate S H c' x z) (hy : recoverY E x z = some y) :
    selectPoint S H E h c = some (some (E.mul h (some (x, y)))) := by
  induction hc using Nat.decreasingInduction with
  | self => rw [turn E h e, hy]; rfl
  | of_succ k lt ih =>
    obtain ⟨_, _, e, n⟩ := before k le_rfl lt
    rw [turn E h e, n]
    exact ih fun k' a => before k' (by omega)

variable (T : Domain K) (H : Hash)

theorem sign_of_first {M d draw criteria i j r s} (hj : i ≤ j)
    (before : ∀ k, i ≤ k → k < j → ∀ r s, criteria r → ¬Signs T H M d (draw k) r s)
    (h : Signs T H M d (draw j) r s) (hc : criteria r) : sign T H d M draw criteria i = some (some (r, s)) := by
  obtain ⟨x, y, h, hR, hh, rfl, hr, rfl, hs⟩ := h
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [sign]; simp only [generateKeyPair, hR, hh, elementToInteger]
    rw [if_no (by simp [hr, hc]), if_no fun z => hs (congrArg GF.val z)]
  | of_succ i lt ih =>
    have ih := ih fun k' a => before k' (by omega)
    rw [sign]; simp only [hh]
    split
    · exact ih
    split
    · exact ih
    rename_i x y hR hr
    split_ifs with hs
    · exact ih
    push Not at hr
    exact absurd ⟨x, y, h, hR, hh, rfl, hr.1, rfl, fun z => hs (GF.ext z)⟩ (before i le_rfl lt _ _ hr.2)

/-- 4.1.7: the first `k` with `r ≠ 0` gives the key pair with `s k = e + r d`, if this `d` is not 0. -/
theorem selfSign_of_first [K.Valid] [T.Valid] (hq : K.q ≤ (T.h + 1) * T.n) {I form draw i j r d} {s : Interval T.n} (hj : i ≤ j)
    (before : ∀ k, i ≤ k → k < j → ∀ x y, T.mul (draw k).val T.G = some (x, y) → Fq.val x % T.n = 0)
    (h : Signs T H (form I (r, s.val)) d (draw j) r s) :
    selfSign T H I form draw s i = some (some (generateKeyPair T d, form I (r, s))) := by
  have valid := (verify_iff T H _ d r s).2 ⟨_, h⟩
  obtain ⟨x, y, h, hR, hh, rfl, hr, hs, -⟩ := h
  induction hj using Nat.decreasingInduction with
  | self =>
    have lt : 1 ≤ Fq.val x % T.n ∧ Fq.val x % T.n ≤ T.n - 1 := by have := Nat.mod_lt (Fq.val x) T.n.pos_of_neZero; omega
    have hd : ((GF.ofNat T.n (Fq.val x % T.n))⁻¹ * (.ofNat T.n (s * draw j) - .ofNat T.n (deriveInteger T h))).val = d := by
      have k := cast_ne_zero T (draw j).2
      have r := cast_ne_zero T lt
      have s' := congrArg (Nat.cast : ℕ → GF T.n) hs
      rw [cast_val] at s'
      refine .trans (congrArg GF.val (?_ : _ = (d.val : GF T.n))) (Nat.mod_eq_of_lt (by have := d.2; omega))
      change (Nat.cast _ : GF T.n)⁻¹ * (Nat.cast _ - Nat.cast _) = _
      change _ = (Nat.cast _ : GF T.n)⁻¹ * Nat.cast _ at s'
      push_cast at s' ⊢
      rw [s']; field_simp; ring
    have found := recover_complete T H _ hq (d.val • T.base) (by rw [smul_comm, nsmul_base, smul_zero]) (r := ⟨_, lt⟩) (s := s)
      (generateKeyPair_Q T d ▸ valid)
    rw [← generateKeyPair_Q] at found
    rw [selfSign]; simp only [generateKeyPair, hR, elementToInteger] at found ⊢
    rw [dif_no hr]
    simp only [hh, Option.bind_eq_bind, Option.bind_some, hd, dif_yes d.2]
    erw [found]; rfl
  | of_succ i lt ih =>
    rw [selfSign]; dsimp only
    split
    · exact ih fun k' a => before k' (by omega)
    · exact (dif_yes (before i le_rfl lt _ _ ‹_›) ..).trans (ih fun k' a => before k' (by omega))

/-! The hypotheses can be met. -/

private def H₀ : Hash := ⟨2, 1, 99, fun M _ => #v[.ofNat 8 (natOfBytesBE (1 :: M) % 251)], by decide⟩

theorem Witness.candidate : ∃ H x z y, Candidate [] H 1 x z ∧ recoverY (K := .prime 17) ⟨1, 2⟩ x z = some y :=
  ⟨H₀, 15, 1, 3, ⟨[1], #v[66], rfl, by norm_num, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

theorem Witness.signs : ∃ (H : Hash) (d k s : Interval Sp800186.P256.n) (r : ℕ), Signs Sp800186.P256 H [] d k r s :=
  ⟨H₀, ⟨1, by decide +kernel⟩, ⟨1, by decide +kernel⟩, ⟨Sp800186.P256.G.1.val + 1, by decide +kernel⟩, _,
    Sp800186.P256.G.1, Sp800186.P256.G.2, #v[1], by decide +kernel, by decide +kernel, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Standards.Sec1
