import Standards.Fips202.Lemmas
import Theorems.Basic

/-! FIPS 202, sections 4 to 7 and A.2. -/
namespace Standards.Fips202
variable {b : ℕ}

/-! ## 4 -/

/-- 4: `m + len(pad(x, m))` is a positive multiple of `x`. -/
theorem isRule_iff (pad : Pad) :
    pad.IsRule ↔ ∀ x [NeZero x] m, ∃ k ≥ 1, m + (pad x m).length = x * k := by
  refine (⟨fun h => h.multiple, fun h => ⟨h⟩⟩ : _ ↔ _).trans (forall₃_congr fun x _ m => ⟨fun ⟨h, k, hk⟩ => ⟨k, ?_, hk⟩,
    fun ⟨k, h, hk⟩ => ⟨?_, k, hk⟩⟩)
  · rw [hk] at h; exact Nat.pos_of_mul_pos_left h
  · rw [hk]; exact Nat.mul_pos (NeZero.pos x) h

/-- Algorithm 8, steps 2 and 4: `n ≥ 1` is the exact quotient and `P = P₀ || … || Pₙ₋₁`. -/
theorem blocks_padded (pad : Pad) [hp : pad.IsRule] (r : ℕ) [NeZero r] (N : Bits) :
    let P := N ++ pad r N.length
    0 < P.length / r ∧ P.length = r * (P.length / r) ∧
      ((List.finRange _).flatMap fun i => (block r P i).toList) = P := by
  intro P
  obtain ⟨h0, h⟩ := hp.multiple r N.length
  rw [← List.length_append] at h0 h
  have h' := Nat.mul_div_cancel' h
  exact ⟨Nat.div_pos (Nat.le_of_dvd h0 h) (NeZero.pos r), h'.symm, by
    rw [flatten_blocks, h', List.take_length]⟩

/-- Algorithm 8, step 4: no other sequence of strings of length `r` gives `P`. -/
theorem blocks_unique {n r : ℕ} (Q Q' : Fin n → Vector Bool r)
    (h : ((List.finRange n).flatMap fun i => (Q i).toList) = (List.finRange n).flatMap fun i => (Q' i).toList) :
    Q = Q' := by
  induction n with
  | zero => exact Subsingleton.elim ..
  | succ n ih =>
    simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    exact funext (Fin.cases (Vector.toList_inj.1 h1) (congrFun (ih _ _ h2)))

/-- `d` determines the number of bits that Algorithm 8 returns, and does not affect their values. -/
theorem SPONGE_prefix (f : Vector Bool b → Vector Bool b) (pad : Pad) [pad.IsRule] (r N d e)
    (hr : 0 < r ∧ r < b) :
    Trunc d (SPONGE f pad r N (d + e) hr) = SPONGE f pad r N d hr := by
  ext i hi
  simp only [getElem_first, Vector.getElem_toList, getElem_SPONGE]

/-! ## 5 -/

theorem length_pad10s1 (x : ℕ) [NeZero x] (m : ℕ) :
    ((pad10s1 x m).length : ℤ) = (-m - 2) % x + 2 := by
  have := coe_mod (-m - 2) x
  simp only [pad10s1, List.length_append, List.length_singleton, Vector.length_toList]; omega

/-- 5.1: the padding is the shortest string `1 || 0^j || 1` that has this property. -/
theorem pad10s1_shortest (x : ℕ) [NeZero x] (m : ℕ) :
    ∃ j, pad10s1 x m = [1] ++ .replicate j 0 ++ [1] ∧ ∀ j', x ∣ m + (j' + 2) → j ≤ j' := by
  refine ⟨_, by simp [pad10s1]; rfl, fun j' h => ?_⟩
  have : (-m - 2 : ℤ) % x = j' % x := by
    obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.2 h
    rw [show (-m - 2 : ℤ) = j' + x * -k by push_cast at hk; linarith, Int.add_mul_emod_self_left]
  have := Nat.mod_le j' x
  omega

/-- The padded string determines the input string `N`. -/
theorem padded_injective (x : ℕ) [NeZero x] : Function.Injective fun N => N ++ pad10s1 x N.length := by
  intro N N' h
  obtain ⟨j, hj, -⟩ := pad10s1_shortest x N.length
  obtain ⟨j', hj', -⟩ := pad10s1_shortest x N'.length
  have h := congrArg (fun P => (P.reverse.tail.dropWhile (· = false)).tail) h
  simpa [hj, hj', List.dropWhile_append] using h

/-- 2.1 and 5.2: for every width, the underlying function is KECCAK-f. -/
theorem KECCAK_family_eq (r c : ℕ) [Width (r + c)] (h : 0 < r ∧ 0 < c) (N d) :
    KECCAK_family r c N d = SPONGE (KECCAK_f (r + c)) pad10s1 r N d := rfl

/-- 5.2: KECCAK[c] is the member of the family with `r + c = 1600`. -/
theorem KECCAK_eq_family (r c : ℕ) [Width (r + c)] (h : r + c = 1600) (h' : 0 < r ∧ 0 < c) (N d) :
    KECCAK c N d = KECCAK_family r c N d := by
  have : 1600 - c = r := by omega
  simp only [KECCAK, KECCAK_family, this]
  generalize_proofs
  generalize r + c = b at *
  subst h; rfl

/-! ## 6 -/

/-- 6.1: the capacity is double the digest length, and `N = M || 01`. -/
theorem SHA3_capacity (M : Bits) :
    SHA3_224 M = KECCAK (2 * 224) (M ++ [0, 1]) 224 ∧ SHA3_256 M = KECCAK (2 * 256) (M ++ [0, 1]) 256 ∧
    SHA3_384 M = KECCAK (2 * 384) (M ++ [0, 1]) 384 ∧ SHA3_512 M = KECCAK (2 * 512) (M ++ [0, 1]) 512 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 6.3: the alternate definitions are equivalent to those of 6.2. -/
theorem Alternate.SHAKE_eq : @Alternate.SHAKE128 = @Fips202.SHAKE128 ∧ @Alternate.SHAKE256 = @Fips202.SHAKE256 := by
  constructor <;> funext M d <;>
    simp only [Alternate.SHAKE128, Alternate.SHAKE256, RawSHAKE128, RawSHAKE256, List.append_assoc] <;> rfl

/-- 6.1 and 6.3: no string ends in both suffixes. -/
theorem domain_separation (M J : Bits) : M ++ [0, 1] ≠ J ++ [1, 1] := fun h => by
  simpa using (List.append_inj' h rfl).2

/-- 6.1 and 6.3: SHA3-256, RawSHAKE256 and SHAKE256 share the capacity 512. The string `N` that the hash function
gives to KECCAK[512] is never one that the other two give, and the padded strings differ as well. -/
theorem inputs_differ (M J : Bits) (d : ℕ) :
    let N := M ++ [0, 1]
    let N' := J ++ [1, 1]
    SHA3_256 M = KECCAK 512 N 256 ∧ RawSHAKE256 J d = KECCAK 512 N' d ∧
      (∀ M', J = M' ++ [1, 1] → SHAKE256 M' d = KECCAK 512 N' d) ∧
      N ≠ N' ∧ N ++ pad10s1 1088 N.length ≠ N' ++ pad10s1 1088 N'.length := by
  refine ⟨rfl, rfl, ?_, domain_separation M J, fun h => domain_separation M J (padded_injective 1088 h)⟩
  rintro M' rfl; rw [← Alternate.SHAKE_eq.2]; rfl

/-! ## 7 -/

/-- Table 3 and footnote 5: the input block size is the rate. -/
theorem table3_rate (M : Bits) :
    SHA3_224 M = SPONGE (KECCAK_p 1600 24) pad10s1 (8 * SHA3_224.B) (M ++ [0, 1]) 224 (by decide) ∧
    SHA3_256 M = SPONGE (KECCAK_p 1600 24) pad10s1 (8 * SHA3_256.B) (M ++ [0, 1]) 256 (by decide) ∧
    SHA3_384 M = SPONGE (KECCAK_p 1600 24) pad10s1 (8 * SHA3_384.B) (M ++ [0, 1]) 384 (by decide) ∧
    SHA3_512 M = SPONGE (KECCAK_p 1600 24) pad10s1 (8 * SHA3_512.B) (M ++ [0, 1]) 512 (by decide) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## A.2 -/

theorem SHAKE_prefix (M : Bits) (d e : ℕ) :
    Trunc d (SHAKE128 M (d + e)) = SHAKE128 M d ∧ Trunc d (SHAKE256 M (d + e)) = SHAKE256 M d :=
  ⟨SPONGE_prefix .., SPONGE_prefix ..⟩

end Standards.Fips202
