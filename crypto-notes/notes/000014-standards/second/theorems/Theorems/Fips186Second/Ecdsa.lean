import Theorems.Fips186.Ecdsa
import Theorems.Rfc8017.Primitives
import Theorems.Fips186Second.Basics

/-! # The second text of FIPS 186-5: ECDSA -/
namespace Standards.Fips186Second
open Fips186 Fips186.secretDeterministic
variable (Hash : HashFunction) {n : ℕ}

/-! ## A.3.3 -/

namespace Deterministic

private theorem fill_closed (H : Standards.Hash) (nlen m : ℕ) (K V T) (le : nlen ≤ T.length + 8 * H.L * m)
    (lt : ∀ j < m, T.length + 8 * H.L * j < nlen) : Rfc6979.fill H nlen K V T =
      ((next H K)^[m] V, T ++ bitsOfBytesMsb ((List.range m).flatMap fun i => ((next H K)^[i + 1] V).toList)) := by
  induction m generalizing V T with
  | zero => rw [Rfc6979.fill, if_no (by omega)]; simp [bitsOfBytesMsb]
  | succ m ih =>
    rw [Rfc6979.fill, if_yes (by simpa using lt 0 (by omega))]
    refine (ih (next H K V) _ (by simp [Nat.mul_succ] at le ⊢; omega) fun j hj => by
      have := lt (j + 1) (by omega); simp [Nat.mul_succ] at this ⊢; omega).trans ?_
    simp [List.range_succ_eq_map, bitsOfBytesMsb, List.flatMap_map, next]

private abbrev step (n : ℕ) (h : Hash.B + Hash.L + 1 < Hash.bytes.max) (s : State Hash.bytes) : State Hash.bytes :=
  rekey Hash.bytes [0x00] h (s.1, after (next Hash.bytes s.1) s.2 (outputs Hash.bytes n))

private theorem while_iff (h) (s : State Hash.bytes) (k : Scalar n) :
    «while» Hash n (Fips186.len n) s.1 s.2 h = some k.interval ↔ ∃ i,
      candidate Hash.bytes n ((step Hash n h)^[i] s) = k.val ∧
        ∀ j < i, scalar? n (candidate Hash.bytes n ((step Hash n h)^[j] s)) = none := by
  have filled (K V) := (fill_eq Hash _ K V []).trans <| fill_closed Hash.bytes (Fips186.len n) (outputs Hash.bytes n) K V [] (by
    have : NeZero (8 * Hash.L) := ⟨by have := Hash.sizes; omega⟩
    simpa [outputs, len_agrees, mul_comm] using le_ceilDiv_mul (Fips186.len n) (8 * Hash.L)) fun j hj => by
      have : NeZero (8 * Hash.L) := ⟨by have := Hash.sizes; omega⟩
      simpa [mul_comm, len_agrees] using mt (ceilDiv_le (m := len n) (n := 8 * Hash.L)) hj.not_ge
  have c (K V) : bitStringToInteger (first _ (fill Hash (Fips186.len n) K V []).2.1 (fill Hash _ K V []).2.2) =
      candidate Hash.bytes n (K, V) := by
    simp only [candidate, leftmost_eq, integer_agrees, after_eq, len_agrees]
    rw [← show (fill Hash (Fips186.len n) K V []).2.1 = _ from (congrArg Prod.snd (filled K V)).trans (List.nil_append _)]
    simp [first]
  have v (K V) : (fill Hash (Fips186.len n) K V []).1 = after (next Hash.bytes K) V (outputs Hash.bytes n) :=
    (congrArg Prod.fst (filled K V)).trans (after_eq ..).symm
  constructor
  · refine while.partial_correctness Hash n _ h (fun K V a => ∃ i, candidate Hash.bytes n ((step Hash n h)^[i] (K, V)) = a.val ∧
      ∀ j < i, scalar? n (candidate Hash.bytes n ((step Hash n h)^[j] (K, V))) = none) ?_ s.1 s.2 _
    intro f ih K V a e
    simp only [c, v] at e
    split at e
    · cases e; exact ⟨0, rfl, by simp⟩
    · obtain ⟨i, hi, below⟩ := ih _ _ _ e
      refine ⟨i + 1, hi, fun j hj => ?_⟩
      rcases j with _ | j
      · exact dif_no (by simp only [Function.iterate_zero_apply]; omega) ..
      · exact below j (by omega)
  · rintro ⟨i, hi, below⟩
    induction i generalizing s with
    | zero =>
      have := k.2
      rw [«while»]; simp only [c, v]
      exact (dif_yes (by rw [show candidate _ n (s.1, s.2) = _ from hi]; omega) ..).trans (congrArg some (Subtype.ext hi))
    | succ i ih =>
      have : ¬(0 < candidate Hash.bytes n s ∧ candidate Hash.bytes n s < n) := fun l => by
        cases (scalar?_eq_some (k := ⟨_, l⟩).2 rfl).symm.trans (below 0 (by omega))
      rw [«while»]; simp only [c, v]
      exact (dif_no this ..).trans (ih (step Hash n h s) hi fun j hj => below (j + 1) (by omega))

private theorem reducedOctets_eq [NeZero n] (b : Bits) (h) :
    (reducedOctets b n h).toList = (bitStringToOctetString b n).toList :=
  Rfc8017.OS2IP_inj (by simp [octets_agrees]) <| by
    rw [reducedOctets, octetString_agrees, (integerToOctetString_eq_I2OSP _).2, leftmost_eq, integer_agrees, len_agrees]
    exact (value_bitStringToOctetString b n rfl).symm

theorem secret_agrees [NeZero n] (d : Scalar n) (H : Vector Bool Hash.hashlen) (h h') :
    (secret Hash.bytes d H h).map Scalar.interval = secretDeterministic Hash n d.interval H h' := by
  ext k
  obtain ⟨k, rfl⟩ := Scalar.interval.surjective k
  simp only [Option.map_eq_some_iff, EmbeddingLike.apply_eq_iff_eq, exists_eq_right, secret, search_eq_some,
    Option.some.injEq, scalar?_eq_some, Nat.cast_inj]
  have e : (octetString (octets n) d.val (lt_octets d.2.2.le)).toList ++ (reducedOctets H.toList n (d.2.1.trans d.2.2)).toList =
      (integerToOctetString d.val (octetLength n) (lt_pow_octetLength d.2.2.le) ++ bitStringToOctetString H n).toList := by
    rw [Vector.toList_append, reducedOctets_eq, octetString_agrees]; congr <;> simp [octets_agrees]
  simp only [secretDeterministic, Id.run, pure, e, List.append_assoc, List.singleton_append, after_eq (α := State _)]
  exact (while_iff Hash _ _ k).symm

end Deterministic

/-! ## 6.4 -/

variable {K : Fq} (D : Domain K) {α : Type} {f : α → Bits} {m : α} {M : Bits} {h : M.length < 2 ^ Hash.B}

theorem representative_agrees (digest : Bits) : representative D digest = .ofNat D.n (ECDSA.verify.e D.n digest) := by
  rw [representative, ECDSA.verify.e_eq, leftmost_eq, integer_agrees, ceilLog_agrees]

private theorem inverse_eq [GF.OddPrime n] (k : Scalar n) : Fips186.inverse k.val n = some (GF.ofNat n k.val)⁻¹.val := by
  have := k.2
  refine Fips186.inverse_eq_some.2 ⟨by omega, by omega, GF.val_lt _, ?_⟩
  have := congrArg GF.val (mul_inv_cancel₀ (Rfc6979.divisor_ne_zero (q := n) k.interval))
  rwa [GF.val_mul, GF.val_ofNat, Nat.mod_mul_mod,
    show (1 : GF n).val = 1 from Nat.mod_eq_of_lt (show 1 < n by omega)] at this

/-- For a prime `n > 2`. -/
theorem verify_agrees [GF.OddPrime D.n] (e : f m = Hash.Hash M h) (r s : ℤ) (Q : Point K) :
    verify D f m r s Q = ECDSA.verify D Hash M r s Q h := by
  unfold verify ECDSA.verify
  rw [e]
  by_cases c : (1 ≤ r ∧ r ≤ D.n - 1) ∧ (1 ≤ s ∧ s ≤ D.n - 1)
  · lift r to ℕ using by omega
    lift s to ℕ using by omega
    rw [(scalar?_eq_some (k := ⟨r, by omega⟩)).2 rfl, (scalar?_eq_some (k := ⟨s, by omega⟩)).2 rfl]
    have m (x : ℕ) : ((x * (GF.ofNat D.n s)⁻¹.val : ℤ) mod D.n).val = (GF.ofNat D.n x / GF.ofNat D.n s).val := by
      have := coe_mod (x * (GF.ofNat D.n s)⁻¹.val) D.n
      rw [div_eq_mul_inv, GF.val_mul, GF.val_ofNat, Nat.mod_mul_mod]; exact_mod_cast this
    simp only [Id.run, if_no (not_not.2 c), Int.toNat_natCast, show Fips186.inverse s D.n = _ from
      inverse_eq ⟨s, by omega⟩, m, representative_agrees, Option.any]
    rcases D.add _ _ with _ | ⟨x, y⟩
    · rfl
    refine decide_eq_decide.2 (Option.some_inj.trans ⟨fun e => ?_, fun e => GF.ext ?_⟩)
    · have := congrArg GF.val e
      rw [GF.val_ofNat, GF.val_ofNat, Nat.mod_eq_of_lt (a := r) (by omega)] at this
      exact_mod_cast this.symm
    · rw [GF.val_ofNat, GF.val_ofNat, Nat.mod_eq_of_lt (a := r) (by omega)]; exact_mod_cast e.symm
  · rw [Id.run, if_yes c]
    unfold scalar?
    by_cases 0 < r ∧ r < D.n <;> by_cases 0 < s ∧ s < D.n <;> first | omega | simp [*, pure]

abbrev Signature.pair (σ : Signature n) : ℕ × ℕ := (σ.1.val, σ.2.val)

/-- For a prime `n > 2`. -/
theorem signWith_agrees [GF.OddPrime D.n] (d k : Scalar D.n) (digest : Bits) :
    (signWith D d digest k).map Signature.pair =
      (ECDSA.sign.pair D d.interval (ECDSA.sign.e D.n digest) k.interval).filter fun σ => ¬(σ.1 = 0 ∨ σ.2 = 0) := by
  have n2 : ¬∃ j, D.n = 2 ^ j := fun ⟨j, e⟩ => by
    have hp := GF.OddPrime.prime (p := D.n); have := GF.OddPrime.two_lt (p := D.n)
    rw [e] at hp this; rw [hp.eq_one_of_pow] at this; omega
  simp only [signWith, ECDSA.sign.pair, show k.interval.val = k.val from rfl, show d.interval.val = d.val from rfl,
    inverse_eq k, (ECDSA.e_eq n2 _).1, representative_agrees]
  rcases D.mul k.val (some D.G) with _ | ⟨x, y⟩
  · rfl
  simp only [abscissa, Option.map_some, Option.bind_eq_bind, Option.bind_some, pure]
  have (r s : GF D.n) : ((scalar? D.n r.val).bind fun r => (scalar? D.n s.val).bind fun s => some (r, s)).map Signature.pair =
      (some (r.val, s.val)).filter fun σ => ¬(σ.1 = 0 ∨ σ.2 = 0) := by
    have := r.val_lt; have := s.val_lt
    by_cases hr : r.val = 0 <;> by_cases hs : s.val = 0 <;> simp [scalar?, Option.filter, Nat.pos_iff_ne_zero, *]
    rfl
  rw [this, div_eq_mul_inv, GF.val_mul, GF.val_add, GF.val_mul]
  simp [GF.val_ofNat, Sp800186.fieldElementToInteger, mul_comm, Nat.mul_mod, Nat.add_mod]

private theorem filter_eq (r s : ℕ) : ((some (r, s)).filter fun σ => ¬(σ.1 = 0 ∨ σ.2 = 0)) =
    if r = 0 ∨ s = 0 then none else some (r, s) := by
  by_cases h : r = 0 ∨ s = 0 <;> simp [Option.filter, h, -not_or]

/-- For valid parameters, and a generation of `k` that does not fail. -/
theorem sign_agrees [K.Valid] [D.Valid] (e : f m = Hash.Hash M h) (d : Scalar D.n) (k : ℕ → Scalar D.n) :
    (sign D f m d fun i => some (k i)).map (·.map Signature.pair) =
      ECDSA.sign D Hash M d.interval (fun i => (k i).interval) h := by
  dsimp only [sign, ECDSA.sign]
  rw [e]; clear e
  generalize (Hash.Hash M h).toList = H, 0 = i
  have one (i) : ∃ r s, ECDSA.sign.pair D d.interval (ECDSA.sign.e D.n H) (k i).interval = some (r, s) ∧
      (signWith D d H (k i)).map Signature.pair = if r = 0 ∨ s = 0 then none else some (r, s) :=
    ⟨_, _, ECDSA.sign.pair_eq D H, by rw [signWith_agrees, ECDSA.sign.pair_eq, filter_eq]; rfl⟩
  ext a
  constructor
  · intro e
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 e
    clear e
    refine search.partial_correctness _ (fun i σ => ECDSA.sign.repeat D _ _ _ i = some (σ.map Signature.pair))
      (fun f ih i σ e => ?_) i σ hσ
    obtain ⟨r, s, e₁, e₂⟩ := one i
    rw [ECDSA.sign.repeat, e₁]
    cases e' : signWith D d H (k i) <;> simp only [e', Option.map_none, Option.map_some] at e e₂ <;>
      split at e₂ <;> simp only [*, reduceCtorEq, ite_true, ite_false] at e₂ ⊢
    · exact ih _ _ e
    · cases e; exact congrArg some e₂.symm
  · refine ECDSA.sign.repeat.partial_correctness D _ _ _ (fun i a => (search _ i).map _ = some a)
      (fun f ih i σ e => ?_) i a
    obtain ⟨r, s, e₁, e₂⟩ := one i
    rw [search]
    cases e' : signWith D d H (k i) <;> simp only [e', Option.map_none, Option.map_some] at e₂ ⊢ <;>
      split at e₂ <;> simp only [*, reduceCtorEq, ite_true, ite_false] at e₂ e
    · exact ih _ _ e
    · exact (congrArg some e₂).trans e

/-- For a prime `n > 2` and messages of whole octets. -/
theorem signDeterministic_agrees [GF.OddPrime D.n] (M : Bytes) (d : Scalar D.n) (hM h h') :
    (signDeterministic D Hash.bytes M d hM h).map (·.map Signature.pair) =
      ECDSA.signDeterministic D Hash (bitsOfBytesMsb M) d.interval h' := by
  simp only [signDeterministic, ECDSA.signDeterministic, bitsOfBytesMsb_bytesOfBitsMsb,
    ← Deterministic.secret_agrees Hash d _ h]
  rcases Deterministic.secret _ _ _ _ with _ | k
  · rfl
  simp only [Option.map_some, signWith_agrees, Option.bind_eq_bind, Option.bind_some]
  rcases ECDSA.sign.pair _ _ _ _ with _ | ⟨r, s⟩
  · rfl
  · exact congrArg some (filter_eq r s)

end Standards.Fips186Second
