import Standards.Rfc9381Second
import Theorems.Rfc8017.Encryption

/-! RFC 9381 in Mathlib's terms: residues for RSA, and a group for the ECVRF. Each algorithm is characterized by a
relation that has no steps. -/
namespace Standards.Rfc9381Second.Mathematics

/-! ## Results -/

@[simp] theorem orElse_eq_ok {α : Type} {e : Refusal} {x : Option α} {a : α} : orElse e x = .ok a ↔ x = some a := by
  cases x <;> simp [orElse]

@[simp] theorem require_eq_ok {p : Prop} [Decidable p] {e : Refusal} {h : PLift p} : require p e = .ok h ↔ p := by
  simp [require, h.down]

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem require_bind {β : Type} {p : Prop} [Decidable p] {e : Refusal} {f : PLift p → Result β} {b : β} :
    require p e >>= f = .ok b ↔ ∃ h : p, f ⟨h⟩ = .ok b := by
  simp only [bind_eq_ok, require_eq_ok]
  exact ⟨fun ⟨h, _, e⟩ => ⟨h.down, e⟩, fun ⟨h, e⟩ => ⟨⟨h⟩, h, e⟩⟩

theorem map_eq_ok {α β : Type} {x : Result α} {f : α → β} {b : β} : x.map f = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Except.map]

/-- 2. -/
theorem verify_eq_ok {V : VRF} {PK alpha pi beta} :
    V.verify PK alpha pi = .ok beta ↔ V.check PK alpha pi = .ok () ∧ V.proofToHash pi = .ok beta := by
  simp only [VRF.verify, bind_eq_ok]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩

/-! ## Numbers and strings -/

theorem size_least {n : ℕ} (h : 0 < n) : IsLeast {len | n < 256 ^ len} (size n) :=
  ⟨lt_size n, fun len e => by
    have := (Nat.log2_lt h.ne').2 (e.trans_eq (pow_mul 2 8 len).symm)
    unfold size; omega⟩

variable {len : ℕ}

/-- 5.5: a string is the function that gives the digits of its number, read in one of two directions. -/
def digits (o : Endian) : Vector Byte len ≃ (Fin len → Fin 256) where
  toFun X i := X[o.place i].toFin
  invFun f := .ofFn fun i => .ofFin (f (o.place i))
  left_inv X := by cases o <;> ext1 i hi <;> simp [Endian.place]
  right_inv f := by cases o <;> ext1 i <;> simp [Endian.place, -Fin.val_rev]

theorem number_eq (o : Endian) (X : Vector Byte len) : o.number X = finFunctionFinEquiv (digits o X) := by
  have : ∑ i, X[i].toNat * 256 ^ (o.place i).val = finFunctionFinEquiv (digits o X) := by
    rw [finFunctionFinEquiv_apply]
    cases o
    · exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp [digits, Endian.place, -Fin.val_rev]
    · rfl
  ext1
  rw [Endian.number, val_mod, ← Fin.sum_univ_def, this, ← Int.natCast_mod, Int.toNat_natCast,
    Nat.mod_eq_of_lt (Fin.isLt _)]

theorem string_eq (o : Endian) (a : Number len) : o.string a = (digits o).symm (finFunctionFinEquiv.symm a) := by
  refine congrArg Vector.ofFn (funext fun i => congrArg BitVec.ofFin (Fin.ext ?_))
  rw [val_mod, ← Int.natCast_mod, Int.toNat_natCast, finFunctionFinEquiv_symm_apply_val]

theorem number_eq_iff {o : Endian} {X : Vector Byte len} {a : Number len} : o.number X = a ↔ X = o.string a := by
  rw [number_eq, string_eq, Equiv.eq_symm_apply, Equiv.eq_symm_apply]

@[simp] theorem number_string (o : Endian) (a : Number len) : o.number (o.string a) = a := number_eq_iff.2 rfl

@[simp] theorem string_number (o : Endian) (X : Vector Byte len) : o.string (o.number X) = X :=
  (number_eq_iff.1 rfl).symm

/-! ## 4 RSA-FDH-VRF -/

namespace RSA
open Rfc8017 Rfc9381Second.RSA
variable {S : Suite} {P : Public} {K : PrivateKey} {alpha pi : Bytes}

/-- 4.1: the hash exists unless its input is too long. -/
theorem EM_exists (n : Modulus) : (∃ EM, S.EM n alpha = .ok EM) ↔
    S.id.length + 1 + (S.salt n).length + alpha.length + 4 < S.Hash.max := by
  have := n.2; have := S.Hash.sizes
  have : size n - 1 ≤ 2 ^ 32 * S.Hash.L := by nlinarith [Nat.sub_le (size n) 1]
  simp only [Suite.EM, orElse_eq_ok, ← Option.isSome_iff_exists, MGF1_isSome]
  simp only [this, true_and, List.length_append, List.length_singleton]

/-- 4: `pi` is the string of a residue whose `e`-th power is the hash of `alpha`. -/
def IsRoot (S : Suite) (P : Public) (alpha pi : Bytes) : Prop :=
  ∃ EM, S.EM P.n alpha = .ok EM ∧ ∃ s : Fin P.n, pi = Endian.big.string (fit s) ∧
    (s.val : ZMod P.n) ^ P.val.e.val = (Endian.big.number EM).val

private theorem hash_lt (EM : Vector Byte (size P.n - 1)) : (Endian.big.number EM).val < P.n :=
  (Fin.isLt _).trans_le (not_lt.1 fun h => by
    have := (size_least P.val.n.2).2 h
    have : size P.n = size P.val.n := rfl
    unfold size at *; omega)

private theorem pow_iff (EM : Vector Byte (size P.n - 1)) (s : ℕ) :
    (s : ZMod P.n) ^ P.val.e.val = (Endian.big.number EM).val ↔ s ^ P.val.e.val % P.n = Endian.big.number EM := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hash_lt EM)]

/-- 4.3. -/
theorem check_iff : S.check P alpha pi = .ok () ↔ IsRoot S P alpha pi := by
  simp only [Suite.check, require_bind, bind_eq_ok (x := S.EM ..), IsRoot, pow_iff, powMod_eq]
  constructor
  · rintro ⟨h, lt, EM, e, m, -⟩
    exact ⟨EM, e, ⟨_, lt⟩, by simp [fit, ← h], m⟩
  · rintro ⟨EM, e, s, rfl, m⟩
    have this (h) : first (size P.n) (Endian.big.string (fit s)).toList h = Endian.big.string (fit s) := by
      simp [← Vector.toList_inj]
    simp only [this, number_string]
    exact ⟨by simp, s.2, EM, e, m, rfl⟩

theorem check_length (h : pi.length ≠ size P.n) : S.check P alpha pi = .error .length := by
  rw [Suite.check, require, dif_no h]; rfl

/-- 4.1: under a key pair, the prover finds the root, and there is no other. -/
theorem prove_iff (h : KeyPair P K) : (S.prove ⟨K, P⟩ alpha).map Vector.toList = .ok pi ↔ IsRoot S P alpha pi := by
  simp only [Suite.prove, map_eq_ok, bind_eq_ok (x := S.EM ..), bind_eq_ok (x := orElse ..), require_bind, orElse_eq_ok,
    RSASP1_eq, RSADP_eq_some h, RSAEP_eq, IsRoot, pow_iff, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨_, ⟨EM, e, s, ⟨lt, m⟩, _, ⟨⟩⟩, rfl⟩
    exact ⟨EM, e, ⟨s, lt⟩, rfl, m⟩
  · rintro ⟨EM, e, s, rfl, m⟩
    exact ⟨_, ⟨EM, e, s, ⟨s.2, m⟩, (fit s).2, rfl⟩, rfl⟩

/-- 4.1: there is a root whenever there is a hash. -/
theorem exists_root (h : KeyPair P K) {EM} (e : S.EM P.n alpha = .ok EM) : ∃ pi, IsRoot S P alpha pi := by
  obtain ⟨s, hs⟩ : ∃ s, RSADP K (Endian.big.number EM) = some s := by
    obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (RSADP_I2OSP K ((hash_lt EM).trans_eq h.n_eq.symm))
    obtain ⟨s, e, -⟩ := Option.bind_eq_some_iff.1 e
    exact ⟨s, e⟩
  rw [RSADP_eq_some h, RSAEP_eq, Option.ite_none_right_eq_some, Option.some.injEq] at hs
  exact ⟨_, EM, e, ⟨s, hs.1⟩, rfl, (pow_iff ..).2 hs.2⟩

/-- 7.2: trusted uniqueness holds unconditionally. -/
theorem not_ambiguous (h : KeyPair P K) : ¬S.vrf.Ambiguous P := by
  rintro ⟨alpha, beta₁, beta₂, ne, ⟨pi₁, h₁⟩, pi₂, h₂⟩
  rw [verify_eq_ok, check_iff, ← prove_iff h] at h₁ h₂
  cases h₁.1.symm.trans h₂.1
  cases h₁.2.symm.trans h₂.2
  exact ne rfl

end RSA

/-! ## 5 ECVRF -/

namespace EC
open Rfc9381Second.EC
variable {E : Type} {O : Options E}

/-- 7.8: inputs for different uses differ. -/
theorem frame_injective {u u' : Use} {b b' : Bytes} (h : O.frame u b = O.frame u' b') : u = u' ∧ b = b' := by
  simp only [Options.frame, List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append,
    List.cons.injEq, List.append_cancel_right_eq] at h
  exact ⟨by cases u <;> cases u' <;> simp_all [Use.front], h.2⟩

/-- 5.4.4: a proof is a string that gives `Gamma`, followed by the strings of `c` and `s`. -/
theorem decodeProof_iff {pi : Bytes} {D : O.Proof} : O.decodeProof pi = .ok D ↔ ∃ gamma : Bytes,
    gamma.length = O.ptLen ∧ O.decode gamma = some D.Gamma ∧
      pi = gamma ++ O.endian.string D.c ++ O.endian.string (fit D.s) := by
  simp only [Options.decodeProof, require_bind, bind_eq_ok (x := orElse ..), orElse_eq_ok]
  constructor
  · rintro ⟨h, Gamma, e, lt, ⟨⟩⟩
    refine ⟨_, Vector.length_toList .., e, ?_⟩
    simp only [fit, Fin.eta, string_number, toList_first]
    rw [← List.take_add, List.take_of_length_le (l := pi.drop _) (by simp [h]), List.take_append_drop]
  · rintro ⟨gamma, l, e, rfl⟩
    generalize hc : O.endian.string D.c = c, hs : O.endian.string (fit D.s) = s
    have e₁ (h) : (first O.ptLen (gamma ++ c.toList ++ s.toList) h).toList = gamma := by simp [← l]
    have e₂ (h) : first O.cLen ((gamma ++ c ++ s).drop O.ptLen) h = c := by simp [← Vector.toList_inj, ← l]
    have e₃ (h) : first (size O.q) ((gamma ++ c ++ s).drop (O.ptLen + O.cLen)) h = s := by
      simp [← Vector.toList_inj, ← l, List.drop_append, List.drop_of_length_le]
    simp only [e₁, e₂, e₃, e]
    subst hc hs
    simp only [number_string]
    exact ⟨by simp [l, add_assoc], _, rfl, D.s.2, rfl⟩

theorem decodeProof_length {pi : Bytes} (h : pi.length ≠ O.ptLen + O.cLen + size O.q) :
    O.decodeProof pi = .error .length := by
  rw [Options.decodeProof, require, dif_no h]; rfl

variable [Zero E] [SMul ℕ E]

/-- 5.4.1.1: the counters that give a point other than the identity. -/
def Hits (O : Options E) (interpret : Vector Byte O.Hash.L → Option E) (salted : Bytes)
    (h : O.id.length + salted.length + 3 < O.Hash.max) (ctr : Fin 256) (H : E) : Prop :=
  ∃ P, interpret (O.oracle .encodeToCurve (salted ++ [.ofFin ctr])) = some P ∧ O.cofactor • P = H ∧ H ≠ 0

/-- 5.4.1.1: the result is the point of the least such counter. -/
theorem tryAndIncrement_iff [DecidableEq E] {interpret salt alpha hf H} :
    O.tryAndIncrement interpret salt alpha hf = .ok H ↔ ∃ h ctr,
      IsLeast {ctr | ∃ H, Hits O interpret (salt ++ alpha) h ctr H} ctr ∧ Hits O interpret (salt ++ alpha) h ctr H := by
  simp only [Options.tryAndIncrement, require_bind, orElse_eq_ok]
  refine exists_congr fun h => ?_
  have one (ctr : Fin 256) : (O.endian.string (len := 1) ctr).toList = [.ofFin ctr] := by
    cases O.endian <;> revert ctr <;> decide +kernel
  have this (ctr H) : O.attempt interpret _ h ctr = some H ↔ Hits O interpret _ h ctr H := by
    simp [Options.attempt, Hits, one, Option.filter_eq_some_iff, ← and_assoc]
  simp only [← this]
  generalize O.attempt interpret _ h = f
  rw [List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨l₁, ctr, l₂, e, hit, miss⟩
    refine ⟨ctr, ⟨⟨H, hit⟩, fun c ⟨_, hc⟩ => not_lt.1 fun lt => ?_⟩, hit⟩
    have sorted := List.pairwise_lt_finRange 256
    have mem := List.mem_finRange c
    simp only [e, List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons] at sorted mem
    grind
  · rintro ⟨ctr, ⟨-, least⟩, hit⟩
    obtain ⟨l₁, l₂, e⟩ := List.append_of_mem (List.mem_finRange ctr)
    refine ⟨l₁, ctr, l₂, e, hit, fun c hc => Option.eq_none_iff_forall_ne_some.2 fun P hP => ?_⟩
    exact (least ⟨P, hP⟩).not_gt ((List.pairwise_append.1 (e ▸ List.pairwise_lt_finRange 256)).2.2 c hc ctr (by simp))

variable [Sub E] {A : Type} [AddCommGroup A]

/-- 5: the elements of `E` that the options deal with represent those of a group `A`, the curve. -/
structure Model (O : Options E) (A : Type) [AddCommGroup A] where
  ι : A → E
  injective : ι.Injective
  zero : ι 0 = 0
  sub : ∀ P Q, ι (P - Q) = ι P - ι Q
  smul : ∀ (k : ℕ) P, ι (k • P) = k • ι P
  B : A
  base : ι B = O.B
  prime : O.q.Prime
  order : addOrderOf B = O.q
  card : Nat.card A = O.cofactor * O.q
  decode : ∀ {s P}, O.decode s = some P → P ∈ Set.range ι
  decode_encode : ∀ P, O.decode (O.encode (ι P)) = some (ι P)

variable (M : Model O A)

/-- 5.4.5: a key is invalid if its order divides the cofactor. -/
theorem weak_iff (Y : A) : O.Weak (M.ι Y) ↔ addOrderOf Y ∣ O.cofactor := by
  rw [Options.Weak, ← M.smul, ← M.zero, M.injective.eq_iff, addOrderOf_dvd_iff_nsmul_eq_zero]

/-- 5.3: the equations of the protocol of Chaum and Pedersen, with the hash as the challenge. -/
def Accepts (Y H Gamma : A) (c : Number O.cLen) (s : Fin O.q) : Prop :=
  ∃ U V, s.val • M.B = U + c.val • Y ∧ s.val • H = V + c.val • Gamma ∧
    c = O.challenge ⟨M.ι Y, M.ι H, M.ι Gamma⟩ (M.ι U) (M.ι V)

theorem consistent_iff {Y H Gamma : A} {c s} :
    O.Consistent (M.ι Y) (M.ι H) ⟨M.ι Gamma, c, s⟩ ↔ Accepts M Y H Gamma c s := by
  simp [Options.Consistent, Accepts, ← M.base, ← M.smul, ← M.sub, ← sub_eq_iff_eq_add]

omit [Zero E] [Sub E] in
/-- 5.1: the response is `k + c x` in the field of scalars. -/
theorem respond_s (x : ℕ) (H : E) (k : Fin O.q) :
    ((O.respond x H k).s.val : ZMod O.q) = k.val + (O.respond x H k).c.val * x := by
  rw [← Int.cast_natCast, Options.respond, coe_mod, ZMod.intCast_mod]; simp

/-- 5.1: on the subgroup of order `q`, the response passes for every nonce. -/
theorem accepts_respond (x : ℕ) {H : A} (hH : O.q • H = 0) (k : Fin O.q) :
    let D := O.respond x (M.ι H) k
    D.Gamma = M.ι (x • H) ∧ Accepts M (x • M.B) H (x • H) D.c D.s := by
  intro D
  have (P : A) (hP : O.q • P = 0) : D.s.val • P = k.val • P + D.c.val • x • P := by
    rw [← mul_nsmul', ← add_nsmul, nsmul_eq_mod_nsmul _ hP, nsmul_eq_mod_nsmul (k.val + _) hP,
      (ZMod.natCast_eq_natCast_iff' ..).1 ((respond_s x _ k).trans (by norm_cast))]
  exact ⟨(M.smul ..).symm, _, _, this _ (M.order ▸ addOrderOf_nsmul_eq_zero _), this _ hH,
    by simp only [M.smul, M.base]; rfl⟩

variable [DecidableEq E]

/-- 5.4.1.1: the result has order `q`. -/
theorem order_tryAndIncrement {interpret salt alpha hf H} (hi : ∀ s P, interpret s = some P → P ∈ Set.range M.ι)
    (h : O.tryAndIncrement interpret salt alpha hf = .ok H) : ∃ H', M.ι H' = H ∧ addOrderOf H' = O.q := by
  obtain ⟨_, _, -, P, e, rfl, ne⟩ := tryAndIncrement_iff.1 h
  obtain ⟨P, rfl⟩ := hi _ _ e
  have := Fact.mk M.prime
  refine ⟨_, M.smul .., addOrderOf_eq_prime ?_ fun e => ne (by rw [← M.smul, e, M.zero])⟩
  rw [← mul_nsmul, ← M.card, card_nsmul_eq_zero']

variable {S : Suite E} (M : Model S.toOptions A)

/-- 5.3: what the verifier accepts. -/
theorem check_iff {validate : Bool} {PK alpha pi : Bytes} {H : A}
    (hH : S.encodeToCurve (S.salt PK) alpha = .ok (M.ι H)) :
    S.check validate PK alpha pi = .ok () ↔ ∃ Y Gamma c s, S.decode PK = some (M.ι Y) ∧
      (validate → ¬addOrderOf Y ∣ S.cofactor) ∧ S.decodeProof pi = .ok ⟨M.ι Gamma, c, s⟩ ∧ Accepts M Y H Gamma c s := by
  simp only [Suite.check, Suite.readKey, hH, bind_eq_ok, orElse_eq_ok, require_eq_ok, ← weak_iff M, ← consistent_iff M]
  constructor
  · rintro ⟨Y, ⟨_, e, _, w, ⟨⟩⟩, ⟨Gamma, c, s⟩, d, _, ⟨⟩, _, h, -⟩
    obtain ⟨Y, rfl⟩ := M.decode e
    obtain ⟨_, -, g, -⟩ := decodeProof_iff.1 d
    obtain ⟨Gamma, rfl⟩ := M.decode g
    exact ⟨Y, Gamma, c, s, e, w, d, h⟩
  · rintro ⟨Y, Gamma, c, s, e, w, d, h⟩
    exact ⟨_, ⟨_, e, ⟨w⟩, w, rfl⟩, _, d, _, rfl, ⟨h⟩, h, rfl⟩

/-- 5, 5.4.1: what the text says of secret scalars and of hashed inputs. -/
structure Sound : Prop where
  scalar : ∀ SK, ¬S.q ∣ S.cofactor * S.scalar SK
  point : ∀ {salt alpha H}, S.encodeToCurve salt alpha = .ok H → ∃ H', M.ι H' = H ∧ S.q • H' = 0 ∧
    ∀ SK, (S.encode (M.ι (S.scalar SK • H'))).val.length = S.ptLen

/-- 2: a proof has the stated length and is valid, and the output is a hash of `cofactor · x · H`. -/
theorem verify_prove (h : Sound M) (validate : Bool) {SK alpha pi}
    (e : (S.vrf validate).prove SK alpha = some (.ok pi)) :
    ∃ H, S.encodeToCurve (S.salt (S.publicKey SK)) alpha = .ok H ∧ pi.length = S.ptLen + S.cLen + size S.q ∧
      (S.vrf validate).verify (S.publicKey SK) alpha pi = .ok (S.output (S.scalar SK • H)) := by
  simp only [Suite.prove, Option.map_eq_some_iff, map_eq_ok] at e
  obtain ⟨_, e, D, rfl, rfl⟩ := e
  split at e; · cases e
  next H hH =>
  obtain ⟨k, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨H, rfl, order, length⟩ := h.point hH
  obtain ⟨g, a⟩ := accepts_respond M (S.scalar SK) order k
  have d : S.decodeProof (S.respond (S.scalar SK) (M.ι H) k).string = .ok (S.respond (S.scalar SK) (M.ι H) k) :=
    decodeProof_iff.2 ⟨_, g ▸ length SK, g ▸ M.decode_encode _, rfl⟩
  refine ⟨_, hH, by simp [Options.Proof.string, g, length, add_assoc], verify_eq_ok.2 ⟨(check_iff M hH).2
    ⟨_, _, _, _, ?_, fun _ w => h.scalar SK ?_, g ▸ d, a⟩, map_eq_ok.2 ⟨_, d, rfl⟩⟩⟩
  · rw [Suite.publicKey, ← M.base, ← M.smul, M.decode_encode]
  · rwa [addOrderOf_dvd_iff_nsmul_eq_zero, ← mul_nsmul', ← addOrderOf_dvd_iff_nsmul_eq_zero, M.order] at w

end EC
end Standards.Rfc9381Second.Mathematics
