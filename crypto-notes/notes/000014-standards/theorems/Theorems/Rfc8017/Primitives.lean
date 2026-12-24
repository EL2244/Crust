import Standards.Rfc8017
import Theorems.Basic
import Theorems.Field
import Mathlib.Data.Nat.ChineseRemainder

/-! Sections 2 to 5: lengths, conversions, keys and the primitives. -/
namespace Standards.Rfc8017

/-! ## Notation -/

theorem congruent_iff {a b : ℤ} {n : ℕ} : a ≡ b modulo n ↔ a ≡ b [ZMOD n] := by
  rw [Congruent, Int.modEq_comm, Int.modEq_iff_dvd]

theorem congruent_one {a b n : ℕ} : (a * b : ℤ) ≡ 1 modulo n ↔ a * b ≡ 1 [MOD n] := by
  rw [congruent_iff, ← Int.natCast_modEq_iff]; simp

/-- `lambda r` divides the common multiples of the numbers `rᵢ - 1`, and nothing else. -/
theorem lambda_dvd_iff {r : List ℕ} {m : ℕ} : lambda r ∣ m ↔ ∀ rᵢ ∈ r, rᵢ - 1 ∣ m := by
  induction r <;> simp_all [lambda, Nat.lcm_dvd_iff]

theorem modBits_spec {n : ℕ} (h : 0 < n) : 2 ^ (modBits n - 1) ≤ n ∧ n < 2 ^ modBits n :=
  ⟨Nat.log2_self_le h.ne', Nat.lt_log2_self⟩

theorem k_spec {n : ℕ} (h : 0 < n) : 0 < k n ∧ 256 ^ (k n - 1) ≤ n ∧ n < 256 ^ k n := by
  have ⟨h1, h2⟩ := modBits_spec h
  have : 0 < k n ∧ 8 * (k n - 1) ≤ modBits n - 1 ∧ modBits n ≤ 8 * k n := by simp [k, ceilDiv, modBits]; omega
  simp only [show 256 = 2 ^ 8 from rfl, ← pow_mul]
  exact ⟨this.1, (Nat.pow_le_pow_right two_pos this.2.1).trans h1, h2.trans_le (Nat.pow_le_pow_right two_pos this.2.2)⟩

/-- The note in 8.1.1 and 8.1.2 on the length of `EM`. -/
theorem emLen_eq (n : ℕ) : ceilDiv (modBits n - 1) 8 = if 8 ∣ modBits n - 1 then k n - 1 else k n := by
  split_ifs <;> simp only [k, ceilDiv, modBits] at * <;> omega

@[simp] theorem toList_octets (n : ℕ) (X : Bytes) (h) : (octets n X h).toList = X := rfl

/-! ## Data conversion -/

theorem OS2IP_eq (X : Bytes) : OS2IP X = ∑ i : Fin X.length, X[i].toNat * 256 ^ (X.length - 1 - i) :=
  natOfBytesBE_eq X

theorem OS2IP_cons (a : Byte) (X : Bytes) : OS2IP (a :: X) = a.toNat * 256 ^ X.length + OS2IP X := by
  simp [OS2IP_eq, Fin.sum_univ_succ, Nat.sub_sub, Nat.add_comm 1]

theorem OS2IP_lt (X : Bytes) : OS2IP X < 256 ^ X.length := by
  induction X with
  | nil => simp [OS2IP_eq]
  | cons a X ih => have := a.isLt; rw [OS2IP_cons, List.length_cons, pow_succ]; nlinarith

theorem OS2IP_inj {X Y : Bytes} (hl : X.length = Y.length) (h : OS2IP X = OS2IP Y) : X = Y := by
  induction X generalizing Y with
  | nil => exact (List.eq_nil_of_length_eq_zero hl.symm).symm
  | cons a X ih =>
    obtain _ | ⟨b, Y⟩ := Y
    · simp at hl
    have hl : X.length = Y.length := by simpa using hl
    have hX := OS2IP_lt X; have hY := hl ▸ OS2IP_lt Y
    rw [OS2IP_cons, OS2IP_cons, ← hl] at h
    have : a.toNat = b.toNat := by
      rcases lt_trichotomy a.toNat b.toNat with h' | h' | h' <;> first | exact h' | nlinarith
    rw [BitVec.eq_of_toNat_eq this, ih hl (by rw [this] at h; omega)]

/-- `I2OSP` gives the one string of the intended length with the value `x`, if there is one. -/
theorem I2OSP_eq_some {x xLen : ℕ} {X} : I2OSP x xLen = some X ↔ OS2IP X.toList = x := by
  have := OS2IP_lt X.toList
  unfold I2OSP; split
  · simp at *; omega
  · rw [Option.some_inj, ← Vector.toList_inj]
    exact ⟨fun h => h ▸ natOfBytesBE_bytesBE _, fun h => OS2IP_inj (by simp) ((natOfBytesBE_bytesBE _).trans h.symm)⟩

theorem I2OSP_eq_none {x xLen : ℕ} : I2OSP x xLen = none ↔ 256 ^ xLen ≤ x := by simp [I2OSP]

/-- The octet `X_i` is the digit `x_(xLen - i)`. -/
theorem getElem_I2OSP {x xLen : ℕ} {X} (h : I2OSP x xLen = some X) (i : ℕ) (hi : 1 ≤ i ∧ i ≤ xLen) :
    (X[i - 1]'(by omega)).toNat = x / 256 ^ (xLen - i) % 256 := by
  unfold I2OSP at h; split at h <;> simp at h
  simp [← h, bytesBE, bytesLE, Nat.shiftRight_eq_div_pow, pow_mul, show xLen - 1 - (i - 1) = xLen - i by omega]

/-! ## Keys -/

theorem Factors.prime {n r} (h : Factors n r) {p} (hp : p ∈ r) : p.Prime := isPrime_iff.1 (h.2.2.1 p hp).1

theorem Factors.coprime {n r} (h : Factors n r) : r.Pairwise Nat.Coprime :=
  h.2.1.imp_of_mem fun ha hb hab => (Nat.coprime_primes (h.prime ha) (h.prime hb)).2 hab

theorem modEq_prod {r : List ℕ} {a b} (h : r.Pairwise Nat.Coprime) : a ≡ b [MOD r.prod] ↔ ∀ p ∈ r, a ≡ b [MOD p] := by
  simpa [List.forall_mem_iff_forall_getElem, Fin.forall_iff] using
    Nat.modEq_list_map_prod_iff (s := id) (l := r) (a := a) (b := b) h

/-- Fermat's little theorem, for every `m`. -/
theorem pow_modEq {p x : ℕ} (hp : p.Prime) (h : x ≡ 1 [MOD p - 1]) (hx : 0 < x) (m : ℕ) : m ^ x ≡ m [MOD p] := by
  have := Fact.mk hp
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hx).1 h.symm
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, show x = (p - 1) * j + 1 by omega]
  by_cases hm : (m : ZMod p) = 0
  · simp [hm]
  · rw [pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hm]; simp

theorem KeyPair.n_eq {P K} (h : KeyPair P K) : K.n = P.n := by
  obtain ⟨r, hP, hK⟩ := h
  cases K
  · exact congrArg Subtype.val hK.1
  · exact (congrArg _ hK.1).trans hP.1.2.2.2.symm

/-! ## Primitives -/

theorem RSAEP_eq (P : PublicKey) (m : ℕ) : RSAEP P m = if m < P.n then some (m ^ P.e.val % P.n) else none := by
  simp only [RSAEP, powMod_eq, ite_not]

theorem RSADP_first (n d : Positive) (c : ℕ) :
    RSADP (.first n d) c = if c < n then some (c ^ d.val % n) else none := by
  simp only [RSADP, powMod_eq, PrivateKey.n, ite_not]

/-- 5.2: the signature primitives are those of encryption. -/
theorem RSASP1_eq : RSASP1 = RSADP := rfl
theorem RSAVP1_eq : RSAVP1 = RSAEP := rfl

/-- One step of Garner's algorithm: `x` is known modulo `R` and modulo `r`, and then modulo `R * r`. -/
theorem garner {R r t m a : ℕ} [NeZero r] (hm : m < R) :
    m + R * ((a - m) * t mod r).val < R * r ∧ ∀ x, R * t ≡ 1 [MOD r] → m ≡ x [MOD R] → a ≡ x [MOD r] →
      m + R * ((a - m) * t mod r).val ≡ x [MOD R * r] := by
  refine ⟨by have := ((a - m) * t mod r).isLt; nlinarith, fun x ht h1 h2 => ?_⟩
  refine (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_of_mul_modEq_one t ht)).1 ⟨by simpa using h1, .trans ?_ h2⟩
  rw [← ZMod.natCast_eq_natCast_iff] at ht ⊢
  have : (((a - m) * t mod r).val : ZMod r) = (a - m) * t := by
    rw [← Int.cast_natCast, coe_mod]; simp
  push_cast at ht ⊢
  rw [this]; linear_combination (a - m : ZMod r) * ht

/-- The product of the first `j` factors. -/
private def SecondForm.prod (K : SecondForm) (j : ℕ) : ℕ := ((K.factors.take j).map (·.val)).prod

private theorem SecondForm.prod_succ (K : SecondForm) (j : ℕ) (h) : K.prod (j + 1) = K.prod j * K.r (j + 1) h := by
  rw [prod, List.take_succ_eq_append_getElem (by simp at *; omega), List.map_append, List.prod_append]
  simp [prod, r]

/-- The coefficients are right, and `x` has the residues of steps 2.b.i and 2.b.ii. -/
def SecondForm.Residues (K : SecondForm) (c x : ℕ) : Prop :=
  K.q * K.qInv ≡ 1 [MOD K.p] ∧ c ^ K.dP.val ≡ x [MOD K.p] ∧ c ^ K.dQ.val ≡ x [MOD K.q] ∧
  ∀ i h, K.R i h * K.t i h ≡ 1 [MOD K.r i] ∧ c ^ (K.d i h).val ≡ x [MOD K.r i]

/-- With any key of the second form the result is below `n`, and it is the number with those residues. -/
theorem RSADP_second (K : SecondForm) {c : ℕ} (hc : c < (PrivateKey.second K).n) :
    ∃ m, RSADP (.second K) c = some m ∧ m < (PrivateKey.second K).n ∧
      ∀ x, K.Residues c x → m ≡ x [MOD (PrivateKey.second K).n] := by
  simp only [RSADP, hc, not_true, ↓reduceIte, List.forIn_pure_yield_eq_foldl, Id.run_bind, Id.run_pure, powMod_eq]
  refine ⟨_, rfl, ?_⟩
  have : (PrivateKey.second K).n = K.prod (K.u + 1 - 1) := by simp [SecondForm.prod, PrivateKey.n, List.take_of_length_le]
  rw [this]
  refine (foldl_between (fun i (s : ℕ × ℕ) => s.2 = K.prod (i - 2) ∧ s.1 < K.prod (i - 1) ∧
    ∀ x, K.Residues c x → s.1 ≡ x [MOD K.prod (i - 1)]) _ (show 3 ≤ K.u + 1 by bound) ?_ ?_).2
  · have := garner (t := K.qInv) (a := c ^ K.dP.val % K.p) (r := K.p) (Nat.mod_lt (c ^ K.dQ.val) K.q.2)
    simp only [show K.prod (3 - 1) = K.q * K.p by simp [SecondForm.prod, mul_comm]]
    exact ⟨by simp [SecondForm.prod, SecondForm.r], this.1, fun x ⟨h, h1, h2, _⟩ =>
      this.2 x h ((Nat.mod_modEq ..).trans h2) ((Nat.mod_modEq ..).trans h1)⟩
  · rintro i hi ⟨m, R⟩ ⟨rfl, hm, ih⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    have := garner (t := K.t (j + 2)) (a := c ^ (K.d (j + 2)).val % K.r (j + 2)) (r := K.r (j + 2)) hm
    simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 from rfl, show j + 2 + 1 - 2 = j + 1 from rfl,
      ← K.prod_succ j, K.prod_succ (j + 1) (by omega)] at this ⊢
    exact ⟨trivial, this.1, fun x h =>
      this.2 x (h.2.2.2 _ hi).1 (ih x h) ((Nat.mod_modEq ..).trans (h.2.2.2 _ hi).2)⟩

/-- The note to 5.1.2: step 2.b is a single loop, which begins with `q` and takes `p` as a triplet. -/
theorem RSADP_single_loop (K : SecondForm) {c : ℕ} (hc : c < (PrivateKey.second K).n) :
    RSADP (.second K) c = some ((⟨K.p, K.dP, K.qInv⟩ :: K.triplets).foldl
      (fun (m, R) T => (m + R * ((powMod c T.d T.r - m) * T.t mod T.r).val, R * T.r)) (powMod c K.dQ K.q, K.q.val)).1 := by
  simp only [RSADP, hc, not_true, ↓reduceIte, List.forIn_pure_yield_eq_foldl, Id.run_bind, Id.run_pure,
    List.foldl_cons, Option.some.injEq]
  generalize hf : (fun (x : ℕ × ℕ) (T : Triplet) => _) = f
  generalize hs : (_, K.q.val * K.p.val) = s
  refine (congrArg Prod.fst (foldl_between (fun i (x : ℕ × ℕ) => ∀ h,
    (x.1, x.2 * K.r (i - 1) h) = (K.triplets.take (i - 3)).foldl f s) _ (show 3 ≤ K.u + 1 by bound) ?_ ?_
    (by bound))).trans (by simp)
  · simp [← hs, SecondForm.r, mul_comm]
  · rintro i hi ⟨m, R⟩ ih h
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    rw [show j + 3 + 1 - 3 = j + 3 - 3 + 1 by omega, List.take_succ_eq_append_getElem (by bound), List.foldl_append,
      ← ih (by bound), ← hf]
    simp only [val_mod, List.foldl_cons, List.foldl_nil]
    simp [SecondForm.r, SecondForm.d, SecondForm.t]

/-- The results of the primitives are between 0 and `n - 1`, with any key. -/
theorem RSAEP_lt {P m c} (h : RSAEP P m = some c) : m < P.n ∧ c < P.n := by
  rw [RSAEP_eq] at h; split at h <;> cases h
  exact ⟨‹_›, Nat.mod_lt _ P.n.2⟩

theorem RSADP_lt {K c m} (h : RSADP K c = some m) : c < K.n ∧ m < K.n := by
  have hc : c < K.n := by by_contra hc; simp [RSADP, hc] at h
  cases K with
  | first n d => rw [RSADP_first, if_yes (c := c < n) hc] at h; cases h; exact ⟨hc, Nat.mod_lt _ n.2⟩
  | second K => obtain ⟨m, e, hm, -⟩ := RSADP_second K hc; cases e.symm.trans h; exact ⟨hc, hm⟩

/-- The steps that follow an encoding never fail: a string of `k` octets that begins with zero is a
representative, and a representative fits into `k` octets. -/
theorem OS2IP_zero_lt {n : ℕ} (hn : 0 < n) {X : Bytes} (h : X.length + 1 = k n) : OS2IP (0 :: X) < n := by
  have := OS2IP_lt X
  have := (k_spec hn).2.1
  simp only [OS2IP_cons, ← h, Nat.add_sub_cancel] at *; simp; omega

theorem I2OSP_k {n x : ℕ} (h : x < n) : ∃ X, I2OSP x (k n) = some X :=
  Option.ne_none_iff_exists'.1 (mt I2OSP_eq_none.1 (h.trans (k_spec (by omega)).2.2).not_ge)

theorem RSAEP_I2OSP (P : PublicKey) {m : ℕ} (h : m < P.n) : ((RSAEP P m).bind (I2OSP · (k P.n))).isSome := by
  obtain ⟨C, e⟩ := I2OSP_k (Nat.mod_lt (m ^ P.e.val) P.n.2)
  simp [RSAEP_eq, h, e]

theorem RSADP_I2OSP (K : PrivateKey) {c} (h : c < K.n) : ((RSADP K c).bind (I2OSP · (k K.n))).isSome := by
  obtain ⟨m, e⟩ : ∃ m, RSADP K c = some m := by
    cases K with
    | first n d => exact ⟨_, by rw [RSADP_first, if_yes (c := c < n) h]⟩
    | second K => exact (RSADP_second K h).imp fun _ h => h.1
  obtain ⟨M, e'⟩ := I2OSP_k (RSADP_lt e).2
  simp [e, e']

theorem mem_between {a b : ℕ} (i : {i // a ≤ i ∧ i ≤ b}) : i ∈ between a b := by
  have := i.2
  simp only [between, List.mem_map, List.mem_finRange, true_and]
  exact ⟨⟨i - a, by omega⟩, Subtype.ext (by simp; omega)⟩

/-- 5.1: decryption undoes encryption, with either form of the key. -/
theorem RSADP_RSAEP {P K m c} (h : KeyPair P K) (e : RSAEP P m = some c) : RSADP K c = some m := by
  have ⟨hm, hc⟩ := RSAEP_lt e
  have hn := h.n_eq
  obtain ⟨r, ⟨hr, -⟩, hK⟩ := h
  have key {p d : ℕ} (hp : p ∈ r) (hd : 0 < d) (h : P.e * d ≡ 1 [MOD p - 1]) : c ^ d ≡ m [MOD p] := by
    rw [RSAEP_eq, if_yes hm] at e; cases e
    refine (((Nat.mod_modEq ..).of_dvd (hr.2.2.2 ▸ List.dvd_prod hp)).pow d).trans ?_
    rw [← pow_mul]; exact pow_modEq (hr.prime hp) h (Nat.mul_pos P.e.2 hd) m
  cases K with
  | first n d =>
    obtain ⟨rfl, -, hd⟩ := hK
    rw [RSADP_first, if_yes hc, ← Nat.mod_eq_of_lt hm, hr.2.2.2]
    exact congrArg _ ((modEq_prod hr.coprime).2 fun p hp =>
      key hp d.2 ((congruent_one.1 hd).of_dvd (lambda_dvd_iff.1 dvd_rfl p hp)))
  | second K =>
    obtain ⟨rfl, -, -, hp, hq, -, hqInv, hi⟩ := hK
    obtain ⟨m', e', hm', H⟩ := RSADP_second K (hn ▸ hc)
    rw [e', Nat.ModEq.eq_of_lt_of_lt (H m ⟨congruent_one.1 hqInv, key (by simp) K.dP.2 (congruent_one.1 hp),
      key (by simp) K.dQ.2 (congruent_one.1 hq), fun i h => ?_⟩) hm' (hn ▸ hm)]
    have := hi ⟨i, h⟩ (mem_between _)
    exact ⟨congruent_one.1 this.2.2, key (List.mem_map_of_mem (List.getElem_mem _)) (K.d i).2 (congruent_one.1 this.1)⟩

/-- For a key pair, `RSAEP` is a permutation of the representatives and `RSADP` is its inverse. -/
theorem RSADP_eq_some {P K m c} (h : KeyPair P K) : RSADP K c = some m ↔ RSAEP P m = some c := by
  refine ⟨fun e => ?_, RSADP_RSAEP h⟩
  let f (m : Fin P.n) : Fin P.n := ⟨m ^ P.e.val % P.n, Nat.mod_lt _ P.n.2⟩
  have hf (m : Fin P.n) : RSAEP P m = some (f m).val := by rw [RSAEP_eq, if_yes m.2]
  have inj : f.Injective := fun a b hab =>
    Fin.ext (Option.some.inj ((RSADP_RSAEP h (hf a)).symm.trans (hab ▸ RSADP_RSAEP h (hf b))))
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective inj ⟨c, h.n_eq ▸ (RSADP_lt e).1⟩
  have := hf x
  rw [hx] at this
  cases e.symm.trans (RSADP_RSAEP h this); exact this

/-- Two private keys for one public key compute the same function. -/
theorem RSADP_congr {P K K'} (h : KeyPair P K) (h' : KeyPair P K') : RSADP K = RSADP K' := by
  ext c m; rw [RSADP_eq_some h, RSADP_eq_some h']

end Standards.Rfc8017
