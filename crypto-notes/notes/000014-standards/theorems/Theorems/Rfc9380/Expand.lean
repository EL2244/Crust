import Standards.Rfc5869
import Standards.Rfc9380
import Theorems.Field
import Theorems.Rfc8017.Primitives
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Count
import Mathlib.Data.Int.CardIntervalMod

/-! Sections 4, 5, 8.10 and 10.7: strings, their expansion and reduction, and the separation of domains. -/
namespace Standards.Rfc9380
open Rfc8017 (I2OSP OS2IP)
open Rfc8032 (ascii)

/-- 4: the examples. -/
theorem examples : ascii "ABC" ++ ascii "DEF" = ascii "ABCDEF" ∧
    (substr (ascii "ABCDEFG") 2 3 (by decide +kernel)).toList = ascii "CDE" ∧ (ascii "ABC").length = 3 ∧
    (strxor (first 3 (ascii "abc") (by decide +kernel)) (first 3 (ascii "XYZ") (by decide +kernel))).toList = ascii "9;9" := by
  decide +kernel

/-! ## hash_to_field -/

theorem ceilLog2_eq {n : ℕ} (h : 2 ≤ n) : ceilLog2 n = Nat.clog 2 n := by
  have := Nat.log2_self_le (show n - 1 ≠ 0 by omega); have := Nat.lt_log2_self (n := n - 1)
  exact le_antisymm ((Nat.lt_clog_iff_pow_lt (by omega)).2 (by omega)) ((Nat.clog_le_iff_le_pow (by omega)).2 (by rw [ceilLog2]; omega))

/-- 5: the residue of `L` uniform bytes is within `2^-k` of uniform. -/
theorem bias {p : ℕ} [NeZero p] (hp : 2 ≤ p) (k : ℕ) :
    ∑ r : GF p, |(Nat.card {tv : Vector Byte (L p k) // GF.ofNat p (OS2IP tv) = r} / 256 ^ L p k : ℚ) - 1 / p| ≤ 1 / 2 ^ k := by
  have size : p * 2 ^ k ≤ 256 ^ L p k := by
    have := le_ceilDiv_mul (ceilLog2 p + k) 8; have := Nat.lt_log2_self (n := p - 1)
    calc p * 2 ^ k ≤ 2 ^ ceilLog2 p * 2 ^ k := Nat.mul_le_mul_right _ (by rw [ceilLog2]; omega)
      _ ≤ 2 ^ (8 * L p k) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by rw [L]; omega)
      _ = _ := pow_mul ..
  generalize L p k = l at *
  have count (r : GF p) : Nat.card {tv : Vector Byte l // GF.ofNat p (OS2IP tv) = r} =
      256 ^ l / p + if r.val < 256 ^ l % p then 1 else 0 := by
    have := Nat.count_modEq_card (256 ^ l) (show 0 < p by omega) r.val
    rw [Nat.mod_eq_of_lt r.val_lt] at this
    rw [← this, Nat.count_eq_card_fintype, Fintype.card_eq_nat_card]
    refine Nat.card_congr (.ofBijective (fun tv => ⟨OS2IP tv.1, by simpa using Rfc8017.OS2IP_lt tv.1.toList,
      (congrArg GF.val tv.2).trans (Nat.mod_eq_of_lt r.val_lt).symm⟩) ⟨fun x y e => ?_, fun ⟨x, hx, e⟩ => ?_⟩)
    · exact Subtype.ext (Vector.toList_inj.1 (Rfc8017.OS2IP_inj (by simp) (congrArg Subtype.val e)))
    · obtain ⟨X, hX⟩ := Option.ne_none_iff_exists'.1 (mt Rfc8017.I2OSP_eq_none.1 hx.not_ge)
      obtain rfl := Rfc8017.I2OSP_eq_some.1 hX
      exact ⟨⟨X, GF.ext (Eq.trans e (Nat.mod_eq_of_lt r.val_lt))⟩, rfl⟩
  have each (r : GF p) : |(Nat.card {tv : Vector Byte l // GF.ofNat p (OS2IP tv) = r} / 256 ^ l : ℚ) - 1 / p| ≤ 1 / 256 ^ l := by
    have d : (p * (256 ^ l / p : ℕ) + (256 ^ l % p : ℕ) : ℚ) = 256 ^ l := by exact_mod_cast Nat.div_add_mod ..
    have : ((256 ^ l % p : ℕ) : ℚ) ≤ p := by exact_mod_cast (Nat.mod_lt _ (by omega)).le
    have : (0 : ℚ) ≤ (256 ^ l % p : ℕ) := by positivity
    have : (0 : ℚ) < p := by positivity
    rw [count, Nat.cast_add, abs_le]
    split_ifs <;> constructor <;> field_simp <;> push_cast <;> linarith
  refine (Finset.sum_le_card_nsmul _ _ _ fun r _ => each r).trans ?_
  rw [Finset.card_univ, GF.card, nsmul_eq_mul]
  field_simp; exact_mod_cast size

/-- 5.2: the function fails just if `expand_message` does. -/
theorem isSome_hash_to_field {F : Type} {p m : ℕ} [NeZero p] [Basis F p m] (DST L expand_message msg count) :
    (hash_to_field F DST L expand_message msg count).isSome = (expand_message msg DST (count * m * L)).isSome := by
  simp only [hash_to_field]; cases expand_message msg DST _ <;> rfl

/-! ## expand_message -/

private theorem I2OSP_zero (n : ℕ) : I2OSP 0 n = some (.replicate n 0) :=
  Rfc8017.I2OSP_eq_some.2 (by simp [Rfc8017.OS2IP_eq])

private theorem I2OSP_one {x : ℕ} (h : x < 256) : I2OSP x 1 = some #v[.ofNat 8 x] :=
  Rfc8017.I2OSP_eq_some.2 (by simp [Rfc8017.OS2IP_eq]; omega)

private theorem I2OSP_two {x : ℕ} (h : x < 65536) : I2OSP x 2 = some #v[.ofNat 8 (x / 256), .ofNat 8 x] :=
  Rfc8017.I2OSP_eq_some.2 (by simp [Rfc8017.OS2IP_eq]; omega)

def DST_prime (DST : Bytes) : Bytes := DST ++ [.ofNat 8 DST.length]

/-- The input of the function in 5.3.2 for an empty `separator`, and what follows `Z_pad` in 5.3.1 for the byte 0. -/
def msg_prime (separator msg DST : Bytes) (n : ℕ) : Bytes :=
  msg ++ [.ofNat 8 (n / 256), .ofNat 8 n] ++ separator ++ DST_prime DST

/-- `b_(i + 1)` in 5.3.1. -/
def b (H : Hash) (b_0 : Vector Byte H.L) (DST : Bytes) (h : H.L + DST.length + 2 < H.max) : ℕ → Vector Byte H.L
  | 0 => H (b_0.toList ++ [1] ++ DST_prime DST) (by simp [DST_prime]; omega)
  | i + 1 => H ((b_0 ^^^ b H b_0 DST h i).toList ++ [.ofNat 8 (i + 2)] ++ DST_prime DST) (by simp [DST_prime]; omega)

variable {H : Hash} {msg msg' DST DST' : Bytes} {n n' : ℕ}

/-- 5.3.1: the conditions under which the function does not abort. -/
def Accepted (H : Hash) (msg DST : Bytes) (n : ℕ) : Prop :=
  n ≤ 255 * H.L ∧ n ≤ 2 ^ 16 - 1 ∧ DST.length ≤ 255 ∧ H.B + msg.length + DST.length + 4 < H.max

theorem xmd_eq (h : Accepted H msg DST n) : have := h.2.2.2; have := H.sizes
    let b_0 := H (List.replicate H.B 0 ++ msg_prime [0] msg DST n) (by simp [msg_prime, DST_prime]; omega)
    expand_message_xmd H msg DST n =
      some (.ofFn fun j => (b H b_0 DST (by omega) (j / H.L))[j % H.L]'(Nat.mod_lt _ (by omega))) := by
  intro h₄ sizes b_0
  obtain ⟨h₁, h₂, h₃, -⟩ := h
  have : NeZero H.L := ⟨by omega⟩
  have ell := ceilDiv_le h₁
  have key (i : {i // 2 ≤ i ∧ i ≤ ceilDiv n H.L}) : I2OSP i.val 1 = some #v[.ofNat 8 i.val] := I2OSP_one (by omega)
  simp only [expand_message_xmd, I2OSP_zero, I2OSP_one (show DST.length < 256 by omega), I2OSP_two (show n < 65536 by omega),
    I2OSP_one (show 1 < 256 by omega), key, Option.bind_eq_bind, Option.bind_some]
  rw [if_no (by omega), dif_no (by simp; omega)]
  simp only [List.forIn_pure_yield_eq_foldl]
  refine congrArg some (Vector.ext fun j hj => ?_)
  have lt : j / H.L < ceilDiv n H.L := Nat.div_lt_of_lt_mul (by have := le_ceilDiv_mul n H.L; rw [mul_comm]; omega)
  simp only [substr, getElem_first, List.drop_zero, Vector.getElem_toList, Vector.getElem_flatten, Vector.getElem_ofFn]
  congr 1
  refine (foldl_between (fun i (s : Vector _ (ceilDiv n H.L + 2)) => s[0] = b_0 ∧
    ∀ k (_ : k < ceilDiv n H.L + 1), k + 1 < i → s[k + 1] = b H b_0 DST (by omega) k) _ (Nat.succ_le_succ (Nat.zero_lt_of_lt lt)) ?_ ?_).2 _ (by omega) (by omega)
  · refine ⟨by simp [b_0, msg_prime, DST_prime], fun k _ _ => ?_⟩
    obtain rfl : k = 0 := by omega
    simp [b, b_0, msg_prime, DST_prime]
  · rintro i hi s ⟨h0, hs⟩
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    refine ⟨by simpa using h0, fun k _ _ => ?_⟩
    simp only [Vector.getElem_set]
    split
    · obtain rfl : k = i + 1 := by omega
      simp [b, strxor, h0, hs i (by omega) (by omega), DST_prime]
    · exact hs k ‹_› (by omega)

theorem xmd_eq_none (h : ¬Accepted H msg DST n) : expand_message_xmd H msg DST n = none := by
  have := H.sizes
  have : NeZero H.L := ⟨by omega⟩
  have := (le_ceilDiv_mul n H.L).trans' le_rfl
  simp only [expand_message_xmd]
  split
  · rfl
  have : ceilDiv n H.L * H.L ≤ 255 * H.L := Nat.mul_le_mul_right _ (by omega)
  simp only [I2OSP_zero, I2OSP_one (show DST.length < 256 by omega), I2OSP_two (show n < 65536 by omega),
    Option.bind_eq_bind, Option.bind_some]
  exact dif_yes (by simp [Accepted] at h ⊢; omega) ..

/-- 5.3.2. -/
theorem xof_eq (H : XOF) (msg DST : Bytes) (n : ℕ) : expand_message_xof H msg DST n =
    if n ≤ 65535 ∧ DST.length ≤ 255 then some (H (msg_prime [] msg DST n) n) else none := by
  simp only [expand_message_xof]
  split
  · rw [if_no (by omega)]
  · simp [I2OSP_one (show DST.length < 256 by omega), I2OSP_two (show n < 65536 by omega), msg_prime, DST_prime]
    omega

/-- 5.3.3: the short tags are accepted. -/
theorem length_shortDST (H : Hash) (H' : XOF) (k : ℕ) (DST h h') (hL : H.L ≤ 255) (hk : k ≤ 1020) :
    (shortDST_xmd H DST h).toList.length ≤ 255 ∧ (shortDST_xof H' k DST h').toList.length ≤ 255 :=
  ⟨by simpa, by simpa using ceilDiv_le (by omega)⟩

/-- 3.1, 5.3.3: the parameter is a tag that both variants accept, and the tag itself if that is short. -/
theorem DST_accepted (H : Hash) (H' : XOF) (k : ℕ) (tag h h') (hL : H.L ≤ 255) (hk : 0 < k ∧ k ≤ 1020) :
    ∀ DST ∈ [DST_xmd H tag h, DST_xof H' k tag h'], IsTag DST ∧ DST.length ≤ 255 ∧ (tag.length ≤ 255 → DST = tag) := by
  have := H.sizes; have := le_ceilDiv_mul (2 * k) 8; have := ceilDiv_le (show 2 * k ≤ 255 * 8 by omega)
  simp only [List.forall_mem_cons, DST_xmd, DST_xof]
  split_ifs <;> simp <;> omega

/-- 5.3.1: the examples of sizes. -/
theorem size_examples : 8 * Fips180.SHA512.bytes.B = 1024 ∧ 8 * Fips202.SHA3_512.B = 576 ∧
    Fips180.SHA256.bytes.L = 32 ∧ Fips180.SHA256.bytes.B = 64 := by decide

/-- 5.3.4: the encoding of tags is suffix-free. -/
theorem DST_prime_suffix_free {x x' : Bytes} (h : DST.length ≤ 255) (h' : DST'.length ≤ 255)
    (e : x ++ DST_prime DST = x' ++ DST_prime DST') : x = x' ∧ DST = DST' := by
  simp only [DST_prime, ← List.append_assoc] at e
  obtain ⟨e, l⟩ := List.append_inj' e rfl
  have := congrArg BitVec.toNat (List.singleton_inj.1 l)
  exact List.append_inj' e (by simp at this; omega)

/-- 5.3.4: distinct inputs give distinct strings to hash. -/
theorem msg_prime_injective {separator : Bytes} (h : n ≤ 65535 ∧ DST.length ≤ 255) (h' : n' ≤ 65535 ∧ DST'.length ≤ 255)
    (e : msg_prime separator msg DST n = msg_prime separator msg' DST' n') : msg = msg' ∧ DST = DST' ∧ n = n' := by
  obtain ⟨e₁, rfl⟩ := DST_prime_suffix_free h.2 h'.2 e
  obtain ⟨rfl, l⟩ := List.append_inj' (List.append_cancel_right e₁) rfl
  simp only [List.cons.injEq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at l
  exact ⟨rfl, rfl, by omega⟩

/-! ## Separation of domains -/

/-- 10.7: both variants depend only on the values of `H` at strings that end in `DST_prime`. -/
theorem xmd_congr (f : (M : Bytes) → M.length < H.max → Vector Byte H.L)
    (e : ∀ M h, DST_prime DST <:+ M → f M h = H M h) :
    expand_message_xmd { H with hash := f } msg DST n = expand_message_xmd H msg DST n := by
  by_cases h : Accepted H msg DST n
  · have eb (b_0 h' i) : b { H with hash := f } b_0 DST h' i = b H b_0 DST h' i := by
      induction i with
      | zero => exact e _ _ (List.suffix_append ..)
      | succ i ih => simp only [b, ih]; exact e _ _ (List.suffix_append ..)
    rw [xmd_eq h, xmd_eq (H := { H with hash := f }) h]
    simp only [eb, e _ _ ((List.suffix_append ..).trans (List.suffix_append _ (msg_prime [0] msg DST n)))]
  · rw [xmd_eq_none h, xmd_eq_none (H := { H with hash := f }) h]

theorem xof_congr {H H' : XOF} (e : ∀ M d, DST_prime DST <:+ M → H' M d = H M d) :
    expand_message_xof H' msg DST n = expand_message_xof H msg DST n := by
  rw [xof_eq, xof_eq, e (msg_prime ..) _ (List.suffix_append ..)]

/-- 10.7, methods 2 and 4: a string that ends in the byte 0 does not end in `DST_prime`. -/
theorem not_suffix_zero (h : 0 < DST.length ∧ DST.length ≤ 255) (M : Bytes) : ¬DST_prime DST <:+ M ++ [0] := by
  rintro ⟨x, e⟩
  rw [DST_prime, ← List.append_assoc] at e
  have := congrArg BitVec.toNat (List.singleton_inj.1 (List.append_inj' e rfl).2)
  simp at this; omega

/-- 10.7, method 1, for a tag that is encoded in the same way. -/
theorem not_suffix_tag (h : DST.length ≤ 255) (h' : DST'.length ≤ 255) (ne : DST ≠ DST') (M : Bytes) :
    ¬DST_prime DST <:+ M ++ DST_prime DST' := fun ⟨_, e⟩ => ne (DST_prime_suffix_free h h' e).2

/-- 10.7, method 3: the input of `Hpo` does not begin with `Z_pad`. -/
theorem not_prefix_zeros {DST_ext : Bytes} (h : Hpo.RecommendedTag H DST_ext) :
    ¬List.replicate H.B 0 <+: DST_ext ++ msg := fun e => h.elim fun _ nz => nz <| Vector.ext fun i _ => by
  have := H.sizes
  have := e.getElem (i := i) (by simp; omega)
  rw [List.getElem_append_left (by omega)] at this
  simpa [first] using this.symm

/-- 10.7: whatever `expand_message` gives under one function and `use` under another, both give under a third. -/
def Separated (H : Hash) (DST : Bytes) {c : Bytes → Prop}
    (use : ((M : Bytes) → M.length < H.max → Vector Byte H.L) → (M : Bytes) → c M → Vector Byte H.L) : Prop :=
  ∀ g, ∃ f, use f = use g ∧ ∀ msg n, expand_message_xmd { H with hash := f } msg DST n = expand_message_xmd H msg DST n

def XOF.Separated (H : XOF) (DST : Bytes) (use : XOF → XOF) : Prop :=
  ∀ g, ∃ f, use f = use g ∧ ∀ msg n, expand_message_xof f msg DST n = expand_message_xof H msg DST n

private theorem separated {c : Bytes → Prop} {use : _ → (M : Bytes) → c M → _}
    (h : ∀ f g, (∀ M h, ¬DST_prime DST <:+ M → f M h = g M h) → use f = use g) : Separated H DST use := fun g =>
  ⟨fun M h => if DST_prime DST <:+ M then H M h else g M h,
    h _ _ fun _ _ e => if_no e .., fun _ _ => xmd_congr _ fun _ _ e => if_yes e ..⟩

private theorem XOF.separated {H : XOF} {use : XOF → XOF}
    (h : ∀ f g : XOF, (∀ M d, ¬DST_prime DST <:+ M → f M d = g M d) → use f = use g) : H.Separated DST use := fun g =>
  ⟨fun M d => if DST_prime DST <:+ M then H M d else g M d,
    h _ _ fun _ _ e => if_no e .., fun _ _ => xof_congr fun _ _ e => if_yes e ..⟩

variable {DST_ext : Bytes}

/-- 10.7, method 1, if neither of `DST_ext` and `DST_prime` is a suffix of the other. -/
theorem Hso_separated (H' : XOF) (h : ¬DST_prime DST <:+ DST_ext ∧ ¬DST_ext <:+ DST_prime DST) :
    Separated H DST (fun f msg (h : msg.length + DST_ext.length < H.max) => Hso { H with hash := f } DST_ext msg h) ∧
      H'.Separated DST (·.Hso DST_ext) :=
  have no (M) (e : DST_prime DST <:+ M ++ DST_ext) := (List.suffix_or_suffix_of_suffix e (List.suffix_append ..)).elim h.1 h.2
  ⟨separated fun _ _ e => funext₂ fun _ _ => e _ _ (no _), XOF.separated fun _ _ e => funext₂ fun _ _ => e _ _ (no _)⟩

/-- 10.7, method 1: it is not enough that they are distinct. -/
theorem Hso_eq_xof (H : XOF) (h : n ≤ 65535 ∧ DST.length ≤ 255) : ∃ DST_ext ≠ DST_prime DST,
    ∀ msg, expand_message_xof H msg DST n = some (H.Hso DST_ext msg n) :=
  ⟨msg_prime [] [] DST n, fun e => by have := congrArg List.length e; simp [msg_prime] at this; omega,
    fun _ => by simp [xof_eq, h, XOF.Hso, msg_prime]⟩

/-- 10.7, method 2. -/
theorem Hps_separated (H' : XOF) (h : IsTag DST ∧ DST.length ≤ 255) :
    Separated H DST (fun f msg (h : DST_ext.length + msg.length + 1 < H.max) => Hps { H with hash := f } DST_ext msg h) ∧
      H'.Separated DST (·.Hps DST_ext) :=
  ⟨separated fun _ _ e => funext₂ fun _ _ => e _ _ (not_suffix_zero h _),
    XOF.separated fun _ _ e => funext₂ fun _ _ => e _ _ (not_suffix_zero h _)⟩

/-- 10.7, method 3: `Hpo` does not depend on the values of `H` at strings that begin with `Z_pad`. -/
theorem Hpo_congr (h : Hpo.RecommendedTag H DST_ext)
    (f : (M : Bytes) → M.length < H.max → Vector Byte H.L) (e : ∀ M h, ¬List.replicate H.B 0 <+: M → f M h = H M h) (hm) :
    Hpo { H with hash := f } DST_ext msg hm = Hpo H DST_ext msg hm :=
  e _ _ (not_prefix_zeros h)

/-- 10.7, method 4: the key, and the use of HKDF. -/
theorem DST_key_separated (h : IsTag DST ∧ DST.length ≤ 255) :
    Separated H DST fun f DST_ext (h : 16 + DST_ext.length + 1 < H.max) => DST_key { H with hash := f } DST_ext h :=
  separated fun _ _ e => funext₂ fun _ _ => e _ _ (not_suffix_zero h _)

theorem Hro_eq_extract (h) : have := H.sizes
    Hro H DST_ext msg h = Rfc5869.HKDF_Extract H (DST_key H DST_ext h.1) msg := rfl

/-! ## Suite IDs -/

/-- 8.9. -/
theorem securityLevel_eq {r : ℕ} (h : 2 ≤ r) : securityLevel r = ⌈Real.logb 2 r / 2⌉₊ := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.ceil_le, div_le_iff₀ two_pos, show (k * 2 : ℝ) = (k * 2 : ℕ) by norm_cast, ← Nat.ceil_le,
    show Real.logb 2 r = Real.logb (2 : ℕ) r by norm_num, Real.natCeil_logb_natCast, ← ceilLog2_eq h, securityLevel, ceilDiv]
  omega


private theorem field_eq {a a' r r' : Bytes} (h : IsField a) (h' : IsField a') (e : a ++ 0x5F :: r <+: a' ++ 0x5F :: r') :
    a = a' ∧ r <+: r' := by
  replace h : ∀ c ∈ a, c ≠ 0x5F := fun c hc => (h.2 c hc).2.2
  replace h' : ∀ c ∈ a', c ≠ 0x5F := fun c hc => (h'.2 c hc).2.2
  induction a generalizing a' with
  | nil => cases a' <;> simp_all [eq_comm]
  | cons x a ih =>
    cases a' with
    | nil => simp_all
    | cons y a' =>
      obtain ⟨rfl, e'⟩ := List.cons_prefix_cons.1 e
      simpa using ih e' (by simp_all) (by simp_all)

/-- 8.10: no Suite ID is a prefix of another. -/
theorem suiteID_prefix_free {a b c d a' b' c' d' : Bytes} (h : ∀ x ∈ [a, b, c, d, a', b', c', d'], IsField x)
    (e : suiteID a b c d <+: suiteID a' b' c' d') : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  simp only [List.forall_mem_cons] at h
  obtain ⟨ha, hb, hc, hd, ha', hb', hc', hd', -⟩ := h
  simp only [suiteID, show ascii "_" = [0x5F] by decide +kernel, List.append_assoc, List.cons_append, List.nil_append] at e
  obtain ⟨ea, e⟩ := field_eq ha ha' e
  obtain ⟨eb, e⟩ := field_eq hb hb' e
  obtain ⟨ec, e⟩ := field_eq hc hc' e
  exact ⟨ea, eb, ec, (field_eq hd hd' e).1⟩

/-- 8.10, B and C: the examples. -/
theorem ID_examples : let (XMD, XOF) := (Variant.expand_message_xmd.EXP_TAG, Variant.expand_message_xof.EXP_TAG)
    hashID XOF (ascii "SHAKE128") = ascii "XOF:SHAKE128" ∧ hashID XMD (ascii "SHA3-256") = ascii "XMD:SHA3-256" ∧
    ristretto255.ID (hashID XMD (ascii "SHA-512")) = ascii "ristretto255_XMD:SHA-512_R255MAP_RO_" ∧
    decaf448.ID (hashID XOF (ascii "SHAKE256")) = ascii "decaf448_XOF:SHAKE256_D448MAP_RO_" ∧
    ∀ x ∈ [ascii "RO:V02", ascii "RO:V02:FOO01:BAR17"], IsField x ∧ EncodingType.hash_to_curve.IsENC_VAR x := by
  unfold IsField EncodingType.IsENC_VAR
  decide +kernel

end Standards.Rfc9380
