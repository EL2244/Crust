import Standards.Fips180
import Standards.Sp80090a.Lemmas
import Theorems.Fips198
import Theorems.Rfc6979.Conversions

/-! RFC 6979, 3.3: the generation of `k` is HMAC_DRBG, until that asks to be reseeded. -/
namespace Standards.Rfc6979
open Sp80090a hiding HMAC select
open Rfc2104 (HMAC)
variable {q max : ℕ} (H : ApprovedHash) (hm : 8 * max ≤ 2 ^ H.B) (sizes : 0 < H.L ∧ H.L ≤ H.B ∧ H.B + H.L < max)
  (interval : ℕ) (suitable : Range q → Bool)

/-- The hash function of the generator, on bytes. -/
abbrev onBytes : Hash := .ofBitsMsb H.B H.L max (fun M _ => H.Hash M) sizes

variable {H}

private def Same (X : Vector Bool H.outlen) (Y : Bytes) : Prop := X.toList = bitsOfBytesMsb Y

private theorem mac {K K' text text' h h'} (eK : Same K K') (e : text = bitsOfBytesMsb text') :
    Same (Sp80090a.HMAC H K text h) (HMAC (onBytes H hm sizes) K' text' h') := by
  have (K : Bits) (eK : K = bitsOfBytesMsb K') (h₁ h₂) : (Fips198.HMAC bitsMsb (@H.Hash) K text h₁ h₂).toList =
      bitsOfBytesMsb (HMAC (onBytes H hm sizes) K' text' h') := by
    subst eK e; exact Fips198.HMAC_Msb _ hm ..
  unfold Same Sp80090a.HMAC
  apply this _ eK

private theorem inner (n) {K V} {K' V' : Vector Byte H.L} (T) (eK : Same K K') (eV : Same V V') :
    let r := whileShorter n V T fun V => let V := Sp80090a.HMAC H K V (by have := H.sizes; bound); (V, V)
    Same r.1 (fill (onBytes H hm sizes) n K' V' T).1 ∧ r.2.val = (fill (onBytes H hm sizes) n K' V' T).2 := by
  fun_induction fill (onBytes H hm sizes) n K' V' T generalizing V with
  | case1 V' T _ h W ih =>
    have e : Same _ W := mac hm sizes (h := by have := H.sizes; bound) eK eV
    rw [whileShorter, dif_yes h]
    have := ih e
    rwa [← e] at this ⊢
  | case2 V' T _ h => rw [whileShorter, dif_no h]; exact ⟨eV, rfl⟩

private theorem turn {W : HMAC_DRBG.State H} {s : State (onBytes H hm sizes)} (h) (h')
    (eK : Same W.Key s.1) (eV : Same W.V s.2) (hc : W.reseed_counter ≤ interval) :
    ∃ bits W', HMAC_DRBG_Generate_algorithm H interval W (qlen q) [] h' = some (bits, W') ∧
      bits2int q bits = candidate _ q s ∧ Same W'.Key (later _ q h s 1).1 ∧ Same W'.V (later _ q h s 1).2 ∧
      W'.reseed_counter = W.reseed_counter + 1 := by
  obtain ⟨e₁, e₂⟩ := inner hm sizes (qlen q) [] eK eV
  refine ⟨_, _, if_no (by omega) .., ?_, ?K, ?V, rfl⟩
  case V => dsimp only [later]; exact mac hm sizes ?K e₁
  case K =>
    dsimp only [later]
    exact mac hm sizes eK (by rw [bitsOfBytesMsb_append, ← e₁]; simp [byte, bitsOfBytesMsb])
  simp [bits2int_eq_take, leftmost, MSB, candidate, ← e₂, List.take_take]

private theorem request_eq_some {W : HMAC_DRBG.State H} {s : State (onBytes H hm sizes)} (h) (k : Range q)
    (eK : Same W.Key s.1) (eV : Same W.V s.2) : request H interval suitable W = some k ↔
      ∃ n, W.reseed_counter + n ≤ interval ∧ candidate _ q (later _ q h s n) = k ∧ suitable k ∧
        ∀ j < n, ¬Accepts suitable (candidate _ q (later _ q h s j)) := by
  have accepts (c) : (∃ range : c ≠ 0 ∧ c < q, suitable ⟨c, by omega⟩) ↔ Accepts suitable c :=
    ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨_, h⟩ => ⟨by omega, h⟩⟩
  fun_induction request H interval suitable W generalizing s with
  | case1 W _ e =>
    refine iff_of_false nofun fun ⟨n, hn, _⟩ => ?_
    obtain ⟨_, _, e', -⟩ := turn hm sizes interval (q := q) h _ eK eV (by omega)
    cases e.symm.trans e'
  | case2 W _ bits W' e c hc =>
    obtain ⟨_, _, e', ec, -⟩ := turn hm sizes interval (q := q) h _ eK eV (not_lt.1 fun lt => by
      simp [HMAC_DRBG_Generate_algorithm, lt] at e)
    have le : W.reseed_counter ≤ interval := not_lt.1 fun lt => by simp [HMAC_DRBG_Generate_algorithm, lt] at e
    cases e.symm.trans e'
    refine ⟨fun a => by cases a; exact ⟨0, le, ec.symm, hc.2, by simp⟩, fun ⟨n, _, a, _, first⟩ => ?_⟩
    rcases n with _ | n
    · exact congrArg some (Subtype.ext (ec.trans a))
    · exact absurd (ec ▸ (accepts c).1 hc) (first 0 (by omega))
  | case3 W _ bits W' e c hc ih =>
    obtain ⟨_, _, e', ec, eK', eV', en⟩ := turn hm sizes interval (q := q) h _ eK eV (not_lt.1 fun lt => by
      simp [HMAC_DRBG_Generate_algorithm, lt] at e)
    cases e.symm.trans e'
    have no : ¬Accepts suitable (candidate _ q (later _ q h s 0)) := fun a => hc ((accepts c).2 ((show c = _ from ec) ▸ a))
    refine (ih eK' eV').trans ?_
    rw [en]
    refine ⟨fun ⟨n, le, a, b, first⟩ => ⟨n + 1, by omega, a, b, fun | 0, _ => no | j + 1, hj => first j (by omega)⟩,
      fun ⟨n, le, a, b, first⟩ => ?_⟩
    rcases n with _ | n
    · exact absurd (a ▸ ⟨k.2, b⟩) no
    · exact ⟨n, by omega, a, b, fun j hj => first (j + 1) (by omega)⟩

/-- Steps b to h with the string `X` are HMAC_DRBG with the seed material `X`, which must not be empty. -/
theorem generate_eq_drbg (e n p : Bytes) (ne : e ++ n ++ p ≠ []) (h h') (k : Range q) :
    generate (onBytes H hm sizes) suitable (e ++ n ++ p) h = some k ↔ ∃ N, ∀ interval ≥ N, request H interval suitable
      (HMAC_DRBG_Instantiate_algorithm H (bitsOfBytesMsb e) (bitsOfBytesMsb n) (bitsOfBytesMsb p) h') = some k := by
  have start (b : Byte) : Same ((Vector.replicate H.L (byte b)).flatten.cast (Nat.mul_comm ..))
      (Vector.replicate H.L b).toList := by
    simp [Same, Vector.flatten, bitsOfBytesMsb, List.flatMap, byte]; rfl
  have ne' : bitsOfBytesMsb e ++ bitsOfBytesMsb n ++ bitsOfBytesMsb p ≠ [] := by
    rw [← List.length_pos_iff] at *; simp at *; omega
  have text {V : Vector Bool H.outlen} {V'} (eV : Same V V') (b : Byte) : V.toList ++ (byte b).toList ++
      (bitsOfBytesMsb e ++ bitsOfBytesMsb n ++ bitsOfBytesMsb p) = bitsOfBytesMsb (V' ++ [b] ++ (e ++ n ++ p)) := by
    rw [eV]; simp [byte, bitsOfBytesMsb]
  set W := HMAC_DRBG_Instantiate_algorithm H (bitsOfBytesMsb e) (bitsOfBytesMsb n) (bitsOfBytesMsb p) h' with hW
  have state : Same W.Key (seed _ _ h).1 ∧ Same W.V (seed _ _ h).2 ∧ W.reseed_counter = 1 := by
    simp only [hW, HMAC_DRBG_Instantiate_algorithm, HMAC_DRBG_Update, ne', ↓reduceIte]
    dsimp only [seed, Id.run, pure]
    refine ⟨?K, mac hm sizes ?K ?V, trivial⟩
    case K => exact mac hm sizes (mac hm sizes (start _) (text (start _) _)) (text ?V _)
    exact mac hm sizes (mac hm sizes (start _) (text (start _) _)) (start _)
  simp only [request_eq_some hm sizes _ suitable (s := seed _ _ h) (by omega) k state.1 state.2.1, state.2.2]
  refine (search_eq_some ..).trans ⟨fun ⟨n, a⟩ => ⟨1 + n, fun _ le => ⟨n, le, a⟩⟩, fun ⟨N, a⟩ => ?_⟩
  obtain ⟨n, -, a⟩ := a N le_rfl
  exact ⟨n, a⟩

variable [NeZero q]

omit [NeZero q] in
private theorem rolen_pos (x : Range q) : 0 < rolen q := by
  have := qlen_le_rlen q; have := lt_two_pow_qlen q
  have : qlen q ≠ 0 := fun e => by have := x.2; simp [e] at *; omega
  simp [rlen] at *; omega

/-- The two descriptions give the same `k`, if the reseed interval is long enough. -/
theorem kOfHash_eq_kOfDRBG (x : Range q) (h1) (h : H.B + H.L + 1 + 2 * rolen q < max) (k : Range q) :
    kOfHash (onBytes H hm sizes) suitable x h1 h = some k ↔ ∃ N, ∀ interval ≥ N,
      kOfDRBG H interval suitable x h1 (by unfold rlen ApprovedHash.outlen; omega) = some k := by
  have := generate_eq_drbg hm sizes suitable (int2octets q x) (bits2octets q h1) [] (by
    have := rolen_pos x; rw [← List.length_pos_iff]; simp; omega) (by bound) (by simp; unfold ApprovedHash.outlen; omega) k
  simpa [kOfHash, kOfDRBG, Vector.toList_append] using this

/-- A shorter interval can only stop the generator. -/
theorem kOfDRBG_mono {interval' : ℕ} (le : interval ≤ interval') (x : Range q) (h1 h) (k : Range q)
    (e : kOfDRBG H interval suitable x h1 h = some k) : kOfDRBG H interval' suitable x h1 h = some k := by
  unfold kOfDRBG at *
  dsimp only at *
  generalize HMAC_DRBG_Instantiate_algorithm H _ _ _ _ = W at *
  fun_induction request H interval suitable W with
  | case1 => cases e
  | case2 W _ bits W' g c hc =>
    have : HMAC_DRBG_Generate_algorithm H interval' W (qlen q) [] = some (bits, W') := by
      simp only [HMAC_DRBG_Generate_algorithm] at g ⊢; split at g <;> [cases g; rwa [if_no (by omega)]]
    rw [request]; split <;> cases this.symm.trans ‹_›
    exact (dif_yes hc ..).trans e
  | case3 W _ bits W' g c hc ih =>
    have : HMAC_DRBG_Generate_algorithm H interval' W (qlen q) [] = some (bits, W') := by
      simp only [HMAC_DRBG_Generate_algorithm] at g ⊢; split at g <;> [cases g; rwa [if_no (by omega)]]
    rw [request]; split <;> cases this.symm.trans ‹_›
    exact (dif_no hc ..).trans (ih e)

/-- 3.6: the additional data enter HMAC_DRBG as the personalization string. -/
theorem kAdditional_eq_drbg (x : Range q) (h1 k' h) (k : Range q)
    (h' : 8 * H.B + H.outlen + 8 + rlen q + rlen q + 8 * k'.length < 2 ^ H.B) :
    kAdditional (onBytes H hm sizes) suitable x h1 k' h = some k ↔ ∃ N, ∀ interval ≥ N, request H interval suitable
      (HMAC_DRBG_Instantiate_algorithm H (bitsOfBytesMsb (int2octets q x)) (bitsOfBytesMsb (bits2octets q h1))
        (bitsOfBytesMsb k') (by simp; exact h')) = some k := by
  simpa [kAdditional, Vector.toList_append] using
    generate_eq_drbg hm sizes suitable (int2octets q x) (bits2octets q h1) k' (by
      have := rolen_pos x; rw [← List.length_pos_iff]; simp; omega) (by bound) (by simp; exact h') k

/-- The premises hold for the functions of FIPS 180-4. -/
theorem onBytes_SHA : onBytes (max := 2 ^ 61) SHA1 (by decide) (by decide) = Fips180.SHA1.bytes ∧
    onBytes (max := 2 ^ 61) SHA224 (by decide) (by decide) = Fips180.SHA224.bytes ∧
    onBytes (max := 2 ^ 61) SHA256 (by decide) (by decide) = Fips180.SHA256.bytes ∧
    onBytes (max := 2 ^ 125) SHA384 (by decide) (by decide) = Fips180.SHA384.bytes ∧
    onBytes (max := 2 ^ 125) SHA512 (by decide) (by decide) = Fips180.SHA512.bytes := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## The functions of SP 800-90A, section 9, which call these algorithms -/

variable {L : Limits} {hL} {n : ℕ} {σ : Type} {D D' : DRBG (HMAC_DRBG H L hL) n σ}

omit [NeZero q] in
/-- Step a: whatever strength is requested, the state is that of the algorithm for the entropy input obtained. -/
theorem instantiate_function {Get nonce strength i}
    (e : Instantiate_function Get D nonce strength false [] (Nat.one_dvd _) = (.ok i, D')) :
    ∃ t entropy source h, Get t t L.max_length false D.source = (.ok entropy, source) ∧
      D'.internal_state[i] = some ⟨HMAC_DRBG_Instantiate_algorithm H entropy nonce [] h, t, false⟩ := by
  obtain ⟨t, _, entropy, source, -, -, -, -, g, rfl⟩ := Instantiate_ok e
  refine ⟨t, entropy, source, ?_, g, (getElem_set ..).trans (if_yes rfl ..)⟩
  have := H.sizes
  have : len(entropy.1) ≤ 2 ^ 35 := entropy.2.2.2.trans hL.1.1
  have : len(nonce.1) ≤ 2 ^ 63 := nonce.2.2.2.trans hL.2
  bound

omit [NeZero q] in
/-- Step b: a request that the limit admits is a call of the algorithm. -/
theorem generate_function {i j s} (e : D.obtain i = some (j, s)) (hq : qlen q ≤ L.max_number_of_bits_per_request) :
    Generate_function_without_reseed D i (qlen q) 0 false [] (Nat.one_dvd _) =
      match HMAC_DRBG_Generate_algorithm H L.reseed_interval s.working_state (qlen q) [] (by have := H.sizes; bound) with
      | none => (.ok none, D.set j none)
      | some (bits, W) => (.ok (some bits), D.set j (some {s with working_state := W})) := by
  have ok := (check_eq_some (D := D) (n := qlen q) (t := 0) (p := false) (h := Nat.one_dvd _) (a' := ⟨[], by simp⟩)).2
    ⟨e, hq, Nat.zero_le _, nofun, rfl⟩
  simp only [Generate_function_without_reseed, ok]
  split <;> rename_i g <;> rw [show HMAC_DRBG_Generate_algorithm H _ s.working_state _ [] _ = _ from g]
  simp [Uninstantiate_function]

end Standards.Rfc6979
