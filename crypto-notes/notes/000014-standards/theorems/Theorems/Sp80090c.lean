import Standards.Sp80090c.Lemmas
import Theorems.Sp80090c.Entropy

/-! Table 4 and the examples of Appendix B. -/
namespace Standards.Sp80090c
open Sp80090a Sp80090b Flag Method
variable {σ : Type} {k : ℕ}

/-- Each row is `s`, `r` and `s + 64`. -/
theorem table4 (H : ApprovedHash) (hH : H.outlen ∈ [256, 384, 512]) (Q g) :
    let row (M : Design) (s : Option ℕ) := s.map fun s => (s, M.reseed_bits s, s + 64)
    (∀ E aes c P h P' h', (row (.CTR_DRBG E c P h) (Table3.cipher E aes),
      row (.CTR_DRBG_df E c P' h') (Table3.cipher E aes)) ∈ [(some (128, 256, 192), some (128, 128, 192)),
        (some (192, 320, 256), some (192, 192, 256)), (some (256, 384, 320), some (256, 256, 320))]) ∧
    row (.Hash_DRBG H Q g) (Table3.hash H) = some (256, 256, 320) ∧
    row (.HMAC_DRBG H Q g) (Table3.hash H) = some (256, 256, 320) := by
  simp only [Table3.hash, hH]
  simp [IsAES, Table3.cipher, Design.reseed_bits, Design.CTR_DRBG, Design.CTR_DRBG_df, Design.Hash_DRBG, Design.HMAC_DRBG,
    AES_128, AES_192, AES_256]

/-- The amounts of seed material in B.2 to B.7. -/
theorem amounts (P h c P' h' c' P'' h'') (request : Request σ) :
    let HMAC := Design.HMAC_DRBG SHA256 P h
    let CTR := Design.CTR_DRBG AES_192 c P' h'
    let CTR_df := Design.CTR_DRBG_df AES_256 c' P'' h''
    [HMAC.seed_bits 256, HMAC.seed_bits 128, HMAC.reseed_bits 256, HMAC.reseed_bits 128] = [384, 192, 256, 128] ∧
    [CTR.seed_bits 192, CTR.reseed_bits 192] = [320, 320] ∧
    [CTR_df.seed_bits 256, Reseeding.bits ⟨request, none⟩ CTR_df 256] = [384, 320] := ⟨rfl, rfl, rfl⟩

/-- Each of the three designs has limits under which it takes these amounts at its highest strength. -/
theorem amounts_taken (request : Request σ) : ∃ P h c P' h' c' P'' h'', ∀ M s, (M, s) ∈ [(Design.HMAC_DRBG SHA256 P h, 256),
      (Design.CTR_DRBG AES_192 c P' h', 192), (Design.CTR_DRBG_df AES_256 c' P'' h'', 256)] →
    M.highest_supported_security_strength = s ∧ ∀ n ∈ [M.seed_bits s, M.reseed_bits s, Reseeding.bits ⟨request, none⟩ M s],
      M.unit ∣ n ∧ M.min_length s ≤ n ∧ n ≤ M.max_length := by
  refine ⟨⟨256, true, 384, 0, 256, 256, 2 ^ 19, 2 ^ 48, by decide, by decide⟩, by unfold Table2; decide, ⟨128, by decide⟩,
    ⟨192, true, 320, 0, 320, 320, 2 ^ 19, 2 ^ 48, by decide, by decide⟩, by unfold Sp80090a.Table3; decide, ⟨128, by decide⟩,
    ⟨256, true, 384, 0, 256, 256, 2 ^ 19, 2 ^ 48, by decide, by decide⟩, by unfold Sp80090a.Table3; decide, fun M s e => ?_⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at e
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨rfl, show ∀ n ∈ [384, 256, 320], 1 ∣ n ∧ 256 ≤ n ∧ n ≤ 384 by decide⟩,
    ⟨rfl, show ∀ n ∈ [320, 320, 320], 1 ∣ n ∧ 320 ≤ n ∧ n ≤ 320 by decide⟩,
    ⟨rfl, show ∀ n ∈ [384, 256, 320], 8 ∣ n ∧ 256 ≤ n ∧ n ≤ 384 by decide⟩]

/-! ## B.5.2, with the checks of the status written out -/

instance : NeZero (Vetted.Hash SHA256).n_out := ⟨by decide⟩

section
variable (Get : EntropySources (Vetted.Hash SHA256).takes σ)

/-- B.5.2.2, entered at step 3. -/
def B5.input (n : ℕ) (temp : Bits) (ctr : ℕ) (source : σ) : Except Flag Bits × σ :=
  if ctr < n then
    match Get 320 Method_1 none source with
    | (.error status, source) => (.error status, source)
    | (.ok ⟨X, h⟩, source) => input n (temp ++ (Fips180.SHA256 X h.2).toList) (ctr + 256) source
  else (.ok (temp.take n), source)
termination_by n - ctr
decreasing_by omega

theorem B5.input_eq (n source) : B5.input Get n [] 0 source =
    ((·.toList) <$> Get_conditioned_full_entropy_input _ Get n Method_1) source := by
  have loop temp ctr h source : B5.input Get n temp ctr source =
      ((·.val.take n) <$> Get_conditioned_full_entropy_input.while _ Get n Method_1 none temp ctr h) source := by
    fun_induction Get_conditioned_full_entropy_input.while _ Get n Method_1 none temp ctr h generalizing source with
    | case1 temp _ h3 ih =>
      rw [B5.input, if_yes h3, map_bind, bind_apply]
      split <;> rename_i e <;> erw [e]
      exact ih ⟨_, ‹_›⟩ _
    | case2 temp _ h3 => rw [B5.input, if_no h3]; rfl
  rw [loop [] 0 rfl]
  simp [Get_conditioned_full_entropy_input, leftmost, MSB, first]

/-- B.5.2.1. -/
theorem B5.Generate_eq {M : Mechanism} (top : M.highest_supported_security_strength = 256) (G : Source M.unit σ)
    (D : DRBG M 1 σ) (n : ℕ) :
    RBG3_XOR_Generate G (Request_entropy _ Get false Method_1) 0 n [] (Nat.dvd_zero _) D =
    match Get_conditioned_full_entropy_input _ Get n Method_1 none D.source with
    | (.error status, source) => (.error status, {D with source})
    | (.ok ES_bits, source) =>
      match DRBG_Generate G 0 n 256 [] (Nat.dvd_zero _) {D with source} with
      | (.error status, D) => (.error status, D)
      | (.ok DRBG_bits, D) => (.ok (ES_bits ^^^ DRBG_bits), D) := by
  simp only [RBG3_XOR_Generate, bind_apply, top, atSource, Request_entropy, Bool.false_eq_true, ite_false]
  rcases Get_conditioned_full_entropy_input _ Get n Method_1 none D.source with ⟨_ | _, _⟩; · rfl
  dsimp only
  split <;> rename_i e <;> simp only [e]; rfl

end

/-! ## B.6.2 and B.6.3, with `last_call` beside the DRBG -/

section
variable {M : Mechanism} (Get : Source M.unit σ) (i n : ℕ)

/-- B.6.2, step 2.3. -/
def B6.while (temp : Bits) (sum : ℕ) : Call (DRBG M k σ) Bits :=
  if sum < n then do
    -- 2.3.1., 2.3.2.
    DRBG_Reseed Get i [] (Nat.dvd_zero _)
    -- 2.3.3., 2.3.4.
    let full_entropy_bits ← DRBG_Generate Get i 256 256 [] (Nat.dvd_zero _)
    -- 2.3.5., 2.3.6.
    «while» (temp ++ full_entropy_bits) (sum + 256)
  else pure temp
termination_by n - sum
decreasing_by omega

/-- B.6.2. -/
def B6.RBG3_RS_Generate : Call (DRBG M k σ × Bool) Bits := fun (D, last_call) =>
  -- 2.1., 2.2.
  match B6.while Get i n [] 0 D with
  | (.error status, D) => (.error status, D, last_call)
  -- 2.4., 2.5.
  | (.ok temp, D) => (.ok (temp.take n), D, true)

/-- B.6.3, where `last_call` sets the flag of step 7 in SP 800-90A, 9.3.1. -/
def B6.DRBG_Generate : Call (DRBG M k σ × Bool) (Vector Bool n) := fun (D, last_call) =>
  match Generate_function.check D i n 256 false [] (Nat.dvd_zero _) with
  | none => (.error ERROR_FLAG, D, last_call)
  | some (j, state, Null) =>
    match Generate_function.from7 Get D j state n false Null last_call with
    | (.error status, D) => (.error status, D, last_call)
    | (.ok returned_bits, D) => (.ok returned_bits, D, false)

end

section
variable {M : Design} (request : Request σ) (i n : ℕ) (G : RS M k σ)

/-- The example gives the result of 6.5.1.2 with Method A, and records it on SUCCESS only. -/
theorem B6.Generate_eq (top : M.highest_supported_security_strength = 256) (last_call) :
    B6.RBG3_RS_Generate (Reseeding.Get ⟨request, none⟩ M) i n (G.toDRBG, last_call) =
      let (result, G) := RS.RBG3_Generate_request ⟨request, none⟩ i n [] (Nat.dvd_zero _) G
      (result.map (·.toList), G.toDRBG, result.isOk || last_call) := by
  have loop temp sum h : B6.while (k := k) (Reseeding.Get ⟨request, none⟩ M) i n temp sum =
      (·.val) <$> RBG3_RS_Generate.while (M := M) ⟨request, none⟩ i n [] temp sum h := by
    fun_induction B6.while (k := k) (Reseeding.Get ⟨request, none⟩ M) i n temp sum with
    | case1 temp sum h3 ih =>
      rw [RBG3_RS_Generate.while, dif_yes h3]
      simp only [map_bind, Method_A_eq]
      generalize_proofs at *
      revert ih; generalize hs : M.highest_supported_security_strength = s at *
      subst top; intro ih
      exact bind_congr fun _ => bind_congr fun bits => ih bits _
    | case2 temp sum h3 => rw [RBG3_RS_Generate.while, dif_no h3]; rfl
  rw [B6.RBG3_RS_Generate, loop [] 0 ⟨Nat.dvd_zero _, rfl⟩]
  change _ = (fun r : Except Flag (Vector Bool n) × _ => (r.1.map (·.toList), r.2, r.1.isOk || last_call))
    (Sp80090c.RBG3_RS_Generate (M := M) ⟨request, none⟩ i n [] (Nat.dvd_zero _) G.toDRBG)
  simp only [Sp80090c.RBG3_RS_Generate, map_eq_pure_bind, bind_apply]
  rcases RBG3_RS_Generate.while (M := M) ⟨request, none⟩ i n [] [] 0 _ G.toDRBG with ⟨_ | _, _⟩ <;> rfl

/-- The example agrees with 6.5.1.3 on requests that pass the checks. -/
theorem B6.direct_eq (ok : (Generate_function.check G.toDRBG i n 256 false [] (Nat.dvd_zero _)).isSome) :
    B6.DRBG_Generate (Reseeding.Get ⟨request, none⟩ M) i n (G.toDRBG, i ∈ G.last_call) =
      (RS.DRBG_Generate_request ⟨request, none⟩ i n 256 [] (Nat.dvd_zero _) G).map id
        fun G => (G.toDRBG, decide (i ∈ G.last_call)) := by
  obtain ⟨⟨j, state, Null, _⟩, ok⟩ := Option.isSome_iff_exists.1 ok
  obtain ⟨e, hn, hs, -, rfl : Null = []⟩ := check_eq_some.1 ok
  obtain ⟨rfl, -⟩ := obtain_eq_some.1 e
  simp only [B6.DRBG_Generate, ok, RS.DRBG_Generate_request, bind_apply, show (get : Call _ _) G = (.ok G, G) from rfl]
  by_cases last : j.val ∈ G.last_call <;>
    simp only [last, decide_true, decide_false, ite_true, ite_false, bind_apply, RS.atDRBG, Method_A_eq, DRBG_Reseed,
      Sp80090c.DRBG_Generate]
  · rw [from7_reseed (.inl rfl), reseedThenDeliver_eq]
    generalize hr : Reseed_function _ G.toDRBG j false [] _ = r
    rcases r with ⟨_ | _, D⟩; · simp [last]
    obtain ⟨j', s', _, x, _, e', -, -, rfl⟩ := Reseed_ok.1 hr
    obtain ⟨rfl, rfl⟩ : j = j' ∧ state = s' := by simpa [e] using e'
    obtain ⟨_, fresh⟩ := Option.ne_none_iff_exists'.1 (M.fresh _ state.working_state x ⟨[], by simp⟩ n ⟨[], by simp⟩)
    simp [Sp80090a.Generate_eq, Generate_function.check, obtain_val, DRBG.set, deliver, Nat.not_lt.2 hn, Nat.not_lt.2 hs, fresh]
    exact Prod.ext rfl (Prod.ext rfl (by change false = decide (_ ∈ List.filter _ _); simp))
  · simp only [Generate_function, ok]
    rcases Generate_function.from7 _ G.toDRBG j state n false _ false with ⟨_ | _, D⟩ <;> simp [last]
    exact Prod.ext rfl (Prod.ext rfl (by change false = decide (_ ∈ List.filter _ _); simp))

end

/-- 6.4: whatever the DRBG gives, the exclusive or permutes the strings from the entropy sources. -/
theorem xor_bijective {n : ℕ} (DRBG_bits : Vector Bool n) : Function.Bijective (· ^^^ DRBG_bits) :=
  Function.Involutive.bijective fun X => by
    ext i; change (Vector.zipWith _ (Vector.zipWith _ _ _) _)[i] = _; simp

/-- Figure 30, with RBGC₁ to RBGC₄: the sources that may reseed RBGC₃. -/
theorem figure30 : [[], [0], [0, 0], [1]].map (fun r => mayReseed (some r) [0, 0]) = [true, true, false, true] := by decide

/-- Figure 45, with DRBG₁, DRBG₂ and DRBG₄ to DRBG₈: the sources that may reseed DRBG₆. -/
theorem figure45 : [[], [0], [1], [2], [0, 2], [0, 0, 2], [1, 0, 2]].map (fun r => mayReseed (some r) [0, 2]) =
    [true, true, true, true, false, false, false] := by decide

end Standards.Sp80090c
