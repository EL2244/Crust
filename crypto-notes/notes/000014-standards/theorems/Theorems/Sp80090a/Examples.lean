import Standards.Sp80090a.Lemmas

/-! Appendix B: where the examples agree with sections 9 and 10. -/
namespace Standards.Sp80090a
open Flag
variable {σ : Type}

/-! ## B.1 Hash_DRBG -/

namespace B1
variable (Get : Source 1 σ) (D : DRBG M 10 σ)

/-- The nonce is the incremented counter, which a success returns. -/
theorem Instantiate_eq (nonce s p x) :
    let r := Hash_DRBG_Instantiate_function Get D nonce s p x
    let next := bitsMod (int nonce + 1) 32
    r.1 = Instantiate_function (M := M) Get D ⟨next, by simp [Hash_DRBG]⟩ s p x (Nat.one_dvd _) ∧
      ∀ i, r.1.1 = .ok i → r.2 = next := by
  have inst (t e n x) : M.Instantiate_algorithm t e n x =
      let V := Hash_df SHA1 (e.val ++ n.val ++ x.val) 440 (fits (by
        have : len(e.val) ≤ 1000 ∧ len(n.val) ≤ 32 ∧ len(x.val) ≤ 512 := ⟨e.2.2.2, n.2.2.2, x.2.2.2⟩
        simp; omega))
      (⟨V, Hash_df SHA1 (byte 0x00 ++ V) 440 (fits (by simp)), 1⟩ : Hash_DRBG.State SHA1) := rfl
  intro r next
  erw [Sp80090a.Instantiate_eq, if_no (c := p ∧ _) (by simp [Hash_DRBG])]
  unfold r Hash_DRBG_Instantiate_function
  by_cases h1 : s > 128
  · erw [if_yes h1, if_yes h1]; simp
  by_cases h2 : len(x) > 512
  · erw [if_no h1, if_no h1, dif_yes h2, dif_yes h2]; simp
  erw [if_no h1, if_no h1, dif_no h2, dif_no h2, if_yes (show s ≤ 128 from Nat.not_lt.1 h1)]
  unfold seeded Find_state_space
  dsimp only
  rcases e : Get (if s ≤ 112 then 112 else 128) _ 1000 p D.source with ⟨_ | ⟨_, _⟩, _⟩ <;> erw [e]
  · simp
  · dsimp only
    rcases D.internal_state.findFinIdx? _ with _ | _
    · exact ⟨rfl, fun _ _ => rfl⟩
    · dsimp only
      refine ⟨?_, fun _ _ => rfl⟩
      erw [inst]

/-- The example lacks step 2 of 9.2. -/
theorem Reseed_eq (i) (p : Bool) (a) (h : ∀ j s, D.obtain i = some (j, s) → p → s.prediction_resistance_flag) :
    Hash_DRBG_Reseed_function Get D i p a = Reseed_function (M := M) Get D i p a (Nat.one_dvd _) := by
  unfold Hash_DRBG_Reseed_function Reseed_function
  split <;> rename_i e <;> simp only [e]
  rw [if_no (by simpa using h _ _ e)]
  refine dite_congr rfl (fun _ => rfl) fun _ => ?_
  split <;> rename_i e <;> erw [e] <;> rfl

theorem for_eq (V i) : Hash_DRBG_Generate_function.for V i = Hashgen.for SHA1 V i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Hash_DRBG_Generate_function.for, ih]; rfl

theorem from7_eq {i s n} {a : Input 1 0 512} (h : ¬Hash_DRBG.State.reseed_counter s.working_state > 100000) :
    ∃ x W, M.Generate_algorithm s.working_state n a = some (x, W) ∧
      Hash_DRBG_Generate_function.from7 D i s n a a.2.2.2 =
        (.ok x, D.set i (some {s with working_state := W})) :=
  ⟨_, _, if_no h .., by simp only [Hash_DRBG_Generate_function.from7, for_eq]; rfl⟩

/-- The example lacks steps 5 and 9.2 of 9.3.1. -/
theorem Generate_eq (i n t p a) (h : ∀ j s, D.obtain i = some (j, s) → s.prediction_resistance_flag = p ∨
      p = false ∧ Hash_DRBG.State.reseed_counter s.working_state ≤ 100000) :
    Hash_DRBG_Generate_function Get D i n t p a = Generate_function (M := M) Get D i n t p a (Nat.one_dvd _) := by
  refine .trans ?_ Sp80090a.Generate_eq.symm
  unfold Hash_DRBG_Generate_function Generate_function.check
  rcases e : D.obtain i with _ | ⟨j, s⟩; · rfl
  replace h := h _ _ e
  obtain rfl := (obtain_eq_some.1 e).1
  have hp : p → s.prediction_resistance_flag := by grind
  simp only [show M.max_number_of_bits_per_request = 5000 from rfl,
    if_no (show ¬(p ∧ ¬s.prediction_resistance_flag) by simpa using hp)]
  by_cases h3 : n > 5000 <;> simp only [h3, ite_true, ite_false]
  by_cases h4 : t > s.security_strength <;> simp only [h4, ite_true, ite_false]
  by_cases h5 : len(a) > 512
  · rw [dif_yes h5, dif_yes (show len(a) > M.max_additional_input_length from h5)]
  rw [dif_no h5, dif_no (show ¬len(a) > M.max_additional_input_length from h5)]
  have same := Reseed_eq Get D j p a fun _ _ e' => by cases e.symm.trans e'; exact hp
  let r := reseedThenDeliver (M := M) Get D j n p ⟨a, Nat.one_dvd _, by omega, Nat.not_lt.1 h5⟩
  have error f D' (e1 : Hash_DRBG_Reseed_function Get D j p a = (.error f, D')) : (.error f, D') = r := by
    refine .trans ?_ reseedThenDeliver_eq.symm
    erw [same.symm.trans e1]
  have ok D' (e1 : Hash_DRBG_Reseed_function Get D j p a = (.ok (), D')) :
      Hash_DRBG_Generate_function.from7 D' j (D'.internal_state[j].get (reseeded _ _ e1)) n [] = r := by
    refine .trans ?_ reseedThenDeliver_eq.symm
    erw [same.symm.trans e1]
    obtain ⟨_, _, _, _, _, e3, -, -, rfl⟩ := Reseed_ok.1 (same.symm.trans e1)
    cases e.symm.trans e3
    obtain ⟨x, W, e4, e5⟩ := from7_eq (DRBG.set _ j (some _)) (i := j) (n := n) (a := ⟨[], by simp⟩)
      (s := {s with working_state := M.Reseed_algorithm s.working_state _ _}) (show ¬1 > 100000 by decide)
    simp only [deliver, getElem_set, ite_true, Option.elim, Option.bind_eq_bind, Option.bind_some, Option.get_some]
    erw [e4]
    exact e5
  dsimp only
  by_cases hc : Hash_DRBG.State.reseed_counter s.working_state > 100000
  · have : M.Generate_algorithm s.working_state n ⟨a, Nat.one_dvd _, by omega, Nat.not_lt.1 h5⟩ = none := if_yes hc ..
    rw [if_yes (.inl hc), this, show s.prediction_resistance_flag = p by grind]
    refine .trans (b := r) ?_ (by cases p <;> rfl)
    split
    · exact error _ _ ‹_›
    · exact ok _ ‹_›
  · cases p
    · obtain ⟨x, W, e4, e5⟩ := from7_eq D (i := j) (n := n) (a := ⟨a, Nat.one_dvd _, by omega, Nat.not_lt.1 h5⟩) hc
      erw [if_no (by simpa using hc), if_no (by simp), e4]
      exact e5
    · rw [if_yes (.inr rfl)]
      split
      · exact error _ _ ‹_›
      · exact ok _ ‹_›

end B1

/-! ## B.2 HMAC_DRBG -/

namespace B2
variable (Get : Source 1 σ) (D : DRBG M 3 σ)

theorem Instantiate_algorithm_eq (e x : Bits) (h : len(e) ≤ 1000 ∧ len(x) ≤ 160) :
    HMAC_DRBG_Instantiate_algorithm e x h = Sp80090a.HMAC_DRBG_Instantiate_algorithm SHA256 e [] x
      (by have := @fits (e ++ x) (by bound); bound) := by
  have k : zeros 256 = (Vector.replicate 32 (byte 0x00)).flatten := by decide +kernel
  simp only [HMAC_DRBG_Instantiate_algorithm, Sp80090a.HMAC_DRBG_Instantiate_algorithm, List.append_nil, k]
  rfl

/-- The test in step 1 admits one request fewer than the reseed interval of 10 000. -/
theorem Generate_algorithm_eq (W n) : HMAC_DRBG_Generate_algorithm W n =
    Sp80090a.HMAC_DRBG_Generate_algorithm SHA256 9999 W n [] (fits (by decide)) := rfl

theorem Instantiate_eq (s x) : HMAC_DRBG_Instantiate_function Get D s x =
    Instantiate_function (M := M) (withNonce Get (· / 2)) D ⟨[], by simp⟩ s false x (Nat.one_dvd _) := by
  refine .trans ?_ Sp80090a.Instantiate_eq.symm
  refine ite_congr rfl (fun _ => rfl) fun h1 =>
    (dite_congr rfl (fun _ => rfl) fun _ => ?_).trans (if_no (by simp) ..).symm
  extract_lets t m
  change _ = seeded _ _ _ t _ _
  have even : m = t + ceilDiv t 2 ∧ m = t + t / 2 := by
    unfold m t
    repeat' split
    all_goals decide
  have same {a a' lo lo'} (h : a = a' ∧ lo = lo') : (Get a lo 1000 false D.source).map (·.map Subtype.val) id =
      (Get a' lo' 1000 false D.source).map (·.map Subtype.val) id := by obtain ⟨rfl, rfl⟩ := h; rfl
  have := same even
  unfold seeded withNonce Find_state_space
  rcases e : Get m m 1000 false D.source with ⟨_ | ⟨_, _⟩, _⟩ <;>
    rcases e' : Get (t + ceilDiv t 2) (t + t / 2) 1000 false D.source with ⟨_ | ⟨_, _⟩, _⟩ <;>
    rw [e, e'] at this <;> cases this <;> erw [e']
  · rfl
  · simp only [Except.map, Instantiate_algorithm_eq]
    rcases D.internal_state.findFinIdx? _ with _ | _ <;> rfl

/-- The example refuses request 10 000, and at the end of the seedlife it does not uninstantiate as step 9.1 of the
notes in 9.3.1 does. -/
theorem Generate_eq (i n t)
    (h : ∀ j s, D.obtain i = some (j, s) → HMAC_DRBG.State.reseed_counter s.working_state ≠ 10000) :
    let r := Generate_function_without_reseed (M := M) D i n t false [] (Nat.one_dvd _)
    let (result, D') := HMAC_DRBG_Generate_function D i n t
    result = r.1 ∧ (result ≠ .ok none → D' = r.2) ∧ (result = .ok none → D' = D) := by
  unfold HMAC_DRBG_Generate_function Generate_function_without_reseed Generate_function.check
  rcases e : D.obtain i with _ | ⟨j, s⟩; · simp
  replace h := h _ _ e
  simp only [show M.max_number_of_bits_per_request = 7500 from rfl, List.length_nil, Nat.not_lt_zero, dite_false,
    Bool.false_eq_true, false_and, ite_false]
  by_cases h3 : n > 7500 <;> simp only [h3, ite_true, ite_false, implies_true, and_self]
  by_cases h4 : t > s.security_strength <;> simp only [h4, ite_true, ite_false, implies_true, and_self]
  by_cases h5 : HMAC_DRBG.State.reseed_counter s.working_state ≥ 10000
  · erw [show HMAC_DRBG_Generate_algorithm s.working_state n = none from if_yes h5 ..,
      show M.Generate_algorithm s.working_state n _ = none from if_yes (Nat.lt_of_le_of_ne h5 h.symm) ..]
    exact ⟨rfl, fun h => absurd rfl h, fun _ => rfl⟩
  · erw [show HMAC_DRBG_Generate_algorithm s.working_state n = some _ from if_no h5 ..,
      show M.Generate_algorithm s.working_state n _ = some _ from if_no (fun h => h5 (Nat.le_of_lt h)) ..]
    exact ⟨rfl, fun _ => rfl, nofun⟩

end B2

/-! ## B.3 and B.4 CTR_DRBG -/

theorem B3.Update_eq : B3.CTR_DRBG_Update = Sp80090a.CTR_DRBG_Update AES_128 ⟨128, by decide⟩ := rfl

/-- The algorithms are those of 10.2.1, and the values are within Table 3. -/
theorem B3.M_eq : B3.M = CTR_DRBG_df AES_128 ⟨128, by decide⟩ B3.M.toLimits (by simp [Table3, AES_128, B3.M]) := rfl

theorem B4.M_eq : B4.M = CTR_DRBG AES_128 ⟨128, by decide⟩ B4.M.toLimits
    (by simp [Table3, AES_128, B4.M, B3.M, BlockCipher.seedlen]) := rfl

namespace B3

/-- The values that the functions of B.3 and B.4 have in their text. -/
def Fits (M : Mechanism) : Prop :=
  M.highest_supported_security_strength = 128 ∧ M.prediction_resistance_supported ∧
  M.max_number_of_bits_per_request = 4000

theorem fits : Fits B3.M ∧ Fits B4.M := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The source of B.3, which gives prediction resistance in every call. -/
def always {unit : Nat} (Get : Source unit σ) : Source unit σ := fun s lo hi _ => Get s lo hi true

variable {M : Mechanism} (F : Fits M) (Get : Source M.unit σ) (D : DRBG M 5 σ)

include F in
/-- The nonce is that of step 6, which a success returns, and the new state has the flag that the theorems below
ask for. -/
theorem Instantiate_eq (step nonce s x h) :
    let r := CTR_DRBG_Instantiate_function Get D step nonce s x h
    r.1 = Instantiate_function Get D (step nonce) s true x h ∧
      ∀ i, r.1.1 = .ok i → r.2 = step nonce ∧ ∃ t, r.1.2.obtain i = some (i, t) ∧ t.prediction_resistance_flag := by
  obtain ⟨h1, h2, -⟩ := F
  rw [Sp80090a.Instantiate_eq, h1, if_no (c := true ∧ _) (by simp [h2])]
  unfold CTR_DRBG_Instantiate_function
  split; · simp
  split; · simp
  rw [if_yes (show s ≤ 128 by omega)]
  unfold seeded Find_state_space
  dsimp only
  rcases Get _ _ _ true D.source with ⟨_ | _, _⟩
  · simp
  · dsimp only
    rcases D.internal_state.findFinIdx? _ with _ | _
    · simp
    · exact ⟨rfl, by rintro _ ⟨⟩; exact ⟨rfl, _, obtain_eq_some.2 ⟨rfl, by rw [getElem_set, if_yes rfl]⟩, rfl⟩⟩

variable {i : Nat} (flag : ∀ j s, D.obtain i = some (j, s) → s.prediction_resistance_flag)
include flag

theorem Reseed_eq (p a h) : CTR_DRBG_Reseed_function Get D i p a h = Reseed_function Get D i p a h := by
  unfold CTR_DRBG_Reseed_function Reseed_function
  split <;> rename_i e <;> simp only [e]
  rw [if_no (by simp [flag _ _ e])]

include F in
/-- The example lacks step 9.2 of 9.3.1, which makes no difference to its source. -/
theorem Generate_eq (n t p a h) :
    CTR_DRBG_Generate_function (always Get) D i n t p a h = Generate_function (always Get) D i n t p a h := by
  rw [Sp80090a.Generate_eq]
  unfold CTR_DRBG_Generate_function Generate_function.check
  rcases e : D.obtain i with _ | ⟨j, s⟩; · rfl
  have hs := flag _ _ e
  obtain rfl := (obtain_eq_some.1 e).1
  simp only [F.2.2, hs, not_true, and_false, ite_false]
  by_cases h3 : n > 4000 <;> simp only [h3, ite_true, ite_false]
  by_cases h4 : t > s.security_strength <;> simp only [h4, ite_true, ite_false]
  by_cases h5 : len(a) > M.max_additional_input_length <;> simp only [h5, dite_true, dite_false]
  have key a (f : Bool) (hf : f ∨ p) : CTR_DRBG_Generate_function.from7 (always Get) D j s n p a f =
      reseedThenDeliver (always Get) D j n true a := by
    have same : CTR_DRBG_Reseed_function (always Get) D j p a a.2.1 = Reseed_function (always Get) D j true a a.2.1 :=
      Reseed_eq _ D flag true a a.2.1
    rw [CTR_DRBG_Generate_function.from7, reseedThenDeliver_eq, ← same]
    split <;> rename_i e7 <;> simp only [CTR_DRBG_Generate_function.reseed, hf, ite_true] at e7 <;>
      split at e7 <;> rename_i e1 <;> cases e7 <;> simp only [e1]
    obtain ⟨s, _, _, _, _, e2, e3⟩ := reseeded _ _ e1
    obtain ⟨_, e4⟩ := Option.ne_none_iff_exists'.1 (e3 ▸ M.fresh _ _ _ _ n ⟨[], by simp⟩)
    split <;> simp_all [deliver]
  cases p
  · rw [CTR_DRBG_Generate_function.from7]
    split <;> rename_i e7 <;> simp [CTR_DRBG_Generate_function.reseed] at e7
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e7
    simp only [Bool.false_eq_true, ite_false]
    split <;> rename_i e8 <;> simp only [e8]
    rw [hs]; exact key _ _ (.inl rfl)
  · exact key _ _ (.inr rfl)

end B3

end Standards.Sp80090a
