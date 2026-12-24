import OneWayActions.Models.MachineProtocols

/-!
# Where every list of gates is broken, there is neither key agreement nor public-key encryption

This holds for any oracle. It is what makes Theorem 1.1 a barrier to relativizing proofs.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography

variable {O : Oracle}

/-- A guess at Bob's key is a guess at Alice's, unless the two differ. -/
theorem pr_eq_le_pr_eq_add (guess : Law F2) (keyA keyB : F2) :
    guess.pr (· = keyB) ≤ guess.pr (· = keyA) + if keyA ≠ keyB then 1 else 0 := by
  split_ifs with differ
  · linarith [guess.pr_le_one (· = keyB), guess.pr_nonneg (· = keyA)]
  · rw [not_not.1 differ, add_zero]

/-- **No key agreement.** Eve guesses Bob's key with probability above 0.6, and hence Alice's with probability above 0.58. -/
theorem Oracle.BreaksEveryProtocol.not_hasKeyAgreement (breaks : O.BreaksEveryProtocol) : ¬O.HasKeyAgreement := by
  rintro ⟨a, b, m, P, runs, secure⟩
  obtain ⟨eve, draws, wins⟩ := breaks.exists_eavesdropper runs
  have input : PTime (ext enc fun n => Fin (P n).messages → Str (m n)) fun x =>
      (⟨x.1, List.ofFn x.2⟩ : Σ n, List (Str (m n))) := by
    have count := runs.messages.ptime
    ptime
  obtain ⟨n, correct, hidden⟩ := (secure (fun x => eve ⟨x.1, List.ofFn x.2⟩) (draws_iff.2 (draws.call input))).exists
  have guesses := (wins n correct).trans_le ((P n).outcome.ex_mono fun o => pr_eq_le_pr_eq_add _ o.2.1 o.2.2)
  rw [Law.ex_add, ← Law.pr_eq, ← Protocol.error_eq_outcome] at guesses
  rw [Protocol.session_eq_outcome, Law.ex_map] at hidden
  linarith

/-! ## Encryption is key agreement in two messages -/

section
variable {p s c r : ℕ} (E : Encryption (Str p) (Str s) F2 (Str c)) (encrypt : (Str p × F2) × Str r → Str c)

/-- The first `k` bits of message number `i`. -/
def received {m : ℕ} (k i : ℕ) (t : List (Str m)) : Str k := strOfList k ((t.map fun x => listOfStr x).getD i [])

/-- Alice sends a public key, and Bob answers with the encryption of a random bit. Both messages are padded to one length. -/
def twoMessages : Protocol (Str p × Str s) (F2 × Str r) (Str (p + c)) F2 where
  secretA := E.gen
  secretB := unif _
  messages := 2
  sayA keys _ := resize _ _ keys.1
  sayB secret t := resize _ _ (encrypt ((received p 0 t, secret.1), secret.2))
  keyA keys t := (E.dec keys.2 (received c 1 t)).getD 0
  keyB secret _ := secret.1

variable {E encrypt}

/-- The transcript is a public key and a ciphertext, and the keys are the decrypted bit and the true one. -/
theorem ex_outcome_twoMessages (enc : ∀ x, E.enc x.1 x.2 = law fun ρ => encrypt (x, ρ))
    (φ : List (Str (p + c)) → F2 × F2 → ℝ) :
    ((twoMessages E encrypt).outcome.ex fun o => φ (List.ofFn o.1) o.2) = (unif F2).ex fun bit => E.gen.ex fun keys =>
      (E.enc keys.1 bit).ex fun y => φ [resize _ _ keys.1, resize _ _ y] ((E.dec keys.2 y).getD 0, bit) := by
  simp only [Protocol.outcome, Law.ex_bind, Law.ex_map, Protocol.ofFn_view]
  rw [Law.ex_comm (unif F2)]
  simp [twoMessages, Protocol.transcript, Protocol.history, Protocol.next, received, strOfList_resize, ex_unif_pair,
    fun key bit => enc (key, bit)]

/-- The parties disagree only if decryption fails. -/
theorem error_twoMessages_le (enc : ∀ x, E.enc x.1 x.2 = law fun ρ => encrypt (x, ρ)) {δ : ℝ} (correct : E.Correct δ) :
    (twoMessages E encrypt).error ≤ δ := by
  rw [Protocol.error_eq_outcome, Law.pr_eq, ex_outcome_twoMessages enc fun _ keys => if keys.1 ≠ keys.2 then 1 else 0]
  refine Law.ex_le_const _ fun bit => le_trans (Law.ex_mono _ fun keys => ?_) (correct bit)
  rw [← Law.pr_eq]
  exact Law.pr_mono _ fun y wrong right => wrong (by simp [right])

end

/-- Machines run that protocol if they run the scheme. -/
theorem runs_twoMessages {p s c r : ℕ → ℕ} {E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))}
    {encrypt : ∀ n, (Str (p n) × F2) × Str (r n) → Str (c n)} (hr : PTime enc r) (gen : O.Draws fun n => (E n).gen)
    (hencrypt : O.Efficient encrypt) (dec : O.Efficient fun n => (E n).dec.uncurry) :
    O.Runs fun n => twoMessages (E n) (encrypt n) := by
  -- The parties find the lengths of keys and ciphertexts by making one of each.
  obtain ⟨keys, hkeys⟩ := (Oracle.draws_iff.1 gen).exists_oTime
  have keyLength : OTime enc p fun _ => O := oTime_length (hkeys.apply fun _ keys => keys.1)
  have cipherLength : OTime enc c fun _ => O := oTime_length <| hencrypt.call .self <|
    hkeys.apply fun n keys => ((keys.1, (0 : F2)), fun _ : Fin (r n) => (0 : F2))
  have length : OTime enc (fun n => p n + c n) fun _ => O :=
    (keyLength.pair cipherLength).apply (γ := fun _ => ℕ) fun _ lengths => lengths.1 + lengths.2
  refine ⟨(PTime.const 2).polyTime, gen, Oracle.draws_iff.2 (.of_pSample (.unif (by ptime))), ?sayA, ?sayB, ?keyA, ?keyB⟩
  all_goals rw [Oracle.efficient_iff]
  case sayA => exact oTime_resize (length.pull _ ptree_ext) PTime.var.fst.fst.oTime
  case sayB =>
    have publicKey : OTime (ext enc fun n => (F2 × Str (r n)) × List (Str (p n + c n)))
        (fun x => received (p x.1) 0 x.2.2) fun _ => O :=
      oTime_strOfList (keyLength.pull _ ptree_ext) (PTime.oTime (by ptime))
    exact oTime_resize (length.pull _ ptree_ext) <|
      hencrypt.call PTime.self.weaken ((publicKey.pair PTime.var.fst.fst.oTime).pair PTime.var.fst.snd.oTime)
  case keyA =>
    have ciphertext : OTime (ext enc fun n => (Str (p n) × Str (s n)) × List (Str (p n + c n)))
        (fun x => received (c x.1) 1 x.2.2) fun _ => O :=
      oTime_strOfList (cipherLength.pull _ ptree_ext) (PTime.oTime (by ptime))
    exact (dec.call PTime.self.weaken (PTime.var.fst.snd.oTime.pair ciphertext)).apply (γ := fun _ => F2)
      fun _ bit => bit.getD 0
  case keyB => exact PTime.var.fst.fst.oTime

/-- **No public-key encryption.** -/
theorem Oracle.BreaksEveryProtocol.not_hasEncryption (breaks : O.BreaksEveryProtocol) : ¬O.HasEncryption := by
  rintro ⟨p, s, c, E, gen, enc', dec, secure⟩
  obtain ⟨keys, hkeys⟩ := (draws_iff.1 gen).exists_oTime
  have short := bounded_str_of_pbound (pbound_of_oTime (oTime_length (hkeys.apply fun _ keys => keys.1)))
  obtain ⟨r, encrypt, hr, hencrypt, same⟩ := OSample.exists_common_coins (e := enc)
    (f := fun n (x : Str (p n) × F2) => (E n).enc x.1 x.2) (draws_iff.1 enc') (short.prod (.const F2))
  obtain ⟨eve, draws, wins⟩ := breaks.exists_eavesdropper (runs_twoMessages hr gen (efficient_iff.2 hencrypt) dec)
  have input : PTime (ext enc fun n => Str (p n) × Str (c n)) fun x =>
      (⟨x.1, [resize _ _ x.2.1, resize _ _ x.2.2]⟩ : Σ n, List (Str (p n + c n))) := by
    have length : PTime (ext enc fun n => Str (p n) × Str (c n)) fun x => p x.1 + c x.1 :=
      .addNat (.of_listed_fin PTime.var.fst.listed) (.of_listed_fin PTime.var.snd.listed)
    simp only [resize_eq_strOfList]
    ptime
  obtain ⟨n, correct, hidden⟩ := (secure _ (draws_iff.2 (draws.call input))).exists
  have guesses := wins n (error_twoMessages_le (same n) correct)
  rw [ex_outcome_twoMessages (same n) fun t keys => (eve ⟨n, t⟩).pr (· = keys.2)] at guesses
  exact absurd (guesses.trans_le hidden) (by norm_num)

end OneWayActions
