import Standards.Rfc9001Second
import Theorems.Rfc9846Second

/-! # RFC 9001, second text: the definitions in the words of the text, and what it asserts -/
namespace Standards.Rfc9001Second
open Rfc9846Second
open Rfc5116 (AEAD_AES_128_GCM)
variable {X : Bytes} {offset : ℕ}

/-! ## 5.4 Header protection -/

theorem offset_long (first version d s token length number payload) :
    Packet.offset ⟨first, longMiddle version d s token length, number, payload⟩ =
      7 + d.val.length + s.val.length + length.length + token.elim 0 fun t => t.1.length + t.2.length := by
  cases token <;> simp [Packet.offset, longMiddle] <;> omega

theorem length_header (p : Packet) : p.header.length = p.offset + numberLength p.first := by
  simp [Packet.header, Packet.offset]; omega

theorem sample_eq (X offset) :
    sample X offset = if h : offset + 4 + 16 ≤ X.length then some (first 16 (X.drop (offset + 4))) else none := by
  simp only [sample, cut]
  split_ifs <;> simp <;> first | omega | skip
  rw [dif_yes (by omega)]; rfl

/-- With 16 bytes of expansion, the packet number and the frames take at least 4 bytes. -/
theorem sample_isSome (p : Packet) (C : Vector Byte (p.payload.length + 16)) :
    (sample (p.header ++ C) p.offset).isSome ↔ 4 ≤ numberLength p.first + p.payload.length := by
  simp [sample_eq, length_header]; omega

/-- The four or five least significant bits of the mask. -/
theorem firstMask_eq (mask form) : firstMask mask form = mask[0] &&& if isLong form then 0x0f else 0x1f := by
  have : ∀ m : Byte, BitVec.ofNat 8 (m.toNat % 16) = m &&& 0x0f ∧ BitVec.ofNat 8 (m.toNat % 32) = m &&& 0x1f := by
    decide +kernel
  unfold firstMask; split <;> simp [this]

theorem isLong_xor (mask form) : isLong (form ^^^ firstMask mask form) = isLong form := by
  have : ∀ b : Byte, isLong b = b.getLsbD 7 := by decide +kernel
  rw [firstMask_eq, this, this (b := form)]
  split <;> simp

@[simp] theorem length_masked (mask first offset X) : (masked mask first offset X).length = X.length := by simp [masked]

theorem masked_masked (mask first offset X) : masked mask first offset (masked mask first offset X) = X :=
  List.ext_getElem (by simp) fun i _ _ => by simp [masked, BitVec.xor_assoc]

theorem sample_masked (mask first X) :
    sample (masked mask first offset X) offset = sample X offset := by
  simp only [sample_eq, length_masked]
  split <;> [congr 1; rfl]
  ext1 i hi
  have : ¬offset + 4 + i < offset + numberLength first := by unfold numberLength; omega
  simp [masked, spread, this]

theorem unprotect_protect {Q : Protection} {hp k p} [Q.AEAD.Correct] (h : protect Q hp k p = some X) {recover keys}
    (recovered : recover (digits (numberLength p.first) p.number) = some p.number) (chosen : keys p.first p.number = some k) :
    unprotect Q hp recover keys p.offset X = some p := by
  simp only [protect, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨C, e, s, hs, rfl⟩ := h
  have form : p.first ^^^ firstMask (Q.masking.mask hp s) p.first ^^^
      firstMask (Q.masking.mask hp s) (p.first ^^^ firstMask (Q.masking.mask hp s) p.first) = p.first := by
    conv => lhs; rhs; rw [firstMask, isLong_xor, ← firstMask]
    simp [BitVec.xor_assoc]
  have head : (masked (Q.masking.mask hp s) p.first p.offset (p.header ++ C)).head? =
      some (p.first ^^^ firstMask (Q.masking.mask hp s) p.first) := by simp [masked, Packet.header, spread]
  have whole : (p.first :: p.middle).take p.offset = p.first :: p.middle :=
    List.take_of_length_le (by simp [Packet.offset])
  have start : cut p.offset (p.header ++ C) = some (first p.offset (p.first :: p.middle) (by simp [Packet.offset]; omega),
      (digits (numberLength p.first) p.number).toList ++ C.toList) :=
    cut_eq_some.2 (by rw [toList_first, whole]; simp [Packet.header])
  have : unmask Q hp p.offset (masked (Q.masking.mask hp s) p.first p.offset (p.header ++ C)) =
      some ⟨p.first, p.middle, digits _ p.number, C⟩ := by
    simp only [unmask, sample_masked, hs, head, Option.bind_eq_bind,
      Option.bind_some]
    generalize p.first ^^^ _ ^^^ _ = b at form ⊢
    subst form
    simp only [masked_masked, start, cut_eq_some.2 rfl, Option.bind_some, toList_first, whole]
    simp [guard, Packet.offset]
  simp only [unprotect, this, recovered, chosen, Option.bind_eq_bind, Option.bind_some,
    show Q.AEAD.tryDecrypt _ _ (p.first :: p.middle ++ _) _ = _ from Q.AEAD.tryDecrypt_tryEncrypt _ _ _ _ e]
  rfl

/-! ## 5.8 Retry packet integrity -/

theorem retryKeys_eq : (packetKeys initialProtection.toSuite retrySecret).map (fun k => (k.key, k.iv)) =
    some (retryKeys.key, retryKeys.iv) := by decide +kernel

theorem retryValid_iff (original) :
    retryValid original X ↔ ∃ retry tag, retryTag original retry = some tag ∧ X = retry ++ tag.toList := by
  simp only [retryValid, Option.any_eq_true, Prod.exists, cut_eq_some, decide_eq_true_eq, retryTag]
  constructor
  · rintro ⟨retry, tag, e, h⟩
    obtain ⟨_, h⟩ := Option.dite_none_right_eq_some.1 h
    obtain ⟨lengths, rfl⟩ := (Rfc5116.registry_correct (id := 1) rfl).2 _ _ _ _ _ _ h
    exact ⟨_, _, dif_yes lengths .., e⟩
  · rintro ⟨retry, tag, h, rfl⟩
    exact ⟨first _ retry (by simp), tag, by simp, by simpa using AEAD_AES_128_GCM.tryDecrypt_tryEncrypt _ _ _ _ h⟩

/-! ## 6 Key update -/

theorem phase_succ (n : ℕ) : phase 0 = false ∧ phase (n + 1) = !phase n := by simp [phase]; grind

theorem generation_eq (H secret₀ n) :
    generation H secret₀ n = (·.bind fun s => KDF H s "quic ku" H.L)^[n] (some secret₀) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem monotone_iff (packets : List (ℕ × ℕ)) (h : packets.Pairwise (·.1 < ·.1)) :
    Monotone packets ↔ packets.Pairwise (·.2 ≤ ·.2) := by
  refine ⟨fun m => h.imp_of_mem fun a b => m _ a _ b, fun s a ha b hb l => ?_⟩
  exact List.Pairwise.forall_of_forall_of_flip (R := fun a b : ℕ × ℕ => a.1 < b.1 → a.2 ≤ b.2) (by simp)
    (s.imp (by tauto)) (h.imp (by simp only [flip]; omega)) ha hb l

/-- The two readings agree outside the range of the numbers of the current phase. -/
theorem choices_readings {current : List ℕ} {pn} (h : current ≠ []) (outside : (∀ q ∈ current, pn < q) ∨ ∀ q ∈ current, q < pn)
    (n bit) : choices .every n current bit pn = choices .some n current bit pn := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h
  have : (current.all (pn < ·) = current.any (pn < ·)) ∧ current.all (pn > ·) = current.any (pn > ·) := by
    rw [Bool.eq_iff_iff, Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    grind
  simp only [choices, this]

theorem choices_differ : choices .every 0 [1, 3] true 2 = [] ∧ choices .some 0 [1, 3] true 2 = [.previous, .next] := by
  decide

private theorem sq_le_iff (n e : ℕ) : n ^ 2 ≤ 2 ^ e ↔ (n : ℝ) ≤ 2 ^ (e / 2 : ℝ) := by
  rw [← pow_le_pow_iff_left₀ (a := (n : ℝ)) (by positivity) (by positivity) two_ne_zero,
    ← Real.rpow_mul_natCast zero_le_two]
  norm_num
  norm_cast

theorem limits_iff (Q : Protection) (n : ℕ) :
    (Q.mayEncrypt n ↔ ∀ e ∈ Q.confidentiality, (n : ℝ) ≤ 2 ^ (e / 2 : ℝ)) ∧
    (Q.mayFail n ↔ (n : ℝ) ≤ 2 ^ (Q.integrity / 2 : ℝ)) := by
  simp [Protection.mayEncrypt, Protection.mayFail, Option.all_eq_true, sq_le_iff]

end Standards.Rfc9001Second
