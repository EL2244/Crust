import Shared.Cryptography.PublicKey.Guessing
import Shared.Cryptography.PublicKey.Transcripts
import Shared.Cryptography.Strings

/-! # Encryption, key encapsulation and key agreement in two messages are equivalent -/

noncomputable section
namespace Cryptography
open Complexity

section
variable {PK SK M C K A B : Type} {S : ℕ} {ε δ : ℝ}

/-! ## From encryption to encapsulation -/

/-- Encrypt a uniform key. -/
def Encryption.toKEM [Finite M] [Nonempty M] (E : Encryption PK SK M C) : KEM PK SK C M where
  gen := E.gen
  encaps pk := (unif M).bind fun m => (E.enc pk m).map fun c => (c, m)
  decaps := E.dec

theorem Encryption.Correct.toKEM [Finite M] [Nonempty M] {E : Encryption PK SK M C} (h : E.Correct δ) :
    E.toKEM.error ≤ δ :=
  (Law.ex_comm E.gen (unif M) E.error).trans_le (Law.ex_le_const _ h)

theorem Encryption.Hides.toKEM [Finite M] [Nonempty M] [Bits PK] [Bits C] [Bits M] {E : Encryption PK SK M C}
    (h : E.Hides S ε) : E.toKEM.CPA S ε := by
  have session : E.toKEM.session = (unif M).bind fun m => (E.view fun _ => m).map (·, m) :=
    E.gen.bind_comm (unif M) fun k m => (E.enc k.1 m).map fun c => ((k.1, c), m)
  have ideal (μ : Law (PK × C)) : μ.prod (unif M) = (unif M).bind fun m => μ.map (·, m) :=
    μ.bind_comm (unif M) fun v m => .pure (v, m)
  have average (m : M) : (E.view fun _ => m) ≈[S, ε] (unif M).bind fun m' => E.view fun _ => m' := by
    simpa only [Law.bind_const] using Indist.bind (unif M) (h m)
  rw [KEM.CPA, PseudorandomGiven, ideal, session]
  exact .bind _ fun m => (average m).map_proj (f := (·, m)) (by fun_prop)

/-! ## From encapsulation to encryption -/

/-- Use the session key as a one-time pad. -/
def KEM.toEncryption [AddCommGroup K] (E : KEM PK SK C K) : Encryption PK SK K (C × K) where
  gen := E.gen
  enc pk m := (E.encaps pk).map fun p => (p.1, p.2 + m)
  dec sk c := (E.decaps sk c.1).map fun k => c.2 - k

theorem KEM.correct_toEncryption [AddCommGroup K] (E : KEM PK SK C K) : E.toEncryption.Correct E.error := fun m =>
  E.gen.ex_mono fun k => (E.encaps k.1).pr_mono fun p wrong right => wrong (by simp [KEM.toEncryption, right])

theorem KEM.CPA.toEncryption [AddCommGroup K] [Finite K] [Bits K] [LinearBits K] [Bits PK] [Bits C] {E : KEM PK SK C K}
    (h : E.CPA S ε) : E.toEncryption.Hides S (ε + ε) := fun m m' =>
  ((PseudorandomGiven.one_time_pad h m).trans (PseudorandomGiven.one_time_pad h m').symm).map_proj
    (f := fun p => (p.1.1, p.1.2, p.2)) (by fun_prop)

/-! ## From encapsulation to key agreement -/

/-- Alice sends a public key, and Bob a ciphertext. He computes it by `g` from the key and his `coins`. -/
def KEM.toProtocol [Zero PK] [Zero C] [Zero K] (E : KEM PK SK C K) (coins : Law B) (g : PK → B → C × K) :
    Protocol (PK × SK) B (PK × C) K where
  secretA := E.gen
  secretB := coins
  messages := 2
  sayA a _ := (a.1, 0)
  sayB b t := (0, (g (t.getD 0 0).1 b).1)
  keyA a t := (E.decaps a.2 (t.getD 1 0).2).getD 0
  keyB b t := (g (t.getD 0 0).1 b).2

theorem KEM.error_toProtocol [Zero PK] [Zero C] [Zero K] (E : KEM PK SK C K) {coins : Law B} {g : PK → B → C × K}
    (eq : ∀ pk, E.encaps pk = coins.map (g pk)) : (E.toProtocol coins g).error ≤ E.error :=
  E.gen.ex_mono fun k => by
    rw [eq]
    exact coins.pr_mono fun b wrong right => wrong (congrArg (Option.getD · 0) right)

theorem KEM.CPA.toProtocol [Zero PK] [Zero C] [Zero K] [Finite K] [Bits K] [Bits PK] [Bits C] {E : KEM PK SK C K}
    (h : E.CPA S ε) {coins : Law B} {g : PK → B → C × K} (eq : ∀ pk, E.encaps pk = coins.map (g pk)) :
    (E.toProtocol coins g).Secure S (E.error + ε) := by
  let layout (v : PK × C) (i : Fin 2) : PK × C := if i = 0 then (v.1, 0) else (0, v.2)
  have view (a b) : (E.toProtocol coins g).view a b = layout (a.1, (g a.1 b).1) :=
    funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  simp only [KEM.CPA, KEM.session, eq] at h
  simp only [Protocol.Secure, Protocol.session, view]
  exact PseudorandomGiven.of_agree (ρ := E.gen.prod coins) (V := fun ω => (ω.1.1, (g ω.1.1 ω.2).1))
    (k := fun ω => (g ω.1.1 ω.2).2) (k' := fun ω => (E.decaps ω.1.2 (g ω.1.1 ω.2).1).getD 0) (f := layout) h
    (.pi fun _ => .ite _ (by fun_prop) (by fun_prop)) (E.error_toProtocol eq)

/-! ## From key agreement to encapsulation -/

namespace Protocol
variable [Zero M] (P : Protocol A B M K)

/-- The first message is the public key and the second is the ciphertext. A message that is not sent counts as zero. -/
def toKEM : KEM M A M K where
  gen := P.secretA.map fun a => (if 0 < P.messages then P.sayA a [] else 0, a)
  encaps x := P.secretB.map fun b =>
    (if 1 < P.messages then P.sayB b [x] else 0, P.keyB b ([x, P.sayB b [x]].take P.messages))
  decaps a y := some (P.keyA a ([P.sayA a [], y].take P.messages))

theorem error_toKEM (two : P.messages ≤ 2) : P.toKEM.error = P.error := by
  obtain ⟨_, _, _ | _ | _ | n, _, _, _, _⟩ := P
  case succ.succ.succ => exact absurd two (by simp)
  all_goals simp [KEM.error, toKEM, error, transcript, history, next]

variable {P} in
theorem Secure.toKEM [Bits M] [Bits K] [Finite K] [Nonempty K] (h : P.Secure S ε) (two : P.messages ≤ 2) :
    P.toKEM.CPA S (P.error + ε) := by
  let get (i : ℕ) (v : Fin P.messages → M) : M := if h : i < P.messages then v ⟨i, h⟩ else 0
  have proj (i : ℕ) : IsProj (get i) := by
    by_cases h : i < P.messages <;> simp only [get, h, dite_true, dite_false] <;> fun_prop
  have key := PseudorandomGiven.of_agree (ρ := P.outcome) (V := (·.1)) (k := (·.2.1)) (k' := (·.2.2)) h
    ((proj 0).prodMk (proj 1)) (δ := P.error) (P.outcome.pr_mono fun _ => Ne.symm)
  obtain ⟨_, _, _ | _ | _ | n, _, _, _, _⟩ := P
  exacts [key, key, key, absurd two (by simp)]

end Protocol
end

/-! ## Existence -/

variable {L : Level} [L.IsStandard] {PK SK C : ℕ → Type} [∀ n, Coded (PK n)] [∀ n, Coded (SK n)] [∀ n, Coded (C n)]

theorem Encryption.IsEfficient.toKEM {E : ∀ n, Encryption (PK n) (SK n) F2 (C n)} (h : Encryption.IsEfficient E) :
    KEM.IsEfficient fun n => (E n).toKEM :=
  ⟨h.gen, by dsimp only [Encryption.toKEM]; efficient [h.enc.call₂], h.dec⟩

theorem KEM.IsEfficient.toEncryption {E : ∀ n, KEM (PK n) (SK n) (C n) F2} (h : KEM.IsEfficient E) :
    Encryption.IsEfficient fun n => (E n).toEncryption := by
  have sub (a b : F2) : a - b = a + b := by decide +revert
  refine ⟨h.gen, ?_, ?_⟩ <;> simp only [KEM.toEncryption, sub]
  · efficient [h.encaps.call]
  · efficient [h.decaps.call₂]

/-- An efficient, correct and secure encapsulation of one bit shows that encryption exists. -/
theorem EncryptionExists.of_kem [∀ n, Bits (PK n)] [∀ n, Coded (Idx (PK n))] [∀ n, Bits (C n)] [∀ n, Coded (Idx (C n))]
    {E : ∀ n, KEM (PK n) (SK n) (C n) F2} (efficient : KEM.IsEfficient E)
    (secure : L fun n S ε => (E n).error ≤ ε ∧ (E n).CPA S ε) (hPK : PSpace enc PK := by ptime)
    (hC : PSpace enc C := by ptime) (short : Bounded enc PK := by ptime) : EncryptionExists L := by
  refine .of_scheme efficient.toEncryption (Level.of_reduces secure ?_) hPK (hC.prod (.const F2)) short
  refine .linear (by monotonic) (by monotonic) (.const 1) (.const 0) (.const 2) (.of_forall fun n S ε _ h => ?_)
  exact ⟨(E n).correct_toEncryption.mono (by push_cast; linarith [h.1]),
    h.2.toEncryption.mono (by omega) (by push_cast; linarith)⟩

theorem EncryptionExists.keyAgreementIn (h : EncryptionExists L) : KeyAgreementIn (fun _ => 2) L := by
  obtain ⟨p, s, c, E, efficient, secure⟩ := h
  obtain ⟨k, hk, -⟩ := (samplable_iff.1 efficient.gen).exists_ptime
  have hp : PTime enc p := (PSample.pure hk.fst).length
  have hc : PTime enc c := (efficient.enc.call₂ .self hk.fst (.const 0)).length
  obtain ⟨r, g, hr, hg, eq⟩ := PSample.common (e := enc) (f := fun n => (E n).toKEM.encaps)
    (ppt_iff.1 efficient.toKEM.encaps) (by ptime)
  have hg : Efficient fun n => Function.uncurry (g n) := by efficient
  refine .of_protocol (P := fun n => (E n).toKEM.toProtocol (unif _) (g n)) ?_ (fun _ => le_rfl)
    (Level.of_reduces secure ?_)
  · obtain ⟨b, hb, le⟩ : Bounded enc fun n => Str (p n) × Str (c n) := by ptime
    obtain ⟨d, hd⟩ := polyBounded_of_pbound hb
    refine ⟨efficient.gen, ?_, ?_, ⟨d, fun n m => (codeLength_eq m).trans_le ((le n m).trans (hd n))⟩, ?_, ?_, ?_, ?_⟩ <;>
      dsimp only [KEM.toProtocol, Encryption.toKEM] <;> efficient [hg.call₂, efficient.dec.call₂]
  · refine .linear (by monotonic) (by monotonic) (.const 1) (.const 0) (.const 2) (.of_forall fun n S ε _ h => ?_)
    have error := h.1.toKEM
    exact ⟨(KEM.error_toProtocol _ (eq n)).trans (by push_cast; linarith),
      (h.2.toKEM.toProtocol (eq n)).mono (by omega) (by push_cast; linarith)⟩

theorem EncryptionExists.keyAgreementExists (h : EncryptionExists L) : KeyAgreementExists L := ⟨_, h.keyAgreementIn⟩

theorem KeyAgreementIn.encryptionExists (h : KeyAgreementIn (fun _ => 2) L) : EncryptionExists L := by
  obtain ⟨a, b, m, P, h, two, secure⟩ := h
  obtain ⟨x, hx, -⟩ := (samplable_iff.1 h.secretA).exists_ptime
  have hm : PTime enc m := h.sayA.length (hx.pair .nil)
  have messages := h.messages.ptime
  refine .of_kem (E := fun n => (P n).toKEM) ?_ (Level.of_reduces secure ?_)
  · constructor <;> dsimp only [Protocol.toKEM] <;>
      efficient [h.secretA.call, h.secretB.call, h.sayA.call₂, h.sayB.call₂, h.keyA.call₂, h.keyB.call₂]
  · refine .linear (by monotonic) (by monotonic) (.const 1) (.const 0) (.const 2) (.of_forall fun n S ε _ h => ?_)
    exact ⟨((P n).error_toKEM (two n)).trans_le (by push_cast; linarith [h.1]),
      (h.2.toKEM (two n)).mono (by omega) (by push_cast; linarith [h.1])⟩

theorem encryptionExists_iff_two_messages : EncryptionExists L ↔ KeyAgreementIn (fun _ => 2) L :=
  ⟨EncryptionExists.keyAgreementIn, KeyAgreementIn.encryptionExists⟩

end Cryptography
