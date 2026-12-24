import WhiteBox.Background.Spelling
import WhiteBox.Protocols.Batch
import WhiteBox.Protocols.TwoMessages

/-!
# Public-key encryption (Theorem 5.1(c))

The public key is Alice's message in `m` copies of the two-message protocol. A ciphertext consists of the `m` transcripts,
which contain Bob's programs, and of the plaintext masked with the XOR of his outputs.
-/

set_option synthInstance.maxSize 1000

noncomputable section
namespace WhiteBox
open Complexity Cryptography Generator

variable {p : ℕ → Params} {G : ∀ t, Generator (p t)} {m : ℕ → ℕ} (PK : Spelling fun t => Fin (m t) → (G t).PublicKey)
  (SK : Spelling fun t => Fin (m t) → (G t).SecretKey) (C : Spelling fun t => (Fin (m t) → (G t).Transcript) × F2)

/-- The scheme, for given ways of writing the two keys and the ciphertext as strings. -/
def encryption (t : ℕ) : Encryption (Str (PK.length t)) (Str (SK.length t)) F2 (Str (C.length t)) where
  gen := law fun sk : Fin (m t) → (G t).SecretKey => (PK.write t fun j => (G t).invent (sk j), SK.write t sk)
  enc pk μ := (law fun (ω : Fin (m t) → Key (p t) × Str (G t).r₁) j => (G t).reply (PK.read t pk j) (ω j)).map
    fun x => C.write t ((G t).transcripts x, (G t).bobXor x + μ)
  dec sk c := some ((C.read t c).2 - (G t).aliceXor (fun j => (SK.read t sk j).2.2.1) (C.read t c).1)

/-- Key generation and encryption together run a real batch. The three parts are the public key, the ciphertext and the
result of decrypting. -/
theorem encryption_is_batch {t : ℕ} (compiler : (G t).IsCompiler) (μ : F2) : let E := encryption PK SK C t
    (E.gen.bind fun k => (E.enc k.1 μ).map fun c => ((k.1, c), E.dec k.2 c)) = law fun u : Fin (m t) → _ =>
      let τ := (G t).transcripts ((G t).executeAll u)
      let masked := (G t).bobXor ((G t).executeAll u) + μ
      ((PK.write t fun j => (G t).publicKeyOf (τ j), C.write t (τ, masked)),
        some (masked - (G t).aliceXor (fun j => (u j).2) τ)) := by
  have folded : (law fun (z : Fin (m t) → (G t).SecretKey × Key (p t) × Str (G t).r₁) j => (G t).fold (z j).1 (z j).2) =
      unif _ := by
    rw [law_pi_eq_pi fun _ (z : (G t).SecretKey × _) => (G t).fold z.1 z.2, compiler.law_fold, unif_fun]
  rw [← law_comp folded, law_unzip]
  simp only [encryption, law_bind, law_map]
  refine Law.bind_congr _ fun sk => law_congr fun ω => ?_
  unfold transcripts bobXor executeAll
  simp only [Spelling.read_write, compiler.transcript_fold, compiler.bobOutput_fold, compiler.publicKeyOf_reply]
  rfl

theorem encryption_correct {t : ℕ} (compiler : (G t).IsCompiler) : (encryption PK SK C t).Correct (m t * (G t).error) := by
  intro μ
  have batch := congrArg (Law.pr · fun z : _ × Option F2 => z.2 ≠ some μ) (encryption_is_batch PK SK C compiler μ)
  refine batch.trans_le (le_trans ?_ ((G t).pr_xors_differ (m t)))
  rw [pr_law]
  exact Law.pr_mono _ fun u wrong same => wrong (by simp [same])

/-- An eavesdropper sees a function of the transcript and of the masked bit. -/
theorem view_encryption {t : ℕ} (compiler : (G t).IsCompiler) (μ : F2) : ((encryption PK SK C t).view fun _ => μ) =
    ((law (G t).executeAll).map fun x => ((G t).transcripts x, (G t).bobXor x + μ)).map
      fun x => (PK.write t fun j => (G t).publicKeyOf (x.1 j), C.write t x) :=
  congrArg (Law.map · Prod.fst) (encryption_is_batch PK SK C compiler μ)

/-- And the masked bit looks uniform, whatever the plaintext. -/
theorem encryption_hides {π : Power} (hG : PGenerator enc G π) (compiler : ∀ t, (G t).IsCompiler)
    (batch : SecureBatch π G m) :
    LooksLike π (fun t => (encryption PK SK C t).view fun _ => 0) fun t => (encryption PK SK C t).view fun _ => 1 := by
  have hm := batch.size
  simpa only [view_encryption PK SK C (compiler _), Law.map_map] using
    ((batch.real.pad 0).trans (batch.real.pad 1).symm).map
      (fun t x => (PK.write t fun j => (G t).publicKeyOf (x.1 j), C.write t x))

theorem encryption_isEncryption {s : Setting} (efficient : IsEfficient s G) (correct : IsCorrect G)
    (compiler : ∀ t, (G t).IsCompiler) (batch : SecureBatch s.hostile G m) : IsEncryption s (encryption PK SK C) :=
  have hm := batch.size
  have hG := isEfficient_iff.1 efficient
  { sizes := PTime.polyTime (by ptime)
    gen := Sample.randomized (by simp only [encryption]; relative)
    enc := Sample.randomized (by simp only [encryption, Function.uncurry]; relative)
    dec := Setting.deterministic_iff.2 (by simp only [encryption, Function.uncurry]; relative)
    correct := ⟨_, correct.poly_mul (polyBounded_of_pbound hm.pbound), fun t => encryption_correct PK SK C (compiler t)⟩
    secure := (encryption_hides PK SK C efficient.hostile compiler batch).indistinguishable }

end WhiteBox
