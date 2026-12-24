import EitherKEM.Combiner.SecondCiphertexts
import EitherKEM.LWE.Domains
/-!
# How the LWE component uses the hash function

Its encryption domain is 49, and its derivation domain is 52.
-/
noncomputable section
namespace EitherKEM.Combiner.LWE
open Classical Function Sum ShannonKEM.KEM
open ShannonKEM (Bits)
variable {L : Level} (X : L.Implementation) (H : L.Hash)

/-- The domains that the LWE component reads. -/
def domains : List ℕ := [53, 48, 58, 49, 52]

theorem uses : X.lweKEM.Uses domains := by
  intro α κ J R other ω H F
  simp only [domains, List.mem_cons, not_or] at other
  obtain ⟨h53, h48, h58, h49, h52, -⟩ := other
  simp only [Component.run, Level.Implementation.lweKEM, Level.expand_write H R F ⟨h53, h48⟩,
    Level.publicKey_write H R F h58, Level.encrypt_write H R F ⟨h58, h49⟩, X.derive_write H R F h52]

/-- The LWE component without its heads. -/
def outline (sk : L.ExpandedKey) : Outline L.Point L.KeyPosition₂ L.CiphertextPosition₂ (Seed × L.Point)
    (Seed × Bits (Fin 256) × Bits (Fin 448)) where
  pk := L.publicKey H sk
  ζ := sk.ζ
  encrypt x := X.relabel (L.publicKey H sk) (L.encrypt H (L.publicKey H sk) x).2
  decrypt ct := L.decrypt sk (X.relabel (L.publicKey H sk) ct)
  select x := (L.publicKey H sk ∘ inl, x)
  derived k ct := (k, X.label (L.publicKey H sk) (X.relabel (L.publicKey H sk) ct))
  contains_coins _ _ same := congrArg Prod.snd same
  contains_preKey same := congrArg Prod.fst same

variable [L.Listed]

/-- The first 320 bits of the sender's randomness. -/
def preKeys : Region L.code (Seed × L.Point) (Fin 320) := L.coinsRegion.restrict inl inl_injective

@[simp] theorem preKeys_domain : (preKeys (L := L)).domain = 49 := rfl

/-- Only the bits after the pre-key affect the ciphertext. -/
theorem encrypt_write (E pk x) : L.encrypt (preKeys.write H E) pk x = (E (pk ∘ inl, x), (L.encrypt H pk x).2) := by
  have coins (a) : L.coinsRegion.read (preKeys.write H E) a = E a ⧺ L.coinsRegion.read H a ∘ inr := by
    rw [preKeys, Region.write_restrict, Region.read_write]
    funext p
    cases p
    exacts [inl_injective.extend_apply .., extend_apply' _ _ _ fun ⟨_, same⟩ => inl_ne_inr same]
  rw [L.encrypt_eq, L.encrypt_eq, coins, Level.matrix_write H preKeys E (by simp)]
  rfl

theorem run_eq {J : ℕ} (ω : Secrets L.Point J) (E G) :
    X.lweKEM.run ω (L.deriveRegion.write (preKeys.write H E) G) =
      some ((outline X H (L.expand H ω.1)).run ω.2 E G) := by
  have expanded := (Level.expand_write _ L.deriveRegion G (by simp)).trans (Level.expand_write H preKeys E (by simp))
  have pk := (Level.publicKey_write _ L.deriveRegion G (by simp)).trans (Level.publicKey_write H preKeys E (by simp))
  have encrypted := Level.encrypt_write (preKeys.write H E) L.deriveRegion G (by simp)
  have accepted (pk core ct) : X.relabel pk core = ct ↔ core = X.relabel pk ct := by
    constructor <;> rintro rfl <;> rw [X.relabel_relabel]
  refine Outline.run_eq _ ?_ ?_ (fun x => ?_) (fun q valid => ?_) fun q valid => ?_
  all_goals
    simp only [Level.Implementation.lweKEM, outline, expanded, pk, encrypted, encrypt_write, X.derive_eq,
      Region.read_write, X.relabel_relabel]
  · exact ite_eq_left ((accepted ..).1 valid)
  · exact ite_eq_right (mt (accepted ..).2 valid)

def heads : Heads X.lweKEM domains where
  preKeys := preKeys
  keys := L.deriveRegion
  finite := ⟨inferInstance, inferInstance⟩
  apart := by simp
  within := by simp [domains]
  outline ω H := ⟨some _, run_eq X H ω⟩

end EitherKEM.Combiner.LWE
