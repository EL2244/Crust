import EitherKEM.Combiner.SecondCiphertexts
import EitherKEM.LWE.Domains
/-!
# How ShannonKEM uses the hash function

In ShannonKEM's own definitions, its encryption domain has the number 5 and its derivation domain the number 20.
-/
noncomputable section
namespace EitherKEM.Combiner.Shannon
open Classical Sum ShannonKEM.KEM
open ShannonKEM (Bits bitAt toNumber)
open Params (Agree useOf bitAt_of_lt chainSum encrypt keyGen preKey publicKey saltOf)
variable {P : Params} (Y : P.Implementation) (H : P.Hash)

/-- The domains that ShannonKEM reads. -/
def domains : List ℕ := [1, 2, 3, 4, 5, 6, 20]

/-- The first 320 bits of the sender's randomness, for a matrix seed, the sum of a hash chain, a salt and a message. -/
def preKeys : Region P (Seed × Bits (Fin 256) × P.Point) (Fin 320) where
  query a _ := Params.hashInput 5 0 a.1 a.2.1 a.2.2
  position := Fin.castLE (by decide)
  domain := 5
  useOf_query _ _ := Params.useOf_hashInput
  same_input same :=
    Prod.ext (congrArg Params.seedOf same) (Prod.ext (congrArg Params.linkOf same) (congrArg Params.pointOf same))
  same_bit _ same := Fin.castLE_injective _ same

/-- The first bits of every block in the derivation domain. -/
def keys (short : P.keyLength ≤ 1088) : Region P {q : Bits P.HashInput // useOf q = 20} (Fin P.keyLength) where
  query q _ := q.1
  position := Fin.castLE short
  domain := 20
  useOf_query q _ := q.2
  same_input same := Subtype.ext same
  same_bit _ same := Fin.castLE_injective _ same

/-- What Derive hashes. -/
def derived (pk : P.PublicKey) (k : Seed) (core : P.Ciphertext) : {q : Bits P.HashInput // useOf q = 20} :=
  let d := bitAt (Y.digest.eval (Y.pkh.eval pk ⧺ core))
  ⟨Params.hashInput 20 (toNumber (fun i => d (P.m + 256 + i)) 56) k (slice d P.m) (saltOf core ⧺ slice d 0),
    Params.useOf_hashInput⟩

theorem derive_eq (short pk k core) : Y.derive H pk k core = (keys short).read H (derived Y pk k core) :=
  funext fun i => (congrArg (bitAt (H (derived Y pk k core).1)) (Nat.zero_add i)).trans
    (bitAt_of_lt _ (i.2.trans_le short))

theorem preKey_eq (pk x) : preKey H pk x = preKeys.read H (pk ∘ inl, chainSum H (pk ∘ inl) x, x) := by
  funext i
  have first : i.val < 1088 := by omega
  simp only [preKey, slice, Params.coins, Params.stream, Nat.zero_add, Nat.div_eq_of_lt first, Nat.mod_eq_of_lt first]
  exact bitAt_of_lt _ first

/-- Only the bits after the pre-key affect the ciphertext. -/
theorem encrypt_write (small : P.ℓB * P.t ≤ 2 ^ 20) (E) : encrypt (preKeys.write H E) = encrypt H := by
  have agree (use) (other : use ≠ 5) : Agree use (preKeys.write H E) H := preKeys.agree_write H E other
  have later (n start : ℕ) (between : 320 ≤ start ∧ start + n ≤ 2 ^ 30) (seed link x) :
      (slice (Params.stream (preKeys.write H E) 5 seed link x) start : Bits (Fin n)) =
        slice (Params.stream H 5 seed link x) start := by
    funext i
    simp only [slice, Params.stream, bitAt_of_lt _ (Nat.mod_lt (start + i) (by decide : 0 < 1088))]
    refine preKeys.write_outside H E fun a k query position => ?_
    have block : 0 = (start + i) / 1088 := ((Params.hashInput_inj (by decide) (by decide) (by omega)).1 query).1
    have place : k.val = (start + i) % 1088 := congrArg Fin.val position
    omega
  have fill : P.fill < 8 := Nat.mod_lt _ (by decide)
  funext pk x
  rw [encrypt, encrypt, Params.encryptWith_congr (agree 1 (by decide)) (agree 2 (by decide))]
  simp only [Params.coins, Params.chainSum_congr (agree 6 (by decide)), Params.encryptWith, Params.sample,
    later 1856 320 (by omega), later (64 * (P.ℓB * P.t)) 2176 (by omega),
    later P.fill (2176 + 64 * (P.ℓB * P.t) + (8 - P.fill)) (by omega)]

theorem relabel_relabel (pk ct) : Y.relabel pk (Y.relabel pk ct) = ct :=
  funext fun _ => CharTwo.add_cancel_right ..

/-- ShannonKEM without its heads. -/
def outline (sk : P.SecretKey) : Outline P.Point P.KeyPosition P.CiphertextPosition
    (Seed × Bits (Fin 256) × P.Point) {q // useOf (P := P) q = 20} where
  pk := publicKey H sk
  ζ := sk.ζ
  encrypt x := Y.relabel (publicKey H sk) (encrypt H (publicKey H sk) x)
  decrypt ct := saltOf (Y.relabel (publicKey H sk) ct) ⧺ Y.decrypt H sk (Y.relabel (publicKey H sk) ct)
  select x := (publicKey H sk ∘ inl, chainSum H (publicKey H sk ∘ inl) x, x)
  derived k ct := derived Y (publicKey H sk) k (Y.relabel (publicKey H sk) ct)
  contains_coins _ _ same := congrArg (·.2.2) same
  contains_preKey same := congrArg Params.seedOf (Subtype.mk.inj same)

variable {L : Level} (X : L.Implementation)

theorem uses : X.shannonKEM.Uses domains := by
  intro α κ J R other ω H F
  have agree : ∀ use ∈ domains, Agree use (R.write H F) H := fun _ mem =>
    R.agree_write H F fun same => other (same ▸ mem)
  simp only [domains, List.forall_mem_cons] at agree
  obtain ⟨h1, h2, h3, h4, h5, h6, h20, -⟩ := agree
  simp only [Component.run, Level.Implementation.shannonKEM, Params.Implementation.encaps,
    Params.Implementation.decaps, Params.keyGen_congr h3 h4, Params.publicKey_congr h1, Params.preKey_congr h5 h6,
    Params.encrypt_congr h1 h2 h5 h6, X.shannon.recover_congr h1 h2 h5 h6, X.shannon.derive_congr h20]

theorem run_eq (short : L.κ ≤ 1088) (small : L.code.ℓB * L.code.t ≤ 2 ^ 20) {J : ℕ} (ω : Secrets L.code.Point J)
    (H : L.Hash) (E G) : X.shannonKEM.run ω ((keys short).write (preKeys.write H E) G) =
      ((keyGen H ω.1).map (outline X.shannon H)).map (·.run ω.2 E G) := by
  have outer (use) (other : use ≠ 20) := (keys short).agree_write (preKeys.write H E) G (use := use) other
  have agree (use) (other : use ≠ 20 ∧ use ≠ 5) := (outer use other.1).trans (preKeys.agree_write H E other.2)
  have key := (keys short).read_write (preKeys.write H E) G
  generalize (keys short).write (preKeys.write H E) G = H' at outer agree key
  have generated := Params.keyGen_congr (agree 3 (by decide)) (agree 4 (by decide))
  have pk := Params.publicKey_congr (agree 1 (by decide))
  have chain := Params.chainSum_congr (agree 6 (by decide))
  have decrypted := X.shannon.decrypt_congr (agree 1 (by decide)) (agree 2 (by decide))
  have encrypted := (Params.encrypt_congr (outer 1 (by decide)) (outer 2 (by decide)) (outer 5 (by decide))
    (outer 6 (by decide))).trans (encrypt_write H small E)
  have first := (preKeys.read_congr (outer 5 (by decide))).trans (preKeys.read_write H E)
  cases found : keyGen H ω.1 with
  | none => simp only [Component.run, Level.Implementation.shannonKEM, generated, found, Option.map_none]
  | some sk =>
    have accepted (core ct) : X.shannon.relabel (publicKey H sk) core = ct ↔
        core = X.shannon.relabel (publicKey H sk) ct := by constructor <;> rintro rfl <;> rw [relabel_relabel]
    refine (outline X.shannon H sk).run_eq ?_ ?_ (fun x => ?_) (fun q valid => ?_) fun q valid => ?_
    all_goals
      simp only [Level.Implementation.shannonKEM, Params.Implementation.encaps, Params.Implementation.decaps,
        Params.Implementation.recover, outline, generated, found, Option.map_some, Option.elim_some, pk, encrypted,
        decrypted, derive_eq _ _ short, key, preKey_eq, first, chain, relabel_relabel]
    all_goals simp only [outline, ne_eq, accepted] at valid
    · rw [ite_eq_left valid]; rfl
    · rw [ite_eq_right valid]; rfl

def heads [L.Listed] : Heads X.shannonKEM domains :=
  have sizes : L.κ ≤ 1088 ∧ L.code.ℓB * L.code.t ≤ 2 ^ 20 := by rcases L.cases with rfl | rfl | rfl <;> decide
  { preKeys, keys := keys sizes.1, finite := ⟨inferInstance, inferInstance⟩
    apart := show 5 ≠ 20 by decide
    within := show 5 ∈ domains ∧ 20 ∈ domains by decide
    outline ω H := ⟨_, run_eq X sizes.1 sizes.2 ω H⟩ }

end EitherKEM.Combiner.Shannon
