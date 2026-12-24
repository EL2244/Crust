import EKEM.ChosenCiphertexts.Runs
import EKEM.Hashing.Halves
import EKEM.Hashing.Pages
import EKEM.Scheme.CiphertextEncoding

/-! # The scheme in terms of pages

With the key fixed, the encapsulation of a message reads only the page of that message. Decapsulation accepts exactly
the encapsulations of its candidates, as long as no two messages have the same tag. -/

noncomputable section
namespace EKEM

attribute [local irreducible] first

variable (base : Hash) (T : Pair → Page) (pk : PublicKey) (K : Message)

/-- The pair `(id, K)`. -/
def PublicKey.pair : Pair := (.of (padded (keyId base pk)), .of (padded (encodeMessage K)))

theorem PublicKey.toList_pair_fst : (pk.pair base K).1.toList = keyId base pk := by
  simp only [pair, Chunk.toList_of, first_padded length_keyId]

theorem PublicKey.toList_pair_snd : (pk.pair base K).2.toList = encodeMessage K := by
  simp only [pair, Chunk.toList_of, first_padded (length_encodeMessage K)]

theorem PublicKey.pair_eq : ((pk.pair base 0).1, (pk.pair base K).2) = pk.pair base K := by simp only [pair]

theorem PublicKey.toList_pair : (pk.pair base K).toList = keyId base pk ++ encodeMessage K := by
  rw [Pair.toList, toList_pair_fst, toList_pair_snd]

theorem PublicKey.pair_inj {base : Hash} {pk pk' : PublicKey} {K K' : Message} (h : pk.pair base K = pk'.pair base K') :
    keyId base pk = keyId base pk' ∧ K = K' :=
  ⟨by rw [← toList_pair_fst base pk K, h, toList_pair_fst],
    encodeMessage_injective (by rw [← toList_pair_snd base pk K, h, toList_pair_snd])⟩

def Coins.halves (c : Coins) : Finset (Fin n) × Finset (Fin n) :=
  (readHalf (padded c.1.toList), readHalf (padded c.2.toList))

theorem law_halves : law Coins.halves = sortedHalf.prod sortedHalf :=
  law_pair (fun c : SortKeys => readHalf (padded c.toList)) fun c : SortKeys => readHalf (padded c.toList)

theorem coins_withPages : coins (withPages base T) pk K = (T (pk.pair base K)).coins.halves := by
  rw [coins, keyId_withPages, ← pk.toList_pair base K]
  refine congrArg₂ Prod.mk (readHalf_congr fun k hk => ?_) (readHalf_congr fun k hk => ?_) <;>
    rw [Chunk.padded_toList _ hk]
  · exact Eq.trans (by rw [stream, Slot.position]) (withPages_position base T (pk.pair base K) (.J ⟨k, hk⟩))
  · exact Eq.trans (by rw [stream, Slot.position]) (withPages_position base T (pk.pair base K) (.I ⟨k, hk⟩))

theorem withPages_head (p : Pair) (i : Fin 1648) : withPages base T (header 12 p.toList) i = (T p).tag.1 i :=
  Eq.trans (by rw [Slot.position]) (withPages_position base T p (.head i))

theorem withPages_tail (p : Pair) (i : Fin 528) : withPages base T (header 12 p.toList) (1648 + i) = (T p).tag.2 i :=
  Eq.trans (by rw [Slot.position]) (withPages_position base T p (.tail i))

theorem tagOf_withPages : tagOf (withPages base T) pk K = (T (pk.pair base K)).tag.toList := by
  rw [tagOf, keyId_withPages, ← pk.toList_pair base K, show 8 * 272 = 1648 + 528 from rfl, first_add, Tag.toList]
  exact congrArg₂ (· ++ ·) (Chunk.first_eq_toList (withPages_head base T (pk.pair base K)))
    (Chunk.first_eq_toList (withPages_tail base T (pk.pair base K)))

/-- The shared key that a page gives for a ciphertext. -/
def PublicKey.keyOn (P : Page) (ct : List Bool) : Chunk 512 := P.key (.of (padded (digest base pk ct)))

theorem sharedKey_withPages (ct : List Bool) :
    sharedKey (withPages base T) pk K ct = (pk.keyOn base (T (pk.pair base K)) ct).toList := by
  have : (Chunk.of (padded (digest base pk ct)) : Chunk 2176).toList = digest base pk ct :=
    (Chunk.toList_of _).trans (first_padded length_first)
  rw [sharedKey, keyId_withPages, digest_withPages, ← pk.toList_pair base K, ← this]
  exact Chunk.first_eq_toList fun i => withPages_position base T _ (.key _ i)

/-- A public key with its own two codes. -/
def PublicKey.source : Source := ⟨pk, (expand base pk.seed).getD ⊥, graph pk.T pk.t⟩

def Source.spaces (k : Source) (K : Message) (JI : Finset (Fin n) × Finset (Fin n)) : Option Spaces :=
  makeSpaces k.C₀ k.C₁ JI.1 JI.2 K

/-- The ciphertext that a page gives. -/
def PublicKey.encryptOn (P : Page) : Option (List Bool) :=
  ((pk.source base).spaces K P.coins.halves).map fun S => S.encode ++ P.tag.toList

/-- What is true of every key that key generation returns. -/
structure PublicKey.Honest : Prop where
  valid : pk.Valid
  expand_eq : expand base pk.seed = some (pk.source base).C₀
  valid_spaces : ∀ K (c : Coins) S, (pk.source base).spaces K c.halves = some S → S.Valid

/-- The first 206 bytes of the tag of a ciphertext. -/
def headOf (ct : List Bool) : Chunk 1648 := .of fun k => padded ct (bodyLength + k)

variable {base T pk K}

theorem PublicKey.Honest.encrypt_eq (h : pk.Honest base) :
    encrypt (withPages base T) pk K = pk.encryptOn base K (T (pk.pair base K)) := by
  rw [encrypt, expand_withPages, h.expand_eq, coins_withPages, tagOf_withPages, encryptOn, Option.map_eq_bind]
  rfl

theorem PublicKey.Honest.padded_tag (h : pk.Honest base) {P : Page} {ct : List Bool}
    (eq : pk.encryptOn base K P = some ct) (k : ℕ) : padded ct (bodyLength + k) = padded P.tag.toList k := by
  obtain ⟨S, hS, rfl⟩ := Option.map_eq_some_iff.1 eq
  have : S.encode.length = bodyLength := by rw [Spaces.length_encode (h.valid_spaces _ _ _ hS), bodyLength_def]
  rw [padded_append, this, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem PublicKey.Honest.headOf_eq (h : pk.Honest base) {P : Page} {ct : List Bool}
    (eq : pk.encryptOn base K P = some ct) : P.tag.1 = headOf ct := funext fun k => by
  rw [headOf, Chunk.of, h.padded_tag eq, Tag.toList, padded_append, ite_eq_left (by simp), Chunk.padded_toList _ k.2]

/-! ## Distinct tags -/

/-- Under the identifier `id`, the first 206 bytes of a tag determine the message. -/
def DistinctTags (T : Pair → Page) (id : Chunk 256) : Prop := Function.Injective fun k => (T (id, k)).tag.1

theorem pr_not_distinctTags (id : Chunk 256) : (unif (Pair → Page)).pr (¬ DistinctTags · id) ≤ 1 / 2 ^ 592 := by
  have head : law (fun P : Page => P.tag.1) = unif (Chunk 1648) :=
    Law.ext' fun φ => by simp only [ex_law, ex_unif_pair, Law.ex_const]
  have heads : law (fun (T : Pair → Page) k => (T (id, k)).tag.1) = unif (Chunk 528 → Chunk 1648) := by
    rw [law_comp (law_restrict (Prod.mk_right_injective id)) fun (T : Chunk 528 → Page) k => (T k).tag.1,
      law_pi_eq_pi fun _ (P : Page) => P.tag.1, head, ← unif_pi]
  refine (pr_unif_comp heads (¬ Function.Injective ·)).trans_le (pr_not_injective.trans_eq ?_)
  rw [Chunk.card, Chunk.card, ← pow_mul, div_eq_div_iff (by positivity) (by positivity), ← pow_add, one_mul]

theorem DistinctTags.message_eq {K' : Message} (h : DistinctTags T (pk.pair base 0).1)
    (eq : (T (pk.pair base K)).tag.1 = (T (pk.pair base K')).tag.1) : K = K' := by
  have same : (pk.pair base K).2 = (pk.pair base K').2 := h (by simpa only [PublicKey.pair_eq] using eq)
  exact encodeMessage_injective (by rw [← pk.toList_pair_snd base K, same, pk.toList_pair_snd])

/-- The message is one of the candidates that decapsulation finds in `ct`. -/
def SecretKey.Finds (sk : SecretKey) (ct : List Bool) (K : Message) : Prop :=
  ∃ S tag, decodeCiphertext ct = some (S, tag) ∧ K ∈ S.candidates sk.a

theorem decaps_eq_some {sk : SecretKey} (h : sk.pk.Honest base) (distinct : DistinctTags T (sk.pk.pair base 0).1)
    {ct key : List Bool} : decaps (withPages base T) sk ct = some key ↔
      ∃ K, sk.Finds ct K ∧ sk.pk.encryptOn base K (T (sk.pk.pair base K)) = some ct ∧
        (sk.pk.keyOn base (T (sk.pk.pair base K)) ct).toList = key := by
  simp only [decaps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, h.encrypt_eq,
    sharedKey_withPages, tagOf_withPages, Option.some.injEq]
  constructor
  · rintro ⟨⟨S, tag⟩, decode, K, found, rest⟩
    exact ⟨K, ⟨S, tag, decode, List.mem_of_find?_eq_some found⟩, rest⟩
  · rintro ⟨K, ⟨S, tag, decode, candidate⟩, eq, rest⟩
    refine ⟨(S, tag), decode, K, ?_, eq, rest⟩
    obtain ⟨-, length, rfl⟩ := decodeCiphertext_eq_some.1 decode
    obtain ⟨S', -, same⟩ := Option.map_eq_some_iff.1 eq
    obtain rfl := List.append_inj_right' same (by simp [Tag.toList, length])
    obtain ⟨K', found⟩ := Option.isSome_iff_exists.1 (List.find?_isSome
      (p := fun K' => (T (sk.pk.pair base K')).tag.toList = (T (sk.pk.pair base K)).tag.toList).2
        ⟨K, candidate, decide_eq_true rfl⟩)
    have tags := List.find?_some found
    exact found.trans (congrArg _ (distinct.message_eq
      (Chunk.toList_inj.1 (List.append_inj_left (of_decide_eq_true tags) (by simp)))))

/-- With these coins nothing aborts, and the message is a candidate, whatever it is. -/
def SecretKey.Decrypts (sk : SecretKey) (base : Hash) (c : Coins) : Prop :=
  ∀ K, ∃ S, (sk.pk.source base).spaces K c.halves = some S ∧ K ∈ S.candidates sk.a

theorem SecretKey.Decrypts.finds {sk : SecretKey} {P : Page} {ct : List Bool} (good : sk.Decrypts base P.coins)
    (h : sk.pk.Honest base) (eq : sk.pk.encryptOn base K P = some ct) : sk.Finds ct K := by
  obtain ⟨S, hS, candidate⟩ := good K
  rw [PublicKey.encryptOn, hS, Option.map_some, Option.some.injEq] at eq
  exact ⟨S, _, eq ▸ decodeCiphertext_encode (h.valid_spaces _ _ _ hS) (by simp [Tag.toList]), candidate⟩

end EKEM
