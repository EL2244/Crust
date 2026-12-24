import EKEM.Costs.Test.Keys
import EKEM.Hashing.Halves
import EKEM.Scheme.CiphertextEncoding
import EKEM.Scheme.Regular

/-! # Step 6: a challenge or a decapsulation costs one encryption -/

noncomputable section
namespace EKEM
open Complexity
set_option synthInstance.maxSize 2048

variable {X β γ : Type} [Bits β] [Bits γ] {Γ : Access X} {S S' : Set (X → F2)} {U a b t u : ℕ}

/-- Split an optional value into a flag and a value. -/
theorem Computes.option {o : X → Option β} {v : X → γ} (ho : Computes Γ S o t) (mode : Γ.mode = .classical)
    (default : β)
    (hv : ∀ S', S ⊆ S' → ∀ (ok : X → Bool) (value : X → β), Computes Γ S' ok 0 → Computes Γ S' value 0 →
      (∀ x, o x = if ok x then some (value x) else none) → Computes Γ S' v u) : Computes Γ S v (t + 7 * len β + u) :=
  ((ho.straight ((Straight.free fun o => o.isSome).pair (straight_getD default))).share fun S' sub both =>
    hv S' sub _ _ (both.free (·.1)) (both.free (·.2)) fun x => by cases o x <;> rfl).mono (by omega)

/-- The same for an optional string of a fixed length. -/
theorem Computes.optionString {o : X → Option (List Bool)} {v : X → γ}
    (ho : Computes Γ S (fun x => optionBits a (o x)) t)
    (mode : Γ.mode = .classical) (length : ∀ x y, o x = some y → y.length = a)
    (hv : ∀ S', S ⊆ S' → ∀ (ok : X → Bool) value, Computes Γ S' ok 0 → Writes Γ S' value a 0 →
      (∀ x, o x = if ok x then some (value x) else none) → Computes Γ S' v u) : Computes Γ S v (t + 7 * a + u) := by
  refine (ho.option (u := u) mode (fun _ => false) fun S' sub ok value hok hvalue eq =>
    hv S' sub ok _ hok hvalue.ofFn fun x => ?_).mono (by add_up)
  have := congrArg (Option.map List.ofFn) (eq x)
  simp only [optionBits, apply_ite (Option.map _), Option.map_some, Option.map_none, Option.map_map] at this
  exact Option.map_id'.symm.trans ((Option.map_congr fun y h => (ofFn_bits (length x y h)).symm).trans this)

/-- Bob's halves, from the bits `s`. -/
theorem Computes.halves {s : X → ℕ → Bool} (hs : Computes Γ S (fun x (i : Fin (8 * 46 * n + 8 * 46 * n)) => s x i) t)
    (mode : Γ.mode = .classical) :
    Computes Γ S (fun x => (readHalf (s x), readHalf fun i => s x (8 * 46 * n + i))) (t + 2 ^ 41) := by
  obtain ⟨g, hg, eq⟩ := straight_readHalf
  have both := hs.straight ((hg.comp (.free fun v i => v (i.castAdd _))).pair
      (hg.comp (.free fun v i => v (i.natAdd _))))
  simp only [← eq]
  exact both.mono (by omega)

namespace Test

theorem freshChallenge_eq (C₀ C₁ : Padded) (K : Message) (s : ℕ → Bool) : freshChallenge C₀ C₁ K s =
    ((makeSpaces C₀ C₁ (readHalf s) (readHalf fun k => s (8 * 46 * n + k)) K).map Spaces.encode).map
      (· ++ first (2176 + 512) fun k => s (8 * 46 * n + 8 * 46 * n + k)) := by
  rw [Option.map_map, freshChallenge, Function.comp_def]

theorem computes_body (mode : Γ.mode = .classical) {C : X → DualRows × DualRows} {J I : X → Finset (Fin n)}
    {K : X → Message} (hC : Computes Γ S C 0) (halves : Computes Γ S (fun x => (J x, I x)) t) (hK : Computes Γ S K 0)
    (hJ : ∀ x, (J x).card = half) (hI : ∀ x, (I x).card = half) :
    Computes Γ S (fun x => optionBits (8 * 10248668)
      ((makeSpaces (rowSpan (C x).1.1) (rowSpan (C x).2.1) (J x) (I x) (K x)).map Spaces.encode))
        (t + 280 * 9514 ^ 3) := by
  have input : Computes (β := EncryptionInput) Γ S
      (fun x => ⟨(((C x).1.1, (C x).2.1), (J x, I x), K x), (C x).1.2, (C x).2.2, hJ x, hI x⟩) t :=
    (((hC.free fun C => (C.1.1, C.2.1)).pair (halves.pair hK)).mono (t := t) (by omega)).same fun _ h => h
  exact input.straight straight_makeSpaces

/-- Compute the ciphertext without its tag, and go on. -/
theorem withBody (mode : Γ.mode = .classical) {C : X → DualRows × DualRows} {s : X → ℕ → Bool} {K : X → Message}
    {v : X → γ} (hC : Computes Γ S C 0) (hs : Computes Γ S (fun x (i : Fin (8 * 46 * n + 8 * 46 * n)) =>
      s x i) (2 ^ 40))
    (hK : Computes Γ S K 0)
    (hv : ∀ S', S ⊆ S' → ∀ (ok : X → Bool) body, Computes Γ S' ok 0 → Writes Γ S' body (8 * 10248668) 0 →
      (∀ x, (makeSpaces (rowSpan (C x).1.1) (rowSpan (C x).2.1) (readHalf (s x))
        (readHalf fun i => s x (8 * 46 * n + i))
        (K x)).map Spaces.encode = if ok x then some (body x) else none) → Computes Γ S' v (2 ^ 41)) :
    Computes Γ S v (290 * 9514 ^ 3) := by
  have spaces := computes_body mode hC (hs.halves mode) hK (fun _ => card_readHalf _) fun _ => card_readHalf _
  refine (spaces.optionString mode (fun x y h => ?_) hv).mono (by norm_num)
  obtain ⟨spaces, made, rfl⟩ := Option.map_eq_some_iff.1 h
  exact Spaces.length_encode (valid_of_makeSpaces (C x).1.2 (C x).2.2 (card_readHalf _) (card_readHalf _) made)

/-- Whether there is no answer, and its first `b` bits. -/
def answerBits (b : ℕ) (answer : Option (ℕ → Bool)) : Bool × (Fin b → Bool) :=
  (answer.isNone, fun j => answer.elim false (· j))

/-- Everything that is fixed before the runs. -/
structure Fixed (U : ℕ) where
  keys : Fin U → Key
  message : Index U → Message
  (H f fresh : Hash)

namespace Fixed
variable (d : Fixed U)

def sim : Simulation U := simulate (fun i => source (d.keys i)) d.message d.H d.f d.fresh

def entries : Fin (U * 2 ^ 33) → Bool := tableOf 33 fun i => entry d.sim.hash (d.keys i)

def messages : Fin (U * maxChallenges * 2 ^ 10) → Bool := tableOf 10 fun c => d.message (finProdFinEquiv.symm c)

end Fixed

/-- The reduction can evaluate its three hash functions, and has written its two tables. -/
structure Knows (Γ : Access X) (S : Set (X → F2)) (d : X → Fixed U) : Prop where
  few : U ≤ 2 ^ 32
  hash : Asks Γ S fun x => (d x).sim.hash
  f : Asks Γ S fun x => (d x).f
  fresh : Asks Γ S fun x => (d x).fresh
  entries : (fun x => padded (.ofFn (d x).entries)) ∈ Γ.tables
  messages : (fun x => padded (.ofFn (d x).messages)) ∈ Γ.tables

namespace Knows
variable {d : X → Fixed U} {i : X → Fin U} {j : X → Fin maxChallenges} {ct : X → List Bool}

theorem weaken (k : Knows Γ S d) (sub : S ⊆ S') : Knows Γ S' d :=
  { k with hash := k.hash.weaken sub, f := k.f.weaken sub, fresh := k.fresh.weaken sub }

variable (k : Knows Γ S d) (mode : Γ.mode = .classical) (hi : Computes Γ S i 0)
include k mode hi

theorem entry : Computes Γ S (fun x => entry (d x).sim.hash ((d x).keys (i x))) (2 ^ 40) :=
  (Computes.lookup (v := fun x i => Test.entry (d x).sim.hash ((d x).keys i)) mode k.entries len_entry
    (hi.string ((Straight.free fun i => i).binary_fin 32)) fun x =>
      number_binary ((i x).2.trans_le k.few)).mono (by omega)

theorem longId : Writes Γ S (fun x => longId (d x).sim.hash ((d x).sim.pk (i x))) 512 (2 ^ 40) := by
  have bits := (k.entry mode hi).free (·.1)
  dsimp only [Test.entry] at bits
  exact bits.writes _ fun _ => by simp [EKEM.longId]

theorem message (hj : Computes Γ S j 0) : Computes Γ S (fun x => (d x).message (i x, j x)) (2 ^ 17) := by
  refine ((Computes.lookup (v := fun x c => (d x).message (finProdFinEquiv.symm c))
    (i := fun x => finProdFinEquiv (i x, j x)) mode k.messages (by add_up)
    ((hj.string ((Straight.free fun j => j).binary_fin 32)).append
      (hi.string ((Straight.free fun i => i).binary_fin 32)))
    fun x => ?_).congr (by simp)).mono (by omega)
  rw [number_append, number_binary ((i x).2.trans_le k.few), number_binary ((j x).2.trans_eq maxChallenges_def),
    length_binary, ← maxChallenges_def]
  rfl

theorem challenge (hj : Computes Γ S j 0) (hb : b ≤ 2 ^ 30) :
    Computes Γ S (fun x => answerBits b (((d x).sim.challenge (i x, j x)).map padded)) (300 * 9514 ^ 3) := by
  have name : Writes Γ S (fun x => Index.name (i x, j x)) 64 0 :=
      (hi.string ((Straight.free fun i => i).binary_fin 32)).append
    (hj.string ((Straight.free fun j => j).binary_fin 32))
  refine ((((k.entry mode hi).free (·.2.2)).pair (k.message mode hi hj)).share (t := 290 * 9514 ^ 3)
    fun S₁ sub₁ given => ?_).mono (by omega)
  refine withBody mode (C := fun x => ((d x).keys (i x)).2) (K := fun x => (d x).message (i x, j x))
    (s := fun x => (d x).fresh (Index.name (i x, j x))) (given.free (·.1))
    ((k.fresh S₁ sub₁ _ 64 (by omega) (8 * 46 * n + 8 * 46 * n) (by add_up) (name.weaken sub₁)).mono (by add_up))
    (given.free (·.2))
    fun S₂ sub₂ ok body hok hbody eq => ?_
  have rest := ((k.fresh.first name (8 * 46 * n + 8 * 46 * n + (2176 + 512)) (by omega) (by add_up)).drop
    (8 * 46 * n + 8 * 46 * n)).weaken (sub₁.trans sub₂)
  refine ((hok.cond ((Computes.const false).pair ((hbody.append rest).bits b)) (.const (answerBits b none))).congr
    fun x => ?_).mono (by add_up)
  simp only [Fixed.sim, simulate, source]
  rw [drop_first, Nat.add_sub_cancel_left, freshChallenge_eq, eq x]
  cases ok x <;> simp [answerBits]

theorem decaps (hct : Writes Γ S ct a 0) (hb : b ≤ 2 ^ 30) :
    Computes Γ S (fun x (l : Fin b) => padded (flagged ((d x).sim.decaps (i x) (ct x))) l) (300 * 9514 ^ 3) := by
  obtain ⟨bits, extracted, hbits⟩ := k.f.extract (k.longId mode hi).keyId hct
  refine ((extracted.straight straight_decodeMessage).option (u := 2 ^ 40 +
    (2 ^ 40 + (0 + 2 ^ 30 + 290 * 9514 ^ 3))) mode 0
    fun S₁ sub₁ valid K hvalid hK decoded => ?_).mono (by add_up)
  refine ((k.entry mode hi).weaken sub₁).share fun S₂ sub₂ entry => ?_
  refine ((k.longId mode hi).weaken (sub₁.trans sub₂)).share fun S₃ sub₃ id => ?_
  refine ((hK.string straight_encodeMessage).weaken (sub₂.trans sub₃)).share fun S₄ sub₄ message => ?_
  have sub := sub₂.trans (sub₃.trans sub₄)
  have asks := k.hash.weaken (sub₁.trans sub)
  replace entry := entry.weaken (sub₃.trans sub₄)
  replace id := id.weaken sub₄
  refine withBody mode (entry.free (·.2.1.2)) (asks.coinBits id message) (hK.weaken sub)
    fun S₅ sub₅ ok body hok hbody eq => ?_
  refine ((hbody.append ((asks.tagOf id message).weaken sub₅)).share (t := 3 * 2 ^ 39) fun S₆ sub₆ again => ?_).mono
    (by omega)
  have sub' := sub₅.trans sub₆
  have accept := ((((hvalid.weaken sub).and (entry.free (·.2.1.1))).weaken sub').and (hok.weaken sub₆)).and
    ((hct.weaken (sub₁.trans (sub.trans sub'))).eq again)
  have key := (Writes.const [true]).append ((asks.weaken sub').sharedKey (id.weaken sub')
      (message.weaken sub') again (by omega))
  refine ((accept.cond (key.bits b) ((Writes.const [false]).bits b)).congr fun x => ?_).mono
    (by add_up)
  have encrypted : encrypt (d x).sim.hash ((d x).sim.pk (i x)) (K x) =
      if (Test.entry (d x).sim.hash ((d x).keys (i x))).2.1.1 then
        (if ok x then some (body x) else none).map (· ++ tagOf (d x).sim.hash ((d x).sim.pk (i x))
          (K x)) else none := by
    rw [← eq x]
    exact encrypt_eq _ ((d x).keys (i x)) _
  dsimp only at hbits
  rw [Simulation.decaps, show (d x).sim.f = (d x).f from rfl, ← hbits x, decoded x]
  cases valid x
  · rfl
  rw [ite_eq_left rfl, Option.bind_some, encrypted]
  cases (Test.entry (d x).sim.hash ((d x).keys (i x))).2.1.1
  · rfl
  cases ok x
  · rfl
  by_cases same : ct x = body x ++ tagOf (d x).sim.hash ((d x).sim.pk (i x)) (K x)
  · simp [← same, flagged]
  · simp [same, Ne.symm same, flagged]

end Knows
end Test
end EKEM
