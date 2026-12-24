import EKEM.Efficiency.Keys
import EKEM.Efficiency.Candidates
import EKEM.Costs.Test.Answers
import EKEM.Scheme.Sizes

/-! # Encapsulation and decapsulation, given a valid key -/

noncomputable section
namespace EKEM
open Complexity Test
set_option synthInstance.maxSize 2048

variable {X : Type} {Γ : Access X} {S : Set (X → F2)} {pk : X → ValidKey} {K : X → Message} {a b t : ℕ}

theorem optionBits_ite (b : ℕ) (ok : Bool) (x : List Bool) :
    optionBits b (if ok then some x else none) = if ok then some fun i : Fin b => padded x i else none := by
  cases ok <;> rfl

theorem Writes.unless_aborted {ok : X → Bool} {f : X → List Bool} {s : ℕ} (hf : Writes Γ S f a t)
    (hok : Computes Γ S ok s)
    (b : ℕ) : Computes Γ S (fun x => optionBits b (if ok x then some (f x) else none)) (s + t + 15 * (1 + b)) :=
  ((hok.cond ((hf.bits b).free some) (.const none)).congr fun _ => (optionBits_ite ..).symm).mono (by add_up)

variable (mode : Γ.mode = .classical)
include mode

/-- Compute a ciphertext and its shared key, and go on. -/
theorem withEncryption {β : Type} [Bits β] {v : X → β} (hpk : Computes Γ S pk 0) (hK : Computes Γ S K 0)
    (id : Writes Γ S (fun x => longId (Γ.hash x) (pk x).1) 512 0)
    (hv : ∀ S', S ⊆ S' → ∀ (ok : X → Bool) ct, Computes Γ S' ok 5 → Writes Γ S' ct (8 * 10248940) 0 →
      Writes Γ S' (fun x => sharedKey (Γ.hash x) (pk x).1 (K x) (ct x)) 512 (2 ^ 30 + 2 ^ 40) →
      (∀ x, encrypt (Γ.hash x) (pk x).1 (K x) = if ok x then some (ct x) else none) → Computes Γ S' v (3 * 2 ^ 39)) :
    Computes Γ S v (2 ^ 49) := by
  have seed := (hpk.free fun pk (i : Fin 512) => padded pk.1.seed i).first.congr fun x =>
      first_padded (pk x).2.length_seed
  have message := hK.string straight_encodeMessage
  have input := Straight.free fun p : (Bool × Skew) × ValidKey => p
  have codes := ((computes_firstCode mode Asks.self seed).pair hpk).straight ((input.then_free (·.1.1)).pair
    ((straight_rows.comp (input.then_free (·.1.2))).pair
      (straight_rows.comp (straight_secondCode.comp (input.then_free (·.2))))))
  have coins := message.share fun S' sub hK => Asks.self.coinBits (id.weaken sub) hK
  refine ((codes.pair coins).share fun S₁ sub₁ codes =>
    withBody mode (s := fun x => stream (Γ.hash x) 3 (keyId (Γ.hash x) (pk x).1 ++ encodeMessage (K x)))
      (codes.free (·.1.2)) ((codes.free (·.2)).mono (Nat.zero_le _)) (hK.weaken sub₁)
      fun S₂ sub₂ ok body hok hbody eq => ?_).mono (by omega)
  have sub := sub₁.trans sub₂
  refine ((hbody.append (Asks.self.tagOf (id.weaken sub) (message.weaken sub))).share fun S₃ sub₃ ct =>
    hv S₃ (sub.trans sub₃) _ _ ((((codes.free (·.1.1)).weaken sub₂).and hok).weaken sub₃) (ct.cast (by omega) le_rfl)
      ((Asks.self.sharedKey (id.weaken (sub.trans sub₃))
        (message.weaken (sub.trans sub₃)) ct (by omega)).cast rfl (by omega))
      fun x => ?_).mono (by omega)
  have := congrArg (Option.map (· ++ tagOf (Γ.hash x) (pk x).1 (K x))) (eq x)
  rw [span_rows (secondCode _), apply_ite (Option.map _), Option.map_map, Option.map_eq_bind] at this
  rw [encrypt, expand_eq]
  dsimp only
  cases (firstCode (Γ.hash x) (pk x).1.seed).1
  exacts [rfl, this]

/-- The first of some optional messages that has a given tag. -/
theorem computes_find {ι : Type} [Finite ι] {c : X → ι → Option Message} {tag : X → List Bool} (hc : Computes Γ S c 0)
    (id : Writes Γ S (fun x => longId (Γ.hash x) (pk x).1) 512 0) (hTag : Writes Γ S tag 2176 0) (l : List ι) :
    Computes Γ S (fun x => (l.filterMap (c x)).find? fun K => tagOf (Γ.hash x) (pk x).1 K = tag x)
      (l.length * 2 ^ 31) := by
  induction l with
  | nil => exact (Computes.const none).mono (Nat.zero_le _)
  | cons i l ih =>
    have one := hc.free (· i)
    have right := (Asks.self.tagOf id ((one.straight (straight_getD 0)).string straight_encodeMessage)).eq hTag
    refine ((((one.free Option.isSome).and right).cond one ih).congr fun x => ?_).mono (by add_up [List.length_cons])
    rcases eq : c x i with _ | K
    · simp [eq]
    · by_cases h : tagOf (Γ.hash x) (pk x).1 K = tag x <;> simp [eq, h]

omit mode in
/-- The candidates of a valid ciphertext. On other strings the result does not matter. -/
theorem exists_candidates : ∃ g : (Fin (8 * 10248940) → Bool) × (Block →ₗ[F] Block) → Fin 16 → Option Message,
    Straight g (2 ^ 57) ∧ ∀ p spaces tag, decodeCiphertext (.ofFn p.1) = some (spaces, tag) →
      g p = fun X : Fin 16 => spaces.candidate p.2 X := by
  generalize 8 * 10248940 = length
  let Valid (p : (Fin length → Bool) × (Block →ₗ[F] Block)) := (decodeCiphertext (.ofFn p.1)).isSome = true
  choose decoded isDecoded using fun p : Subtype Valid => Option.isSome_iff_exists.1 p.2
  have spec (p : Subtype Valid) := decodeCiphertext_eq_some.1 (isDecoded p)
  have body := (((Straight.free fun p : Subtype Valid => p.1.1).ofFn.congr fun p => (spec p).2.2.symm).split
    fun p => Spaces.length_encode (spec p).1).1
  have all := straight_candidates ((straight_readSpaces (fun p => (spec p).1) body).pair (.free (·.1.2)))
  obtain ⟨g, cost, eq⟩ := ((Straight.pi fun q : Fin 16 × Fin κ =>
    (Straight.free fun c : Fin 16 → Option Message => (c q.1).isSome).pair
      (((Straight.free fun c : Fin 16 → Option Message => c q.1).getD 0).then_free (· q.2))).comp all).exists_extension
  let i : Fin κ := ⟨0, by add_up⟩
  have pack := Straight.vector fun X : Fin 16 =>
    ((Straight.free fun v : Fin 16 × Fin κ → Bool × F => (v (X, i)).1).small (· = true)).ite
      (.free fun v => some fun j => (v (X, j)).2) (.const none)
  refine ⟨_, (pack.comp cost).mono (by add_up), fun p spaces tag h => funext fun X => ?_⟩
  have valid : Valid p := Option.isSome_iff_exists.2 ⟨_, h⟩
  simp only [eq ⟨p, valid⟩, Option.some.inj ((isDecoded ⟨p, valid⟩).symm.trans h)]
  cases spaces.candidate p.2 X <;> rfl

omit mode in
theorem isSome_decode_of_encrypt {H : Hash} {pk : PublicKey} {K ct} (valid : pk.Valid) (h : encrypt H pk K = some ct) :
    (decodeCiphertext ct).isSome := by
  obtain ⟨spaces, valid, eq⟩ := exists_spaces_of_encrypt valid h
  rw [← eq, decodeCiphertext_encode valid (by rw [tagOf, length_first]), Option.isSome_some]

theorem computes_decaps {a : X → Block →ₗ[F] Block} {ct : X → List Bool} (hpk : Computes Γ S pk 0)
    (ha : Computes Γ S a 0)
    (id : Writes Γ S (fun x => longId (Γ.hash x) (pk x).1) 512 0) (hct : Writes Γ S ct (8 * 10248940) 0) :
    Computes Γ S (fun x => optionBits 512 (decaps (Γ.hash x) ⟨(pk x).1, a x⟩ (ct x))) (2 ^ 57 + 2 ^ 50) := by
  obtain ⟨g, cost, spec⟩ := exists_candidates
  have found := (((hct.bits _).pair ha).straight cost).share fun S' sub hc =>
    computes_find mode hc (id.weaken sub) (((hct.drop (8 * 10248668)).weaken sub).cast (by omega) le_rfl)
      (List.finRange 16).tail
  refine (found.option mode 0 fun S₁ sub₁ some K hsome hK found =>
    withEncryption mode (hpk.weaken sub₁) hK (id.weaken sub₁) fun S₂ sub₂ ok again hok hagain key eq =>
    ((key.unless_aborted ((hsome.weaken sub₂).and (hok.and (hagain.eq (hct.weaken (sub₁.trans sub₂))))) 512).congr
      fun x => congrArg _ ?_).mono (by omega)).mono (by add_up [List.length_tail, List.length_finRange])
  rcases decoded : decodeCiphertext (ct x) with _ | ⟨spaces, tag⟩
  · rw [decaps, decoded]
    refine ite_eq_right fun h => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [h.2.2, decoded] using isSome_decode_of_encrypt (pk x).2 ((eq x).trans (ite_eq_left h.2.1))
  obtain ⟨valid, -, whole⟩ := decodeCiphertext_eq_some.1 decoded
  have first := found x
  rw [spec _ spaces tag (by rwa [← first_eq_ofFn, first_padded (hct.length x)]),
    show (ct x).drop (8 * 10248668) = tag from whole ▸ List.drop_left' (Spaces.length_encode valid)] at first
  have same : spaces.candidates (a x) = (List.finRange 16).tail.filterMap fun X => spaces.candidate (a x) X.val := by
    rw [Spaces.candidates, show List.range' 1 15 =
      (List.finRange 16).tail.map Fin.val by decide, List.filterMap_map]; rfl
  simp only [decaps, decoded, Option.bind_eq_bind, Option.bind_some, same, first]
  cases some x
  · rfl
  · by_cases h : again x = ct x <;> simp [eq, h]

end EKEM
