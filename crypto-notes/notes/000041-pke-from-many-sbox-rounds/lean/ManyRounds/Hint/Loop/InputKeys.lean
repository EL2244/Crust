import Foundations.Bits.Field
import ManyRounds.Hint.Loop.Sharing

/-! # Input keys for the answers

We encrypt the private note of each question under its seed. Then the receiver, who has the seeds of the answers yes,
obtains one key for each question: the key for its true answer. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace ManyRounds.Loop
open Pke Finset Function Classical

/-- A way to send one of two keys for each question, with seeds of n bits, in size T and at the security level E. -/
structure KeyTransfer (Q Key : Type) [Fintype Q] [Bits Key] (n T E : ℕ) where
  (Coins Message : Space)
  send : (Q → F2 → Key) × (Q → V n) × Count Q × Coins → Message
  receive : Message × (Q → F2) × (Q → V n) → Q → Key
  short : len Coins ≤ T ∧ len Message ≤ T
  send_size : HasCirc send T
  receive_size : HasCirc receive T
  correct : ∀ keys k ζ ξ, receive (send (keys, k, unary ζ, ξ), ζ, onYes ζ k 0) = fun e => keys e (ζ e)
  /-- If the seeds of the answers no are uniform, then the false keys are hidden. -/
  hides : ∀ keys keys' k ζ, (∀ e, keys e (ζ e) = keys' e (ζ e)) →
    (law fun p : (Q → V n) × Coins => send (keys, onYes ζ k p.1, unary ζ, p.2)) ≈[2 ^ E, T / 2 ^ E]
      law fun p : (Q → V n) × Coins => send (keys', onYes ζ k p.1, unary ζ, p.2)

variable {Q : Type} [Fintype Q] {n T E s : ℕ} {ε : ℝ}

section Encryption
variable {A : Type} [Bits A] [AddCommGroup A] [LinearBits A] {G : V n → A}

def encrypt (G : V n → A) (k : Q → V n) (notes : A × (Q → A)) : A × (Q → A) := (notes.1, fun e => notes.2 e + G (k e))

omit [Fintype Q] in
theorem encrypt_encrypt (ζ : Q → F2) (k : Q → V n) (notes : A × (Q → A)) :
    SameOnYes ζ (encrypt G (onYes ζ k 0) (encrypt G k notes)) notes :=
  ⟨rfl, fun e yes => by simp only [encrypt, onYes, yes, ite_true, LinearBits.add_add_cancel_right]⟩

theorem encrypt_size (circuit : HasCirc G s) :
    HasCirc (fun p : (Q → V n) × A × (Q → A) => encrypt G p.1 p.2) (0 + Fintype.card Q * (0 + s + len A)) :=
  HasCirc.prodMk (IsProj.hasCirc (by fun_prop)) (HasCirc.pi_const fun e =>
    HasCirc.add (IsProj.hasCirc (by fun_prop)) (circuit.comp_proj (by fun_prop)))

theorem encrypt_hides [Finite A] (secure : Pseudorandom s ε G) {ζ : Q → F2} (k : Q → V n) {notes notes' : A × (Q → A)}
    (same : SameOnYes ζ notes notes') :
    (law fun k' => encrypt G (onYes ζ k k') notes) ≈[s, Fintype.card Q * ε + Fintype.card Q * ε]
      law fun k' => encrypt G (onYes ζ k k') notes' := by
  have ideal (x : A × (Q → A)) (same : SameOnYes ζ x notes') :
      (law fun k' => encrypt G (onYes ζ k k') x) ≈[s, Fintype.card Q * ε]
        law fun U : Q → A => (notes'.1, fun e => if ζ e = 1 then notes'.2 e + G (k e) else U e) := by
    have real (k' : Q → V n) : encrypt G (onYes ζ k k') x =
        (notes'.1, fun e => if ζ e = 1 then notes'.2 e + G (k e) else x.2 e + G (k' e)) := by
      refine Prod.ext same.1 (funext fun e => ?_)
      by_cases yes : ζ e = 1
      · simp only [encrypt, onYes, yes, ite_true, same.2 e yes]
      · simp only [encrypt, onYes, yes, ite_false]
    have := Indist.map_proj (Pseudorandom.pi (G := fun e k => x.2 e + G k) fun e => secure.const_add (x.2 e))
      (f := fun U : Q → A => (notes'.1, fun e => if ζ e = 1 then notes'.2 e + G (k e) else U e)) (by fun_prop)
    rw [law_map, unif_map] at this
    rwa [law_congr real]
  exact (ideal notes same).trans (ideal notes' ⟨rfl, fun _ _ => rfl⟩).symm

end Encryption

/-- The transfer, for keys that are strings of field elements. -/
theorem exists_fieldTransfer {K B : Type} [Field K] [Bits K] [LinearBits K] [Finite K] [Fintype B] (point : Option Q ↪ K)
    (two : 2 ≤ T) (hQ : Fintype.card Q ≤ T) (hB : Fintype.card B ≤ T) (hK : len K ≤ T) (hn : n ≤ T)
    (generators : HasGenerators n E) (level : T ^ 3 ≤ 2 ^ E) : Nonempty (KeyTransfer Q (B → K) n (T ^ 22) E) := by
  have note : len (Note K Q B) ≤ T ^ 3 := by simp only [len_fun]; monomial_bound two
  have notes : len (Notes K Q B) ≤ T ^ 5 := by simp only [len_prod, len_fun]; monomial_bound two
  have coins : len (Coefficients K Q B) ≤ T ^ 4 := by simp only [len_fun, Fintype.card_fin]; monomial_bound two
  have input : len ((Q → F2 → B → K) × Coefficients K Q B) ≤ T ^ 6 := by
    simp only [len_prod, len_fun, Fintype.card_fin, ZMod.card]; monomial_bound two
  obtain ⟨G, circuit, secure⟩ := exists_generator (Note K Q B) generators (note.trans level)
  let Input := (Q → F2 → B → K) × (Q → V n) × Count Q × Coefficients K Q B
  -- The sender prepares shares for every weight, and selects those for the true one.
  let write (p : Input) : Notes K Q B := ∑ w, if p.2.2.1 w = 1 then share point w p.1 p.2.2.2 else 0
  have write_eq (keys k ζ ρ) : write (keys, k, unary ζ, ρ) = share point (weight ζ) keys ρ := by
    simp only [write, unary_eq_one, sum_ite_eq, mem_univ, ite_true]
  have write_size : HasCirc write (T ^ 18) := by
    refine (HasCirc.sum univ fun w _ => HasCirc.ite (c := fun p : Input => p.2.2.1 w)
      (IsProj.hasCirc (s := 0) (by fun_prop))
      ((share_isAffine point w).hasCirc.comp_proj (f := fun p : Input => (p.1, p.2.2.2)) (by fun_prop))
      ((IsProj.const 0).hasCirc (s := 0))).mono ?_
    rw [card_univ, Fintype.card_fin]
    monomial_bound two
  have send_size : HasCirc (fun p : Input => encrypt G p.2.1 (write p)) (T ^ 22) :=
    ((encrypt_size circuit).comp₂ (IsProj.hasCirc (s := 0) (by fun_prop)) write_size).mono (by monomial_bound two)
  have receive_size :
      HasCirc (fun p : Notes K Q B × (Q → F2) × (Q → V n) => combine point p.2.1 (encrypt G p.2.2 p.1)) (T ^ 22) :=
    ((combine_size point two hQ hB hK).comp₂ (IsProj.hasCirc (s := 0) (by fun_prop)) ((encrypt_size circuit).comp₂
      (IsProj.hasCirc (s := 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop)))).mono (by monomial_bound two)
  have short : len (Coefficients K Q B) ≤ T ^ 22 ∧ len (Notes K Q B) ≤ T ^ 22 := by constructor <;> monomial_bound two
  have error : Fintype.card Q * (1 / 2 ^ E : ℝ) + Fintype.card Q * (1 / 2 ^ E) ≤ (T ^ 22 : ℕ) / 2 ^ E := by
    have : Fintype.card Q + Fintype.card Q ≤ T ^ 22 := by monomial_bound two
    rw [← add_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
  refine ⟨⟨Coefficients K Q B⟩, ⟨Notes K Q B⟩, _, _, short, send_size, receive_size, fun keys k ζ ρ => ?_,
    fun keys keys' k ζ agree => ?_⟩
  · refine combine_share (point := point) (ρ := ρ) ?_
    rw [← write_eq keys k ζ ρ]
    exact encrypt_encrypt (G := G) ζ k _
  · obtain ⟨δ, same⟩ := share_hides (point := point) agree
    show (law fun p : (Q → V n) × Coefficients K Q B =>
        encrypt G (onYes ζ k p.1) (write (keys, onYes ζ k p.1, unary ζ, p.2)))
      ≈[2 ^ E, _] law fun p : (Q → V n) × Coefficients K Q B =>
        encrypt G (onYes ζ k p.1) (write (keys', onYes ζ k p.1, unary ζ, p.2))
    simp only [write_eq]
    rw [← law_comp_snd (e := fun (_ : Q → V n) ρ => ρ + δ) (fun _ => law_add_right δ)
      fun p => encrypt G (onYes ζ k p.1) (share point (weight ζ) keys' p.2)]
    exact Indist.law_prod' fun ρ => (encrypt_hides secure k (same ρ)).mono le_rfl error

/-- Any other key is sent as a string of the field elements 0 and 1. -/
theorem exists_keyTransfer (Key : Type) [Bits Key] [AddCommGroup Key] [LinearBits Key] (two : 2 ≤ T)
    (hQ : Fintype.card Q ≤ T) (hKey : len Key ≤ T) (hn : n ≤ T) (generators : HasGenerators n E) (level : T ^ 3 ≤ 2 ^ E) :
    Nonempty (KeyTransfer Q Key n (T ^ 24) E) := by
  obtain ⟨K⟩ := exists_binField (h := T) (by omega)
  obtain ⟨i, one⟩ := K.exists_bit_one
  obtain ⟨point⟩ : Nonempty (Option Q ↪ K) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, K.card]; exact lt_of_le_of_lt hQ Nat.lt_two_pow_self)
  obtain ⟨X⟩ := exists_fieldTransfer (B := Idx Key) point two hQ (card_idx.trans_le hKey) K.len_eq.le hn generators level
  let encode (keys : Q → F2 → Key) : Q → F2 → Idx Key → K := fun e v b => if bit b (keys e v) = 1 then 1 else 0
  let decode (y : Q → Idx Key → K) : Q → Key := fun e => ofBits Key id fun b => bit i (y e b)
  have encode_size : HasCirc encode (T ^ 6) := by
    refine (IsShift.pi fun e => IsShift.pi fun v => IsShift.pi fun b =>
      (IsShift.of_F2 fun c => if c = 1 then (1 : K) else 0).comp
        (IsProj.isShift (f := fun keys : Q → F2 → Key => bit b (keys e v)) (by fun_prop))).hasCirc.mono ?_
    simp only [len_fun, ZMod.card, card_idx, K.len_eq]
    monomial_bound two
  have decode_proj : IsProj decode := IsProj.pi fun e => (isProj_ofBits id).comp (by fun_prop)
  have grow : T ^ 22 ≤ T ^ 24 := by monomial_bound two
  refine ⟨X.Coins, X.Message, fun p => X.send (encode p.1, p.2), fun p => decode (X.receive p),
    ⟨X.short.1.trans grow, X.short.2.trans grow⟩, ?_, (decode_proj.comp_circ X.receive_size).mono grow,
    fun keys k ζ ξ => ?_, fun keys keys' k ζ agree => ?_⟩
  · exact (X.send_size.comp ((encode_size.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0)))).mono
      (by clear grow; monomial_bound two)
  · refine (congrArg decode (X.correct (encode keys) k ζ ξ)).trans (funext fun e => ?_)
    refine (congrArg (ofBits Key id) (funext fun b => ?_)).trans (ofBits_bits _)
    rcases F2.eq_zero_or_one (bit b (keys e (ζ e))) with h | h <;> simp [encode, bits, h, one, bit_zero]
  · exact (X.hides (encode keys) (encode keys') k ζ fun e => by simp only [encode, agree e]).mono le_rfl
      (div_le_div_of_nonneg_right (by exact_mod_cast grow) (by positivity))

end ManyRounds.Loop
