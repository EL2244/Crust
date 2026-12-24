import PerfectCorrectness.Oracle.Base
import PerfectCorrectness.Oracle.Scheme
import PerfectCorrectness.Sanity.OracleCircuits

/-!
# Before the gaps and the changes, the oracle has the primitives that Theorem 5.1(b) rules out

So each of these relativized notions can be met by algorithms that use their oracle, with no assumption.
-/

noncomputable section
namespace PerfectCorrectness.Separation
open Complexity Cryptography Filter Oracle Shared

/-- Gaps that remove nothing. -/
def noGaps : Gaps where
  start j := Nat.rec 1 (fun _ m => hintLevel m) j
  stop j := Nat.rec 1 (fun _ m => hintLevel m) j
  start_pos j := by
    cases j
    exacts [one_pos, Nat.pow_pos (Nat.two_pow_pos _)]
  start_le_stop _ := le_rfl
  stop_le _ := Nat.lt_two_pow_self.le
  sparse _ := le_rfl

/-- Every level holds an ideal key exchange, and encryption with it resists circuits of exponential size. -/
structure Unspoiled (O : Oracle) : Prop where
  ideal : ∀ n, ∃ H, interface O n = exchange H
  injective : ∀ n, Function.Injective fun s => (interface O n (false, s, 0)).1
  hides : AtSize (2 ^ ·) fun n S ε =>
    IndistWith O.gates S ε ((scheme (interface O n)).view fun _ => 0) ((scheme (interface O n)).view fun _ => 1)

theorem exists_unspoiled : ∃ O, Unspoiled O := by
  obtain ⟨O, base, -⟩ := exists_base noGaps default
  have active (n : ℕ) : noGaps.Active n := fun _ h => h
  refine ⟨O, fun n => base.ideal n (active n), fun n => base.injective n (active n),
    (eventually_ge_atTop 5).mono fun n large => ?_⟩
  have room : 4 * 2 ^ n ≤ 4 ^ n :=
    (Nat.mul_le_mul_right _ (le_trans (by decide) (Nat.pow_le_pow_right two_pos large))).trans (mul_pow 2 2 n).ge
  have pos := Nat.two_pow_pos n
  refine (indist_view _ (base.resists n large (active n) O (2 ^ n + 1) (by omega) ⟨∅, by simp, by simp⟩)).mono le_rfl ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 pos), one_mul]
  exact_mod_cast (by omega : 2 * 2 * 2 ^ n ≤ 4 ^ n)

/-- Each party sends its public value. -/
def exchangeProtocol (O : Oracle) (n : ℕ) : Protocol (Secret n) (Secret n) (Public n) F2 where
  secretA := unif _
  secretB := unif _
  messages := 2
  sayA a _ := (interface O n (false, a, 0)).1
  sayB b _ := (interface O n (true, b, 0)).1
  keyA a t := (interface O n (false, a, t.getD 1 0)).2
  keyB b t := (interface O n (true, b, t.getD 0 0)).2

/-- The public value of the secret with which `x` begins, followed by the rest of `x`. -/
def publicValue (O : Oracle) (n : ℕ) (x : Str n) : Str (64 * (n / 32) + n) :=
  Fin.append (interface O (n / 32) (false, resize _ _ x, 0)).1 (overwrite (0 : Secret (n / 32)) x)

/-- Decrypt with a guessed secret key, if it fits the public key. -/
def tryKey (O : Oracle) (ℓ : ℕ) (p : Secret ℓ × Public ℓ × Str (64 * ℓ + 1)) : F2 :=
  if (interface O ℓ (false, p.1, 0)).1 = p.2.1 then p.2.2 0 - (interface O ℓ (false, p.1, Fin.tail p.2.2)).2 else 0

theorem polyTimeWith_tryKey (O : Oracle) :
    PolyTimeWith O fun p : Σ ℓ, Secret ℓ × Public ℓ × Str (64 * ℓ + 1) => tryKey O p.1 p.2 := by
  have input : PTime (ext enc fun ℓ => Secret ℓ × Public ℓ × Str (64 * ℓ + 1)) fun p => p.2 := .var
  have compare {γ : Type} {e : γ → Tree} {m : γ → ℕ} {y y' : ∀ c, Str (m c)} {b b' : γ → F2} (hy : PTime e y)
      (hy' : PTime e y') (hb : PTime e b) (hb' : PTime e b') : PTime e fun c => if y c = y' c then b c - b' c else 0 := by
    ptime
  have first : PTime (ext enc fun ℓ => Secret ℓ × Public ℓ × Str (64 * ℓ + 1)) fun p => p.2.2.2 0 := by ptime
  have own := computes_public (O := O) false input.fst
  have key := computes_interface (O := O) false input.fst input.snd.snd.finTail
  exact OTime.polyTimeWith <| (own.pair (key.pair (.of_ptime (input.snd.fst.pair first)))).post
    fun _ h => compare h.fst h.snd.snd.fst h.snd.snd.snd h.snd.fst.snd

theorem hasCircWith_tryKey (O : Oracle) : ∃ c, ∀ᶠ ℓ in atTop, HasCircWith O.gates (tryKey O ℓ) (ℓ ^ c) :=
  hasCircWith_of_polyTimeWith (X := fun ℓ => Secret ℓ × Public ℓ × Str (64 * ℓ + 1)) (shape := fun ℓ => ℓ)
    (polyTimeWith_tryKey O) PTime.self.size fun e h => by
    have hℓ : PTime e fun ℓ => ℓ := h
    exact ⟨by ptime, by ptime⟩

namespace Unspoiled
variable {O : Oracle} (h : Unspoiled O)
include h

theorem hides_polynomially : Polynomially fun n S ε =>
    IndistWith O.gates S ε ((scheme (interface O n)).view fun _ => 0) ((scheme (interface O n)).view fun _ => 1) :=
  Level.of_exponential h.hides fun _ _ _ _ _ secure => secure.mono

/-- The key is a function of the two public values. -/
theorem key_eq {n : ℕ} {p p' : Secret n × Secret n} (same : (interface O n).seen p = (interface O n).seen p') :
    (interface O n).key p = (interface O n).key p' := by
  obtain ⟨H, ideal⟩ := h.ideal n
  simp only [ideal, Interface.seen, Interface.key, exchange, Prod.mk.injEq] at same ⊢
  simp [same.1, same.2]

theorem hasEncryption : O.HasEncryption (fun _ => 0) Polynomially ∧ O.HasEncryption (fun _ => 0) (AtSize (2 ^ ·)) := by
  obtain ⟨gen, enc, dec⟩ := efficient_scheme (O := O) (ℓ := fun n => n) (.of_ptime .self)
  have correct : ∀ᶠ n in atTop, (scheme (interface O n)).Correct 0 := .of_forall fun n => by
    obtain ⟨H, ideal⟩ := h.ideal n
    refine (correct_scheme _ H).mono ?_
    rw [← ideal]
    simp [damage]
  exact ⟨⟨_, _, _, _, gen, enc, dec, correct, h.hides_polynomially⟩, _, _, _, _, gen, enc, dec, correct, h.hides⟩

/-- Send a public key and a ciphertext. -/
theorem hasCommitment : O.HasCommitment := by
  let commit (n : ℕ) (x : F2) (k : Str (32 * n + 32 * n)) : Str (64 * n + (64 * n + 1)) :=
    Fin.append ((interface O n).seen (left k, right k)).1
      (Fin.cons ((interface O n).key (left k, right k) + x) ((interface O n).seen (left k, right k)).2)
  have halves (n : ℕ) : (law fun k : Str (32 * n + 32 * n) => (left k, right k)) = unif (Secret n × Secret n) :=
    law_bijective (Fin.appendEquiv _ _).symm.bijective
  have view (n x) : law (commit n x) = ((scheme (interface O n)).view fun _ => x).map fun v => Fin.append v.1 v.2 := by
    rw [view_scheme, law_map, ← law_comp (halves n)]
  refine ⟨_, _, commit, OTime.polyTimeWith (Computes.of_ptime (O := O) (by ptime)), ?_, .of_forall fun n k k' same => ?_,
    h.hides_polynomially.imp (.of_forall fun n S ε secure => ?_)⟩
  · let e := ext enc fun n => F2 × Str (32 * n + 32 * n)
    have hn : PTime e fun p => p.1 := PTree.self.fst
    have input : PTime e fun p => p.2 := .var
    have pk := computes_public (O := O) false (PTime.left (by ptime) input.snd)
    have text := Oracle.Efficient.call (efficient_enc (O := O) (ℓ := fun n => n))
      ((Computes.of_ptime hn).sigma (X := fun n => Public n × F2) (pk.pair (.of_ptime input.fst)))
      (.of_ptime (PTime.right (by ptime) (by ptime) input.snd))
    exact Computes.efficient ((pk.pair text).post fun _ h => h.fst.finAppend h.snd)
  · have first := congrArg left same
    have second := congrArg right same
    simp only [commit, left_append, right_append, Fin.cons_inj] at first second
    have key := h.key_eq (Prod.ext first second.2)
    simpa [key] using second.1
  · rw [view, view]
    exact secure.map_proj (by fun_prop)

theorem hasPerfectKeyAgreement : O.HasPerfectKeyAgreement := by
  have agree (n a b) : (exchangeProtocol O n).keyA a ((exchangeProtocol O n).transcript a b) =
      (exchangeProtocol O n).keyB b ((exchangeProtocol O n).transcript a b) := by
    obtain ⟨H, ideal⟩ := h.ideal n
    simp [exchangeProtocol, Protocol.transcript, Protocol.history, Protocol.next, ideal, exchange]
  have secret : O.Samplable fun n => unif (Secret n) :=
    ⟨fun n => 32 * n, fun _ r => r, OTime.polyTimeWith (Computes.of_ptime (O := O) (by ptime)),
      Computes.efficient (.of_ptime .var), fun _ => rfl⟩
  have input : PTime (ext enc fun n => Secret n × List (Public n)) fun p => p.2 := .var
  have hn := ptime_level input.fst
  have say (side : Bool) : O.Efficient fun n (p : Secret n × List (Public n)) => (interface O n (side, p.1, 0)).1 :=
    Computes.efficient (computes_public side input.fst)
  have key (side : Bool) (i : ℕ) :
      O.Efficient fun n (p : Secret n × List (Public n)) => (interface O n (side, p.1, p.2.getD i 0)).2 :=
    Computes.efficient ((computes_interface side input.fst (input.snd.getD (.const i) (by ptime))).post fun _ => PTime.snd)
  refine ⟨_, _, _, exchangeProtocol O, secret, secret, OTime.polyTimeWith (Computes.of_ptime (O := O) (.const 2)),
    say false, say true, key false 1, key true 0, .of_forall fun n => ?_,
    h.hides_polynomially.imp (.of_forall fun n S ε secure => ?_)⟩
  · simp [Protocol.error, agree]
  -- The key is the first bit of an encryption of 0, and a uniform bit is that of an encryption of a uniform bit.
  let read (v : Public n × Str (64 * n + 1)) : (Fin 2 → Public n) × F2 := (![v.1, Fin.tail v.2], v.2 0)
  have wiring : IsProj read := by fun_prop
  have masked (x : F2) : ((scheme (interface O n)).view fun _ => x).map read =
      (exchangeProtocol O n).session.map fun v => (v.1, v.2 + x) := by
    have view (a b) : (exchangeProtocol O n).view a b = ![_, _] := (List.ofFn_inj.1 rfl)
    rw [view_scheme, law_map, law_prod]
    simp only [Protocol.session, agree, view]
    rfl
  have close (x : F2) : IndistWith O.gates S ε (exchangeProtocol O n).session
      ((exchangeProtocol O n).session.map fun v => (v.1, v.2 + x)) := by
    obtain rfl | rfl := F2.eq_zero_or_one x
    · simpa using (IndistWith.refl _).mono le_rfl secure.nonneg
    · have flipped := secure.map_proj wiring
      simp only [masked, add_zero] at flipped
      exact flipped
  have mixed := IndistWith.bind (unif F2) close
  refine (congrArg₂ (IndistWith _ _ _) (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)).mp mixed
  · simp
  · simp only [Law.ex_bind, Law.ex_map, Law.ex_prod]
    rw [Law.ex_comm]
    exact Law.ex_congr _ fun v => congrArg (·.ex fun x => φ (v.1, x)) (law_add_left v.2)

/-- Whoever inverts `publicValue` finds secret keys. -/
theorem hasInjectiveOneWayFunction : O.HasInjectiveOneWayFunction := by
  have le (n : ℕ) : 32 * (n / 32) ≤ n := Nat.mul_div_le n 32
  have first {n : ℕ} {x x' : Str n} (same : publicValue O n x = publicValue O n x') : resize _ _ x = resize _ _ x' :=
    h.injective (n / 32) (by simpa [publicValue] using congrArg left same)
  obtain ⟨c, circuit⟩ := hasCircWith_tryKey O
  have large : ∀ᶠ n : ℕ in atTop, n ≤ (n / 32) ^ 2 := (eventually_ge_atTop (32 * 33)).mono fun n _ => by
    have : 33 * (n / 32) ≤ n / 32 * (n / 32) := Nat.mul_le_mul_right _ (by omega)
    rw [sq]
    omega
  refine ⟨_, publicValue O, ?_, .of_forall fun n x x' same => funext fun i => ?_,
    Polynomially.of_reduces (Level.comp h.hides_polynomially (fun _ _ _ _ _ secure => secure.mono) large) <|
      .linear (fun _ _ _ _ _ secure => secure.mono) (fun _ _ _ _ _ secure le le' A hA => (secure A (hA.mono le)).trans le')
        (.const 1) (PolyBounded.id.pow c) (.const 1) ?_⟩
  · have input : PTime (ext enc Str) fun p => p.2 := .var
    have rest : PTime (ext enc Str) fun p => overwrite (0 : Secret (p.1 / 32)) p.2 := by unfold overwrite; ptime
    exact Computes.efficient <| ((computes_public false (ptime_resize (by ptime) (by ptime) input)).pair
      (.of_ptime rest)).post fun _ h => h.fst.finAppend h.snd
  · by_cases early : i.1 < 32 * (n / 32)
    · simpa [resize_apply] using congrFun (first same) ⟨i, early⟩
    · simpa [publicValue, overwrite, early] using congrFun (congrArg right same) i
  filter_upwards [(tendsto_of_le_pow large).eventually circuit] with n circuit S ε _ secure A hA
  have uniform := law_of_surjective (AddMonoidHom.mk' (fun p : Secret (n / 32) × Str n => overwrite p.1 p.2)
    fun _ _ => funext fun i => by simp only [overwrite, Pi.add_apply]; split_ifs <;> rfl) fun x => ⟨(_, x), overwrite_resize x⟩
  rw [← pr_unif_comp uniform, Nat.cast_one, one_mul]
  refine pr_le_of_fixing_snd fun r => ?_
  let guess (pk : Public (n / 32)) : Secret (n / 32) := resize _ _ (A (Fin.append pk (overwrite (0 : Secret (n / 32)) r)))
  have guessing : HasCircWith O.gates (fun v : Public (n / 32) × Str (64 * (n / 32) + 1) => (guess v.1, v)) (S + 0) :=
    ((hA.comp_proj (by fun_prop)).proj_comp isProj_resize).prodMk IsProj.id.with
  have advantage := secure _ ((circuit.comp guessing).mono
    (by have := Nat.pow_le_pow_left (Nat.div_le_self n 32) c; omega))
  obtain ⟨H, ideal⟩ := h.ideal (n / 32)
  have value (p : Secret (n / 32) × Secret (n / 32)) (x : F2) :
      tryKey O _ (guess ((interface O _).seen p).1, ((interface O _).seen p).1,
        Fin.cons ((interface O _).key p + x) ((interface O _).seen p).2) =
      if guess (interface O _ (false, p.1, 0)).1 = p.1 then x else 0 := by
    refine if_ctx_congr (h.injective _).eq_iff (fun right => ?_) fun _ => rfl
    simp only [Interface.seen, right]
    simp [ideal, Interface.key, Interface.seen, exchange]
  simp only [view_scheme, law, Law.pr_map, value, ite_self, zero_ne_one, Law.pr_false, zero_sub, abs_neg] at advantage
  refine le_trans ?_ ((le_abs_self _).trans advantage)
  rw [← pr_unif_fst (Ξ := Secret (n / 32))]
  refine Law.pr_mono _ fun p inverts => ?_
  have image : publicValue O n (overwrite p.1 r) =
      Fin.append (interface O _ (false, p.1, 0)).1 (overwrite (0 : Secret (n / 32)) r) := by
    rw [publicValue, resize_overwrite (le n)]
    exact congrArg _ (funext fun i => by simp +contextual [overwrite])
  have found := first inverts
  simp only [AddMonoidHom.mk'_apply, image, resize_overwrite (le n)] at found
  exact ite_eq_left found

end Unspoiled

/-- **There is an oracle with all four primitives.** Its encryption is as secure as any size bound allows. -/
theorem exists_oracle_with_perfect_primitives :
    ∃ O : Oracle, O.HasCommitment ∧ O.HasEncryption (fun _ => 0) Polynomially ∧ O.HasPerfectKeyAgreement ∧
      O.HasInjectiveOneWayFunction ∧ O.HasEncryption (fun _ => 0) (AtSize (2 ^ ·)) :=
  let ⟨O, h⟩ := exists_unspoiled
  ⟨O, h.hasCommitment, h.hasEncryption.1, h.hasPerfectKeyAgreement, h.hasInjectiveOneWayFunction, h.hasEncryption.2⟩

end PerfectCorrectness.Separation
