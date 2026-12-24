import Shared.Cryptography.Ideal.Simulation
import Shared.Cryptography.Pseudorandom.LazyCircuits
import Shared.Sanity.EncryptionChosenPlaintext

/-!
# Encryption: chosen ciphertexts and key encapsulation

Tests of `Encryption.ccaGame`, `Encryption.CCA` and `KEM`. Both stages of the game have the oracle and only the challenge is
refused. Malleable schemes fail, the game is harder than the passive one, and a correct scheme can pass it. The security
of an encapsulation needs a lower bound on the length of the session key.
-/

noncomputable section
namespace Cryptography.Sanity.EncryptionChosenCiphertext
open Complexity Filter Shared EncryptionChosenPlaintext

variable {PK SK M C K X : Type} {S T : ℕ} {ε δ : ℝ}

/-! ## The game -/

/-- The value bit of an optional bit. A rejection reads as 0. -/
def valueBit (o : Option F2) : F2 := bit (Sum.inr () : Idx (Option F2)) o

/-- The value bit is 1 exactly for `some 1`. -/
theorem valueBit_eq_one {o : Option F2} : valueBit o = 1 ↔ o = some 1 := by
  rcases o with _ | b
  · exact ⟨fun h => absurd (h : (0 : F2) = 1) (by decide), nofun⟩
  · exact ⟨fun h => congrArg some (h : b = 1), fun h => (Option.some.inj h : b = 1)⟩

/-- Asking for the challenge itself gives nothing. -/
theorem challenge_is_rejected (E : Encryption PK SK M C) {State : Type}
    (choose : (C → Option M) → PK → (F2 → M) × State) (out : Option M → F2) (b : F2) :
    E.ccaGame choose (fun O p => out (O p.2)) b = .pure (out none) := by
  simp [Encryption.ccaGame]

/-- The first stage can have any ciphertext decrypted, and pass the answer on. -/
theorem first_stage_decrypts (E : Encryption PK SK F2 C) (c : C) (m : F2 → F2) (b : F2) :
    E.ccaGame (fun O _ => (m, (O c).getD 0)) (fun _ p => p.1) b = E.gen.map fun k => (E.dec k.2 c).getD 0 := by
  simp only [Encryption.ccaGame, Law.map_map, Law.map_const, Law.bind_pure_comp]

/-- In a game in which the two messages are 0 and 1, an attacker that outputs what the receiver would has advantage
`1 - 2 δ`. -/
theorem advantage_of_decrypting {E : Encryption PK SK F2 C} (correct : E.Correct δ) {game : F2 → Law F2}
    (plays : ∀ b, game b = E.gen.bind fun k => (E.enc k.1 b).map fun c => valueBit (E.dec k.2 c)) :
    1 - 2 * δ ≤ |(game 0).pr (· = 1) - (game 1).pr (· = 1)| := by
  have one : (game 1).pr (· = 1) = 1 - E.gen.ex fun k => E.error k 1 := by
    simp only [plays, Law.pr_bind, Law.pr_map, valueBit_eq_one, Encryption.error, ne_eq, Law.pr_not, Law.ex_sub,
      Law.ex_const, sub_sub_cancel]
  have zero : (game 0).pr (· = 1) ≤ E.gen.ex fun k => E.error k 0 := by
    simp only [plays, Law.pr_bind, Law.pr_map, valueBit_eq_one]
    exact E.gen.ex_mono fun k => Law.pr_mono _ fun c eq eq' => absurd (eq.symm.trans eq') (by decide)
  rw [abs_sub_comm]
  linarith [correct 0, correct 1, le_abs_self ((game 1).pr (· = 1) - (game 0).pr (· = 1))]

section
variable [Bits PK] [Bits C]

/-- Coins do not help an attacker. -/
theorem cca_with_coins [Bits M] {E : Encryption PK SK M C} (h : E.CCA S ε) {Ω : Type} (coins : Law Ω) {σ : ℕ}
    {choose : Ω → _ → PK → _ × Str σ} {guess : Ω → _ → Str σ × C → F2} (first : ∀ ω, HasOracleCirc (choose ω) S)
    (second : ∀ ω, HasOracleCirc (guess ω) S) :
    |(coins.bind fun ω => E.ccaGame (choose ω) (guess ω) 0).pr (· = 1) -
      (coins.bind fun ω => E.ccaGame (choose ω) (guess ω) 1).pr (· = 1)| ≤ ε :=
  coins.abs_ex_sub_le_const fun ω => h σ _ _ (first ω) (second ω)

/-- **A malleable scheme fails.** If a circuit turns each ciphertext into another one that decrypts alike, then one query
in the second stage breaks the scheme. -/
theorem cca_fails_if_malleable {E : Encryption PK SK F2 C} {maul : C → C} (circ : HasCirc maul T) (new : ∀ c, maul c ≠ c)
    (same : ∀ sk c, E.dec sk (maul c) = E.dec sk c) (correct : E.Correct δ) (h : E.CCA (T + 1) ε) : 1 - 2 * δ ≤ ε := by
  refine le_trans (advantage_of_decrypting correct fun b => ?_)
    (h 0 (fun _ _ => (fun b => b, 0)) (fun O p => valueBit (O (maul p.2))) (IsProj.const _).hasCirc.hasOracleCirc
      (((HasOracleCirc.queryBit _).comp (circ.comp_proj IsProj.id.snd).hasOracleCirc).mono (by omega)))
  simp only [Encryption.ccaGame, ite_eq_right (new _), same]

/-- **The first stage has an oracle too.** If some ciphertexts decrypt to the bits of the secret key, then the first
stage collects the key, and the second stage decrypts without a query. -/
theorem cca_fails_if_key_leaks {s : ℕ} {E : Encryption PK (Str s) F2 C} {ask : Fin s → C}
    (leaks : ∀ sk i, E.dec sk (ask i) = some (sk i)) (circ : HasCirc (Function.uncurry E.dec) T) (correct : E.Correct δ)
    (h : E.CCA (s + T) ε) : 1 - 2 * δ ≤ ε := by
  have collect : HasOracleCirc (fun (O : C → Option F2) (_ : PK) i => valueBit (O (ask i))) (Fintype.card (Fin s) * 1) :=
    .pi fun i => (HasOracleCirc.queryBit _).comp_proj (IsProj.const (ask i))
  refine le_trans (advantage_of_decrypting correct fun b => ?_)
    (h s (fun O pk => (fun b => b, fun i => valueBit (O (ask i)))) (fun _ p => valueBit (E.dec p.1 p.2))
      ((((IsProj.const _).hasCirc (s := 0)).hasOracleCirc.prodMk collect).mono (by simp))
      (((IsProj.id.bit _).comp_circ circ).mono (by omega)).hasOracleCirc)
  simp only [Encryption.ccaGame, leaks]
  rfl

/-- The same scheme with one more bit in the ciphertext, which decryption ignores. -/
def withSpareBit (E : Encryption PK SK M C) : Encryption PK SK M (C × F2) where
  gen := E.gen
  enc pk m := (E.enc pk m).map (·, 0)
  dec sk c := E.dec sk c.1

/-- **`CCA` is stronger than `CPA`.** A spare bit keeps correctness and passive security, and loses security against chosen
ciphertexts to an attacker with two gates. -/
theorem withSpareBit_separates {E : Encryption PK SK F2 C} (correct : E.Correct δ) :
    (withSpareBit E).Correct δ ∧ (∀ S ε, E.CPA S ε → (withSpareBit E).CPA S ε) ∧
      ∀ ε, (withSpareBit E).CCA 2 ε → 1 - 2 * δ ≤ ε :=
  ⟨correct, fun _ _ h m m' hm hm' => (h m m' hm hm').map_proj (f := fun v => (v.1, v.2, (0 : F2))) (by fun_prop),
    fun _ => cca_fails_if_malleable (T := 1) (maul := fun c => (c.1, c.2 + 1))
      ((IsProj.id.fst.hasCirc (s := 0)).prodMk (IsProj.op (fun x _ => x + 1) IsProj.id.snd IsProj.id.snd))
      (fun c eq => absurd (congrArg Prod.snd eq) (by simp)) (fun _ _ => rfl) correct⟩

end

/-! ## A scheme that passes the chosen-ciphertext game -/

section Tagged
variable {τ N : ℕ}

/-- A pad for the bit, and a tag for each of the two padded values. -/
abbrev Secret (τ : ℕ) : Type := F2 × (F2 → Str τ)

/-- The padded bit with its tag. -/
def lock (s : Secret τ) (m : F2) : F2 × Str τ := (m + s.1, s.2 (m + s.1))

/-- A ciphertext with the wrong tag is rejected. -/
def unlock (s : Secret τ) (c : F2 × Str τ) : Option F2 := if c.2 = s.2 c.1 then some (c.1 + s.1) else none

/-- Every bit of the secret is published in shares. -/
def publish (N : ℕ) (s : Secret τ) : Law (Idx (Secret τ) → Str (N + 1)) := Law.pi fun i => law (shares (bit i s))

/-- The sender adds the shares up. -/
def recover (pk : Idx (Secret τ) → Str (N + 1)) : Secret τ := (bitsEquiv _).symm fun i => ∑ j, pk i j

/-- The sender reads the whole public key, which small circuits cannot do. -/
def tagged (τ N : ℕ) : Encryption (Idx (Secret τ) → Str (N + 1)) (Secret τ) F2 (F2 × Str τ) where
  gen := (unif (Secret τ)).bind fun s => (publish N s).map (·, s)
  enc pk m := .pure (lock (recover pk) m)
  dec := unlock

/-- The sender recovers the secret. -/
theorem recover_publish {s : Secret τ} {pk} (h : pk ∈ (publish N s).support) : recover pk = s := by
  refine (bitsEquiv _).symm_apply_eq.2 (funext fun i => ?_)
  obtain ⟨r, eq⟩ := mem_support_law.1 (Law.mem_support_pi.1 h i)
  exact eq ▸ sum_shares _ r

/-- The tagged scheme never errs. -/
theorem tagged_correct : (tagged τ N).Correct 0 := fun m =>
  (unif (Secret τ)).ex_le_const fun s => (publish N s).ex_le_const_support
    (φ := fun pk => (tagged τ N).error (pk, s) m) fun pk h => by
    refine (Law.pr_eq_zero_iff.2 fun c hc ne => ne ?_).le
    obtain rfl : c = lock s m := by simpa [tagged, recover_publish h] using hc
    simp [tagged, lock, unlock, add_assoc, CharTwo.add_self_eq_zero]

/-- Small circuits learn nothing about the secret from the public key. -/
theorem publish_hides (small : 2 * T + 1 ≤ N) (s s' : Secret τ) : publish N s ≈[T, 0] publish N s' := by
  have := Fintype.ofFinite (Idx (Secret τ))
  exact (Indist.pi fun i : Idx (Secret τ) =>
    (sharing_hides small (bit i s) (bit i s')).map_proj (f := Prod.snd) (by fun_prop)).mono le_rfl (by simp)

/-- While the secret is uniform, queries are rejected unless they guess a tag, and the challenge is uniform. -/
theorem lock_game {State : Type} {first : QueryAlg (F2 × Str τ) (Option F2) ((F2 → F2) × State)} (few : first.AtMost S)
    {second : State × F2 × Str τ → QueryAlg (F2 × Str τ) (Option F2) F2} (few' : ∀ p, (second p).AtMost S) (b : F2) :
    Close (S / 2 ^ τ + S / 2 ^ τ)
      (law fun s : Secret τ =>
        let chosen := first.run (unlock s)
        let c := lock s (chosen.1 b)
        (second (chosen.2, c)).run fun c' => if c' = c then none else unlock s c')
      (law fun c => (second ((first.run fun _ => none).2, c)).run fun _ => none) := by
  classical
  let chosen := first.run fun _ => none
  let m := chosen.1 b
  let build (ω : (F2 × Str τ) × Str τ) : Secret τ := (ω.1.1 + m, fun i => if i = ω.1.1 then ω.1.2 else ω.2)
  have cancel : ∀ x y : F2, x + (y + x) = y := by decide
  have locked (ω) : lock (build ω) m = ω.1 := by simp [lock, build, cancel]
  have uniform : law build = unif (Secret τ) := by
    refine law_bijective (Function.bijective_iff_has_inverse.2
      ⟨fun s => (lock s m, s.2 (m + s.1 + 1)), fun ω => Prod.ext (locked ω) ?_, fun s => Prod.ext ?_ (funext fun i => ?_)⟩)
    · simp [build, cancel]
    · exact (by decide : ∀ x y : F2, x + y + x = y) _ _
    · rcases (by decide : ∀ x y : F2, x = y ∨ x = y + 1 ∧ ¬x = y) i (m + s.1) with eq | ⟨eq, ne⟩
      · simp [build, lock, eq]
      · exact (ite_eq_right ne).trans (congrArg s.2 eq.symm)
  have guessing (l : List (F2 × Str τ)) (short : l.length ≤ S) {Ω : Type} (μ : Law Ω) (tag : F2 × Str τ → Ω → Str τ)
      (each : ∀ q, μ.map (tag q) = unif _) : (μ.pr fun ω => ∃ q ∈ l, q.2 = tag q ω) ≤ S / 2 ^ τ := by
    have one (q : F2 × Str τ) : (μ.pr fun ω => q.2 = tag q ω) ≤ 1 / 2 ^ τ :=
      ((μ.pr_congr fun _ => eq_comm).trans ((congrArg (·.pr (· = q.2)) (each q)).trans (pr_unif_eq _))).trans_le (by simp)
    refine le_trans (μ.pr_congr fun ω => by simp only [List.mem_toFinset]).le
      ((μ.pr_exists_mem_le_card_mul l.toFinset fun q _ => one q).trans ?_)
    rw [mul_one_div]
    gcongr
    exact_mod_cast (List.toFinset_card_le l).trans short
  have early : ((unif (Secret τ)).pr fun s => ∃ q ∈ first.asked fun _ => none, q.2 = s.2 q.1) ≤ S / 2 ^ τ :=
    guessing _ (few.length_le _) _ _ fun q => (law_snd fun t : F2 → Str τ => t q.1).trans <| by
      rw [law, unif_fun]
      exact Law.pi_map_apply _ _
  have late : ((unif (Secret τ)).pr fun s =>
      ∃ q ∈ (second (chosen.2, lock s m)).asked fun _ => none, q ≠ lock s m ∧ q.2 = s.2 q.1) ≤ S / 2 ^ τ := by
    rw [← pr_unif_comp uniform, pr_unif_prod]
    refine Law.ex_le_const _ fun c => le_trans (Law.pr_mono _ fun v ⟨q, mem, ne, eq⟩ => ?_)
      (guessing _ ((few' (chosen.2, c)).length_le fun _ => none) (unif _) (fun _ v => v) fun _ => rfl)
    rw [locked] at mem ne
    refine ⟨q, mem, eq.trans (ite_eq_right fun same => ne (Prod.ext same (eq.trans (ite_eq_left same))))⟩
  have challenge : (law fun s : Secret τ => lock s m) = unif _ :=
    (law_comp uniform _).symm.trans ((law_congr locked).trans (law_fst fun c => c))
  rw [← law_comp challenge]
  refine (close_map_map _ _ _).mono (le_trans (Law.pr_le_add _ fun s ne => ?_) (add_le_add early late))
  by_contra good
  simp only [not_or, not_exists, not_and] at good
  have same : first.run (unlock s) = chosen := QueryAlg.run_congr fun q hq => ite_eq_right (good.1 q hq)
  refine ne ?_
  simp only [same]
  refine QueryAlg.run_congr fun q hq => ?_
  split_ifs with eq
  exacts [rfl, ite_eq_right (good.2 q hq eq)]

/-- **The chosen-ciphertext game can be passed.** For every size, some tagged scheme leaves attackers of that size
an advantage that falls exponentially with the length of the tags. -/
theorem tagged_cca (τ S : ℕ) : ∃ N, (tagged τ N).CCA S (4 * S / 2 ^ τ) := by
  classical
  let table (X Y : Type) [Bits X] [Bits Y] [Fintype X] : ℕ := Fintype.card X * (len X + 2 * len Y)
  let size := S * (table ((F2 × Str τ) × F2 × Str τ) (Option F2) + 1) +
    (table F2 (F2 × Str τ) + (0 + table F2 (F2 × Str τ))) + S * (table (F2 × Str τ) (Option F2) + 1)
  refine ⟨2 * size + 1, fun σ choose guess hChoose hGuess => ?_⟩
  let play (b : F2) (s : Secret τ) (pk : Idx (Secret τ) → Str (2 * size + 1 + 1)) : F2 :=
    let chosen := choose (unlock s) pk
    let c := lock s (chosen.1 b)
    guess (fun c' => if c' = c then none else unlock s c') (chosen.2, c)
  have circ (b s) : HasCirc (play b s) size := by
    have locking : HasCirc (fun p : (F2 → F2) × Str σ => lock s (p.1 b)) _ :=
      (HasCirc.table (lock s)).comp_proj (by fun_prop)
    exact ((hGuess.hasCirc (O := fun c c' => if c' = c then none else unlock s c') (.table _)).comp
      (locking.prodMk ((IsProj.id.snd.hasCirc (s := 0)).prodMk locking))).comp (hChoose.hasCirc_fixed (.table _))
  have game (b : F2) : ((tagged τ _).ccaGame choose guess b).pr (· = 1) =
      (publish _ 0).ex fun pk => (unif (Secret τ)).pr fun s => play b s pk = 1 := by
    refine Eq.trans ((unif (Secret τ)).ex_congr fun s => ?_) (Law.ex_comm (unif (Secret τ)) (publish _ 0) _)
    refine Eq.trans ?_ (sub_eq_zero.1 (abs_nonpos_iff.1 (publish_hides le_rfl s 0 _ (circ b s))))
    refine (publish _ s).ex_congr_support fun pk h => ?_
    simp only [tagged, recover_publish h, Law.map_pure, Law.pr, Law.ex_pure]
    congr!
  rw [game, game]
  refine Law.abs_ex_sub_le_const _ fun pk => ?_
  obtain ⟨first, few, run⟩ := hChoose.exists_queryAlg id pk
  choose second few' run' using hGuess.exists_queryAlg id
  have close := (lock_game few few' 0).trans (lock_game few few' 1).symm (· = 1)
  simp only [pr_law, run, run', id] at close
  exact close.trans_eq (by ring)

end Tagged

/-! ## Key encapsulation -/

section DiffieHellman
variable (F : Type) {G : Type} [CommRing F] [Finite F] [AddCommGroup G] [Module F G] (g : G)

/-- ElGamal's key encapsulation, in a group that is written additively. -/
def elGamalKEM : KEM G F G G where
  gen := law fun a => (a • g, a)
  encaps pk := law fun b : F => (b • g, b • pk)
  decaps a c := some (a • c)

/-- The encapsulation never errs, and its passive security is the decisional Diffie–Hellman assumption. -/
theorem elGamalKEM_spec [Finite G] [Bits G] :
    (elGamalKEM F g).error = 0 ∧ ((elGamalKEM F g).CPA S ε ↔
      (law fun p : F × F => ((p.1 • g, p.2 • g), (p.1 * p.2) • g)) ≈[S, ε]
        law fun p : (F × F) × G => ((p.1.1 • g, p.1.2 • g), p.2)) := by
  have session : (elGamalKEM F g).session = law fun p : F × F => ((p.1 • g, p.2 • g), (p.1 * p.2) • g) := by
    rw [law_prod]
    exact Law.bind_congr (unif F) fun a => law_congr fun b => by simp only [mul_comm a b, mul_smul]
  refine ⟨by simp [KEM.error, elGamalKEM, smul_comm (_ : F) (_ : F) g], ?_⟩
  rw [KEM.CPA, PseudorandomGiven, session, law_prod fun p : (F × F) × G => ((p.1.1 • g, p.1.2 • g), p.2)]
  rfl

end DiffieHellman

/-- A key that a circuit finds from the public part does not look uniform. -/
theorem pseudorandomGiven_guess [Bits X] [Bits K] [Faithful K] [Fintype K] [Nonempty K] {μ : Law (X × K)} {guess : X → K}
    (h : PseudorandomGiven μ (T + 2 * len K) ε) (circ : HasCirc guess T) :
    (μ.pr fun p => guess p.1 = p.2) ≤ 1 / Fintype.card K + ε := by
  classical
  have close := h (fun p => if guess p.1 = p.2 then 1 else 0)
    (((circ.comp_proj IsProj.id.fst).eqTest (IsProj.id.snd.hasCirc (s := 0))).mono (by omega))
  have same (ν : Law (X × K)) : (ν.pr fun p => (if guess p.1 = p.2 then (1 : F2) else 0) = 1) = ν.pr fun p => guess p.1 = p.2 :=
    ν.pr_congr fun p => by simp
  have blind : (((μ.map Prod.fst).prod (unif K)).pr fun p => guess p.1 = p.2) = 1 / Fintype.card K := by
    rw [Law.pr_prod]
    exact (Law.ex_congr _ fun x => ((unif K).pr_congr fun _ => eq_comm).trans (pr_unif_eq (guess x))).trans (Law.ex_const _ _)
  rw [same, same, blind] at close
  linarith [(abs_le.1 close).2]

section
variable [Bits PK] [Bits C]

/-- A session key that a circuit computes from the public key and the ciphertext is not secure. -/
theorem kem_cpa_fails_if_key_shows [Bits K] [Faithful K] [Fintype K] [Nonempty K] {E : KEM PK SK C K} {read : PK × C → K}
    (circ : HasCirc read T) (shows : ∀ pk, ∀ p ∈ (E.encaps pk).support, read (pk, p.1) = p.2)
    (h : E.CPA (T + 2 * len K) ε) : 1 - 1 / Fintype.card K ≤ ε := by
  have always : (E.session.pr fun p => read p.1 = p.2) = 1 :=
    (E.gen.ex_congr fun k => Law.pr_eq_one_iff.2 (shows k.1)).trans (E.gen.ex_const 1)
  linarith [pseudorandomGiven_guess h circ]

/-- A malleable mechanism fails against chosen ciphertexts. -/
theorem kem_cca_fails_if_malleable {E : KEM PK SK C F2} {maul : C → C} (circ : HasCirc maul T) (new : ∀ c, maul c ≠ c)
    (same : ∀ sk c, E.decaps sk (maul c) = E.decaps sk c) (h : E.CCA (T + 2) ε) : 1 / 2 - E.error ≤ ε := by
  have ask : HasOracleCirc (fun (O : C → Option F2) (p : (PK × C) × F2) => valueBit (O (maul p.1.2))) (1 + T) :=
    (HasOracleCirc.queryBit _).comp (circ.comp_proj IsProj.id.fst.snd).hasOracleCirc
  have close := h (fun O p => p.2 + valueBit (O (maul p.1.2)) + 1)
    ((ask.share (B := fun _ p => p.1.2 + p.2 + 1)
      (IsProj.op (· + · + 1) IsProj.id.fst.snd IsProj.id.snd).hasOracleCirc).mono (by omega))
  simp only [KEM.ccaGame, ite_eq_right (new _), same, Law.pr_bind, Law.pr_map, ite_true, one_ne_zero, ite_false] at close
  have blind (v : F2) : ((unif F2).pr fun u => u + v + 1 = 1) = 1 / 2 :=
    ((unif F2).pr_congr fun u => (by decide : ∀ u v : F2, u + v + 1 = 1 ↔ u = v) u v).trans (by simpa using pr_unif_eq v)
  have real : 1 - E.error ≤ E.gen.ex fun k => (E.encaps k.1).ex fun p =>
      (unif F2).pr fun _ => p.2 + valueBit (E.decaps k.2 p.1) + 1 = 1 := by
    rw [KEM.error, ← E.gen.ex_const 1, ← Law.ex_sub]
    refine E.gen.ex_mono fun k => ?_
    rw [← Law.pr_not]
    refine Law.pr_le_ex _ (fun _ => Law.pr_nonneg _ _) fun p right => (Law.pr_eq_one _ fun _ => ?_).ge
    rw [not_not.1 right]
    exact (by decide : ∀ v : F2, v + v + 1 = 1) p.2
  simp only [blind, Law.ex_const] at close
  linarith [(abs_le.1 close).2]

/-- The public key consists of shares of the session key, and there is only one ciphertext. -/
def sharedKey (N : ℕ) : KEM (Str (N + 1)) F2 Unit F2 where
  gen := (unif F2).bind fun k => law fun r => (shares k r, k)
  encaps pk := .pure ((), ∑ j, pk j)
  decaps sk _ := some sk

/-- **The game for key encapsulation can be passed,** against circuits that are too small to read the public key. -/
theorem sharedKey_cca {N : ℕ} (small : 2 * S + 1 ≤ N) : (sharedKey N).error = 0 ∧ (sharedKey N).CCA S 0 := by
  refine ⟨by simp [KEM.error, sharedKey, sum_shares, Law.pr], fun A hA => ?_⟩
  have circ (u : F2) : HasCirc (fun v : Str 0 × Str (N + 1) => A (fun _ => none) ((v.2, ()), u)) S :=
    ((hA.hasCirc_fixed ((IsProj.const none).hasCirc (s := 0))).mono (by omega)).comp_proj (by fun_prop)
  have same (k u : F2) : ((unif (Str N)).pr fun r => A (fun _ => none) ((shares k r, ()), u) = 1) =
      (unif (Str N)).pr fun r => A (fun _ => none) ((shares 0 r, ()), u) = 1 :=
    sub_eq_zero.1 (abs_nonpos_iff.1 (sharing_hides small k 0 _ (circ u)))
  have game (b : F2) : ((sharedKey N).ccaGame A b).pr (· = 1) = (unif F2).ex fun k => (unif F2).ex fun u =>
      (unif (Str N)).pr fun r => A (fun _ => none) ((shares k r, ()), if b = 0 then k else u) = 1 := by
    refine (unif F2).ex_congr fun k => Eq.trans ?_ (Law.ex_comm (unif (Str N)) (unif F2) _)
    simp [sharedKey, sum_shares, Law.pr]
    congr!
  simp only [game, same, ite_true, one_ne_zero, ite_false, Law.ex_const, sub_self, abs_zero, le_refl]

/-- **An empty key is always secure,** so a statement has to say how long the session key is. -/
theorem kem_secure_of_empty_key (E : KEM PK SK C (Str 0)) : E.CCA S 0 := fun A _ => by
  have same : E.ccaGame A 0 = E.ccaGame A 1 :=
    Law.bind_congr _ fun k => Law.bind_congr _ fun p => Law.map_congr _ fun u => congrArg _ (Prod.ext rfl (Subsingleton.elim _ _))
  simp [same]

end

end Cryptography.Sanity.EncryptionChosenCiphertext
