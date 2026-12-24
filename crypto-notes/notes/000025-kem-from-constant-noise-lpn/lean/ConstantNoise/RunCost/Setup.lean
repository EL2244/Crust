import ConstantNoise.RunCost.Answers

/-! # Before the attacker runs

The simulation makes the public keys and the challenges, sets the hash blocks that they depend on, and puts them into
tables, from which it will answer the queries. -/

noncomputable section
namespace ConstantNoise
open Complexity Parameters
variable {U c : ℕ}

/-! ## The public keys and the challenges -/

/-- The matrices of the keys, and the matrices and messages of the challenges. -/
abbrev SimulationInput (U c : ℕ) : Type := (Fin U → KeyMatrix) × (Fin U × Fin c → Body) × (Fin U × Fin c → Message)

/-- The public keys, their hashes, and the challenges. -/
abbrev Published (U c : ℕ) : Type := (Fin U → PublicKey) × (Fin U → Str 256) × (Fin U × Fin c → Ciphertext × SharedKey)

/-- The first part of `simulate`. -/
def publish (M : Fin U → KeyMatrix) (Z : Fin U × Fin c → Body) (m : Fin U × Fin c → Message) :
    Lazy (Published U c) := fun table =>
  (unif (Fin U → Str 256)).bind fun seedA =>
  (unif (Fin U × Fin n → Str 320)).bind fun padding =>
  (unif (Fin U × Fin c → Header)).bind fun header =>
  let pk : Fin U → PublicKey := fun ν => (label, seedA ν, back (M ν))
  (Lazy.each (fun ν => Lazy.get (β := Str 256) (.key (pk ν))) table).bind fun hashes =>
  (Lazy.each (β := CodeBlocks) (fun t => Lazy.each fun p => Lazy.get (.code (header t).r₀ p.1 p.2)) hashes.1).bind fun codes =>
  (Law.pi fun t => sim (Z t + codeword (innerCodeOf (codes.2 t)) (m t))).map fun sent =>
    (codes.1
      |>.program (fun p : (Fin U × Fin c) × Fin 25816 => .offset (header p.1).σ p.2) (fun p => (sent p.1).1.2 p.2)
      |>.program (fun p : (Fin U × Fin c) × Fin 1040 => .band (header p.1).σ p.2) (fun p => (sent p.1).1.1 p.2)
      |>.program (fun p : Fin U × Fin n => .row (seedA p.1) p.2) (fun p => (front (M p.1) p.2, padding p)),
      pk, hashes.2, fun t => (header t).attach (sent t).2)

theorem simulate_eq_publish (A : Attacker U) (M : Fin U → KeyMatrix) (Z : Fin U × Fin c → Body) (m : Fin U × Fin c → Message) :
    simulate A M Z m = (publish M Z m blank).bind fun (table, pk, hashes, challenges) =>
      ((A pk).runWith (handle ⟨hashes, M, fun t => some (challenges t)⟩) (table, Books.empty)).map fun s =>
        ⟨hashes, fun t => (challenges t).1.1, s.2⟩ := rfl

/-- Most of the time goes into the rows of the matrices A, and into Sim. -/
theorem hashes_publish :
    Hashes (fun p : SimulationInput U c => publish p.1 p.2.1 p.2.2) (20 * 10 ^ 9 * U + 16 * 10 ^ 9 * (U * c) + 3) := by
  have hashKey (ν : Fin U) := hashes_get (Str 256) (fun pk : Fin U → PublicKey => .key (pk ν)) .shake256 fun pk => pk ν
  have hashCode (t : Fin U × Fin c) := hashes_codeBlocks.comp_proj (.of fun header : Fin U × Fin c → Header => (header t).2.2.1)
  have send (t : Fin U × Fin c) := (samples_sim.comp computes_addCodeword).comp_proj
    (.of fun p : Fin U × Fin c → Body × InnerCode × Message => p t)
  have setOffsets := updates_program (α := Fin U × Fin c → Str 256 × PublicString) (I := (Fin U × Fin c) × Fin 25816)
    (fun a i => .offset (a i.1).1 i.2) (fun a i => (a i.1).2.2 i.2) .shake128 (fun a i => ((a i.1).1, word 2, word i.2)) 1
    (by simp [Shake.blockLength])
  have setBand := updates_program (α := Fin U × Fin c → Str 256 × PublicString) (I := (Fin U × Fin c) × Fin 1040)
    (fun a i => .band (a i.1).1 i.2) (fun a i => (a i.1).2.1 i.2) .shake128 (fun a i => ((a i.1).1, word 8, word i.2)) 1
    (by simp [Shake.blockLength])
  have setRows := updates_program (α := (Fin U → Str 256) × (Fin U × Fin n → Str k × Str 320)) (I := Fin U × Fin n)
    (fun a i => .row (a.1 i.1) i.2) (fun a => a.2) .shake256 (fun a i => (a.1 i.1, word 0, word i.2)) 4
    (by simp [k_eq, Shake.blockLength])
  refine .of_program (program% (M, Z, m) =>
    let seedA ← (Samples.uniform (Fin U → Str 256)).performs at ()
    let padding ← (Samples.uniform (Fin U × Fin n → Str 320)).performs at ()
    let header ← (Samples.uniform (Fin U × Fin c → Header)).performs at ()
    let hashes ← hashes_each hashKey at fun ν => (label, seedA ν, back (M ν))
    let codes ← hashes_each hashCode at header
    let sent ← (Samples.pi send).performs at fun t => (Z t, innerCodeOf (codes t), m t)
    let _ ← setOffsets at fun t => (Header.σ (header t), (sent t).1)
    let _ ← setBand at fun t => (Header.σ (header t), (sent t).1)
    let _ ← setRows at (seedA, fun i => (front (M i.1) i.2, padding i))
    return (fun ν => (label, seedA ν, back (M ν)), hashes, fun t => Header.attach (header t) (sent t).2)) ?_
  count_bits
  simp only [bitLength_prod, bitLength_array, bitLength_F2]
  rw [L_eq, n_eq, k_eq]
  omega

/-! ## The tables -/

def challengeKey (t : Fin U × Fin c) : Str 64 × Str 64 := (word t.1, word t.2)

/-- Enter the matrices and the challenges into their tables. -/
def Setup.enter (setup : Setup U c) (s : Prepared) : Prepared :=
  (s.1, (listOf (Fin U)).foldr (fun ν table => Function.update table (setup.hash ν) (setup.matrix ν)) s.2.1,
    Function.extend challengeKey setup.challenge s.2.2)

variable (hU : U ≤ 2 ^ 64) (hc : c ≤ 2 ^ 64)
include hU hc

theorem eq_of_challengeKey {t : Fin U × Fin c} {ν i : ℕ} (hν : ν < 2 ^ 64) (hi : i < 2 ^ 64)
    (e : challengeKey t = (word ν, word i)) : t.1 = ν ∧ t.2 = i :=
  ⟨bin_injOn (by omega) hν (congrArg Prod.fst e), bin_injOn (by omega) hi (congrArg Prod.snd e)⟩

theorem challengeKey_injective : Function.Injective (challengeKey (U := U) (c := c)) := fun t t' e => by
  obtain ⟨key, number⟩ := eq_of_challengeKey hU hc (ν := t'.1) (i := t'.2) (by omega) (by omega) e
  exact Prod.ext (Fin.ext key) (Fin.ext number)

theorem updates_enter :
    Updates (fun (s : Prepared)
        (p : (Fin U → Str 256) × (Fin U → KeyMatrix) × (Fin U × Fin c → Option (Ciphertext × SharedKey))) =>
      (Setup.enter ⟨p.1, p.2.1, p.2.2⟩ s, ())) (115 * 10 ^ 8 * U + 2 * 10 ^ 8 * (U * c)) := by
  have enterMatrices := Updates.foldl (listOf (Fin U)).reverse fun ν _ =>
    Updates.store.comp_proj (.of fun p : (Fin U → Str 256) × (Fin U → KeyMatrix) => (p.1 ν, p.2 ν))
  have enterChallenges := Updates.storeAll (V := Option (Ciphertext × SharedKey)) (.const challengeKey) .id
    fun _ => challengeKey_injective hU hc
  refine .of_program (program% (hashes, M, challenges) =>
    let _ ← enterMatrices.zoom (IsPart.snd.trans .fst) at (hashes, M)
    let _ ← enterChallenges.zoom (IsPart.snd.trans .snd) at challenges
    return ()) ?_ fun _ _ => ?_
  · rw [len_keyMatrix, Cryptography.len_option, len_challenge, List.length_reverse, length_listOf]
    count_bits
    omega
  · simp only [Setup.enter, List.foldl_reverse]

/-- With the setup in its tables, `respond` is the handler of the simulation. -/
theorem respond_enter (setup : Setup U c) (s : HashTable × Books) (q : Query) :
    respond setup.hash (s.2, setup.enter (s.1, blank)) q =
      (handle setup s q).map fun r => ((r.1.2, setup.enter (r.1.1, blank)), r.2) := by
  cases q with
  | hash f x j =>
    rw [respond, handle]
    cases (Query.hash f x j).chainInput <;> rfl
  | decaps => rfl
  | challenge ν i =>
    refine congrArg (fun answer => Law.pure (_, answer)) ?_
    by_cases valid : ν < U ∧ i < c
    · rw [ite_eq_left (by omega), dite_eq_left valid]
      exact congrArg flagged ((challengeKey_injective hU hc).extend_apply _ _ (⟨ν, valid.1⟩, ⟨i, valid.2⟩))
    · rw [dite_eq_right valid]
      refine ite_eq_right_iff.2 fun small => congrArg flagged (a₂ := none) (Function.extend_apply' _ _ _ fun ⟨t, e⟩ => ?_)
      have := eq_of_challengeKey hU hc small.1 small.2 e
      omega

theorem runWith_respond (setup : Setup U c) (A : Strategy Query) (s : HashTable × Books) :
    A.runWith (respond setup.hash) (s.2, setup.enter (s.1, blank)) =
      (A.runWith (handle setup) s).map fun s => (s.2, setup.enter (s.1, blank)) := by
  induction A generalizing s with
  | output => rfl
  | draw l next ih => exact Law.bind_congr _ fun x => ih x s
  | ask q next ih =>
    rw [Strategy.runWith, respond_enter hU hc]
    exact Law.bind_congr (handle setup s q) fun r => ih r.2 r.1

end ConstantNoise
