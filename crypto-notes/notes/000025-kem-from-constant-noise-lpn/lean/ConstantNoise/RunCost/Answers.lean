import ConstantNoise.Programming.Attacker
import ConstantNoise.RunCost.Books
import ConstantNoise.RunCost.Hashing

/-! # The cost of answering each kind of query

A hash query is answered for less than the attacker is charged for it. If it has the form of a step of a chain, this
includes the books and the savings for an encryption. A decapsulation query costs 1.25 · 10^8, which is below 2^26.9, and
handing over a challenge costs 2 · 10^8. -/

noncomputable section
namespace ConstantNoise
open Complexity
open scoped Classical
variable {α : Type} [Bits α] {U : ℕ}

/-- The hash blocks, the matrices of the keys under their hashes, and the challenges under their numbers. -/
abbrev Prepared : Type := HashTable × Table (Str 256) KeyMatrix × Table (Str 64 × Str 64) (Option (Ciphertext × SharedKey))

/-- The simulation's answers, with its setup in tables. -/
def respond (hash : Fin U → Str 256) (s : Books × Prepared) : Query → Law ((Books × Prepared) × Tape)
  | .hash f x j => (Lazy.block (f, x, j - 1) s.2.1).bind fun r =>
    (Query.hash f x j).chainInput.elim (.pure ((s.1, r.1, s.2.2), r.2)) fun x =>
      (observe s.2.2.1 s.1 x (r.2.take 1088) r.1).map fun y => ((y.2, y.1, s.2.2), r.2)
  | .decaps ν ct => .pure (s, if h : ν < U then flagged (s.1.lookup (hash ⟨ν, h⟩) ct) else 0)
  | .challenge ν t => .pure (s, if ν < 2 ^ 64 ∧ t < 2 ^ 64 then flagged (s.2.2.2 (word ν, word t)) else 0)

/-- What the simulation spends on the queries that are free for the attacker. -/
def Query.extra : Query → ℕ
  | .hash .. => 0
  | .decaps .. => 125000000
  | .challenge .. => 200000000

/-- A subroutine of this length answers the queries of this name. It is paid for by the attacker's charge, the extra
amount and the savings. -/
def Affordable (hash : α → Fin U → Str 256) (name : QueryName) (length : ℕ) : Prop :=
  Answerable (gameOracles name) (fun a => respond (hash a)) Query.extra (fun s => s.1.savings) length (2 ^ 42)

variable {hash : α → Fin U → Str 256}

/-! ## Queries that leave the books alone -/

theorem respond_keeps_books {hash : Fin U → Str 256} {s : Books × Prepared} {q : Query} (noStep : q.chainInput = none) :
    ∀ y ∈ (respond hash s q).support, y.1.1 = s.1 := by
  intro y mem
  cases q with
  | hash f x j =>
    rw [respond, noStep] at mem
    obtain ⟨_, -, rfl⟩ := Law.mem_support_map.1 mem
    rfl
  | _ =>
    rw [respond, Law.support_pure, Finset.mem_singleton] at mem
    rw [mem]

theorem Affordable.of_routine {name : QueryName} {query : Tape → Query} {bits cost length : ℕ} {c : Cost}
    (oracle : gameOracles name = ⟨query, bits, cost⟩)
    (routine : Routine (fun (s : Port × Books × Prepared) a =>
      (respond (hash a) s.2 (query s.1.content)).map fun y => ((s.1, y.1), clip bits y.2)) c)
    (noStep : ∀ x, (query x).chainInput = none)
    (fits : ∀ x, c.time + 2 * bits + 5 ≤ cost + (query x).extra ∧ c.length + bits + 5 ≤ length ∧
      c.wires + bits + 1 ≤ 2 ^ 42 ∧ c.room ≤ 2 ^ 42) : Affordable hash name length := by
  rw [Affordable, oracle]
  refine ⟨_, _, _, _, routine.map_proj (IsProj.id.snd.prodMk (.const 0)), .wiring (.const ()), ?_,
    fun port s a => ⟨rfl, fun _ mem => ?_, fun _ mem => ?_⟩⟩
  · have := (fits 0).2
    dsimp only
    omega
  · rw [Law.map_map] at mem
    obtain ⟨y, possible, rfl⟩ := Law.mem_support_map.1 mem
    exact Nat.add_le_add (fits _).1 (congrArg Books.savings (respond_keeps_books (noStep _) y possible)).le
  · rw [Law.support_pure, Finset.mem_singleton] at mem
    rw [mem]

/-- The block that a hash query asks for. -/
def Port.key (port : Port) (f : Shake) (l d : ℕ) : HashKey :=
  hashKey f (List.ofFn (port.content.take l)) ((port.content.drop l).take d)

theorem routine_portBlock (f : Shake) (l d : ℕ) :
    Routine (fun (s : Port × Books × Prepared) (_ : Unit) =>
        (Lazy.block (s.1.key f l d) s.2.2.1).map fun r => ((s.1, s.2.1, r.1, s.2.2.2), clip f.blockLength r.2))
      ⟨2 * (l + d) + 6730, 4100, 5400, 0⟩ := by
  have shows : Place.Shows (.fixed (Sum.inl ()) 0) (someOrder Unit)
      fun (s : Port × Books × Prepared) _ => s.1.content.take (l + d) :=
    fun _ _ s _ _ holds _ => congrArg (Tape.take · (l + d)) ((Tape.drop_zero _).trans holds.1)
  have form (port : Port) : (port.key f l d).HasForm f d (List.ofFn (port.content.take (l + d))) := by
    rw [List.ofFn_add]
    exact hashKey_hasForm ..
  exact .of_program (routine_block (IsPart.snd.trans (IsPart.snd.trans .fst)) shows (fun s _ => form s.1) (fun _ => rfl)
    f.blockLength) (by simp [Cost.le_iff, len_unit])

theorem affordable_hash {f : Shake} {l d : ℕ} (other : QueryName.hash f l d ≠ .hash .shake256 1024 0) :
    Affordable hash (.hash f l d) (2 ^ 13) := by
  have noStep (x : Tape) : (Query.hash f (List.ofFn (x.take l)) (2 ^ d + num ((x.drop l).take d))).chainInput = none := by
    refine ite_eq_right fun ⟨shake, length, first⟩ => other ?_
    have := d.lt_two_pow_self
    rw [List.length_ofFn] at length
    rw [shake, length, show d = 0 by omega]
  refine .of_routine (gameOracles.eq_1 f l d) (((routine_portBlock f l d).comp_proj (.const ())).congr fun s a => ?_) noStep
    fun _ => ?_
  · simp only [respond, noStep]
    rfl
  · have := f.blockLength_le
    dsimp only
    omega

/-- Select the hash of the key with the number `ν`, if there is one. -/
theorem computes_select (few : U ≤ 2 ^ 7) :
    Computes (fun p : (Fin U → Str 256) × Str 64 => if h : num p.2 < U then some (p.1 ⟨num p.2, h⟩) else none) 70000 := by
  have short := len_fin_le few
  have index := Computes.table (fun ν : Str 64 => if h : num ν < U then some (Fin.mk _ h) else none) 64 8 (by count_bits; omega)
  have options : IsProj fun (p : (Fin U → Str 256) × Option (Fin U)) (o : Option (Fin U)) => o.map p.1 := .pi fun
    | none => .const none
    | some ν => isProj_some (IsProj.id.fst.at ν)
  refine .of_program (program% (hashes, ν) =>
    let i ← index at ν
    let h ← (HasCirc.lookup (options.hasCirc (s := 0)) (IsProj.id.snd.hasCirc (s := 0))).computes at (hashes, i)
    return h) ?_ fun p => ?_
  · count_bits
    rw [Fintype.card_option, Fintype.card_fin]
    nlinarith
  · dsimp only
    split <;> rfl

theorem affordable_decaps (wiring : IsProj hash) (few : U ≤ 2 ^ 7) : Affordable hash .decaps (2 ^ 108) := by
  have check : Updates (fun (s : Port × Books × Prepared) (p : (Salt × Str 384) × Str 256) =>
      (s, (s.2.1.2.2 (p.2, p.1)).bind fun entry => if entry.1 = ofBits (s.1.content.drop 64) then some entry.2 else none))
      123600000 :=
    .of_program (program% ((salt, τ), h) =>
      let K ← (Archive.updates_check (K := Str 256 × Salt × Str 384) (C := Ciphertext) (S := SharedKey) 64).zoom
        (IsPart.fst.trans (IsPart.snd.trans .snd)).beside at (h, salt, τ)
      return K) (by rw [bitLength_ciphertext]; simp)
  refine .of_routine (c := .ofTime 124000000) gameOracles.eq_2 (Performs.of_program (program% a =>
    let (ν, salt, τ) ← (updates_readPort (Str 64 × Salt × Str 384)).zoom .fst at ()
    let h ← (computes_select few).updates at (hash a, ν)
    let K ← check.ifSome at ((salt, τ), h)
    let answer ← computes_flagged.updates at K
    return answer) (by count_bits; simp) fun s a => ?_) (fun _ => rfl) fun _ => ?_
  · simp only [respond, Law.pure_bind, Law.map_pure, ofBits_prod (α := Str 64), ofBits_str]
    split <;> rfl
  · unfold_costs
    simp [Query.extra]

theorem affordable_challenge : Affordable hash .challenge (2 ^ 108) := by
  refine .of_routine (c := .ofTime 62000000) gameOracles.eq_3 (Performs.of_program (program% _ =>
    let number ← (updates_readPort (Str 64 × Str 64)).zoom .fst at ()
    let challenge ← Updates.lookup.zoom (IsPart.snd.trans (IsPart.snd.trans (IsPart.snd.trans .snd))) at number
    let answer ← computes_flagged.updates at challenge
    return answer) ?_ fun s a => ?_) (fun _ => rfl) fun _ => ?_
  · rw [Cryptography.len_option, len_challenge]
    count_bits
    simp
  · simp only [respond, num_lt, and_self, ite_true, word, bin_num, ofBits_prod, ofBits_str]
    rfl
  · rw [← len_eq_bitLength, len_challenge]
    unfold_costs
    simp [Query.extra]

/-! ## Steps of chains -/

/-- The encryption of an evaluated input costs no more than the savings from its steps. -/
theorem performs_encrypt :
    Performs (fun (s : Books × Prepared) ξ => (encryptEvaluated s.2.2.1 s.1 ξ s.2.1).map fun y => ((y.2, y.1, s.2.2), ()))
      (1706 * 10 ^ 9) :=
  .of_program (program% ξ =>
    let (r₀, _, rnd, _) ← Books.updates_slow.zoom .fst at ξ
    let ρ ← Performs.zoom hashes_randomness (IsPart.snd.trans .fst) at (r₀, rnd)
    let M ← Updates.lookup.zoom (IsPart.snd.trans (IsPart.snd.trans .fst)) at (messageParts ξ).1
    let _ ← Books.updates_store.zoom .fst at (ξ, M, ρ)
    return ()) (by rw [len_keyMatrix, len_str]; norm_num) fun (_, _, _, _) _ => by
      simp only [encryptEvaluated, Books.store, Lazy.map, Lazy.bind, Lazy.pure, Law.bind_map, Law.map_bind, Law.map_pure,
        Law.pure_bind]

theorem observe_eq_track (matrixOf : Str 256 → KeyMatrix) (b : Books) (x : ChainInput) (block : Str 1088) :
    observe matrixOf b x block =
      if (b.track x block).2 = 1 then encryptEvaluated matrixOf (b.track x block).1 x.1 else .pure (b.track x block).1 := by
  by_cases next : b.IsNext x <;> by_cases done : (b.advance x.chain block).Evaluated x.1 <;>
    simp only [observe, Books.track, next, done, ite_true, ite_false, zero_ne_one]

theorem chainInput_query (x : Tape) :
    (Query.hash .shake256 (List.ofFn (x.take 1024)) (2 ^ 0 + num ((x.drop 1024).take 0))).chainInput = some (ofBits x) := by
  rw [Query.chainInput, ite_eq_left ⟨rfl, List.length_ofFn, by simp [num]⟩, ← toBits_str]
  exact congrArg some (ofBits_congr fun i lt => (tape_take _ _ _).trans (ite_eq_left (by simpa using lt)))

/-- The quick routine answers and keeps the books. If the input has become evaluated, the slow one encrypts it. -/
theorem affordable_chain : Affordable hash (.hash .shake256 1024 0) (2 ^ 108) := by
  have quick : Routine (fun (s : Port × Books × Prepared) (_ : α) => (Lazy.block (s.1.key .shake256 1024 0) s.2.2.1).map fun r =>
      let tracked := s.2.1.track (ofBits s.1.content) (r.2.take 1088)
      ((s.1, tracked.1, r.1, s.2.2.2), clip 1088 r.2, fun _ : Fin 1 => tracked.2)) (.ofTime 49500) :=
    .of_program (program% _ =>
      let block ← routine_portBlock .shake256 1024 0 at ()
      let x ← (updates_readPort ChainInput).zoom .fst at ()
      let done ← Books.updates_track.zoom (IsPart.snd.trans .fst) at (x, Clipped.visible block)
      return (block, fun _ => done)) (by unfold_costs; simp)
  have slow : Performs (fun (s : Port × Books × Prepared) (_ : α) =>
      (encryptEvaluated s.2.2.2.1 s.2.1 (ofBits s.1.content : ChainInput).1 s.2.2.1).map fun y => ((s.1, y.2, y.1, s.2.2.2), ()))
      (101700 * 2 ^ 24) :=
    .of_program (program% _ =>
      let (ξ, _) ← (updates_readPort ChainInput).zoom .fst at ()
      let _ ← performs_encrypt.zoom .snd at ξ
      return ()) (by simp)
  refine ⟨_, _, _, _, quick, slow, by unfold_costs; decide +kernel,
    fun port s a => ⟨?answer, fun y mem => ?paid, fun z mem => ?savings⟩⟩
  case answer =>
    simp only [gameOracles, respond, chainInput_query, Option.elim, observe_eq_track]
    refine Law.bind_congr _ fun r => ?_
    dsimp only
    split <;> rfl
  case paid =>
    obtain ⟨r, -, rfl⟩ := Law.mem_support_map.1 mem
    have := s.1.savings_track (ofBits port.content) (r.2.take 1088)
    simp only [gameOracles, Shake.blockLength, Cost.ofTime_time]
    omega
  case savings =>
    obtain ⟨y, possible, rfl⟩ := Law.mem_support_map.1 mem
    obtain ⟨_, -, rfl⟩ := Law.mem_support_map.1 possible
    exact (Books.savings_store ..).le

end ConstantNoise
