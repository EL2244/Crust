import PlantedClique.Machines.Feasible
import PlantedClique.Turns

/-!
# Machines can take turns

The number of turns grows with the pattern, so we cannot go through them one by one with the rules of `Feasible.lean`.
This file has a rule for the whole loop `takeTurns`. Its messages and secrets have a different type in each turn. A
machine keeps them in a table that has room for all of these types, and leaves the rest of the table blank.
-/

noncomputable section

namespace PlantedClique

open Complexity Cryptography Function

/-- An odd number `T` of turns, as an experiment. Alice has the previous message and her secret, and Bob has his secret.
She speaks first, and therefore also last. Each party ends with the last message and its own last secret. -/
def turnsExperiment {M X : ℕ → Type} (speak : ∀ t, M (t + 1) → X (t + 2) → Law (M t × X t)) (T : ℕ) :
    M T × X (T + 1) → X T → Law (Turns M T × (M 0 × X 0) × (M 0 × X 1))
  | (B, x), y => (takeTurns speak T (B, x, y)).map fun (sent, Z, his, hers) => (sent, (Z, hers), (Z, his))

namespace Machines

variable {I J : ℕ → Type} {n T : ℕ}

/-! ## One type for all turns -/

/-- A message or a secret of turn `t`, with one bit for each element of `I t`. -/
abbrev Table (I : ℕ → Type) (t : ℕ) : Type := I t → Bool

/-- A table with room for the bits of each of `n` turns. -/
abbrev Padded (I : ℕ → Type) (n : ℕ) : Type := (Σ t : Fin n, I t.val) → Bool

/-- The table that is blank except in the place for turn `t`. -/
def pad (t : ℕ) (z : Table I t) (room : t < n := by omega) : Padded I n := fun ⟨u, i⟩ =>
  update (β := fun u : Fin n => Table I u.val) (fun _ _ => false) ⟨t, room⟩ z u i

/-- What a table has in the place for turn `t`. -/
def unpad (t : ℕ) (table : Padded I n) (room : t < n := by omega) : Table I t := fun i => table ⟨⟨t, room⟩, i⟩

@[simp] theorem unpad_pad (t : ℕ) (z : Table I t) (room : t < n) : unpad t (pad t z room) = z :=
  funext fun i => by simp [pad, unpad]

/-- Padding only adds constant bits. -/
theorem isProj_pad [∀ t, Finite (I t)] (t : ℕ) (room : t < n) : IsProj fun z : Table I t => pad t z room := by
  refine .pi fun ⟨u, i⟩ => ?_
  obtain rfl | other := eq_or_ne u ⟨t, room⟩
  · simpa only [pad, update_self] using IsProj.apply i
  · simpa only [pad, update_of_ne other] using IsProj.const false

/-! ## The two parties -/

/-- What a party keeps during `T` turns: the last message, and its own secret. -/
abbrev Memory (I J : ℕ → Type) (T : ℕ) : Type := Padded I (T + 1) × Padded J (T + 2)

variable (speak : ∀ t, Table I (t + 1) → Table J (t + 2) → Law (Table I t × Table J t))

/-- The speaker's step in turn `t`. The result is its new memory and its message. -/
def paddedTurn (t : Fin T) : Memory I J T → Law (Memory I J T × Padded I (T + 1))
  | (last, secret) => (speak t.val (unpad (t.val + 1) last) (unpad (t.val + 2) secret)).map fun (Z, x) =>
    ((pad t.val Z, pad t.val x), pad t.val Z)

/-- Wait until `T` rounds are left. Then speak in the rounds of the given parity, and listen in the others. A party that
does not speak sends zeros. -/
def alternate (pos : 0 < T) (parity : ℕ) : Strategy (Σ t : Fin (T + 1), I t.val) (Memory I J T) where
  speak t s := if t < T ∧ t % 2 = parity then paddedTurn speak ⟨t % T, t.mod_lt pos⟩ s else .pure (s, fun _ => false)
  hear := fun t (last, secret) heard => (if t < T ∧ t % 2 ≠ parity then heard else last, secret)

/-- The party that speaks first. Its input is the previous message and its secret. -/
def firstSpeaker (pos : 0 < T) :
    Party (Σ t : Fin (T + 1), I t.val) (Memory I J T) (Table I T × Table J (T + 1)) (Table I 0 × Table J 0) where
  toStrategy := alternate speak pos 0
  start := fun (B, x) => (pad T B, pad (T + 1) x)
  output := fun (last, secret) => (unpad 0 last, unpad 0 secret)

/-- The party that listens first. Its input is its secret. -/
def firstListener (pos : 0 < T) :
    Party (Σ t : Fin (T + 1), I t.val) (Memory I J T) (Table J T) (Table I 0 × Table J 1) where
  toStrategy := alternate speak pos 1
  start y := (fun _ => false, pad T y)
  output := fun (last, secret) => (unpad 0 last, unpad 1 secret)

/-! ## They carry out the turns -/

/-- The transcript of the last `t` rounds, given the messages of these turns. -/
def Transcript.ofTurns : ∀ t, t ≤ T → Turns (Table I) t → Transcript (Σ t : Fin (T + 1), I t.val)
  | 0, _, _ => .silence
  | t + 1, _, (Z, later) => (ofTurns t (by omega) later).record t
    (if t % 2 = 0 then pad t Z else fun _ => false) (if t % 2 = 0 then fun _ => false else pad t Z)

/-- It can be read off these messages. -/
theorem isWiring_ofTurns [∀ t, Finite (I t)] (t : ℕ) (le : t ≤ T) : IsWiring (Transcript.ofTurns (I := I) t le) := by
  induction t with
  | zero => exact fun _ _ => .const _
  | succ t ih =>
    have sent : IsProj fun v : Table I t × Turns (Table I) t => pad (n := T + 1) t v.1 :=
      (isProj_pad t _).comp IsProj.id.fst
    exact IsWiring.record (fun u i => (ih (by omega) u i).comp IsProj.id.snd) t (.ite _ sent (.const _))
      (.ite _ (.const _) sent)

/-- The last `t` rounds are `t` turns, in which Alice speaks first if `t` is odd. The listener is about to hear a new
message, so it does not matter which message `m` it holds, unless no turn is left. -/
theorem talk_alternate (pos : 0 < T) (t : ℕ) (le : t ≤ T) (B : Table I t) (x : Table J (t + 1)) (y : Table J t)
    (m : Padded I (T + 1)) (knows : t = 0 → m = pad t B) :
    let speaker : Memory I J T := (pad t B, pad (t + 1) x)
    let listener : Memory I J T := (m, pad t y)
    talk (alternate speak pos 0) (alternate speak pos 1) t
        (if t % 2 = 1 then speaker else listener) (if t % 2 = 1 then listener else speaker) =
      (takeTurns speak t (B, x, y)).map fun (sent, Z, his, hers) =>
        (.ofTurns t le sent, (pad 0 Z, pad 0 hers), (pad 0 Z, pad 1 his)) := by
  induction t generalizing m with
  | zero => rw [knows rfl]; rfl
  | succ t ih =>
    have lt : t < T := le
    -- In round `t` one party speaks and the other listens.
    have speaks (parity s) : (alternate speak pos parity).speak t s =
        if t % 2 = parity then paddedTurn speak ⟨t, lt⟩ s else .pure (s, fun _ => false) := by
      simp only [alternate, Nat.mod_eq_of_lt lt, lt, true_and]
    have hears (parity last secret heard) : (alternate speak pos parity).hear t (last, secret) heard =
        (if t % 2 = parity then last else heard, secret) := by simp [alternate, lt]
    -- Then both know the new message `Z`, and they change roles.
    have later (Z x') := ih lt.le Z y x' (pad t Z) fun _ => rfl
    obtain ⟨now, before⟩ | ⟨now, before⟩ : t % 2 = 0 ∧ (t + 1) % 2 = 1 ∨ t % 2 = 1 ∧ (t + 1) % 2 = 0 := by omega
    all_goals
      simp only [now, zero_ne_one, ↓reduceIte] at later
      simp only [talk, takeTurns, Transcript.ofTurns, speaks, hears, now, before, zero_ne_one, one_ne_zero, ↓reduceIte,
        paddedTurn, unpad_pad, Law.pure_bind, Law.map_bind, Law.bind_map, Law.map_map, later]

/-- The two parties carry out the turns, in any number `k ≥ T` of rounds. -/
theorem carryOut_takeTurns [∀ t, Finite (I t)] (pos : 0 < T) (odd : T % 2 = 1) {k : ℕ} (enough : T ≤ k) :
    CarryOut (firstSpeaker speak pos) (firstListener speak pos) k (turnsExperiment speak T) := by
  induction k, enough using Nat.le_induction with
  | base =>
    refine ⟨_, isWiring_ofTurns T le_rfl, fun (B, x) y => ?_⟩
    have turns := talk_alternate speak pos T le_rfl B x y (fun _ => false) fun zero => absurd zero pos.ne'
    simp only [odd, ↓reduceIte] at turns
    simp only [converse, firstSpeaker, firstListener, turnsExperiment, turns, Law.map_map, unpad_pad]
  | succ k early ih =>
    -- In an earlier round both parties wait.
    obtain ⟨wires, free, same⟩ := ih
    refine ⟨_, free.record k (.const fun _ => false) (.const fun _ => false), fun x y => ?_⟩
    have waits (parity s) : (alternate speak pos parity).speak k s = .pure (s, fun _ => false) ∧
        ∀ heard, (alternate speak pos parity).hear k s heard = s := by simp [alternate, early.not_gt]
    calc _ = (converse (firstSpeaker speak pos) (firstListener speak pos) k x y).map fun (τ, outputs) =>
          (τ.record k (fun _ => false) (fun _ => false), outputs) := by
          simp only [converse, talk, firstSpeaker, firstListener, waits]; rfl
      _ = _ := by rw [same]; rfl

end Machines

open Machines

variable {α : Type} {e : α → Tree} {r : α → ℕ}

/-- **An odd number of turns is feasible if one turn is.** The messages and the secrets are tables of polynomially many
bits. The hypothesis `turn` says that one machine can sample `speak a t B x`, given `a`, a turn `t`, `B` and `x`. -/
theorem Feasible.takeTurns {I J : α → ℕ → Type} [∀ a t, Coded (I a t)] [∀ a t, Fintype (I a t)] [∀ a t, Coded (J a t)]
    [∀ a t, Fintype (J a t)] (T : α → ℕ)
    (speak : ∀ a t, Table (I a) (t + 1) → Table (J a) (t + 2) → Law (Table (I a) t × Table (J a) t))
    (hT : PTime e T) (odd : ∀ a, T a % 2 = 1) (few : ∀ a, T a ≤ r a)
    (hI : Listed (ext e fun a => Fin (T a + 1)) fun p => I p.1 p.2.val)
    (hJ : Listed (ext e fun a => Fin (T a + 2)) fun p => J p.1 p.2.val)
    (turn : PApprox
      (ext (ext e fun a => Fin (T a)) fun p => (I p.1 (p.2.val + 1) → Bool) × (J p.1 (p.2.val + 2) → Bool))
      fun q => speak q.1.1 q.1.2.val q.2.1 q.2.2) :
    Feasible e r fun a => turnsExperiment (speak a) (T a) := fun _ => by
  have pos (a) : 0 < T a := by have := odd a; omega
  have step : PApprox (ext e fun a => Fin (T a) × Memory (I a) (J a) (T a))
      fun p => paddedTurn (speak p.1) p.2.1 p.2.2 := by
    have : Listed (ext e fun a => Fin (T a)) fun p => I p.1 (p.2.val + 1) := hI⟪fun ⟨a, t⟩ => ⟨a, t.val + 1, by omega⟩⟫
    have : Listed (ext e fun a => Fin (T a)) fun p => J p.1 (p.2.val + 2) := hJ⟪fun ⟨a, t⟩ => ⟨a, t.val + 2, by omega⟩⟫
    unfold paddedTurn pad unpad
    ptime
  have : Listed e fun a => I a 0 := hI⟪fun a => ⟨a, 0, by omega⟩⟫
  have alice : Party.Efficient e fun a => firstSpeaker (speak a) (pos a) := by
    have : Listed e fun a => J a 0 := hJ⟪fun a => ⟨a, 0, by omega⟩⟫
    dsimp only [firstSpeaker, alternate]
    unfold pad unpad
    constructor <;> ptime
  have bob : Party.Efficient e fun a => firstListener (speak a) (pos a) := by
    have : Listed e fun a => J a 1 := hJ⟪fun a => ⟨a, 1, by omega⟩⟫
    dsimp only [firstListener, alternate]
    unfold pad unpad
    constructor <;> ptime
  exact ⟨1, alice, bob, fun a => carryOut_takeTurns _ _ (odd a) (by have := few a; omega)⟩

end PlantedClique
