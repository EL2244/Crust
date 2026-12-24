import OneWayActions.Actions.Basic
import OneWayActions.Actions.Induced
import OneWayActions.Actions.InQuotients
import OneWayActions.OneOracle.Operations

/-!
# The action on encodings

A point of the induced action is written as a string that holds the encoding of its position, and its coset in the open.
Strings that are not points stay where they are. If the action on positions passes to the quotients, then one vote computes
it.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Classical Filter Shared

/-- Machines and circuits write the elements of `G n` with polynomially many bits. -/
structure HasShortElements (G : ℕ → Type) [∀ n, Coded (G n)] [∀ n, Bits (G n)] : Prop where
  code : Bounded enc G
  bits : PolyBounded fun n => len (G n)
  faithful : ∀ n, Faithful (G n)

/-- For every `n`, a subgroup `M n` of `G n` acts on the positions of the `n`-th tower, and respects its hashes. -/
structure Blueprints {Ω : ℕ → Type} [∀ n, Finite (Ω n)] (T : Towers Ω) (M G : ℕ → Type) [∀ n, Group (M n)]
    [∀ n, MulAction (M n) (Ω n)] [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, Coded (G n)] [∀ n, Bits (G n)] where
  nth : ∀ n, Blueprint (M n) (G n) (Ω n)
  invariant : ∀ n, (T.tower n).Invariant (M n)
  short : HasShortElements G

namespace Blueprints
variable {Ω M G : ℕ → Type} [∀ n, Finite (Ω n)] {T : Towers Ω} [∀ n, Group (M n)] [∀ n, MulAction (M n) (Ω n)]
  [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, Coded (G n)] [∀ n, Bits (G n)] (B : Blueprints T M G)
  (w : T.hashing.World) (n : ℕ)

/-! ## Points as strings -/

/-- The length of a point: room for an encoding and for a group element. -/
def length : ℕ := T.length n + poly B.short.bits.choose n

@[ptime] theorem ptime_length {α : Type} {e : α → Tree} {n : α → ℕ} (h : PTime e n) : PTime e fun a => B.length (n a) := by
  unfold length
  ptime

@[fun_prop] theorem polyBounded_length : PolyBounded B.length := by
  unfold length Towers.length poly
  fun_prop

theorem card_le : Nat.card (Str (T.length n) × (B.nth n).Coset) ≤ 2 ^ B.length n := by
  have := B.short.faithful n
  have := Fintype.ofFinite (G n)
  rw [Nat.card_prod, length, pow_add]
  refine Nat.mul_le_mul (by simp) ?_
  calc Nat.card (B.nth n).Coset ≤ Nat.card (G n) := Nat.card_le_card_of_surjective _ QuotientGroup.mk_surjective
    _ ≤ 2 ^ len (G n) := Nat.card_eq_fintype_card.trans_le card_le_two_pow_len
    _ ≤ _ := Nat.pow_le_pow_right two_pos (B.short.bits.choose_spec n)

theorem card_point_le : Nat.card (B.nth n).Point ≤ 2 ^ B.length n := by
  refine le_trans ?_ (B.card_le n)
  rw [Nat.card_prod, Nat.card_prod]
  exact Nat.mul_le_mul_right _ <| (T.card_le n).trans <|
    (Nat.pow_le_pow_right two_pos (show _ ≤ T.length n by rw [Towers.length]; omega)).trans (by simp)

/-- A fixed way to write an encoding and a coset as one string. Any way will do, since the oracle can compute it. -/
def join : Str (T.length n) × (B.nth n).Coset ↪ Str (B.length n) :=
  letI := Fintype.ofFinite (Str (T.length n) × (B.nth n).Coset)
  (Function.Embedding.nonempty_of_card_le (Fintype.card_eq_nat_card.trans_le ((B.card_le n).trans (by simp)))).some

/-- The encoding and the coset in a string. -/
def split : Str (B.length n) → Str (T.length n) × (B.nth n).Coset := Function.invFun (B.join n)

/-- The string of a point. -/
def write (x : (B.nth n).Point) : Str (B.length n) := B.join n (T.encode w n x.1, x.2)

/-- The point that the string `s` stands for, if its encoding stands for `p`. -/
def point (s : Str (B.length n)) (p : Option (Ω n)) : Option (B.nth n).Point :=
  if B.join n (B.split n s) = s then p.map (·, (B.split n s).2) else none

/-- The point that a string really stands for. -/
def read (s : Str (B.length n)) : Option (B.nth n).Point := B.point n s (T.decode w n (B.split n s).1)

variable {w n}

@[simp] theorem read_write (x : (B.nth n).Point) : B.read w n (B.write w n x) = some x := by
  simp [read, write, point, split, Function.leftInverse_invFun (B.join n).injective _]

theorem write_of_read {s : Str (B.length n)} {x : (B.nth n).Point} (h : B.read w n s = some x) : B.write w n x = s := by
  obtain ⟨valid, found⟩ := Option.ite_none_right_eq_some.1 h
  obtain ⟨z, decoded, rfl⟩ := Option.map_eq_some_iff.1 found
  rwa [write, T.decode_eq_some.1 decoded]

@[simp] theorem write_inj {x y : (B.nth n).Point} : B.write w n x = B.write w n y ↔ x = y :=
  ⟨fun eq => by simpa using congrArg (B.read w n) eq, congrArg _⟩

/-! ## The action -/

variable (w n)

/-- The action on strings. -/
def act (g : G n) (s : Str (B.length n)) : Str (B.length n) :=
  (B.read w n s).elim s fun x => B.write w n ((B.nth n).act g x)

theorem act_one (s : Str (B.length n)) : B.act w n 1 s = s := by
  cases h : B.read w n s with
  | none => simp [act, h]
  | some x => simp [act, h, Blueprint.act_one, B.write_of_read h]

theorem act_mul (g h : G n) (s : Str (B.length n)) : B.act w n (g * h) s = B.act w n g (B.act w n h s) := by
  cases eq : B.read w n s <;> simp [act, eq, Blueprint.act_mul]

/-- **The action of `G n`** in the world `w`. -/
@[reducible] def action : Action (G n) where
  length := B.length n
  act := MonoidHom.toHomPerm
    { toFun := B.act w n, map_one' := funext (B.act_one w n), map_mul' := fun g h => funext (B.act_mul w n g h) }
  points := (B.nth n).points.map (B.write w n)
  invariant g := show Law.map _ (B.act w n g) = _ by
    simpa [act] using congrArg (Law.map · (B.write w n)) ((B.nth n).points_map_act g)

theorem action_write (g : G n) (x : (B.nth n).Point) :
    (B.action w n).act g (B.write w n x) = B.write w n ((B.nth n).act g x) :=
  show B.act w n g _ = _ by simp [act]

theorem free : (B.action w n).Free := fun s mem g fixed => by
  obtain ⟨x, possible, rfl⟩ := Law.mem_support_map.1 mem
  rw [action_write, write_inj] at fixed
  exact (B.nth n).eq_one_of_act_eq possible fixed

/-- The orbits have the same probabilities as the orbits of positions. -/
theorem orbitMass_eq {s : Str (B.length n)} (mem : s ∈ (B.action w n).points.support) :
    ∃ z ∈ (B.nth n).start.support, (B.action w n).orbitMass s = (B.nth n).start.pr fun z' => ∃ m : M n, m • z = z' := by
  obtain ⟨x, possible, rfl⟩ := Law.mem_support_map.1 mem
  refine ⟨x.1, (Law.mem_support_prod.1 possible).1, ?_⟩
  rw [← Law.prod_map_fst (B.nth n).start (unif (B.nth n).Coset)]
  exact (B.nth n).points.pr_congr fun y =>
    (exists_congr fun g => by rw [action_write, write_inj]).trans ((B.nth n).exists_act_eq (x := x) (y := y))

/-! ## A vote computes it -/

/-- Move a position, or its hash, by `m`. -/
def move {n : ℕ} (m : M n) : Operation (Ω n) Unit := fun r p _ => p.elim (.inl ()) fun z => .inr (r (m • z))

include B in
theorem passes_move (m : M n) : (T.tower n).Passes (move m) := fun j _ _ => RandomHash.passes_of_forall fun
  | _, none, _ => rfl
  | ω, some z, _ =>
    congrArg Sum.inr ((RandomHash.rep_eq_rep _ ω).2 (B.invariant n j ω m _ _ (RandomHash.hash_rep _ ω z)))

/-- To apply `g`, move the coset in the open, and let a vote move the position by what is left of `g`. -/
theorem eventually_acts :
    ∀ᶠ w in T.hashing.worlds, w.oracle.Efficient fun n (p : G n × Str (B.length n)) => B.act w n p.1 p.2 := by
  have parameter : PTime enc fun a : Σ n, G n × Str (B.length n) => a.1 := PTime.self.sigmaFst
  have operates := T.eventually_operates parameter (bounded_str (B.ptime_length parameter))
    (passes := fun a => B.passes_move a.1 ((B.nth a.1).rest a.2.1 (B.split a.1 a.2.2).2))
    (y := fun a => (B.split a.1 a.2.2).1) (y' := fun _ => 0)
    (finish := fun ⟨n, g, s⟩ => Sum.elim (fun _ => s) fun y =>
      if B.join n (B.split n s) = s then B.join n (y, g • (B.split n s).2) else s)
  refine operates.mono fun w computes => Oracle.computes_iff.2 ((Oracle.computes_iff.1 computes).congr fun ⟨n, g, s⟩ => ?_)
  simp only [act, read, point]
  split_ifs <;> cases T.decode w n (B.split n s).1 <;> rfl

/-- **The action is efficient** in almost all worlds. -/
theorem eventually_efficient : ∀ᶠ w in T.hashing.worlds, Action.IsEfficient w.oracle (B.action w) := by
  have computed : PTime enc B.length := B.ptime_length .self
  have samples := T.eventually_samples computed B.card_point_le (bounded_str computed) (fun n => (B.nth n).points)
    (fun _ x => x.1) fun n x y => B.join n (y, x.2)
  filter_upwards [B.eventually_acts, samples] with w acts samples
  exact ⟨computed.polyTime, acts, samples⟩

end Blueprints
end OneWayActions
