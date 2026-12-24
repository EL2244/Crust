import Vrf.Vole.AesHide.Witness.QuantumPins
import Vrf.Vole.AesHide.Statement.QuantumMeaning
import Vrf.Vole.AesHide.Statement.Unveil
import Vrf.Vole.AesHide.Statement.Keyed
import Vrf.Vole.AesHide.Statement.Wrappers
import Vrf.Vole.AesHide.Proof.Shape
/-! # The premises hold together at nine trees, 112 bits and commitments of 136 bits -/
noncomputable section
namespace Vrf.Vole.Cipher.Met
open Classical Common Fintype Nizk Qrom Quantum
attribute [local irreducible] List.finRange

abbrev P : Params := sample' 9 112 136
/-- A side world with one random bit. -/
abbrev Bit : Unit → Type := fun _ => Bool
abbrev side : Env Unit Bit := .random fun _ => unif Bool
/-- One user with one true statement, which has a witness for each offset. -/
def users : Users P Unit := ⟨id, fun _ => True, fun _ x => Sum.elim x fun _ => x 0 * x 1⟩
def off : Off := Classical.arbitrary _
abbrev wit : Wits (S := P.S) P.R Bit := users.at' fun _ => off
/-- It asks for a proof, hashes the salt, and outputs a. -/
def player {W α : Type} (w : W) (a : α) : Asker Bit (V P) P.St W (Proof (ops P)) α :=
  .ask (.prove () w) fun _ => .ask (.hash (.inl (.salt ()))) fun _ => .ret a
/-- It calls AES-128 in a layer with one slot, hashes the salt, and asks for a proof. -/
def foe : Foe P Bit := ⟨{ X := Blk, V := Blk, W := Unit, K := 1 }, fun z => if z = (0, 0, ()) then 1 else 0, fun _ =>
  .layer Finset.univ (fun x => .ask (.hash (.inr (.inl (0, true, x)))) .ret) <|
    .ask (.hash (.inl (.salt ()))) fun _ => .ask (.prove () ()) fun π => .ret (π.isSome = true)⟩
/-- It tests a guess, and sends the call for one hidden node. -/
def keyed : Prog (Keyed.Call (fun _ : Blk => Blk) (Secret Unit Unit) (Unit × Blk) Unit) (Keyed.Call.Reply (fun _ => Bool) Bit) Bool :=
  .ask (.test ((), 0)) fun r => .ask (.keyed 1 fun _ => nodeCall () 0 0 0 1) fun _ => .ret r

/-- The set is in order and meets the page's sizes. -/
theorem set_met : (Finite P.St ∧ Finite P.Y ∧ Finite P.Lane ∧ Nonempty (Fintype (Pt P))) ∧ (P.Ok ∧ P.G.Exact ∧ P.R.Graded (P.dm + 1)) ∧
    keys P ≤ 2 ^ 10 ∧ nvHide P ≤ 2 ^ 24 ∧ 2 ≤ card P.G.Chal ∧ 2 ^ 41 ≤ P.thr ∧ P.thr ≤ 2 ^ 64 ∧ 0 < P.thr := by
  obtain ⟨a, b, c, ok, ex, gr, ch, -⟩ := premises_at 9 112 136 (by decide) (by decide) (by decide) (by decide) (by decide)
  have blocks (i) : blocks P i = (136 + 712 + 12 * (Crt.depth 9 112 i - 1 + 1) + 127) / 128 := rfl
  have E : card P.G.E = 312 := card_E ..
  have := finite_pt P
  refine ⟨⟨a, b, c, ⟨.ofFinite _⟩⟩, ⟨ok, ex, gr⟩, ?_, ?_, ch.trans_eq (@Nat.card_eq_fintype_card _ (_)), by decide, by decide, by decide⟩ <;>
    simp only [nvHide, keys, blocks, E] <;> decide +kernel
theorem users_ok : users.Ok := fun _ x _ => ⟨fun _ => ⟨fun _ => by
  show algebraMap F2 (Math.Gf 128) (x 0 * x 1) + algebraMap F2 _ (x 0) * algebraMap F2 _ (x 1) = 0
  rw [map_mul, CharTwo.add_self_eq_zero], fun _ _ _ => rfl⟩, rfl⟩
/-- The user and its witness are in order, beside a side world that is steady and a table. -/
theorem users_met : users.Ok ∧ users.true' () ∧ wit.Valid ∧
    (∀ s, Leaves (fun y => ∀ x ∈ y, x.1 ∘ .inl ≠ 0 ∧ x.1 ∘ .inl ≠ num 1) (wit s)) ∧ Math.Steady side ∧ Tabled side Qrom.all := by
  refine ⟨users_ok, trivial, fun s => ⟨trivial, fun y hy => ?_⟩, fun s y hy => ?_, Math.steady_random _, Lifting.tabled_random ..⟩ <;>
    cases (Option.ite_none_right_eq_some.1 hy).2
  exacts [⟨(users_ok s _ trivial).1, fun _ => off.2.1⟩, off.2]
theorem counted {Q α : Type} {R : Q → Type} {p : Prog Q R α} {a o} (h : Law.Calls o p 1) : Counted a o 1 1 1 1 p :=
  (Counted.classical h).mono zero_le_one zero_le_one zero_le_one le_rfl
theorem unit {S : Regs} (b : S.Basis) : Quantum.mass (fun z => if z = b then 1 else 0) = 1 := by simp [Quantum.mass, apply_ite]
/-- Players with one request or batch and one query keep their counts, and so does an attacker with a layer. -/
theorem players_met : (∀ (W α : Type) (w : W) (a : α), (player w a).Fits 1 1) ∧
    (∀ (α : Type) (a : α), Plays 1 1 1 1 1 (player () a) ∧ Plays 1 1 1 1 (2 ^ 64) (player () a)) ∧
    (foe.Meets hashing (Law.Plain (fun c => !(c matches .prove ..)) · 1) 1 1 1 ∧
      Law.Calls (· matches .prove ..) (foe.tree ()).skel 1 ∧ ∀ v : foe.S.V, v + v = 0) ∧
    Counted (Keyed.Call.oracle Qrom.all) Keyed.Call.counted 1 1 1 1 keyed ∧ Law.Calls Keyed.Call.batch keyed 1 := by
  have f (W α : Type) (w : W) (a : α) : (player w a).Fits 1 1 :=
    ⟨⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  refine ⟨f, fun α a => ⟨⟨counted (f _ _ () a).1, (f _ _ () a).2⟩, counted (f _ _ () a).1, Nat.one_le_two_pow, fun _ =>
    ⟨Nat.zero_le _, fun _ => trivial⟩⟩, ⟨⟨by unfold foe; convert unit _, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩,
      (Finset.card_fin 1).le, le_rfl, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ?_, fun x : Blk => funext fun k => CharTwo.add_self_eq_zero (x k)⟩,
    counted ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
/-- All premises on users, sets and players at once, with 2^64 requests allowed. -/
theorem offsets_met : ∃ (P : Params) (_ : Fintype (Pt P)) (_ : Fintype P.St) (A : Users P Unit), A.Ok ∧ (∃ s, A.true' s) ∧
    P.Ok ∧ P.G.Exact ∧ P.R.Graded (P.dm + 1) ∧ keys P ≤ 2 ^ 10 ∧ nvHide P ≤ 2 ^ 24 ∧ 2 ≤ card P.G.Chal ∧ 2 ^ 41 ≤ P.thr ∧ P.thr ≤ 2 ^ 64 ∧
    ∃ p : Asker Bit (V P) P.St Unit (Proof (ops P)) (Unit × Blk), Plays 1 1 1 1 (2 ^ 64) p :=
  let ⟨⟨_, _, _, ⟨i⟩⟩, ⟨a, b, c⟩, d, e, f, g, h, _⟩ := set_met
  ⟨P, i, inferInstance, users, users_ok, ⟨(), trivial⟩, a, b, c, d, e, by convert f, g, h, _, (players_met.2.1 _ ((), 0)).2⟩
/-- Each set has proofs in both forms. At this set a simulated proof notes the verifier's labels, and the pins of the finders have a case. -/
theorem types_met : (∀ P : Params, Nonempty (Proof (ops P)) ∧ Nonempty (Proof (opsTwo P)) ∧
      ∃ O : Ops P.R (Z P) (V P), Nonempty (Faker O) ∧ Nonempty (Proof O)) ∧
    (∃ m : Made P, (∃ ω s w x i c, m = made ω s w x i c) ∧ m.note.1 = m.v.lab ∧ (∃ π : Proof (ops P), π.opening = m.o ∧ π.later.c = m.c) ∧
      ∃ π : Proof (opsTwo P), π.opening = m.o ∧ π.later.c = m.c) ∧
    ∃ (g : (c : Chk P Unit) → Checked P Bit c) (A : Foe P Bit) (k : _), A.tree () = .ask (.hash (.inl (.salt ()))) k ∧ g (.inr ()) = true := by
  have a (P : Params) : Proof (ops P) := ⟨(), 0, 0, fun _ => 0, 0, (), 0, (), nofun, 0, 0, (0 : Fin (2 ^ 32))⟩
  let m : Made P := made 1 () 0 (1, 0, Classical.arbitrary _) 0 0
  exact ⟨fun P => ⟨⟨a P⟩, ⟨⟨(), 0, 0, fun _ => 0, 0, (), 0, (), nofun, 0, 0, (0 : Fin (2 ^ 32))⟩⟩, ops P, ⟨faker P⟩, ⟨a P⟩⟩,
    ⟨m, ⟨_, _, _, _, _, _, rfl⟩, made_note .., ⟨⟨(), 0, 0, m.o, 0, (), 0, (), nofun, 0, m.c, m.i⟩, rfl, rfl⟩,
      ⟨(), 0, 0, m.o, 0, (), 0, (), nofun, 0, m.c, m.i⟩, rfl, rfl⟩,
    fun | .inl (.other _) => true | .inl (.hash _) => Classical.arbitrary _ | .inl (.prove ..) => none | .inr _ => true,
    ⟨Qrom.bare, fun _ => 1, fun _ => .ask (.hash (.inl (.salt ()))) fun _ => .ret True⟩, _, rfl, rfl⟩
/-- A player that also calls the side world keeps both counts, and tables of replies exist for each set. -/
theorem side_met : (∃ p : Asker Bit (V P) P.St Unit (Proof (ops P)) Bool, Plays 1 1 1 1 1 p ∧
      Counted (fun c => !(c matches .prove ..)) (· matches .other _) 1 1 1 1 p ∧ ¬ Law.Calls (· matches .other _) p 0) ∧
    ∀ P : Params, Nonempty ((c : Ask Empty (Z P) P.St Unit) → c.Reply (fun _ => Unit) (V P) (Proof (ops P))) :=
  ⟨⟨.ask (.other ()) (player ()), ⟨counted ⟨Nat.zero_le _, fun a => (players_met.1 _ _ () a).1⟩,
      Nat.zero_le _, fun a => (players_met.1 _ _ () a).2⟩,
      counted ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun h => absurd h.1 (by decide)⟩,
    fun _ => ⟨fun | .other _ => () | .hash _ => Classical.arbitrary _ | .prove .. => none⟩⟩
/-- The user's witness is handed out. One keyed call of either form is not wild for Q = ν = 1, the same call twice is wild,
and the keyed player is wild with chance zero. -/
theorem wild_met : wit () = pure (some (users.wit () off, (say ()).2)) ∧ (∀ (s : Secret Unit Unit) (y : Blk),
    ¬ Wild 1 1 s [⟨nodeCall () 0 0 0 1, y⟩] ∧ ¬ Wild 1 1 s [⟨padCall () () 0 0, y⟩] ∧
    Wild 2 2 s [⟨nodeCall () 0 0 0 1, y⟩, ⟨nodeCall () 0 0 0 1, y⟩]) ∧
    (Keyed.chance (unif _) tested side false keyed fun r => Wild 1 1 r.2.1 r.2.2) = 0 := by
  have one (s : Secret Unit Unit) (r) (h : (∃ u k up x b, r.1 = nodeCall u k up x b) ∨ ∃ u j k x, r.1 = padCall u j k x) :
      ¬ Wild 1 1 s [r] := by
    rintro (n | ⟨r', m, a, b⟩ | ⟨k, n⟩ | n)
    · exact n.false
    · cases List.mem_singleton.1 m
      rcases h with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩
      exacts [a _ _ _ _ _ e, b _ _ _ _ e]
    · exact n.not_ge List.countP_le_length
    · exact n (List.nodup_singleton _)
  refine ⟨congrArg pure (if_pos trivial), fun s y => ⟨one _ _ (.inl ⟨_, _, _, _, _, rfl⟩), one _ _ (.inr ⟨_, _, _, _, rfl⟩),
    .inr (.inr (.inr (by simp)))⟩, ?_⟩
  have l : Leaves (fun r => ¬ Wild 1 1 r.2.1 r.2.2) (Keyed.game (unif _) tested false keyed) :=
    fun s _ y => one s ⟨nodeCall () 0 0 0 1, y 0⟩ (.inl ⟨_, _, _, _, _, rfl⟩)
  refine (ENNReal.toReal_eq_zero_iff _).2 (.inl ((PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun r h => ?_)))
  obtain ⟨u, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨x, k, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact lawWith_leaves l u x k
end Vrf.Vole.Cipher.Met
