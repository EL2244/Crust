import Vrf.Symmetric.Predict.Proof.Ascon
import Vrf.Symmetric.Predict.Proof.Crate
import Vrf.Symmetric.Ideal.Witness.Met
/-! # The premises of the bounds on prediction hold together -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Common hiding right
open Classical Vrf.Core Qrom Vole Fintype _root_.Vrf.Symmetric.Ideal.Witness _root_.Vrf.Symmetric.Ideal
abbrev tests := padded (In := In32) (Gp := Fin 2)
section
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (e : (z : Z') → Prog Z V (V' z))
/-- One query on a test of the offset and a check of a value, then a call of P and a request, and a guess at another value. -/
def guesser : ((mode X In32 e).probed tests).Player (List (In32 × Block)) := fun _ =>
  sums ![.inr (.peek (.inl (.inl (0, 0)))), .inr (.peek (.inr (1, 0)))]
    (Fin.cons (fun r : Option _ => if r.isSome then 1 else 0) (Fin.cons (fun r : Bool => if r then 1 else 0) finZeroElim)) >>= fun b =>
  .ask (.inl (.inr (true, 0))) fun y : Block => .ask (.inr (.output 0)) fun _ => .ret [(1, if b then y else 0)]
def guesserOn : (probedBy (keyedOn X In32 e) tests).Player (List (In32 × Block)) := guesser X e
/-- Its counts in the game of the mode and in that of the Ascon mode. -/
def Counts : Prop := let M := mode X In32 e; let S := probedBy (keyedOn X In32 e) tests
  ((∀ pk, Counted (M.probed tests).mark Mode.onP 1 1 1 1 (guesser X e pk)) ∧
    (∀ pk, Counted (M.probed tests).mark (M.onChecks tests) 1 1 1 1 (guesser X e pk)) ∧ ∀ pk, Law.Calls Mode.requests (guesser X e pk) 1) ∧
  (∀ pk, Counted S.mark onP 1 1 1 1 (guesserOn X e pk)) ∧ (∀ pk, Counted S.mark onChecks 1 1 1 1 (guesserOn X e pk)) ∧
    ∀ pk, Law.Calls requests (guesserOn X e pk) 1
theorem counts : Counts X e :=
  have two := fun p => (Fin.forall_fin_two (p := p)).2
  ⟨⟨fun _ => counted_after (two _ ⟨rfl, rfl⟩) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => counted_after (two _ ⟨rfl, rfl⟩) fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => calls_after (two _ ⟨rfl, rfl⟩) fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun _ => counted_after (two _ ⟨rfl, rfl⟩) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => counted_after (two _ ⟨rfl, rfl⟩) fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => calls_after (two _ ⟨rfl, rfl⟩) fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
end
/-- The Ascon mode beside the oracles of the crate, with its tests and padded checks on inputs of 32 bytes, meets the premises of
Predicting at m' = 4, j = 3 and η = 2^-128, and those of Predicting128 at the work 2^64. -/
def PredictMeets : Prop := ∀ s : Coded.Size, let P := Coded.P s In32; let e := shared P; let M := mode expand In32 e
  let r : ℕ := 1; let q : ℕ := 1; let d : ℕ := 1; let h : ℕ := 1; let u : ℕ := 1; let n : ℕ := 1; let g : ℕ := 1
  ModeMeets ∧ AsconMeets ∧ Counts expand e ∧ (∀ p, mass (unif _) {s | tests (some s) p ≠ tests none p} ≤ 1 / 2 ^ 128) ∧
  (((3 : ℕ) + 2) * (4 : ℕ) : ℝ) / card M.Key ≤ 1 / 2 ^ 128 ∧ 4 < card M.X ∧
  work (r * q) (max d (n + 2)) (h + g) ≤ 2 ^ 64 ∧ work q d (2 * u + g + 3 : ℕ) ≤ 2 ^ 64
set_option exponentiation.threshold 320 in
theorem predictMeets : PredictMeets := fun s => by
  intro P e M r q d h u n g
  have a : card M.X = 2 ^ 320 := card_block
  have b : card M.Key = 2 ^ 136 := Keys.card_selfKey
  refine ⟨modeMeets, asconMeets, counts expand e, fun p => by convert paddedShare In32 (Fin 2) p, by rw [b]; norm_num, ?_,
    work_small (by norm_num [r, q, d, n]) (by norm_num [h, g]), work_small (by norm_num [q, d]) (by norm_num [u, g])⟩
  rw [a]; exact (show 4 < 2 ^ 3 by decide).trans_le (Nat.pow_le_pow_right two_pos (by decide))
/-- In the crate's own game it tests an offset, asks for a value and guesses it at another input. -/
def prober (u : Setting) : (probed In32 u).Player (List (In32 × Block)) := fun _ =>
  .ask (.inr (.peek (.inl (.inl (0, 0))))) fun _ => .ask (.inr (.output 0)) fun y => .ret [(1, y.getD 0)]
/-- The oracles of that game at the recommended set. -/
def probedWorld : Env _ (Oracles In32 (Coded.setting .recommended)) := aesWorld ..
open Keyed in
/-- On one permutation of 128-bit blocks, one query on both directions, then one keyed call at the secret. -/
def keyedCall : Prog (Call (fun _ : Unit => Math.Bits 128) (Math.Bits 128) Unit Bool) (Call.Reply (fun _ => Bool) fun _ => Bool) Prop :=
  sums ![.fwd () 0, .inv () 0] (Fin.cons (· 0) (Fin.cons (· 0) finZeroElim)) >>= fun b =>
    .ask (.keyed 1 fun _ => { key := (), z := id, lam := id }) fun y => .ret (b ∧ y 0 = 0)
/-- The first makes two calls of the owner. The second meets the premises of the root form beside a random oracle. -/
def ProbesMeet : Prop := (∀ s pk, Law.Calls Sum.isRight (prober (Coded.setting s) pk) 2) ∧
  Quantum.Tabled (Env.random fun _ : Bool => unif Bool) all ∧
  Counted (Keyed.Call.oracle all) Keyed.Call.counted 1 1 1 0 keyedCall ∧ Law.Calls Keyed.Call.batch keyedCall 1
theorem probesMeet : ProbesMeet :=
  have two := fun p => (Fin.forall_fin_two (p := p)).2
  ⟨fun _ _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, Proof.whole_tabled (Proof.whole_random _) _,
    counted_after (two _ ⟨rfl, rfl⟩) fun _ => ⟨le_rfl, fun _ => trivial⟩, calls_after (two _ ⟨rfl, rfl⟩) fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
/-! The theorems apply to this player. -/
attribute [local irreducible] NoDraw in
example (s : Coded.Size) : True := by
  obtain ⟨m, a, c, t, e, f, w, w'⟩ := predictMeets s
  obtain ⟨-, ok, hE, l, g, -⟩ := m s
  obtain ⟨he, h₁, h₂, -, -, -, -, h⟩ := a s
  have := Predict.predicting _ _ _ _ _ _ _ _ _ _ _ _ ok hE l g _ _ _ tests _ _ _ _ _ _ _ _ _ 1 4 3 _ t e f c.1.1 c.1.2.1 c.1.2.2
  have := predicting128 _ _ _ _ _ _ _ _ he h₁ h₂ hE _ _ _ tests _ 1 1 1 1 1 1 1 1 1 _ t c.2.1 c.2.2.1 c.2.2.2 (by norm_num) w w' (by norm_num) h
  have := fun B V => Keyed.Root.search _ _ _ _ _ _ _ _ (unif _) B _ _ _ _ _ _ _ _ 1 (1 / 2 ^ 128) 0 V probesMeet.2.1 (by norm_num) probesMeet.2.2.1 probesMeet.2.2.2
  trivial
end Vrf.Symmetric.AsconVrf
