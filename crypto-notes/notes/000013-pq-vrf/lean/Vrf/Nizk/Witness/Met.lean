import Vrf.Nizk.Main
import Vrf.Nizk.Statement.Parts
/-! # Points of a hash in two steps, and premises that hold together -/
noncomputable section
namespace Vrf.Nizk.Witness
open Classical Common
/-- Even numbers are marked points, whose half the inner hash reads, and odd numbers are not marked. -/
def evens : Digests fun _ : ℕ => Fin 256 → Bool where
  A := ℕ
  D := Fin 256 → Bool
  B := Unit
  F _ := ℕ
  O _ := Fin 256 → Bool
  k _ := 1
  ι := ⟨(2 * ·.2), fun _ => .refl _, fun ⟨_, _⟩ ⟨_, _⟩ e => congrArg _ (Nat.eq_of_mul_eq_mul_left two_pos e)⟩
  parts _ p _ := p
/-- With digests of 256 bits there are inner, outer and unmarked points, and each has an answer. -/
theorem pointsMet : Nonempty evens.Pt ∧ Nonempty evens.ι.Rest ∧ (∀ y : evens.Pt, Nonempty (evens.Ans y)) ∧
    Nonempty (evens.Ans (.inner (0 : ℕ))) ∧ Nonempty (evens.Ans (.outer () fun _ _ => false)) :=
  ⟨⟨.inner (0 : ℕ)⟩, ⟨⟨(1 : ℕ), fun (x : Σ _ : Unit, ℕ) (e : 2 * x.2 = 1) => by omega⟩⟩,
    fun | .inner _ | .outer .. | .rest _ => ⟨fun _ => false⟩, ⟨fun _ => false⟩, ⟨fun _ => false⟩⟩

abbrev Pair := Big × Big
abbrev Bit : Unit → Type := fun _ => Bool
/-- Two copies of the proof for a linear map, each on a hash of its own. -/
def twins (_ : Fin 2) := Witness.linear flat id
def coins (_ : Fin 2) (_ : Pair × Pair) := unif Big
abbrev Hashes : (Σ _ : Fin 2, Pair × Pair) → Type := All fun _ _ => Big
abbrev Of (A : Type) := Σ _ : Fin 2, A
/-- Players that make a further call and a query, and then have a proof simulated and checked, ask for a proof, or name a claim. -/
def trier : Trier Bit Hashes (Of Pair) (Of Pair) (Of (Pair × Pair)) (Of Unit) Bool :=
  .ask (.other ()) fun _ => .ask (.hash ⟨0, 0⟩) fun _ => .ask (.simulate ⟨0, (0, 1)⟩) fun π => .ask (.check ⟨1, (0, 1)⟩ (π.getD ⟨1, 0⟩)) fun r => .ret r.1
def asker : Asker Bit Hashes (Of Pair) (Of Pair) (Of (Pair × Pair)) Prop :=
  .ask (.other ()) fun _ => .ask (.hash ⟨0, 0⟩) fun _ => .ask (.prove ⟨1, (1, 0)⟩ ⟨1, (1, 1)⟩) fun π => .ret π.isSome
def claimer : World Bit Hashes (Of Pair × Of (Pair × Pair)) :=
  .ask (.inl ()) fun _ => .ask (.inr ⟨1, 0⟩) fun c => .ret (⟨1, (0, 1)⟩, ⟨1, 0, c, 0⟩)
/-- The premises on systems side by side hold together at two copies over a field of 2^128 elements. -/
theorem sumsMet : (∀ i, Nonempty (Pair × Pair) ∧ Nonempty (Pair × Pair × Pair) ∧ (twins i).Lawful 0 1 1 0) ∧ (∀ i, (twins i).Lawful 0 1 1 0) ∧
    (∀ i, (twins i).Complete (coins i) fun _ => 0) ∧ (∀ i, (twins i).Sound (coins i) fun q => (q + 1) / 2 ^ 128) ∧
    (∀ i, (twins i).Hides (coins i) fun q n => n * (q + n) / 2 ^ 128) ∧ (∀ i, (twins i).SimSound (coins i) fun q _ m => (q + m) / 2 ^ 128) ∧
    (∀ i, (twins i).Extracts (coins i) fun q _ m => (q + m) / 2 ^ 128) ∧
    trier.Fits 1 1 1 ∧ trier.Quiet ∧ Law.Calls (Try.others fun _ => true) trier 1 ∧ asker.Fits 1 1 ∧
    Law.Calls (Ask.others fun _ => true) asker 1 ∧ Law.Calls Sum.isRight claimer 1 ∧ Law.Calls (Sum.elim (fun _ => true) fun _ => false) claimer 1 :=
  have ⟨_, _, _, l, c, h, s, t, e, _⟩ := Nizk.figures
  have z {n : ℕ} : 0 ≤ n := Nat.zero_le n
  ⟨fun _ => ⟨⟨0⟩, ⟨0⟩, l⟩, fun _ => l, fun _ => c, fun _ => s, fun _ => h, fun _ => t, fun _ => e,
    ⟨⟨z, fun _ => ⟨le_rfl, fun _ => ⟨z, fun _ => ⟨z, fun _ => trivial⟩⟩⟩⟩, ⟨z, fun _ => ⟨z, fun _ => ⟨le_rfl, fun _ => ⟨z, fun _ => trivial⟩⟩⟩⟩,
      z, fun _ => ⟨z, fun _ => ⟨z, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    ⟨z, fun _ => ⟨z, fun _ => ⟨z, fun _ => ⟨z, fun _ => trivial⟩⟩⟩⟩, ⟨le_rfl, fun _ => ⟨z, fun _ => ⟨z, fun _ => ⟨z, fun _ => trivial⟩⟩⟩⟩,
    ⟨⟨z, fun _ => ⟨le_rfl, fun _ => ⟨z, fun _ => trivial⟩⟩⟩, z, fun _ => ⟨z, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨z, fun _ => ⟨z, fun _ => trivial⟩⟩⟩, ⟨z, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, le_rfl, fun _ => ⟨z, fun _ => trivial⟩⟩
/-- A witness with a further bit maps to the witness alone. -/
def relabel : Hom (fun (s : Pair) (w : Pair × Bool) => flat w.1 = s) fun s w => flat w = s :=
  ⟨id, some, fun _ => Prod.fst, fun _ => (·, false), fun _ => rfl, fun _ _ => id, fun _ _ => id⟩
/-- The premises on moving a system hold at one copy: along a map that drops part of the witness (there is no secret part), and into the family of both hashes. -/
theorem movesMet : (∀ s w, flat w.1 = s → (fun _ _ => ()) s ((twins 0).secret (relabel.wit s w)) = (fun _ => ()) w) ∧
    let ι : Into (fun _ : Pair × Pair => Big) Hashes := part (Z := fun _ : Fin 2 => Pair × Pair) (fun _ _ => Big) 0
    (∀ z, ((fun y : Of (Pair × Pair) => coins y.1 y.2) (ι.e z)).map (ι.m z) = coins 0 z) ∧ Nonempty ι.Rest :=
  ⟨fun _ _ _ => rfl, fun _ => PMF.map_id _, ⟨other (Z := fun _ : Fin 2 => Pair × Pair) (V := fun _ _ => Big) (i := 0) (j := 1) (by decide) 0⟩⟩
/-- The premises of the laws on one system hold at the two copies side by side, for the same players, on random oracles. -/
theorem gamesMet : (System.pi twins).Lawful 0 1 1 0 ∧ (∀ z, (System.pi twins).set (System.pi twins).start z = none) ∧
    (∀ u z, (System.pi twins).guess u z = []) ∧ Nonempty (Env (Unit ⊕ Of (Pair × Pair)) (Two Bit Hashes)) ∧
    Law.Calls (· matches .simulate _) trier 1 ∧ Law.Calls (· matches .check ..) trier 1 ∧ Law.Calls (· matches .prove ..) asker 1 ∧
    Law.Calls (· matches .simulate _) (System.plain claimer : Trier Bit Hashes (Of Pair) (Of Pair) (Of (Pair × Pair)) (Of Unit) _) 0 :=
  have ⟨_, l, _, _, _, _, _, t, _, _, a, _⟩ := sumsMet
  ⟨.pi twins l, fun _ => rfl, fun _ _ => rfl, ⟨rom (.random fun _ => unif Bool) fun z => coins z.1 z.2⟩, t.2.1, t.2.2, a.2,
    le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
/-- Codes of the answers of oracles agree in the three worlds, and are one-to-one. -/
theorem codesMet : ∃ (code : (c : Unit ⊕ Of (Pair × Pair)) → Two Bit Hashes c → Option (Bool ⊕ Big))
    (enc : (c : Ask Unit (Of (Pair × Pair)) (Of Pair) (Of Pair)) → c.Reply Bit Hashes (Of (Pair × Pair)) → _)
    (mid : (c : Try Unit (Of (Pair × Pair)) (Of Pair) (Of (Pair × Pair))) → c.Reply Bit Hashes (Of Pair) (Of Unit) → _),
    (∀ g, enc (.other g) = code (.inl g) ∧ mid (.other g) = code (.inl g)) ∧
    (∀ z, enc (.hash z) = code (.inr z) ∧ mid (.hash z) = code (.inr z)) ∧ ∀ c, Function.Injective (code c) :=
  ⟨fun | .inl _, b => some (.inl b) | .inr _, c => some (.inr c), fun | .other _, b => some (.inl b) | .hash _, c => some (.inr c) | _, _ => none,
    fun | .other _, b => some (.inl b) | .hash _, c => some (.inr c) | _, _ => none, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    fun | .inl _, _, _, h => Sum.inl.inj (Option.some.inj h) | .inr _, _, _, h => Sum.inr.inj (Option.some.inj h)⟩
end Vrf.Nizk.Witness
