import Vrf.Symmetric.Written.Statement
import Vrf.Symmetric.Statement.CrateJoined
/-! # The quantum bound on the crate, on bytes

An attacker on bytes gives an attacker on the typed crate with the same registers, slots and layers. It answers strings that
stand for no point from a table of its own, which it fills before each layer at the points that the layer reads. The two attackers
have one δ and one advantage, so each bound for the typed crate holds on bytes. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole Qrom Quantum Function

section Hold
variable {I J Q G Z α β : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {S : Regs} (ν : (z : Z) → PMF (V z))
/-- Draws the listed points that the table lacks. -/
def filling : List Z → ((z : Z) → Option (V z)) → (((z : Z) → Option (V z)) → Tree S Q R α) → Tree S Q R α
  | [], T, k => k T
  | z :: l, T, k => if T z = none then .draw (ν z) fun v => filling l (update T z (some v)) k else filling l T k
/-- The private point that a routine reads first. -/
def ownPoint : Prog (Q ⊕ Z) (Two R V) β → Option Z | .ask (.inr z) _ => some z | _ => none
/-- The tree that holds the oracles ν in the table T. -/
def holding : Tree S (Q ⊕ Z) (Two R V) α → ((z : Z) → Option (V z)) → Tree S Q R α
  | .ret a, _ => .ret a
  | .draw p k, T => .draw p fun b => holding (k b) T
  | .ask (.inl x) k, T => .ask x fun r => holding (k r) T
  | .ask (.inr z) k, T => (T z).elim (.draw (ν z) fun v => holding (k v) (update T z (some v))) fun v => holding (k v) T
  | .act m op k, T => .act m op fun o => holding (k o) T
  | .layer l f k, T => filling ν (Finset.univ.toList.filterMap fun x => ownPoint (f x)) T fun T' =>
      .layer l (fun x => fixSide (fun z => (T' z).getD (ν z).support_nonempty.some) (f x)) (holding k T')
/-- **The reduction:** the attacker inside the layer L, whose oracles it holds. -/
def within (L : Layer I R α J RG β) (A : Attacker I Q R α) : Attacker J G RG β :=
  ⟨A.S, A.start, fun j => holding L.ν ((A.through L).tree j) fun _ => none⟩
/-- At most q calls that o marks in d layers, h classical ones, and n messages that m marks. -/
def Fits (o m : Q → Bool) (q d h n : ℕ) (A : Attacker I Q R α) : Prop := A.Caps o 1 q d h ∧ ∀ i, Law.Calls m (A.tree i).skel n
/-- The reduction keeps the counts, and has the law of the layer around the attacker under every host. -/
def Keeps (L : Layer I R α J RG β) (o m : Q → Bool) (o' m' : G → Bool) : Prop := ∀ (A : Attacker I Q R α) q d h n, Fits o m q d h n A →
  Fits o' m' q d h n (within L A) ∧ ∀ j, Same (L.run A.shadow j) ((within L A).shadow j)
/-- The attacker that computes π in the place of the further calls. -/
def solved (π : (z : Z) → V z) (A : Attacker I (Q ⊕ Z) (Two R V) α) : Attacker I Q R α := ⟨A.S, A.start, fun i => solve π (A.tree i)⟩
/-- The marks of oracles and of messages, beside further calls. -/
abbrev oracles : (Q ⊕ G) ⊕ Z → Bool := Sum.elim Sum.isLeft all
abbrev messages : (Q ⊕ G) ⊕ Z → Bool := Sum.elim Sum.isRight fun _ => false
end Hold
/-- **The player and the tester lift,** also with further calls passed on. -/
def WrittenAttackers : Prop := EachWriting fun C back _ _ ρ U => let L := C.player back U ρ Prop; let L' := C.tester back U ρ
  Keeps L Sum.isLeft Sum.isRight Sum.isLeft Sum.isRight ∧ Keeps L' Sum.isLeft Sum.isRight Sum.isLeft Sum.isRight ∧
  ∀ (M : Type) (RM : M → Type), Keeps (passingLayer RM L) oracles messages oracles messages ∧
    Keeps (passingLayer RM L') oracles messages oracles messages

namespace Coded
open AsconVrf Vrf.Ascon
open Cipher (Dg Pt quantumErr npHide)
variable (s : Size) {In : Type} (bytes : In → Bytes) (m : ℕ)
abbrev playerLayer := (writing s bytes).player (back s bytes) (crowd s m) (Hashes.law s) Prop
abbrev testerLayer := (writing s bytes).tester (back s bytes) (crowd s m) (Hashes.law s)
abbrev Perm : Bool × Block → Type := fun _ => Block
/-- Quantum attackers and testers on bytes, and those that also call a permutation. -/
abbrev Foe := Attacker (users s bytes m).Pub _ (Two (Ans s) (users s bytes m).Reply) Prop
abbrev Tester := Attacker (users s bytes m).Pub _ (users s bytes m).Tests Prop
abbrev FoeOn := Attacker (users s bytes m).Pub _ (Two (Two (Ans s) (users s bytes m).Reply) Perm) Prop
abbrev TesterOn := Attacker (users s bytes m).Pub _ (Two (users s bytes m).Tests Perm) Prop
/-- The simulator on bytes that M gives, its δ, and the advantage against pseudorandomness. -/
def simulator (M : ((crate In (setting s)).system (crowd s m)).Sim) : (users s bytes m).Sim :=
  (writing s bytes).sim (back s bytes) _ (Hashes.law s) (own s In) (Kept.law s In) M
def deltaOf (M : ((crate In (setting s)).system (crowd s m)).Sim) (A : Foe s bytes m) : ℝ :=
  (simulator s bytes m M).delta (world s) (fun _ => (unif Dg).map str) A.shadow
def advantage (A : Tester s bytes m) : ℝ := (users s bytes m).pseudorandom (world s) (fun _ => (unif Dg).map str) A.shadow
/-- **Each typed bound holds on bytes,** for any number of users and any typed simulator: the named attacker has the same counts,
and the same δ or advantage. -/
def Carries : Prop := ∀ (s : Size) (In : Type) (bytes : In → Bytes) (m q d h n : ℕ), bytes.Injective →
  let T := (crate In (setting s)).system (crowd s m); let E := typedWorld s (In := In); let μ : T.Entry → PMF T.Out := fun _ => unif Dg
  let L := playerLayer s bytes m; let L' := testerLayer s bytes m
  (∀ (M : T.Sim) k, 1 ≤ k → M.Still μ k → (simulator s bytes m M).Still (fun _ => (unif Dg).map str) k) ∧
  (∀ A : Foe s bytes m, Fits Sum.isLeft Sum.isRight q d h n A → Fits Sum.isLeft Sum.isRight q d h n (within L A) ∧
    ∀ M : T.Sim, deltaOf s bytes m M A = M.delta E μ (within L A).shadow) ∧
  (∀ A : Tester s bytes m, Fits Sum.isLeft Sum.isRight q d h n A → Fits Sum.isLeft Sum.isRight q d h n (within L' A) ∧
    advantage s bytes m A = T.pseudorandom E μ (within L' A).shadow) ∧
  ∀ π : (a : Bool × Block) → Perm a,
    (∀ A : FoeOn s bytes m, Fits oracles messages q d h n A → let B := within (passingLayer Perm L) A
      Fits oracles messages q d h n B ∧ ∀ M : T.Sim, deltaOf s bytes m M (solved π A) = M.delta E μ (solved π B).shadow) ∧
    ∀ A : TesterOn s bytes m, Fits oracles messages q d h n A → let B := within (passingLayer Perm L') A
      Fits oracles messages q d h n B ∧ advantage s bytes m (solved π A) = T.pseudorandom E μ (solved π B).shadow
/-- A claim on one owner at each set, for inputs with distinct strings, q calls in d layers, h classical ones and n messages. -/
def EachOwner (C : ∀ (s : Size) (In : Type) [Fintype In] [Fintype (Pt (P s In))] [Fintype (St In)], (In → Bytes) →
    (_q _d _h _n : ℕ) → Prop) : Prop :=
  ∀ (s : Size) (In : Type) [Fintype In] [Fintype (Pt (P s In))] [Fintype (St In)] (bytes : In → Bytes) (q d h n : ℕ),
    bytes.Injective → C s In bytes q d h n
/-- **The crate on bytes against quantum queries,** with the root of CrateQuantum and CrateTester. -/
def Quantum : Prop := EachOwner fun s In _ _ _ bytes q d h n => ∀ ν, 0 < ν → let u := setting s
  let root (B : AsconVrf.Foe In u) := √((4 * d + 1) * ((probed In u).chance (aesWorld In u) ((probed In u).predicts (q + 1)) (predictor ν B) +
    quantumErr (P s In) ν n (work q d (h + 1280 + n * npHide (P s In) : ℕ))))
  (simulator s bytes 1 (honestly In u)).Still (fun _ => (unif Dg).map str) 3 ∧
  (∀ A : Foe s bytes 1, Fits Sum.isLeft Sum.isRight q d h n A →
    deltaOf s bytes 1 (honestly In u) A ≤ root (within (playerLayer s bytes 1) A) + 2 / 2 ^ 128) ∧
  ∀ A : Tester s bytes 1, Fits Sum.isLeft Sum.isRight q d h n A → let B := answering (within (testerLayer s bytes 1) A)
    (∀ b, Fits Sum.isLeft Sum.isRight q d h n (B b)) ∧ |advantage s bytes 1 A| ≤ root (B true) + root (B false) + 4 / 2 ^ 128
/-- **The figures of CrateJoined and TesterJoined on bytes,** for attackers that call Ascon's permutation and inputs of 32 bytes. -/
def Joined : Prop := EachOwner fun s In _ _ _ bytes q d h n => Fintype.card In ≤ 2 ^ 256 → let u := setting s
  let W := idealWork In u q d h n
  ∀ r ∈ [(64, 34), (32, 55)], n ≤ 2 ^ r.1 → W ≤ 2 ^ 122 → let root (γ : ℝ) := √((4 * d + 1) * (492 * W / 2 ^ 128 + 1 / 2 ^ r.2 + γ))
  (∀ A : FoeOn s bytes 1, Fits oracles messages q d h n A →
    let γ := excess (within (passingLayer Perm (playerLayer s bytes 1)) A : Caller' In u) (q + 1)
    let δ := deltaOf s bytes 1 (honestly In u) (solved (both Ascon.P) A)
    δ ≤ root γ + 2 / 2 ^ 128 ∧ ((4 * d + 1) * W ≤ 2 ^ 117 → 4 * d + 1 ≤ 2 ^ (r.2 - 7) → δ ≤ 1 / 2 + √((4 * d + 1) * γ) + 2 / 2 ^ 128)) ∧
  ∀ A : TesterOn s bytes 1, Fits oracles messages q d h n A →
    let B := AsconVrf.TesterOn.answering (In := In) (u := u) (within (passingLayer Perm (testerLayer s bytes 1)) A)
    let γ b := excess (B b) (q + 1); let adv := |advantage s bytes 1 (solved (both Ascon.P) A)|
    (∀ b, Fits oracles messages q d h n (B b)) ∧ adv ≤ root (γ true) + root (γ false) + 4 / 2 ^ 128 ∧
    ((4 * d + 1) * W ≤ 2 ^ 115 → 4 * d + 1 ≤ 2 ^ (r.2 - 9) → adv ≤ 1 / 2 + √((4 * d + 1) * γ true) + √((4 * d + 1) * γ false) + 4 / 2 ^ 128)
end Coded
end Vrf.Symmetric
