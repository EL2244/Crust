import Vrf.Symmetric.Sets.Main
import Vrf.Symmetric.Secret.Proof.Small
import Vrf.Symmetric.Secret.Witness.Bridges
/-! # The theorems on all sets, with numbers -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Vrf.Core Vole AsconVrf Vrf.Ascon
open Common hiding right Block PK
open Cipher (Dg Blk)

section
variable {In : Type} (bytes : In → Bytes) (m ν : ℕ)
/-- A tester on strings that also calls a permutation. -/
abbrev Caller := (onStrings bytes m).Pub → Prog _ (Two (onStrings bytes m).Tests fun _ : Bool × Block => Block) Prop
variable {bytes m} (A : Caller bytes m)
/-- The counts of AllBridge. -/
def Caller.Fits (h q n l : ℕ) : Prop :=
  (∀ k, Law.Calls Sum.isRight (A k) h) ∧ (∀ k, Law.Calls (onOracle Sum.isLeft) (A k) q) ∧ (∀ k, Law.Calls (onOracle onRequest) (A k) n) ∧
    ∀ k, Law.Calls (onOracle onChallenge) (A k) l
/-- The error is 2^-42, and the player's chance at an ideal permutation is at most 2^-37. -/
def Caller.Small : Prop :=
  let B := Many.Caller.lister ((sets In).system (2 * ν)) (jointSubjects In) (dressAll In) (sets In).wary True
    ((passing _ (relay In m)).run ((passingLayer _ (typer bytes m)).run A))
  let C := keyedOn expand In (common In)
  (onStrings bytes m).pseudorandom wideWorld (fun _ => (unif Dg).map str) (fun k => drawn (fun a => .pure (both Ascon.P a)) (A k)) ≤
    1 / 2 ^ 42 + C.listingAny m (beside (jointWorld In) (.fixed (both Ascon.P))) B ∧
  C.listingAny m (idealWorld expand In (sets In).ideal) B ≤ 1 / 2 ^ 37
/-- The error of AllSecret is 2^-42. -/
def Plain (A : (onStrings bytes m).Tester) : Prop :=
  (onStrings bytes m).pseudorandom wideWorld (fun _ => (unif Dg).map str) A ≤
    1 / 2 ^ 42 + (jointFrame In).keyed.listingAny m (jointWorld In) (allLister bytes m ν A)
end
/-- Two users at ν = 4, with at most 2^64 calls of the permutation, 2^64 calls of the other oracles, 2^62 requests and 2^63
challenges. A tester with one call of each kind is a case, and none of its counts can be 0. -/
def AllApplied : Prop := ∀ (In : Type) [Finite In] (bytes : In → Bytes), bytes.Injective →
  (∀ (A : (onStrings bytes 2).Tester) (q n : ℕ), (∀ k, Law.Calls Sum.isLeft (A k) q) → (∀ k, Law.Calls onRequest (A k) n) →
    q ≤ 2 ^ 64 → n ≤ 2 ^ 62 → Plain 4 A) ∧
  (∀ (A : Caller bytes 2) h q n l, A.Fits h q n l → h ≤ 2 ^ 64 → q ≤ 2 ^ 64 → n ≤ 2 ^ 62 → l ≤ 2 ^ 63 → A.Small 4) ∧
  (Nonempty In → ∃ A : Caller bytes 2, (∀ h q n l, A.Fits h q n l ↔ 0 < h ∧ 0 < q ∧ 0 < n ∧ 0 < l) ∧ A.Small 4)
attribute [local irreducible] nvAll setsErr in
theorem sets_small (In : Type) {q n : ℕ} (hq : q ≤ 2 ^ 64) (hn : n ≤ 2 ^ 62) (x : ℝ) :
    setsErr (2 ^ 10) (nvAll In) (1 / 2 ^ 128) 4 (q + 2 * 1920) (n * 3) + x + twinErr 2 ≤ 1 / 2 ^ 42 + x :=
  (add_right_comm ..).trans_le (add_le_add_left ((Sets.Main.allFigure In 2 4 q n 0 (.inr ⟨rfl, rfl⟩) (by omega) (by norm_num)).trans
    ((add_le_add_right (by norm_num) _).trans (work_small (c := 3840) (n := n * 3) hq (by norm_num) (by omega) (proves.2 In).2
      (by push_cast; ring)))) _)
attribute [local irreducible] nvAll setsErr idealErrAny in
theorem allApplied : AllApplied := fun In _ bytes inj => by
  have one (A : Caller bytes 2) (h q n l) (f : A.Fits h q n l) (hh : h ≤ 2 ^ 64) (hq : q ≤ 2 ^ 64) (hn : n ≤ 2 ^ 62) (hl : l ≤ 2 ^ 63) : A.Small 4 := by
    have b := Sets.Main.allBridge In bytes 2 4 inj (by omega) A h q n l f.1 f.2.1 f.2.2.1 f.2.2.2
    refine ⟨b.1.trans (sets_small In hq hn _), b.2.trans ?_⟩
    have v : n * (3 * nvAll In) ≤ 2 ^ 62 * (3 * 2 ^ 23) := Nat.mul_le_mul hn (Nat.mul_le_mul_left _ (proves.2 In).2)
    generalize n * (3 * nvAll In) = w at v
    exact (Sharp.errAny_le (u := 2 * q + 2 * n + l + 4) (m := 2) (Q := 2 ^ 90) (by omega) (by omega) (by omega) (by norm_num)).trans (by norm_num)
  refine ⟨fun A q n a b hq hn => (Sets.Main.allSecret In bytes 2 4 inj (by omega) A q n a b).trans (sets_small In hq hn _), one, fun ⟨x⟩ => ?_⟩
  let A : Caller bytes 2 := fun _ => .ask (.inr (true, 0)) fun _ =>
    .ask (.inl (.inl (.inl (.inr [])))) fun _ => .ask (.inl (.inr (.inl (.act (.prove 1 x .slow))))) fun _ =>
    .ask (.inl (.inr (.inr (0, x)))) fun _ => .ret True
  have k : (onStrings bytes 2).Pub := fun _ => ⟨List.replicate 56 default, List.length_replicate⟩
  have a (h q n l) : A.Fits h q n l ↔ 0 < h ∧ 0 < q ∧ 0 < n ∧ 0 < l := by
    refine ⟨fun s => ⟨(s.1 k).1, ((s.2.1 k).2 (0 : Block)).1, (((s.2.2.1 k).2 (0 : Block)).2 (0 : Dg)).1,
      ((((s.2.2.2 k).2 (0 : Block)).2 (0 : Dg)).2 (none, ())).1⟩, fun ⟨a, b, c, d⟩ => ?_⟩
    refine ⟨fun _ => Law.calls_mono (n := 1) ?_ a, fun _ => Law.calls_mono (n := 1) ?_ b, fun _ => Law.calls_mono (n := 1) ?_ c,
      fun _ => Law.calls_mono (n := 1) ?_ d⟩ <;> repeat' first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  exact ⟨A, a, one A 1 1 1 1 ((a ..).2 (by simp)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
end Vrf.Symmetric.Coded
