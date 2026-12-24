import Vrf.Core.Main
import Vrf.Core.Witness.Groups
import Vrf.Core.Witness.LedgerMembers
/-! # Premises of the laws that hold together -/
noncomputable section
namespace Vrf.Core.Witness
open Classical Common Quantum

section
variable (K C X M Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
theorem blind_still (n : ℕ) : (Ledger.blind K C X M Y n).Still (unif Y) 1 := by
  rintro (z | _) s hx
  · let up := call (R := Two (Ledger.Answer K C X M Y) (Two Nothing fun _ : Fin n × X => Y)) (.inl z)
    cases z with
    | check w => exact ⟨(fun b : Bool => b || decide (w ∈ s.2)) <$> up, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    | _ => exact ⟨up, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · cases hx
end

section
open Table
variable (N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
/-- The simulator of the table for the owner of a tag. It also counts the links. -/
@[reducible] def tagSim (b : Bool) : ((tag N K C Y).system 1 b).Sim where
  τ := ((Fin N → C) × (Fin N → K)) × ℕ
  Z := Empty
  V := Nothing
  ν _ := .pure ()
  start := (fun t => (fun _ => t.1, t, 0)) <$> sample (unif _)
  oracle z t := (·, t) <$> (tied N K C Y t.1 z).elim (left (left (call z))) fun u => do
    (← right (call (0, u.1))).elim (left (left (call z))) fun y => pure (u.2 y)
  defined _ _ := pure true
  agrees | .reply .., t => pure (true, t) | .prove _ j .., t => pure (decide (j < t.2) || b, t)
  act | .reply .., _, t => pure ((some (), ()), t.1, t.2 + 1)
      | .prove _ j x _, _, t => pure (if j < t.2 then some (some (t.1.2 x), ()) else none, t)
  keeps | .reply .., _ => rfl
        | .prove _ j .., t => by
          show ((((if j < t.2 then _ else _ : Option _).bind _).isSome || b) = (decide _ || b)); split <;> simp [*]
theorem tagSim_still (b) : (tagSim N K C Y b).Still (fun _ => unif Y) 2 :=
  (systemPlayed _ Unit _ _ (fun _ _ => pure True) (fun _ => unif Y) true).2.2.2.2 _ 2 |>.1 (fun z t => ⟨_, by
    cases tied N K C Y t.1 z with
    | none => exact ⟨rfl, two_pos, fun _ => trivial⟩
    | some u => exact ⟨rfl, two_pos, fun | none => ⟨rfl, one_pos, fun _ => trivial⟩ | some _ => trivial⟩, rfl⟩) fun p => p.elim

/-- On the table, the menu of the true output is single and local, the prover keeps no state, and the grades hold at rate 0. -/
def Graded : Prop := let S := vrf N K C Y; let E := rom N K C Y; let M := menu N K C Y
  Tabled E (fun _ => true) ∧ M.Single ∧ S.Gapped E M 0 ∧ S.Listed E ({·}) M 0 0 1 ∧ S.Stateless ∧ S.Costs N 1 ∧
  ∀ k, let inner : S.PK → S.In → _ := fun c x => .inr ((c, x), k); Function.Injective (Function.uncurry inner) ∧ M.Local inner
theorem graded : Graded N K C Y :=
  have g := Table.graded (N := N) (K := K) (C := C) (Y := Y)
  ⟨Proof.whole_tabled (Proof.whole_random _) _, g.1.1, g.1, g.2.1, (g.2.2 (Classical.arbitrary K)).2.1, costs,
    fun k => ⟨(g.2.2 k).2.2.1, (g.2.2 k).2.2.2.1⟩⟩

/-- The tag agrees with other code, whose request draws a bit and drops it, and it has a simulator and a player that hashes and asks. -/
def Recoded : Prop := let T := tag N K C Y; let E := rom N K C Y
  let q (k : T.PK) : Prog _ (Answer N K C Y) (T.Req × T.Wait) := .draw (unif Bool) fun _ => .ret ((), k)
  Agree E T.keygen T.keygen ∧ (∀ k s x, Agree E (T.eval k s x) (T.eval k s x)) ∧ (∀ k, Agree E (T.request k) (q k)) ∧
  (∀ s z, Agree E (T.reply s z) (T.reply s z)) ∧ (∀ w z, Agree E (T.check w z) (T.check w z)) ∧
  (∀ s l x a, Agree E (T.prove s l x a) (T.prove s l x a)) ∧ (∀ k x π, Agree E (T.verify k x π) (T.verify k x π)) ∧
  ∀ b, Nonempty (T.system 1 b).Sim ∧ ∃ A : (T.system 1 b).Player Prop, ∀ k, ¬ Law.Calls Sum.isLeft (A k) 0 ∧ ¬ Law.Calls Sum.isRight (A k) 0
theorem recoded (x : Fin N) : Recoded N K C Y :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => (PMF.bind_const ..).symm, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun b => ⟨⟨tagSim N K C Y b⟩, fun k => .ask (.inl (.inr ((k 0, x), Classical.arbitrary K))) fun y =>
      .ask (.inr (.output (0, x))) fun o => .ret (o = some y), fun _ => ⟨fun h => Nat.not_succ_le_zero _ h.1,
        fun h => Nat.not_succ_le_zero _ (h.2 (Classical.arbitrary Y)).1⟩⟩⟩
/-- Beside a further oracle on numbers, there are attackers on the table that call it. -/
def Widened : Prop := let V : ℕ → Type := fun _ => Bool
  let S := (vrf N K C Y).toVerifier.via fun z => left (R' := V) (call z); let U := (user N K C Y).wider V
  (∃ A : Unit → Prog _ (Two (Answer N K C Y) V) S.Claim, ¬ Law.Calls Sum.isRight (A ()) 0) ∧
  (∃ A : Unit → Prog _ (Two (Answer N K C Y) V) (S.Claim × S.Proof), ¬ Law.Calls Sum.isRight (A ()) 0) ∧
  (∃ A : Unit → Prog _ (Two (Answer N K C Y) V) (S.Claim × S.Claim), ¬ Law.Calls Sum.isRight (A ()) 0) ∧
  Nonempty (U.Entry → PMF U.Out) ∧ ∃ A : U.Tester, ∀ k, ¬ Law.Calls (· matches .inl (.inr _)) (A k) 0
theorem widened (x : Fin N) : Widened N K C Y :=
  have c : (vrf N K C Y).Claim := (fun _ => Classical.arbitrary C, x, Classical.arbitrary K)
  ⟨⟨fun _ => .ask (.inr 0) fun _ => .ret c, fun h => Nat.not_succ_le_zero _ h.1⟩,
    ⟨fun _ => .ask (.inr 0) fun _ => .ret (c, c.2.2), fun h => Nat.not_succ_le_zero _ h.1⟩,
    ⟨fun _ => .ask (.inr 0) fun _ => .ret (c, c), fun h => Nat.not_succ_le_zero _ h.1⟩, ⟨fun _ => unif Y⟩,
    fun _ => .ask (.inl (.inr 0)) fun b => .ask (.inr (.inr (0, x))) fun y => .ret (b = y.isSome), fun _ h => Nat.not_succ_le_zero _ h.1⟩
end

/-- The blind simulator of the ledger answers each oracle call from one value, and the simulator of the tag from two. -/
theorem stillMet : (Ledger.blind (Fin (2 ^ 128)) (Fin (2 ^ 512)) (Fin (2 ^ 20)) Bool (Fin (2 ^ 256)) (2 ^ 20)).Still (unif _) 1 ∧
    ∀ b, (tagSim (2 ^ 20) (Fin (2 ^ 128)) (Fin (2 ^ 512)) (Fin (2 ^ 256)) b).Still (fun _ => unif _) 2 :=
  ⟨blind_still _ _ _ _ _ _, tagSim_still _ _ _ _⟩
/-- The premises on grades, single candidates, forks and many users hold together on the table. -/
theorem gradesMet : Graded (2 ^ 20) (Fin (2 ^ 128)) (Fin (2 ^ 512)) (Fin (2 ^ 256)) := graded _ _ _ _
/-- On the same table, the premises on other code for a tag hold, and attackers on further oracles exist. -/
theorem recodeMet : Recoded (2 ^ 20) (Fin (2 ^ 128)) (Fin (2 ^ 512)) (Fin (2 ^ 256)) ∧
    Widened (2 ^ 20) (Fin (2 ^ 128)) (Fin (2 ^ 512)) (Fin (2 ^ 256)) := ⟨recoded _ _ _ _ 0, widened _ _ _ _ 0⟩
end Vrf.Core.Witness
