import PrunedLedger.PaddedPlans
import PrunedLedger.RowsMintToy
import Ledger.KernelNonVacuity
/-! A 3-of-4 account pays one payee under each file (wide under Sp) -/
namespace PrunedLedger.M.ToyQuorumPay
open PrunedLedger.ToySizeRuns
set_option maxRecDepth 100000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 400000
def row (f : File) : Row := ⟨0, 1, 2, 5, 6, 4, f, if f = .Sp then 2 else 3, 3, [5]⟩
def T (f : File) : Table := ⟨P, 1, [row f]⟩
def G : Tokens := ⟨fun η a l => mix (H .ot [η, H .tk [a]]) l, fun o l t => t == mix o l⟩
def Q : Kem := ⟨fun c => (c, c), fun k c => (c, mix k c), fun k c => some (mix k c), fun _ => true⟩
def R : Roster := ⟨3, [11, 12, 13, 14].map (pairOf H S · 1 0), 77⟩
def N : Note Nat := ⟨addr (R.keys H) 0, 30, H .mint [7], 47⟩
def ch : WChain := [[mint H (N.tri H).κ 7 30], [], [], []]
def O (f : File) (l : List Nat) : Order := ⟨row f, R, l.map fun i => seedSigner H 1 0 (i, 11 + i, 50 + i),
  ⟨0, 5, 5, 5⟩, 1, [(0, N)], [{ Acct.str H Q ⟨5, 6⟩ 5 10 with ξ := 3, v := 20 }], 11, 8, 2, 0, 0, 6, [], 9, 5,
  fun r i => H .co [1, r, i], fun i j => H .co [2, i, j]⟩
def J (f l) := (O f l).job (T f) H Q
instance (T H S G x e) : Decidable (LinkedOwners.Files T H S G x e) := by unfold LinkedOwners.Files; infer_instance
theorem good (f) : ((T f).Ok ∧ (T f).Sound ∧ (J f [3, 0, 1]).Answered (T f) H G) ∧ (O f [3, 0, 1]).Ok (T f) H S Q ∧ Wd (T f) H (ch ++ [[]]) ∧
    Sized (T f) ch.pub ∧ (J f [3, 0, 1]).Due (T f) H ch [] 4 1 ∧ (J f [3, 0, 1]).Young (T f) H ch.pub 4 ∧
    ¬ LinkedOwners.Files (T f) H S G ((J f [3, 0, 3]).eff (T f) H) ((J f [3, 0, 3]).ev (T f) H S G) := by
  cases f <;> exact ⟨⟨⟨rfl, ⟨_, .head _, rfl⟩, by decide, List.forall_mem_singleton.2 (by constructor <;> decide)⟩,
    ⟨by decide, by decide⟩, fun _ _ _ => by simp [G]⟩, by constructor <;> decide +kernel, by decide +kernel,
    by decide +kernel, by constructor <;> decide +kernel, by decide +kernel, by decide +kernel⟩
/-- a signer of tokens that refuses one label -/
def G' : Tokens := ⟨fun η a l => if l = 0 then G.sign η a l + 1 else G.sign η a l, G.ver⟩
theorem refusing : ¬ G'.Correct H ∧ (J .Eo [3, 0, 1]).Answered (T .Eo) H G' :=
  ⟨fun h => absurd (h 0 0 0) (by simp [G', G]), fun _ => by decide +kernel⟩
theorem clean (f) : Clean H ((J f [3, 0, 1]).calls (T f) H ch [] 4 1) := by cases f <;> exact clean_of (by decide +kernel)
end PrunedLedger.M.ToyQuorumPay
